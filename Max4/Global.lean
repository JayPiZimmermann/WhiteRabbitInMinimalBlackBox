import Max4.Basic

/-!
# Computing `max4` everywhere needs five first-layer neurons

Write `sⱼ = Σᵢ (W₁)ⱼᵢ` for the weight sum of first-layer neuron `j`. Along the diagonal `max4`
only shifts, `max4 (t𝟙 + w) = t + max4 w`, while at `t = Tε` with `T` large every neuron with
`ε sⱼ < 0` is off. So if `net.eval = max4`, the rows with `ε sⱼ ≥ 0` have no common nonzero
orthogonal vector `w`: else the network could not see the step from `t𝟙` to `t𝟙 ± w`, which
changes `max4` by `max4 (±w)`, nonzero for one of the signs (`Global.exists_detector`). With
`w = 𝟙` and `ε = -1` some neuron has `sⱼ < 0`; with `ε = 1` the at most `h₁ - 1` rows with
`sⱼ ≥ 0` must then span `ℝ⁴`. Hence `h₁ ≥ 5`.
-/

namespace Max4

open BigOperators

namespace Global

/-- `max4` commutes with translation along the diagonal. -/
theorem max4_add_const (c : ℝ) (w : Point 4) : max4 (fun i => c + w i) = c + max4 w := by
  simp only [max4, max_add_add_left]

/-- If `net` computes `max4`, then for every `ε` and every `v ≠ 0` some first-layer neuron
with `ε sⱼ ≥ 0` is not orthogonal to `v`. -/
theorem exists_detector {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) (h : net.eval = max4) (ε : ℝ)
    {v : Point 4} (hv : v ≠ 0) :
    ∃ j, 0 ≤ ε * ∑ i, net.W₁ j i ∧ ∑ i, net.W₁ j i * v i ≠ 0 := by
  by_contra hno
  push_neg at hno
  -- Replace `v` by `w = ±v` with `max4 w ≠ 0`.
  obtain ⟨w, hw, hwj⟩ : ∃ w : Point 4, max4 w ≠ 0 ∧
      ∀ j, 0 ≤ ε * ∑ i, net.W₁ j i → ∑ i, net.W₁ j i * w i = 0 := by
    by_cases h0 : max4 v = 0
    · refine ⟨-v, fun h1 => hv (funext fun k => ?_), fun j hj => ?_⟩
      · have := le_max4 (-v) k
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        linarith [le_max4 v k]
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hno j hj, neg_zero]
    · exact ⟨v, h0, hno⟩
  -- Far along the diagonal the neurons with `ε sⱼ < 0` are off.
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ j, ε * ∑ i, net.W₁ j i < 0 →
      T * (ε * ∑ i, net.W₁ j i) + (|∑ i, net.W₁ j i * w i| + |net.b₁ j|) ≤ 0 := by
    refine ⟨∑ j, (|∑ i, net.W₁ j i * w i| + |net.b₁ j|) / |ε * ∑ i, net.W₁ j i|,
      fun j hj => ?_⟩
    have := (div_le_iff (abs_pos.2 hj.ne)).1 (Finset.single_le_sum (f := fun j =>
      (|∑ i, net.W₁ j i * w i| + |net.b₁ j|) / |ε * ∑ i, net.W₁ j i|)
      (fun j _ => div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (Finset.mem_univ j))
    rw [abs_of_neg hj, mul_neg] at this
    linarith
  -- There the first layer cannot see the step from `T ε 𝟙` to `T ε 𝟙 + w`.
  have hpre : ∀ j (u : Point 4), ∑ i, net.W₁ j i * (T * ε + u i) =
      T * (ε * ∑ i, net.W₁ j i) + ∑ i, net.W₁ j i * u i := fun j u => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfirst : ∀ j, relu (∑ i, net.W₁ j i * (T * ε + w i) + net.b₁ j) =
      relu (∑ i, net.W₁ j i * (T * ε + (0 : Point 4) i) + net.b₁ j) := fun j => by
    rw [hpre j w, hpre j 0]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rcases le_or_lt 0 (ε * ∑ i, net.W₁ j i) with hj | hj
    · rw [hwj j hj, add_zero]
    · have h1 := hT j hj
      have h2 := le_abs_self (∑ i, net.W₁ j i * w i)
      have h3 := abs_nonneg (∑ i, net.W₁ j i * w i)
      have h4 := le_abs_self (net.b₁ j)
      rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  have key : net.eval (fun i => T * ε + w i) = net.eval (fun i => T * ε + (0 : Point 4) i) := by
    simp only [Network.eval, hfirst]
  rw [h, max4_add_const, max4_add_const, add_right_inj] at key
  exact hw (key.trans (by simp [max4]))

end Global

/-- A two-hidden-layer network that computes `max4` everywhere has at least five
first-layer neurons. (Six is sharp; this weaker bound is all that is used here.) -/
theorem five_le_of_eval_eq_max4 {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) (h : net.eval = max4) :
    5 ≤ h₁ := by
  -- `ε = -1`, `v = 𝟙`: some neuron has negative weight sum.
  obtain ⟨j₀, hj₀, hj₀'⟩ := Global.exists_detector net h (-1) (v := fun _ => 1)
    (fun h1 => one_ne_zero (congrFun h1 0))
  simp only [mul_one] at hj₀'
  -- `ε = 1`: the rows with nonnegative weight sum have no common nonzero orthogonal vector.
  have hinj : Function.Injective (Matrix.mulVecLin
      (Matrix.of fun (j : {j // 0 ≤ ∑ i, net.W₁ j i}) i => net.W₁ j i)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    obtain ⟨j, hj, hj'⟩ := Global.exists_detector net h 1 hv0
    have := congrFun hv ⟨j, by simpa using hj⟩
    exact hj' (by simpa [Matrix.mulVec, Matrix.dotProduct] using this)
  have h4 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [FiniteDimensional.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  have hlt := Fintype.card_subtype_lt (p := fun j : Fin h₁ => 0 ≤ ∑ i, net.W₁ j i) (x := j₀)
    (not_le.2 (lt_of_le_of_ne (by linarith) hj₀'))
  rw [Fintype.card_fin] at hlt
  exact lt_of_le_of_lt h4 hlt

/-- In particular no `(4,2)` network computes `max4`. -/
theorem eval_ne_max4 (net : Network 4 4 2) : net.eval ≠ max4 := fun h =>
  absurd (five_le_of_eval_eq_max4 net h) (by norm_num)

end Max4
