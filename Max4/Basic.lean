import Mathlib

/-!
# The model

Scalar ReLU networks with two hidden layers of widths `(h₁, h₂)`, arbitrary real
weights and biases, an affine output, and no skip connections; and the maximum
of four real numbers.
-/

namespace Max4

open BigOperators

abbrev Point (N : ℕ) := Fin N → ℝ

/-- The ReLU `σ(t) = max(0, t)`. -/
noncomputable def relu (t : ℝ) : ℝ := max 0 t

/-- Parameters of a network `ℝ^N → ℝ` with two hidden layers of widths `h₁, h₂`.
Matrix rows index the neurons of the receiving layer. -/
structure Network (N h₁ h₂ : ℕ) where
  W₁ : Fin h₁ → Fin N → ℝ
  b₁ : Fin h₁ → ℝ
  W₂ : Fin h₂ → Fin h₁ → ℝ
  b₂ : Fin h₂ → ℝ
  w₃ : Fin h₂ → ℝ
  b₃ : ℝ

/-- The realization `x ↦ w₃ · σ(W₂ σ(W₁ x + b₁) + b₂) + b₃`. -/
noncomputable def Network.eval {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (x : Point N) : ℝ :=
  (∑ k, net.w₃ k * relu
    ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) + net.b₃

/-- The maximum of four reals. -/
noncomputable def max4 (x : Point 4) : ℝ := max (max (x 0) (x 1)) (max (x 2) (x 3))

/-! ## ReLU -/

theorem relu_of_nonneg {t : ℝ} (h : 0 ≤ t) : relu t = t := max_eq_right h

theorem relu_of_nonpos {t : ℝ} (h : t ≤ 0) : relu t = 0 := max_eq_left h

theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t

theorem relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  rcases le_total 0 t with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.mpr h), sub_zero]
  · rw [relu_of_nonpos h, relu_of_nonneg (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem continuous_relu : Continuous relu := continuous_const.max continuous_id

/-! ## Basic facts about networks and `max4` -/

theorem Network.continuous_eval {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) :
    Continuous net.eval := by
  unfold Network.eval
  refine (continuous_finset_sum _ fun k _ => continuous_const.mul ?_).add continuous_const
  refine continuous_relu.comp
    ((continuous_finset_sum _ fun j _ => continuous_const.mul ?_).add continuous_const)
  exact continuous_relu.comp
    ((continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)).add
      continuous_const)

theorem continuous_max4 : Continuous max4 :=
  ((continuous_apply 0).max (continuous_apply 1)).max
    ((continuous_apply 2).max (continuous_apply 3))

theorem le_max4 (x : Point 4) (i : Fin 4) : x i ≤ max4 x := by
  unfold max4
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem exists_max4_eq (x : Point 4) : ∃ i, max4 x = x i := by
  obtain ⟨i, hi⟩ : ∃ i, max (x 0) (x 1) = x i :=
    (max_choice (x 0) (x 1)).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  obtain ⟨j, hj⟩ : ∃ j, max (x 2) (x 3) = x j :=
    (max_choice (x 2) (x 3)).elim (fun h => ⟨2, h⟩) (fun h => ⟨3, h⟩)
  unfold max4
  rw [hi, hj]
  exact (max_choice (x i) (x j)).elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)

/-! ## Unused neurons: every width pair can be enlarged -/

/-- Append `m` first-layer neurons with zero incoming and outgoing weights. -/
def Network.padFirst {N h₁ h₂ : ℕ} (m : ℕ) (net : Network N h₁ h₂) : Network N (h₁ + m) h₂ :=
  ⟨Fin.append net.W₁ (fun _ _ => 0), Fin.append net.b₁ (fun _ => 0),
    fun k => Fin.append (net.W₂ k) (fun _ => 0), net.b₂, net.w₃, net.b₃⟩

/-- Append `m` second-layer neurons with zero incoming and outgoing weights. -/
def Network.padSecond {N h₁ h₂ : ℕ} (m : ℕ) (net : Network N h₁ h₂) : Network N h₁ (h₂ + m) :=
  ⟨net.W₁, net.b₁, Fin.append net.W₂ (fun _ _ => 0), Fin.append net.b₂ (fun _ => 0),
    Fin.append net.w₃ (fun _ => 0), net.b₃⟩

theorem Network.padFirst_eval {N h₁ h₂ : ℕ} (m : ℕ) (net : Network N h₁ h₂) :
    (net.padFirst m).eval = net.eval := by
  funext x
  unfold Network.eval Network.padFirst
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]

theorem Network.padSecond_eval {N h₁ h₂ : ℕ} (m : ℕ) (net : Network N h₁ h₂) :
    (net.padSecond m).eval = net.eval := by
  funext x
  unfold Network.eval Network.padSecond
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]

/-- A network of widths `(a, b)` is realized at every larger width pair. -/
theorem Network.exists_widen {N a b h₁ h₂ : ℕ} (net : Network N a b) (ha : a ≤ h₁)
    (hb : b ≤ h₂) : ∃ net' : Network N h₁ h₂, net'.eval = net.eval := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact ⟨(net.padFirst m).padSecond n, by rw [Network.padSecond_eval, Network.padFirst_eval]⟩

end Max4
