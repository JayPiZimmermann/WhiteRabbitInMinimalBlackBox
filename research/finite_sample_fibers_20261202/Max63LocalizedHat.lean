import research.finite_sample_fibers_20261202.Max63FiniteSeparation

/-! A localized ReLU perturbation in the two unused first-hidden-layer slots
and one unused second-hidden-layer slot of the finite-data MAX interpolant.
The architecture remains exactly (6,3), with all biases allowed. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber
open BigOperators Frontier

noncomputable def affineProbe (w : Fin 4 → ℝ) (b : ℝ) (x : Point 4) : ℝ :=
  (∑ i, w i * x i) + b

noncomputable def localizedHatMax63 (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ) :
    Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], w, fun i => -w i]
  b₁ := ![0, -L, 0, -L, b, -b]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, -1, -1]]
  b₂ := ![0, 0, 1]
  w₃ := ![1, 1, c]
  b₃ := L

lemma relu_add_relu_neg_abs (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, show relu (-t) = 0 from max_eq_left (neg_nonpos.mpr ht),
      abs_of_nonneg ht, add_zero]
  · rw [show relu t = 0 from max_eq_left ht,
      relu_of_nonneg (neg_nonneg.mpr ht), abs_of_nonpos ht, zero_add]

theorem localizedHatMax63_eval (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ)
    (x : Point 4) :
    (localizedHatMax63 L w b c).eval x =
      (lowerThresholdMax63 L).eval x + c * relu (1 - |affineProbe w b x|) := by
  have hsum : (∑ i : Fin 4, -w i * x i) + -b = -affineProbe w b x := by
    simp only [affineProbe, neg_mul, Finset.sum_neg_distrib]
    ring
  have hhat : relu (-relu (affineProbe w b x) + -relu (-affineProbe w b x) + 1) =
      relu (1 - |affineProbe w b x|) := by
    rw [← relu_add_relu_neg_abs]
    congr 1
    ring
  simp only [Network.eval, localizedHatMax63, lowerThresholdMax63,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have hneg : -w 0 * x 0 + (-w 1 * x 1 + (-w 2 * x 2 + -w 3 * x 3)) + -b =
      -affineProbe w b x := by
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using hsum
  have hpos : w 0 * x 0 + (w 1 * x 1 + (w 2 * x 2 + w 3 * x 3)) + b =
      affineProbe w b x := by
    simp only [affineProbe, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hneg, hpos, hhat]
  ring

theorem localizedHatMax63_agrees (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ)
    (x : Point 4) (hx : 1 ≤ |affineProbe w b x|) :
    (localizedHatMax63 L w b c).eval x = (lowerThresholdMax63 L).eval x := by
  rw [localizedHatMax63_eval,
    show relu (1 - |affineProbe w b x|) = 0 from max_eq_left (sub_nonpos.mpr hx),
    mul_zero, add_zero]

theorem localizedHatMax63_at_center (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ)
    (x : Point 4) (hx : affineProbe w b x = 0) :
    (localizedHatMax63 L w b c).eval x = (lowerThresholdMax63 L).eval x + c := by
  rw [localizedHatMax63_eval, hx]
  norm_num [relu]

theorem continuous_localizedHatMax63 (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) :
    Continuous (localizedHatMax63 L w b) := by
  apply (Fiber.continuous_network_iff _).mpr
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun _ : ℝ => (1 : ℝ)); exact continuous_const
  · change Continuous (fun _ : ℝ => (1 : ℝ)); exact continuous_const
  · change Continuous (fun c : ℝ => c); exact continuous_id

theorem localizedHatMax63_realization_injective (L : ℝ) (w : Fin 4 → ℝ)
    (b : ℝ) (x : Point 4) (hx : affineProbe w b x = 0) :
    Function.Injective (fun c => (localizedHatMax63 L w b c).eval) := by
  intro c d h
  have he := congrFun h x
  dsimp only at he
  rw [localizedHatMax63_at_center L w b c x hx,
    localizedHatMax63_at_center L w b d x hx] at he
  exact add_left_cancel he

#check @localizedHatMax63_eval
#check @localizedHatMax63_agrees
#check @localizedHatMax63_at_center
#check @continuous_localizedHatMax63
#check @localizedHatMax63_realization_injective
#print axioms localizedHatMax63_eval
#print axioms localizedHatMax63_agrees
#print axioms localizedHatMax63_at_center
#print axioms continuous_localizedHatMax63
#print axioms localizedHatMax63_realization_injective

end MaxCaterpillar.FiniteSampleFiber
