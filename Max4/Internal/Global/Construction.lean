import Max4.Internal.Basic

namespace Max4

open BigOperators

/-- The network of widths `(6, 3)` computing `max₄` (zero biases). -/
noncomputable def maxFourNet : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1],
    ![0, 0, 0, -1]]
  b₁ := 0
  W₂ := ![![0, 1, 0, 0, 1, -1], ![0, -1, 0, 0, -1, 1], ![1, -1, 1, -1, -1, 1]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

theorem maxFourNet_eval (x : Point 4) : maxFourNet.eval x = max4 x := by
  simp only [Network.eval, maxFourNet, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_mul, add_zero, zero_add, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  unfold max4
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have hA : relu (x 2 + -x 3) + (relu (x 3) + -relu (-x 3)) = max (x 2) (x 3) := by
    have := relu_sub_add (x 2) (x 3)
    rw [sub_eq_add_neg] at this
    linarith [relu_sub_relu_neg (x 3)]
  have hB : relu (x 0 + -x 1) + (relu (x 1) + -relu (-x 1)) = max (x 0) (x 1) := by
    have := relu_sub_add (x 0) (x 1)
    rw [sub_eq_add_neg] at this
    linarith [relu_sub_relu_neg (x 1)]
  have e2 : relu (-relu (x 2 + -x 3) + (-relu (x 3) + relu (-x 3))) =
      relu (-(relu (x 2 + -x 3) + (relu (x 3) + -relu (-x 3)))) := by ring_nf
  have e3 : relu (relu (x 0 + -x 1) + (-relu (x 2 + -x 3) + (relu (x 1) + (-relu (-x 1) +
      (-relu (x 3) + relu (-x 3)))))) = relu ((relu (x 0 + -x 1) + (relu (x 1) + -relu (-x 1))) -
      (relu (x 2 + -x 3) + (relu (x 3) + -relu (-x 3)))) := by ring_nf
  rw [e2, e3, hA, hB]
  linarith [relu_sub_relu_neg (max (x 2) (x 3)), relu_sub_add (max (x 0) (x 1)) (max (x 2) (x 3)),
    max_comm (max (x 0) (x 1)) (max (x 2) (x 3))]


end Max4
