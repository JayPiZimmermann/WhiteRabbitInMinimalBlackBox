import Max4.Basic

/-!
# The `(4,2)` threshold network

`F_L(x) = σ(A - B) + σ(B) + L` with `A = σ(x₀ - x₁) + σ(x₁ - L)` and
`B = σ(x₂ - x₃) + σ(x₃ - L)`. It is the maximum of seven affine functions, equals
`max4` wherever `x₁, x₃ ≥ L`, and returns `max t L` on the diagonal `(t,t,t,t)`.
Since every finite set has such a lower bound `L`, widths `(4,2)` fit every finite
`max4`-labelled sample.
-/

namespace Max4

open BigOperators

/-- The threshold network with lower threshold `L`. -/
noncomputable def threshold (L : ℝ) : Network 4 4 2 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]
  b₁ := ![0, -L, 0, -L]
  W₂ := ![![1, 1, -1, -1], ![0, 0, 1, 1]]
  b₂ := ![0, 0]
  w₃ := ![1, 1]
  b₃ := L

@[simp] private theorem vecCons_two₂ {α : Type*} (a : α) (u : Fin 2 → α) :
    Matrix.vecCons a u 2 = u 1 := rfl
@[simp] private theorem vecCons_two₃ {α : Type*} (a : α) (u : Fin 3 → α) :
    Matrix.vecCons a u 2 = u 1 := rfl
@[simp] private theorem vecCons_three {α : Type*} (a : α) (u : Fin 3 → α) :
    Matrix.vecCons a u 3 = u 2 := rfl

/-- One pair: `σ(a - b) + σ(b - L) = max(a - L, b - L, a - b, 0)`. -/
theorem pair_eq (a b L : ℝ) :
    relu (a - b) + relu (b - L) = max (max (a - L) (b - L)) (max (a - b) 0) := by
  unfold relu
  simp only [max_def]
  split_ifs <;> linarith

theorem threshold_eval (L : ℝ) (x : Point 4) :
    (threshold L).eval x =
      relu ((relu (x 0 - x 1) + relu (x 1 - L)) - (relu (x 2 - x 3) + relu (x 3 - L))) +
        relu (relu (x 2 - x 3) + relu (x 3 - L)) + L := by
  simp [threshold, Network.eval, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]
  ring_nf

/-- **The threshold network is a maximum of seven affine functions.** -/
theorem threshold_eval_eq_max (L : ℝ) (x : Point 4) :
    (threshold L).eval x =
      max (max4 x) (max L (max (x 0 - x 1 + L) (x 2 - x 3 + L))) := by
  have hB : 0 ≤ relu (x 2 - x 3) + relu (x 3 - L) := add_nonneg (relu_nonneg _) (relu_nonneg _)
  have key : ∀ A B : ℝ, 0 ≤ B → relu (A - B) + relu B = max A B := by
    intro A B hB
    rw [relu_of_nonneg hB]
    rcases le_total A B with h | h
    · rw [relu_of_nonpos (by linarith), max_eq_right h, zero_add]
    · rw [relu_of_nonneg (by linarith), max_eq_left h]; ring
  rw [threshold_eval, key _ _ hB, pair_eq, pair_eq, max4]
  apply le_antisymm
  · refine add_le_of_le_sub_right (max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_))
      (max_le (max_le ?_ ?_) (max_le ?_ ?_))) <;>
    simp only [le_sub_iff_add_le, sub_add_cancel, zero_add, le_max_iff, le_refl, true_or, or_true]
  · refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ (max_le ?_ ?_)) <;>
    simp only [← sub_le_iff_le_add, sub_self, add_sub_cancel, le_max_iff, le_refl, true_or,
      or_true]

/-- Above the threshold the network computes `max4` exactly. -/
theorem threshold_eq_max4 {L : ℝ} {x : Point 4} (h₁ : L ≤ x 1) (h₃ : L ≤ x 3) :
    (threshold L).eval x = max4 x := by
  rw [threshold_eval_eq_max]
  refine max_eq_left (max_le ((h₁.trans (le_max4 x 1))) (max_le ?_ ?_))
  · linarith [le_max4 x 0]
  · linarith [le_max4 x 2]

/-- On the diagonal the network returns `max t L`, which is wrong for `t < L`. -/
theorem threshold_diagonal (L t : ℝ) : (threshold L).eval (fun _ => t) = max t L := by
  rw [threshold_eval_eq_max, max4]
  simp only [max_self, sub_self, zero_add]

/-- Every finite set of inputs has a common lower threshold. -/
theorem exists_threshold (S : Finset (Point 4)) : ∃ L : ℝ, ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
  refine ⟨-∑ y in S, (|y 1| + |y 3|), fun x hx => ?_⟩
  have h : |x 1| + |x 3| ≤ ∑ y in S, (|y 1| + |y 3|) :=
    Finset.single_le_sum (f := fun y : Point 4 => |y 1| + |y 3|)
      (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hx
  have h₁ := (abs_le.mp (le_refl |x 1|)).1
  have h₃ := (abs_le.mp (le_refl |x 3|)).1
  constructor <;> linarith [abs_nonneg (x 1), abs_nonneg (x 3)]

/-- **Widths `(4,2)` fit every finite `max4`-labelled sample** (by a network depending on
the sample), and the fitting network is wrong on part of the diagonal. -/
theorem fits_every_finite_sample (S : Finset (Point 4)) :
    ∃ L : ℝ, (∀ x ∈ S, (threshold L).eval x = max4 x) ∧
      (threshold L).eval (fun _ => L - 1) ≠ max4 (fun _ => L - 1) := by
  obtain ⟨L, hL⟩ := exists_threshold S
  refine ⟨L, fun x hx => threshold_eq_max4 (hL x hx).1 (hL x hx).2, ?_⟩
  rw [threshold_diagonal, max4]
  simp only [max_self]
  rw [max_eq_right (by linarith)]
  linarith

end Max4
