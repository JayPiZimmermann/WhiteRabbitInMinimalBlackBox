import MaxCaterpillar.Fiber.JumpBalance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# A tied ReLU hinge cannot carry a differentiable slope

This scalar lemma is the analytic obstruction behind the equal-coordinate
boundary of the four-feature pair core.  It is intentionally architecture
independent and does not by itself prove a network lower bound.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

theorem not_differentiableAt_relu_zero :
    ¬ DifferentiableAt ℝ (relu : ℝ → ℝ) 0 := by
  intro hrelu
  have hout : DifferentiableAt ℝ relu (-(0 : ℝ)) := by
    simpa using hrelu
  have hneg : DifferentiableAt ℝ (fun t : ℝ => relu (-t)) 0 :=
    hout.comp 0 (hasDerivAt_neg (0 : ℝ)).differentiableAt
  have hsum : DifferentiableAt ℝ (fun t : ℝ => relu t + relu (-t)) 0 :=
    hrelu.add hneg
  have heq : (fun t : ℝ => relu t + relu (-t)) = abs := by
    funext t
    exact Fiber.relu_add_relu_neg_eq_abs t
  rw [heq] at hsum
  exact not_differentiableAt_abs_zero hsum

theorem differentiableAt_scaled_relu_zero_iff (beta : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => beta * relu t) 0 ↔ beta = 0 := by
  constructor
  · intro hdiff
    by_contra hbeta
    have hscaled := hdiff.const_mul beta⁻¹
    have heq : (fun t : ℝ => beta⁻¹ * (beta * relu t)) = relu := by
      funext t
      field_simp [hbeta]
      ring
    apply not_differentiableAt_relu_zero
    rw [← heq]
    exact hscaled
  · rintro rfl
    simpa using differentiableAt_const (c := (0 : ℝ))

#check @not_differentiableAt_relu_zero
#check @differentiableAt_scaled_relu_zero_iff
#print axioms not_differentiableAt_relu_zero
#print axioms differentiableAt_scaled_relu_zero_iff

end MaxCaterpillar.FiniteSampleFiber
