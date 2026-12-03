import research.finite_sample_fibers_20261202.GaussianMoments
import research.finite_sample_fibers_20261202.NetworkLinearGrowth

/-!
# Finite Gaussian MSE for canonical networks

The scalar Gaussian second moment and the deterministic linear-growth bound
combine here.  Thus every fixed finite two-hidden-layer network has a genuine
finite real-valued squared risk against `MAX`, not merely an extended
nonnegative integral that could equal infinity.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory

variable {N h₁ h₂ : ℕ} [NeZero N]

lemma norm_point_le_sum_abs (x : Point N) :
    ‖x‖ ≤ ∑ i : Fin N, |x i| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))).mpr
  intro i
  simpa only [Real.norm_eq_abs] using
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (x j))
      (Finset.mem_univ i)

/-- The network-minus-MAX residual is bounded by an explicit constant times
the square-integrable standard gauge. -/
theorem Network.abs_eval_sub_maximum_le_sum_abs_growth
    (net : Network N h₁ h₂) (x : Point N) :
    |net.eval x - Maximum N x| ≤
      (|net.eval 0| + net.evalLipschitzConstant + 1) *
        (1 + ∑ i : Fin N, |x i|) := by
  let C : ℝ := |net.eval 0| + net.evalLipschitzConstant
  let s : ℝ := ∑ i : Fin N, |x i|
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (abs_nonneg _) net.evalLipschitzConstant_nonneg
  have hs : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  have hnorm : ‖x‖ ≤ s := norm_point_le_sum_abs x
  have hnet := net.abs_eval_le_linear_growth x
  have hmax := abs_maximum_le_norm x
  have htri : |net.eval x - Maximum N x| ≤
      |net.eval x| + |Maximum N x| := abs_sub _ _
  calc
    |net.eval x - Maximum N x| ≤ |net.eval x| + |Maximum N x| := htri
    _ ≤ C * (1 + ‖x‖) + ‖x‖ := add_le_add hnet hmax
    _ ≤ C * (1 + s) + s := by nlinarith
    _ ≤ (C + 1) * (1 + s) := by nlinarith

/-- Every fixed canonical finite network has integrable squared error against
`MAX` under independent standard Gaussian inputs. -/
theorem Network.integrable_sq_error_maximum_standardGaussian
    (net : Network N h₁ h₂) :
    Integrable (fun x : Point N ↦ (net.eval x - Maximum N x) ^ 2)
      (standardGaussian N) := by
  let C : ℝ := |net.eval 0| + net.evalLipschitzConstant + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (add_nonneg (abs_nonneg _) net.evalLipschitzConstant_nonneg) zero_le_one
  have hdom : Integrable
      (fun x : Point N ↦ C ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2)
      (standardGaussian N) :=
    (standardGaussian_integrable_linearGrowth_sq N).const_mul (C ^ 2)
  apply Integrable.mono' hdom
  · exact ((net.lipschitzWith_eval.continuous.sub
      lipschitzWith_maximum.continuous).pow 2).aestronglyMeasurable
  · apply Filter.eventually_of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hab := Network.abs_eval_sub_maximum_le_sum_abs_growth net x
    have hs : 0 ≤ 1 + ∑ i : Fin N, |x i| :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
    have hsq : (net.eval x - Maximum N x) ^ 2 ≤
        (C * (1 + ∑ i : Fin N, |x i|)) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_mul, abs_of_nonneg hC, abs_of_nonneg hs]
      simpa only [C] using hab
    calc
      (net.eval x - Maximum N x) ^ 2 ≤
          (C * (1 + ∑ i : Fin N, |x i|)) ^ 2 := hsq
      _ = C ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2 := by ring

#check @norm_point_le_sum_abs
#check @Network.abs_eval_sub_maximum_le_sum_abs_growth
#check @Network.integrable_sq_error_maximum_standardGaussian
#print axioms Network.integrable_sq_error_maximum_standardGaussian

end MaxCaterpillar.FiniteSampleFiber
