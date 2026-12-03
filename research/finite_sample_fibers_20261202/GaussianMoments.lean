import research.finite_sample_fibers_20261202.GaussianMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Second moments of the standard product Gaussian. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory ProbabilityTheory Set

theorem gaussianReal_zero_one_integrable_sq :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [integrable_withDensity_iff (measurable_gaussianPdf 0 1)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp only [gaussianPdf]
  simp_rw [ENNReal.toReal_ofReal (gaussianPdfReal_nonneg 0 1 _)]
  rw [gaussianPdfReal_def]
  have h : Integrable (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) := by
    exact integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)
  convert h.const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ using 1
  funext x
  norm_num
  ring

theorem measurePreserving_eval_standardGaussian (N : ℕ) (i : Fin N) :
    MeasurePreserving (fun x : Point N => x i) (standardGaussian N)
      (gaussianReal 0 1) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  rw [← univ_pi_update_univ]
  rw [standardGaussian, Measure.pi_pi]
  classical
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    rw [Function.update_noteq hji]
    simp
  · simp

theorem gaussianReal_zero_one_memLp_two :
    Memℒp (fun x : ℝ => x) 2 (gaussianReal 0 1) := by
  exact (memℒp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    gaussianReal_zero_one_integrable_sq

theorem standardGaussian_coordinate_memLp_two (N : ℕ) (i : Fin N) :
    Memℒp (fun x : Point N => x i) 2 (standardGaussian N) := by
  simpa only [Function.comp_apply] using
    gaussianReal_zero_one_memLp_two.comp_measurePreserving
      (measurePreserving_eval_standardGaussian N i)

/-- The standard linear-growth gauge is square integrable.  This is the
consumer-facing moment bound for finite ReLU networks. -/
theorem standardGaussian_one_add_sum_abs_memLp_two (N : ℕ) :
    Memℒp (fun x : Point N => 1 + ∑ i : Fin N, |x i|) 2
      (standardGaussian N) := by
  apply (memℒp_const (1 : ℝ)).add
  apply memℒp_finset_sum Finset.univ
  intro i _
  simpa only [Real.norm_eq_abs] using (standardGaussian_coordinate_memLp_two N i).norm

theorem standardGaussian_integrable_linearGrowth_sq (N : ℕ) :
    Integrable (fun x : Point N => (1 + ∑ i : Fin N, |x i|) ^ 2)
      (standardGaussian N) :=
  (standardGaussian_one_add_sum_abs_memLp_two N).integrable_sq

#check @gaussianReal_zero_one_integrable_sq
#check @measurePreserving_eval_standardGaussian
#check @gaussianReal_zero_one_memLp_two
#check @standardGaussian_coordinate_memLp_two
#check @standardGaussian_one_add_sum_abs_memLp_two
#check @standardGaussian_integrable_linearGrowth_sq
#print axioms gaussianReal_zero_one_integrable_sq
#print axioms measurePreserving_eval_standardGaussian
#print axioms gaussianReal_zero_one_memLp_two
#print axioms standardGaussian_coordinate_memLp_two
#print axioms standardGaussian_one_add_sum_abs_memLp_two
#print axioms standardGaussian_integrable_linearGrowth_sq

end MaxCaterpillar.FiniteSampleFiber
