import research.finite_sample_fibers_20261202.Core
import research.finite_sample_fibers_20261202.FullSupportRisk
import research.finite_sample_fibers_20261202.GaussianNetworkIntegrability
import research.finite_sample_fibers_20261202.MultipleOffSampleFreedom
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic

/-!
# Gaussian approximation by the finite-data `(4,2)` threshold family

The lower-threshold `(4,2)` networks converge pointwise to `MAX4` as the
threshold tends to minus infinity.  Their squared residuals admit one
integrable Gaussian dominator, so their genuine standard-Gaussian MSE tends
to zero.  Every fixed threshold still differs from `MAX4` globally and hence
has strictly positive risk.  Thus the infimum is zero but is not attained.

For every fixed finite sample, all sufficiently low thresholds fit every
sample point exactly.  Consequently every positive error tolerance admits a
same-architecture exact finite-data interpolant with risk below that
tolerance.  This is an approximation statement, not population zero loss.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory Set

/-- One thresholded pair equals the exact pair maximum plus a nonnegative
lower-tail correction. -/
theorem thresholdPair_eq_max_add_relu (L a b : ℝ) :
    relu (a - b) + relu (b - L) + L = max a b + relu (L - b) := by
  have hpair := relu_sub_add b a
  rw [max_comm] at hpair
  by_cases h : L ≤ b
  · rw [relu_of_nonneg (sub_nonneg.mpr h),
      relu_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have hbL : b ≤ L := le_of_lt (lt_of_not_ge h)
    rw [relu_of_nonpos (sub_nonpos.mpr hbL),
      relu_of_nonneg (sub_nonneg.mpr hbL)]
    linarith

/-- Exact global error bounds for the `(4,2)` threshold family. -/
theorem lowerThresholdMax42_error_bounds (L : ℝ) (x : Point 4) :
    0 ≤ (lowerThresholdMax42 L).eval x - Maximum 4 x ∧
      (lowerThresholdMax42 L).eval x - Maximum 4 x ≤
        max (relu (L - x 1)) (relu (L - x 3)) := by
  rw [lowerThresholdMax42_eval, Maximum_four, ← max_add_add_right,
    thresholdPair_eq_max_add_relu, thresholdPair_eq_max_add_relu]
  constructor
  · apply sub_nonneg.mpr
    apply max_le_max
    · exact le_add_of_nonneg_right (relu_nonneg _)
    · exact le_add_of_nonneg_right (relu_nonneg _)
  · apply sub_le_iff_le_add.mpr
    apply max_le
    · simpa only [add_comm] using
        add_le_add (le_max_left (max (x 0) (x 1)) (max (x 2) (x 3)))
          (le_max_left (relu (L - x 1)) (relu (L - x 3)))
    · simpa only [add_comm] using
        add_le_add (le_max_right (max (x 0) (x 1)) (max (x 2) (x 3)))
          (le_max_right (relu (L - x 1)) (relu (L - x 3)))

/-- For nonpositive thresholds, one fixed square-integrable Gaussian gauge
dominates every squared residual. -/
theorem lowerThresholdMax42_sq_error_le_gauge
    {L : ℝ} (hL : L ≤ 0) (x : Point 4) :
    ‖((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2‖ ≤
      (1 + ∑ i : Fin 4, |x i|) ^ 2 := by
  have hb := lowerThresholdMax42_error_bounds L x
  have hrelu1 : relu (L - x 1) ≤ |x 1| := by
    unfold relu
    apply max_le (abs_nonneg _)
    linarith [neg_le_abs_self (x 1)]
  have hrelu3 : relu (L - x 3) ≤ |x 3| := by
    unfold relu
    apply max_le (abs_nonneg _)
    linarith [neg_le_abs_self (x 3)]
  have herr : |(lowerThresholdMax42 L).eval x - Maximum 4 x| ≤
      1 + ∑ i : Fin 4, |x i| := by
    rw [abs_of_nonneg hb.1]
    calc
      (lowerThresholdMax42 L).eval x - Maximum 4 x ≤
          max (relu (L - x 1)) (relu (L - x 3)) := hb.2
      _ ≤ max |x 1| |x 3| := max_le_max hrelu1 hrelu3
      _ ≤ |x 1| + |x 3| := max_le
        (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
      _ ≤ 1 + ∑ i : Fin 4, |x i| := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show (Fin.succ 2 : Fin 4) = 3 from rfl]
        linarith [abs_nonneg (x 0), abs_nonneg (x 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ => abs_nonneg (x i)))]
    exact herr)

/-- The exact Gaussian squared risk of the threshold family tends to zero as
the threshold tends to minus infinity. -/
theorem lowerThresholdMax42_gaussianRisk_tendsto_zero :
    Tendsto (fun L : ℝ =>
      squaredRisk (standardGaussian 4) (lowerThresholdMax42 L).eval (Maximum 4))
      atBot (nhds 0) := by
  let F : ℝ → Point 4 → ℝ := fun L x =>
    ((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2
  let bound : Point 4 → ℝ := fun x => (1 + ∑ i : Fin 4, |x i|) ^ 2
  have hmeas : ∀ᶠ L : ℝ in atBot,
      AEStronglyMeasurable (F L) (standardGaussian 4) := by
    exact eventually_of_forall fun L =>
      (Network.integrable_sq_error_maximum_standardGaussian
        (lowerThresholdMax42 L)).aestronglyMeasurable
  have hbound : ∀ᶠ L : ℝ in atBot, ∀ᵐ x : Point 4 ∂standardGaussian 4,
      ‖F L x‖ ≤ bound x := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with L hL
    exact ae_of_all (standardGaussian 4) fun x =>
      lowerThresholdMax42_sq_error_le_gauge hL x
  have hpoint : ∀ᵐ x : Point 4 ∂standardGaussian 4,
      Tendsto (fun L : ℝ => F L x) atBot (nhds 0) := by
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (min (x 1) (x 3))] with L hL
    have h1 : L ≤ x 1 := hL.trans (min_le_left _ _)
    have h3 : L ≤ x 3 := hL.trans (min_le_right _ _)
    simp [F, lowerThresholdMax42_eval_of_lower_bounds L x h1 h3]
  have ht := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound (standardGaussian_integrable_linearGrowth_sq 4) hpoint
  simpa only [squaredRisk, F, bound, integral_zero] using ht

/-- Every fixed threshold fails to represent `MAX4` globally. -/
theorem lowerThresholdMax42_not_global (L : ℝ) :
    ¬ ∀ x, (lowerThresholdMax42 L).eval x = Maximum 4 x := by
  intro h
  apply lowerThresholdMax63_not_exact L
  have heq :
      (lowerThresholdMax63 L).eval (fun _ => L - 1) =
        (lowerThresholdMax42 L).eval (fun _ => L - 1) := by
    rw [lowerThresholdMax63_eval, lowerThresholdMax42_eval]
  rw [heq]
  exact h (fun _ => L - 1)

/-- Hence every member has strictly positive Gaussian MSE, although those
risks tend to zero. -/
theorem lowerThresholdMax42_gaussianRisk_pos (L : ℝ) :
    0 < squaredRisk (standardGaussian 4)
      (lowerThresholdMax42 L).eval (Maximum 4) := by
  have hne : squaredRisk (standardGaussian 4)
      (lowerThresholdMax42 L).eval (Maximum 4) ≠ 0 := by
    intro hzero
    have hint := Network.integrable_sq_error_maximum_standardGaussian
      (lowerThresholdMax42 L)
    change populationSquaredLoss (standardGaussian 4) (Maximum 4)
      (lowerThresholdMax42 L) = 0 at hzero
    have hae := (populationSquaredLoss_eq_zero_iff_ae
      (standardGaussian 4) (Maximum 4) (lowerThresholdMax42 L) hint).mp hzero
    have heq : (lowerThresholdMax42 L).eval = Maximum 4 :=
      ((continuous_network_realization (lowerThresholdMax42 L)).ae_eq_iff_eq
        (standardGaussian 4) continuous_maximum).mp hae
    exact lowerThresholdMax42_not_global L (Function.funext_iff.mp heq)
  have hnonneg : 0 ≤ squaredRisk (standardGaussian 4)
      (lowerThresholdMax42 L).eval (Maximum 4) := by
    change 0 ≤ ∫ x, ((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2
      ∂standardGaussian 4
    exact integral_nonneg fun x => sq_nonneg _
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- All sufficiently low thresholds fit any fixed finite MAX4 sample. -/
theorem lowerThresholdMax42_eventually_fits_finiteSample
    (S : Finset (Point 4)) :
    ∀ᶠ L : ℝ in atBot,
      lowerThresholdMax42 L ∈ FiniteSampleSet S (Maximum 4) := by
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold S
  filter_upwards [eventually_le_atBot L₀] with L hL x hx
  exact lowerThresholdMax42_eval_of_lower_bounds L x
    (hL.trans (hL₀ x hx).1) (hL.trans (hL₀ x hx).2)

/-- Every positive tolerance admits an exact finite-data `(4,2)` interpolant
whose genuine Gaussian MSE is below that tolerance. -/
theorem exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt
    (S : Finset (Point 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ,
      lowerThresholdMax42 L ∈ FiniteSampleSet S (Maximum 4) ∧
      0 < squaredRisk (standardGaussian 4)
        (lowerThresholdMax42 L).eval (Maximum 4) ∧
      squaredRisk (standardGaussian 4)
        (lowerThresholdMax42 L).eval (Maximum 4) < ε := by
  have hrisk : ∀ᶠ L : ℝ in atBot,
      squaredRisk (standardGaussian 4)
        (lowerThresholdMax42 L).eval (Maximum 4) < ε :=
    lowerThresholdMax42_gaussianRisk_tendsto_zero.eventually
      (Iio_mem_nhds hε)
  obtain ⟨L, hfit, hsmall⟩ :=
    (lowerThresholdMax42_eventually_fits_finiteSample S).and hrisk |>.exists
  exact ⟨L, hfit, lowerThresholdMax42_gaussianRisk_pos L, hsmall⟩

/-- The family has risk infimum zero, and strict positivity above shows that
this infimum is not attained at any finite threshold. -/
theorem lowerThresholdMax42_gaussianRisk_sInf_eq_zero :
    sInf (Set.range fun L : ℝ =>
      squaredRisk (standardGaussian 4)
        (lowerThresholdMax42 L).eval (Maximum 4)) = 0 := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact Set.range_nonempty _
  · rintro _ ⟨L, rfl⟩
    exact (lowerThresholdMax42_gaussianRisk_pos L).le
  · intro w hw
    have hevent := lowerThresholdMax42_gaussianRisk_tendsto_zero.eventually
      (Iio_mem_nhds hw)
    obtain ⟨L, hL⟩ := hevent.exists
    exact ⟨_, ⟨L, rfl⟩, hL⟩

#check @lowerThresholdMax42_error_bounds
#check @lowerThresholdMax42_gaussianRisk_tendsto_zero
#check @lowerThresholdMax42_gaussianRisk_pos
#check @lowerThresholdMax42_eventually_fits_finiteSample
#check @exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt
#check @lowerThresholdMax42_gaussianRisk_sInf_eq_zero

#print axioms lowerThresholdMax42_gaussianRisk_tendsto_zero
#print axioms lowerThresholdMax42_gaussianRisk_pos
#print axioms exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt
#print axioms lowerThresholdMax42_gaussianRisk_sInf_eq_zero

end MaxCaterpillar.FiniteSampleFiber
