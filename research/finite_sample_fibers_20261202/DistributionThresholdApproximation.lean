import research.finite_sample_fibers_20261202.GaussianThresholdApproximation
import MaxCaterpillar.Frontier.Main

/-!
# Finite-moment distributional approximation by the `(4,2)` threshold family

The lower-threshold `(4,2)` construction does not need Gaussian inputs for
its approximation property.  For any probability law on `ℝ⁴` whose four
coordinate squares are integrable, the same pointwise error bound supplies
an integrable dominator.  Dominated convergence therefore sends its genuine
squared risk to zero as the threshold tends to minus infinity.

No assumption excludes coordinate ties.  No full-support assumption is made,
so this file does not claim that each fixed threshold has positive risk.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory Set

/-- Finite second moments of the four coordinates make the standard
linear-growth square gauge integrable under any probability law. -/
theorem integrable_fourCoordinateGauge_sq
    (μ : Measure (Point 4)) [IsProbabilityMeasure μ]
    (hmom : ∀ i : Fin 4, Integrable (fun x : Point 4 => (x i) ^ 2) μ) :
    Integrable (fun x : Point 4 => (1 + ∑ i : Fin 4, |x i|) ^ 2) μ := by
  have hcoord : ∀ i : Fin 4, Memℒp (fun x : Point 4 => x i) 2 μ := by
    intro i
    exact (memℒp_two_iff_integrable_sq
      (continuous_apply i).aestronglyMeasurable).2 (hmom i)
  have hgauge : Memℒp (fun x : Point 4 => 1 + ∑ i : Fin 4, |x i|) 2 μ := by
    apply (memℒp_const (1 : ℝ)).add
    apply memℒp_finset_sum Finset.univ
    intro i _
    simpa only [Real.norm_eq_abs] using (hcoord i).norm
  exact hgauge.integrable_sq

/-- Under only finite coordinate second moments, the exact squared risk of
the `(4,2)` threshold family tends to zero as `L → -∞`. -/
theorem lowerThresholdMax42_risk_tendsto_zero_of_finiteSecondMoments
    (μ : Measure (Point 4)) [IsProbabilityMeasure μ]
    (hmom : ∀ i : Fin 4, Integrable (fun x : Point 4 => (x i) ^ 2) μ) :
    Tendsto (fun L : ℝ =>
      squaredRisk μ (lowerThresholdMax42 L).eval (Maximum 4))
      atBot (nhds 0) := by
  let F : ℝ → Point 4 → ℝ := fun L x =>
    ((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2
  let bound : Point 4 → ℝ := fun x => (1 + ∑ i : Fin 4, |x i|) ^ 2
  have hmeas : ∀ᶠ L : ℝ in atBot, AEStronglyMeasurable (F L) μ := by
    exact eventually_of_forall fun L =>
      (((continuous_network_realization (lowerThresholdMax42 L)).sub
        continuous_maximum).pow 2).aestronglyMeasurable
  have hbound : ∀ᶠ L : ℝ in atBot, ∀ᵐ x : Point 4 ∂μ,
      ‖F L x‖ ≤ bound x := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with L hL
    exact ae_of_all μ fun x => lowerThresholdMax42_sq_error_le_gauge hL x
  have hpoint : ∀ᵐ x : Point 4 ∂μ,
      Tendsto (fun L : ℝ => F L x) atBot (nhds 0) := by
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (min (x 1) (x 3))] with L hL
    have h1 : L ≤ x 1 := hL.trans (min_le_left _ _)
    have h3 : L ≤ x 3 := hL.trans (min_le_right _ _)
    simp [F, lowerThresholdMax42_eval_of_lower_bounds L x h1 h3]
  have ht := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound (integrable_fourCoordinateGauge_sq μ hmom) hpoint
  simpa only [squaredRisk, F, bound, integral_zero] using ht

/-- For all nonpositive thresholds, finite coordinate second moments also
make the displayed squared residual genuinely integrable. -/
theorem lowerThresholdMax42_integrable_sq_error_of_nonpos
    (μ : Measure (Point 4)) [IsProbabilityMeasure μ]
    (hmom : ∀ i : Fin 4, Integrable (fun x : Point 4 => (x i) ^ 2) μ)
    {L : ℝ} (hL : L ≤ 0) :
    Integrable (fun x : Point 4 =>
      ((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2) μ := by
  apply (integrable_fourCoordinateGauge_sq μ hmom).mono'
  · exact (((continuous_network_realization (lowerThresholdMax42 L)).sub
      continuous_maximum).pow 2).aestronglyMeasurable
  · exact ae_of_all μ fun x => lowerThresholdMax42_sq_error_le_gauge hL x

/-- For every finite sample and every positive tolerance, one `(4,2)` network
fits all sample labels exactly and has genuine squared risk below the
tolerance under the given finite-second-moment probability law. -/
theorem exists_lowerThresholdMax42_finiteSample_risk_lt_of_finiteSecondMoments
    (μ : Measure (Point 4)) [IsProbabilityMeasure μ]
    (hmom : ∀ i : Fin 4, Integrable (fun x : Point 4 => (x i) ^ 2) μ)
    (S : Finset (Point 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ,
      lowerThresholdMax42 L ∈ FiniteSampleSet S (Maximum 4) ∧
      Integrable (fun x : Point 4 =>
        ((lowerThresholdMax42 L).eval x - Maximum 4 x) ^ 2) μ ∧
      squaredRisk μ (lowerThresholdMax42 L).eval (Maximum 4) < ε := by
  have hrisk : ∀ᶠ L : ℝ in atBot,
      squaredRisk μ (lowerThresholdMax42 L).eval (Maximum 4) < ε :=
    (lowerThresholdMax42_risk_tendsto_zero_of_finiteSecondMoments μ hmom).eventually
      (Iio_mem_nhds hε)
  have hnonpos : ∀ᶠ L : ℝ in atBot, L ≤ 0 := eventually_le_atBot 0
  obtain ⟨L, ⟨hfit, hsmall⟩, hL⟩ :=
    ((lowerThresholdMax42_eventually_fits_finiteSample S).and hrisk).and
      hnonpos |>.exists
  exact ⟨L, hfit,
    lowerThresholdMax42_integrable_sq_error_of_nonpos μ hmom hL, hsmall⟩

/-! ## Exact standard-Gaussian consequence for the whole `(4,2)` sample fiber -/

/-- No `(4,2)` network has zero standard-Gaussian MAX4 risk.  The finite-data
hypothesis is retained in the consumer statement to delimit the sample fiber,
although the global width obstruction already excludes every `(4,2)` network. -/
theorem no_zeroGaussianRisk_in_max4_finiteSampleSet_42
    (S : Finset (Point 4)) :
    ¬ ∃ net : Network 4 4 2,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = 0 := by
  rintro ⟨net, _hfit, hzero⟩
  have hint := Network.integrable_sq_error_maximum_standardGaussian net
  change populationSquaredLoss (standardGaussian 4) (Maximum 4) net = 0 at hzero
  have hae := (populationSquaredLoss_eq_zero_iff_ae
    (standardGaussian 4) (Maximum 4) net hint).mp hzero
  have heq : net.eval = Maximum 4 :=
    ((continuous_network_realization net).ae_eq_iff_eq
      (standardGaussian 4) continuous_maximum).mp hae
  have hw := Frontier.max4_widths_iff.mp
    ⟨net, Function.funext_iff.mp heq⟩
  omega

/-- Nevertheless, the infimum of standard-Gaussian risk over the entire
`(4,2)` exact finite-sample fiber is zero.  By the preceding theorem this
infimum is not attained. -/
theorem max4_finiteSampleSet_42_gaussianRisk_sInf_eq_zero
    (S : Finset (Point 4)) :
    sInf {r : ℝ | ∃ net : Network 4 4 2,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      r = squaredRisk (standardGaussian 4) net.eval (Maximum 4)} = 0 := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨L, hfit, _hpos, _hsmall⟩ :=
      exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt S zero_lt_one
    exact ⟨_, ⟨lowerThresholdMax42 L, hfit, rfl⟩⟩
  · rintro r ⟨net, _hfit, rfl⟩
    change 0 ≤ ∫ x, (net.eval x - Maximum 4 x) ^ 2 ∂standardGaussian 4
    exact integral_nonneg fun x => sq_nonneg _
  · intro w hw
    obtain ⟨L, hfit, _hpos, hsmall⟩ :=
      exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt S hw
    exact ⟨_, ⟨lowerThresholdMax42 L, hfit, rfl⟩, hsmall⟩

#check @integrable_fourCoordinateGauge_sq
#check @lowerThresholdMax42_risk_tendsto_zero_of_finiteSecondMoments
#check @lowerThresholdMax42_integrable_sq_error_of_nonpos
#check @exists_lowerThresholdMax42_finiteSample_risk_lt_of_finiteSecondMoments
#check @no_zeroGaussianRisk_in_max4_finiteSampleSet_42
#check @max4_finiteSampleSet_42_gaussianRisk_sInf_eq_zero

#print axioms lowerThresholdMax42_risk_tendsto_zero_of_finiteSecondMoments
#print axioms exists_lowerThresholdMax42_finiteSample_risk_lt_of_finiteSecondMoments
#print axioms no_zeroGaussianRisk_in_max4_finiteSampleSet_42
#print axioms max4_finiteSampleSet_42_gaussianRisk_sInf_eq_zero

end MaxCaterpillar.FiniteSampleFiber
