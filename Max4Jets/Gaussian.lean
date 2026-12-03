import Max4Jets.FiniteData.Jets63
import Max4Jets.FiniteData.ThresholdCore42
import research.finite_sample_fibers_20261202.GaussianZeroRiskMinimality
import research.finite_sample_fibers_20261202.GaussianThresholdApproximation
import research.finite_sample_fibers_20261202.FixedGradientGaussianDoubleMax
import research.finite_sample_fibers_20261202.DistributionThresholdApproximation
import research.finite_sample_fibers_20261202.FixedJetCarrierExactGaussianRisksPermutation

/-!
# Standard-Gaussian population error

These are paper-facing forms of three complementary facts. Zero Gaussian MSE
is exactly global equality with `MAX4`, hence has the global `(6,3)` width
frontier. The finite-data `(4,2)` threshold networks instead have arbitrarily
small but strictly positive Gaussian MSE. At widths `(6,3)`, fitting arbitrary
finite data and prescribing a query gradient can coexist with unbounded
Gaussian MSE on the at-most-two-maximizer query stratum.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open MeasureTheory Set

/-- The canonical product of four standard one-dimensional Gaussian
measures used throughout the package. -/
abbrev standardGaussian4 : Measure Point4 :=
  MaxCaterpillar.FiniteSampleFiber.standardGaussian 4

/-- Genuine real-valued mean squared error against `MAX4` under standard
Gaussian input. -/
abbrev gaussianMSE {firstWidth secondWidth : Nat}
    (net : TwoHiddenNetwork firstWidth secondWidth) : Real :=
  MaxCaterpillar.FiniteSampleFiber.squaredRisk
    standardGaussian4 net.eval max4

/-- Genuine real-valued mean squared error against `MAX4` under an arbitrary
input measure. -/
abbrev populationMSE {firstWidth secondWidth : Nat}
    (inputLaw : Measure Point4)
    (net : TwoHiddenNetwork firstWidth secondWidth) : Real :=
  MaxCaterpillar.FiniteSampleFiber.squaredRisk inputLaw net.eval max4

/-- Every fixed canonical network has integrable squared residual against
`MAX4` under the standard Gaussian. -/
theorem gaussianSquaredResidual_integrable
    {firstWidth secondWidth : Nat}
    (net : TwoHiddenNetwork firstWidth secondWidth) :
    Integrable (fun x => (net.eval x - max4 x) ^ 2) standardGaussian4 :=
  MaxCaterpillar.FiniteSampleFiber.Network.integrable_sq_error_maximum_standardGaussian net

/-- For a fixed network, zero standard-Gaussian MSE is equivalent to global
equality with `MAX4`. The integrability conjunct makes the statement immune
to the Bochner integral's convention for nonintegrable functions. -/
theorem gaussianMSE_zero_iff_global
    {firstWidth secondWidth : Nat}
    (net : TwoHiddenNetwork firstWidth secondWidth) :
    (Integrable (fun x => (net.eval x - max4 x) ^ 2) standardGaussian4 ∧
      gaussianMSE net = 0) ↔ RepresentsMax4 net :=
  MaxCaterpillar.FiniteSampleFiber.standardGaussian_maximum_zeroLoss_iff_global net

/-- Standard-Gaussian population zero loss for `MAX4` is possible exactly at
the global two-hidden-layer width frontier `(6,3)`. -/
theorem gaussianZeroMSE_widths_iff
    {firstWidth secondWidth : Nat} :
    (∃ net : TwoHiddenNetwork firstWidth secondWidth,
      Integrable (fun x => (net.eval x - max4 x) ^ 2) standardGaussian4 ∧
      gaussianMSE net = 0) ↔
      6 ≤ firstWidth ∧ 3 ≤ secondWidth :=
  MaxCaterpillar.FiniteSampleFiber.max4_standardGaussian_zeroLoss_widths_iff

/-- Every finite `MAX4` dataset has a biased `(4,2)` threshold interpolant
whose standard-Gaussian MSE is positive but smaller than any prescribed
positive tolerance. -/
theorem finiteData_exists42_positiveGaussianMSE_lt
    (sample : Finset Point4) {tolerance : Real} (htolerance : 0 < tolerance) :
    ∃ lower : Real,
      FitsMax4On sample (thresholdCore42 lower) ∧
      Integrable
        (fun x => ((thresholdCore42 lower).eval x - max4 x) ^ 2)
        standardGaussian4 ∧
      0 < gaussianMSE (thresholdCore42 lower) ∧
      gaussianMSE (thresholdCore42 lower) < tolerance := by
  obtain ⟨lower, hfit, hpos, hsmall⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_lowerThresholdMax42_finiteSample_gaussianRisk_lt
      sample htolerance
  exact ⟨lower, hfit, gaussianSquaredResidual_integrable _, hpos, hsmall⟩

/-- The `(4,2)` threshold construction approximates `MAX4` under every
probability law with finite coordinate second moments. It fits an arbitrary
finite sample exactly and has genuine MSE below any positive tolerance. Full
support is not assumed, so strict positivity is not claimed here. -/
theorem finiteData_exists42_populationMSE_lt_of_finiteSecondMoments
    (inputLaw : Measure Point4) [IsProbabilityMeasure inputLaw]
    (finiteSecondMoments :
      ∀ i : Fin 4, Integrable (fun x : Point4 => (x i) ^ 2) inputLaw)
    (sample : Finset Point4) {tolerance : Real} (htolerance : 0 < tolerance) :
    ∃ lower : Real,
      FitsMax4On sample (thresholdCore42 lower) ∧
      Integrable
        (fun x => ((thresholdCore42 lower).eval x - max4 x) ^ 2)
        inputLaw ∧
      populationMSE inputLaw (thresholdCore42 lower) < tolerance :=
  MaxCaterpillar.FiniteSampleFiber.exists_lowerThresholdMax42_finiteSample_risk_lt_of_finiteSecondMoments
    inputLaw finiteSecondMoments sample htolerance

/-- No exact finite-data `(4,2)` interpolant has zero standard-Gaussian MSE.
In fact, the global width obstruction excludes zero Gaussian MSE for every
`(4,2)` network. -/
theorem finiteData42_no_zeroGaussianMSE (sample : Finset Point4) :
    ¬ ∃ net : TwoHiddenNetwork 4 2,
      FitsMax4On sample net ∧ gaussianMSE net = 0 :=
  MaxCaterpillar.FiniteSampleFiber.no_zeroGaussianRisk_in_max4_finiteSampleSet_42
    sample

/-- The infimum of standard-Gaussian MSE over the entire `(4,2)` exact
finite-sample fiber is zero. Together with `finiteData42_no_zeroGaussianMSE`,
this infimum is not attained. -/
theorem finiteData42_gaussianMSE_sInf_eq_zero (sample : Finset Point4) :
    sInf {risk : Real | ∃ net : TwoHiddenNetwork 4 2,
      FitsMax4On sample net ∧ risk = gaussianMSE net} = 0 :=
  MaxCaterpillar.FiniteSampleFiber.max4_finiteSampleSet_42_gaussianRisk_sInf_eq_zero
    sample

/-- At an unsampled query with at most two maximizing coordinates, one can
hold an arbitrary prescribed gradient fixed throughout a family of minimal
`(6,3)` interpolants while their standard-Gaussian MSE is unbounded above. -/
theorem finiteData_fixedGradient63_gaussianMSE_unbounded
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query) (gradient : Point4) :
    ∃ family : Real → TwoHiddenNetwork 6 3,
      (∀ t, FitsMax4On sample (family t)) ∧
      (∀ t,
        HasFDerivAt (family t).eval (inputGradientCLM gradient) query) ∧
      (∀ t,
        Integrable (fun x => ((family t).eval x - max4 x) ^ 2)
          standardGaussian4) ∧
      ¬ BddAbove (Set.range fun t => gaussianMSE (family t)) :=
  MaxCaterpillar.FiniteSampleFiber.max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_atMostTwoMaximizers
    sample query hquery hmax gradient

/-- At an unsampled query with at most two maximizing coordinates, every
strictly positive standard-Gaussian MSE is compatible with an arbitrary
prescribed wrong output and arbitrary gradient in the minimal global
architecture `(6,3)`. The network also agrees with `MAX4` on a neighborhood
of every sampled input. The hypotheses `output ≠ max4 query` and `0 < risk`
are part of the checked boundary. -/
theorem finiteData_atMostTwoMaximizers_fixedJet63_exactPositiveGaussianMSE
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query)
    (output : Real) (houtput : output ≠ max4 query)
    (gradient : Point4) (risk : Real) (hrisk : 0 < risk) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      (∀ x ∈ sample, net.eval =ᶠ[nhds x] max4) ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query ∧
      gaussianMSE net = risk :=
  MaxCaterpillar.FiniteSampleFiber.exists_same63_atMostTwoMaximizers_fixed_jet_every_positive_gaussianRisk_carrier
    sample query hquery hmax output houtput gradient risk hrisk

/-- The exact-positive-risk construction also preserves the correct
standard-basis derivative at every uniquely maximized sampled input. In fact,
it preserves the complete `MAX4` germ at every sample, including tied ones;
the derivative conclusion is restricted to unique winners because `MAX4` is
nondifferentiable at ties. -/
theorem finiteData_atMostTwoMaximizers_fixedJet63_exactPositiveGaussianMSE_preservingSampleDerivatives
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query)
    (output : Real) (houtput : output ≠ max4 query)
    (gradient : Point4) (risk : Real) (hrisk : 0 < risk) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      (∀ x ∈ sample, net.eval =ᶠ[nhds x] max4) ∧
      (∀ x ∈ sample,
        MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x →
          ∃ i : Fin 4,
            (∀ j : Fin 4, j ≠ i → x j < x i) ∧
            HasFDerivAt net.eval
              (inputGradientCLM (standardBasisGradient i)) x) ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query ∧
      gaussianMSE net = risk := by
  obtain ⟨net, hfit, hgerms, hvalue, hderiv, hrisk'⟩ :=
    finiteData_atMostTwoMaximizers_fixedJet63_exactPositiveGaussianMSE
      sample query hquery hmax output houtput gradient risk hrisk
  refine ⟨net, hfit, hgerms, ?_, hvalue, hderiv, hrisk'⟩
  intro x hx hunique
  exact sampleGerm_hasTargetGradient63 net x (hgerms x hx) hunique

end Max4Jets
