import Max4Jets.FiniteData.Jets
import research.finite_sample_fibers_20261202.ActiveHatSampleGerms

/-! # Same-architecture arbitrary jets on the at-most-two-maximizer stratum -/

set_option autoImplicit false

namespace Max4Jets

open Filter

/-- The query has either one or exactly two maximizing coordinates. -/
abbrev HasAtMostTwoMaximizers (query : Point4) : Prop :=
  MaxCaterpillar.FiniteSampleFiber.HasAtMostTwoMaximizers query

/-- At an unsampled query with at most two maximizing coordinates, every
gradient and every output distinct from `MAX4(query)` occurs in the finite
`MAX4` fiber of the globally minimal `(6,3)` architecture. The finite dataset
is arbitrary. -/
theorem finiteData_atMostTwoMaximizers_arbitraryJet63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, hvalue, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_same63_atMostTwoMaximizers_arbitrary_offsample_jet_activeHat
        sample query hquery hmax output houtput gradient
  exact ⟨net, hfit, hvalue, hderiv⟩

/-- Strong form used by the article: in addition to the arbitrary query value
and gradient, the `(6,3)` network remains exactly `MAX4` on a neighborhood of
every sampled point. Thus it preserves all sampled local behavior, including
ties, rather than only the sampled values. -/
theorem finiteData_atMostTwoMaximizers_arbitraryJetPreservingSampleGerms63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      (∀ x ∈ sample, net.eval =ᶠ[nhds x] max4) ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, hgerms, hvalue, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs
      sample query hquery hmax output houtput gradient
  exact ⟨net, hfit, hgerms, hvalue, hderiv⟩

/-- At the same query stratum, every gradient occurs at widths `(6,3)` when
the query output is allowed to be selected by the construction. -/
theorem finiteData_atMostTwoMaximizers_arbitraryGradient63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_same63_atMostTwoMaximizers_arbitrary_gradient
        sample query hquery hmax gradient
  exact ⟨net, hfit, hderiv⟩

/-- The standard-basis gradient of the winning input coordinate. -/
abbrev standardBasisGradient :=
  MaxCaterpillar.FiniteSampleFiber.standardBasisGradient

/-- If a `(6,3)` network preserves the `MAX4` germ at a sample with a unique
winner, its derivative there is the corresponding standard-basis gradient. -/
theorem sampleGerm_hasTargetGradient63
    (net : TwoHiddenNetwork 6 3) (x : Point4)
    (hgerm : net.eval =ᶠ[nhds x] max4)
    (hmax : MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x) :
    ∃ i : Fin 4,
      (∀ j : Fin 4, j ≠ i → x j < x i) ∧
      HasFDerivAt net.eval (inputGradientCLM (standardBasisGradient i)) x :=
  MaxCaterpillar.FiniteSampleFiber.sample_germ_hasFDerivAt_standardBasis
    net x hgerm hmax

end Max4Jets
