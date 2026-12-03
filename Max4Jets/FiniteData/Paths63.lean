import Max4Jets.FiniteData.Jets63
import research.finite_sample_fibers_20261202.Max63SampleJetPath

/-!
# Explicit parameter paths inside the `(6,3)` sample-germ fiber

The theorem below constructs one continuous path from a global `MAX4`
network to a network with prescribed off-sample first-order behavior. It does
not assert that the entire finite-data fiber is path connected.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open Filter Set

/-- The `(6,3)` networks which agree with `MAX4` on a neighborhood of every
sampled point. -/
def SampleGermFiber63 (sample : Finset Point4) :
    Set (TwoHiddenNetwork 6 3) :=
  {net | ∀ x ∈ sample, net.eval =ᶠ[nhds x] max4}

/-- For every query with at most two maximizing coordinates, a globally
exact `(6,3)` `MAX4` network can be joined, inside the full sample-germ fiber,
to a same-architecture network with any non-`MAX4` query value and any input
gradient. -/
theorem finiteData_atMostTwoMaximizers_arbitraryJet_joinedToGlobal63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (hmax : HasAtMostTwoMaximizers query)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ start target : TwoHiddenNetwork 6 3,
      RepresentsMax4 start ∧
      JoinedIn (SampleGermFiber63 sample) start target ∧
      target.eval query = output ∧
      HasFDerivAt target.eval (inputGradientCLM gradient) query :=
  MaxCaterpillar.FiniteSampleFiber.exists_globalMax_joined_atMostTwoMaximizers_arbitrary_jet
    sample query hquery hmax output houtput gradient

end Max4Jets
