import Max4Jets.FiniteData.Jets
import research.finite_sample_fibers_20261202.TwoHiddenJetReplacement75

/-! # Universal arbitrary first jets at widths `(7,5)` -/

set_option autoImplicit false

namespace Max4Jets

open Filter

/-- For every finite `MAX4` dataset, every unsampled query, every output, and
every gradient, a biased `(7,5)` network fits the dataset and agrees locally
with the prescribed affine jet at the query. -/
theorem finiteData_arbitraryOffSampleJet75
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 7 5,
      FitsMax4On sample net ∧
      (∀ᶠ x in nhds query,
        net.eval x = affineJet query gradient output x) ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  simpa only [FitsMax4On, max4, affineJet, inputGradientCLM] using
    (MaxCaterpillar.FiniteSampleFiber.exists_twoHidden75_max4_offsample_value_gradient
        sample query hquery output gradient)

end Max4Jets
