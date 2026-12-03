import Max4Jets.Network
import research.finite_sample_fibers_20261202.Max63OffSampleFreedom

/-! # Arbitrary off-sample values at the globally minimal widths `(6,3)` -/

set_option autoImplicit false

namespace Max4Jets

/-- For every finite `MAX4` dataset, every unsampled query, and every prescribed
real output, a biased `(6,3)` network fits the whole dataset and takes that
output at the query. The finite dataset is completely arbitrary. -/
theorem finiteData_arbitraryOffSampleOutput63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧ net.eval query = output := by
  obtain ⟨net, hvalue⟩ :=
    MaxCaterpillar.FiniteSampleFiber.max63_offSample_evaluation_surjective
      sample query hquery output
  exact ⟨net.1, net.2, hvalue⟩

/-- The arbitrary outputs can be chosen as a continuous, functionally
injective line inside the same finite-data fiber. -/
theorem finiteData_continuousOutputLine63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample) :
    ∃ family : Real → TwoHiddenNetwork 6 3,
      Continuous family ∧
      Function.Injective (fun c => (family c).eval) ∧
      (∀ c, FitsMax4On sample (family c)) ∧
      (∀ c, (family c).eval query = max4 query + c) := by
  simpa only [FitsMax4On, max4] using
    (MaxCaterpillar.FiniteSampleFiber.max63_arbitrary_offSample_prediction_family
      sample query hquery)

end Max4Jets
