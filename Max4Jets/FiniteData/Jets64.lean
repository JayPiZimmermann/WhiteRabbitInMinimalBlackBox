import Max4Jets.FiniteData.Jets63
import research.two_level_hat64_20261203.TwoLevelHat64Universal

/-! # Universal arbitrary affine query germs at widths `(6,4)` -/

set_option autoImplicit false

namespace Max4Jets

open Filter

/-- Every finite `MAX4` sample and every omitted query admit an arbitrary
affine query germ at widths `(6,4)`.  Unlike the `(6,3)` theorem, the output
may equal `MAX4(query)`. -/
theorem finiteData_arbitraryOffSampleJet64
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 4,
      FitsMax4On sample net ∧
      net.eval =ᶠ[nhds query] affineJet query gradient output ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, _hgerms, hlocal, hvalue, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64.exists_same64_universal_full_query_and_unique_sample_germs
      sample query output gradient hquery
  exact ⟨net, hfit, hlocal, hvalue, hderiv⟩

/-- Strong form: the arbitrary affine query germ coexists with the complete
`MAX4` germ and the correct standard-basis derivative at every uniquely
maximized sample.  The finite sample and query are otherwise arbitrary, and
the prescribed output may be `MAX4(query)`. -/
theorem finiteData_arbitraryOffSampleJet64_preservingUniqueSampleDerivatives
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 4,
      FitsMax4On sample net ∧
      (∀ x ∈ sample,
        MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x →
          net.eval =ᶠ[nhds x] max4) ∧
      (∀ x ∈ sample,
        MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x →
          ∃ i : Fin 4,
            (∀ j : Fin 4, j ≠ i → x j < x i) ∧
            HasFDerivAt net.eval
              (inputGradientCLM (standardBasisGradient i)) x) ∧
      net.eval =ᶠ[nhds query] affineJet query gradient output ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64.exists_same64_universal_full_query_and_unique_sample_germs
      sample query output gradient hquery
  refine ⟨net, hfit, hgerms, ?_, hlocal, hvalue, hderiv⟩
  intro x hx hmax
  obtain ⟨i, hi⟩ := hmax
  exact ⟨i, hi,
    (max4_hasFDerivAt_of_uniqueWinner x i hi).congr_of_eventuallyEq
      (hgerms x hx ⟨i, hi⟩)⟩

end Max4Jets
