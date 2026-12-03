import Max4Jets.FiniteData.Jets
import research.finite_sample_fibers_20261202.ActiveHatSampleGermsUnified
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricUniversalSampleGerms
import research.finite_sample_fibers_20261202.GeneralQuadRawJointRampNormalForm

/-! # Same-architecture arbitrary jets for finite `MAX4` data -/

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

/-- At every unsampled query, with no restriction on how many coordinates
maximize `MAX4`, every output distinct from `MAX4(query)` and every input
gradient occur in the finite-value fiber of the exact `(6,3)` architecture.
The finite dataset is arbitrary. This theorem preserves the sampled values;
unlike the following stratum-specific strengthening, it does not assert
equality with the complete `MAX4` germ at tied sampled inputs. -/
theorem finiteData_arbitraryOffSampleWrongOutputJet63
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
      FitsMax4On sample net ∧
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, _hgerms, _hlocal, hvalue, hderiv⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_same63_symmetric_universal_full_query_and_unique_sample_germs
      sample query output gradient hquery houtput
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
    MaxCaterpillar.FiniteSampleFiber.exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs_unified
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
def standardBasisGradient (i : Fin 4) : Point4 :=
  fun j => if j = i then 1 else 0

theorem inputGradientCLM_standardBasis (i : Fin 4) :
    inputGradientCLM (standardBasisGradient i) =
      ContinuousLinearMap.proj (R := Real) (φ := fun _ : Fin 4 => Real) i := by
  ext x
  simp [inputGradientCLM,
    MaxCaterpillar.FiniteSampleFiber.jetInputGradientCLM_apply,
    standardBasisGradient]

/-- At a unique `MAX4` input, the derivative is the projection onto the
winning coordinate. -/
theorem max4_hasFDerivAt_of_uniqueWinner
    (x : Point4) (i : Fin 4)
    (hi : ∀ j : Fin 4, j ≠ i → x j < x i) :
    HasFDerivAt max4 (inputGradientCLM (standardBasisGradient i)) x := by
  have hall : ∀ᶠ y in nhds x, ∀ j : Fin 4, j ≠ i → y j < y i := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.eventually_of_forall fun _ hj => (hj hji).elim
    · exact (continuous_apply j).continuousAt.eventually_lt
        (continuous_apply i).continuousAt (hi j hji) |>.mono
          (fun y hy _ => hy)
  have hlocal : max4 =ᶠ[nhds x] fun y => y i := by
    filter_upwards [hall] with y hy
    apply le_antisymm
    · exact (MaxCaterpillar.Frontier.Maximum_le_iff _ _).2 fun j => by
        by_cases hji : j = i
        · simpa [hji]
        · exact (hy j hji).le
    · exact MaxCaterpillar.Frontier.le_Maximum y i
  rw [inputGradientCLM_standardBasis]
  exact (ContinuousLinearMap.proj (R := Real)
    (φ := fun _ : Fin 4 => Real) i).hasFDerivAt.congr_of_eventuallyEq hlocal

/-- If a `(6,3)` network preserves the `MAX4` germ at a sample with a unique
winner, its derivative there is the corresponding standard-basis gradient. -/
theorem sampleGerm_hasTargetGradient63
    (net : TwoHiddenNetwork 6 3) (x : Point4)
    (hgerm : net.eval =ᶠ[nhds x] max4)
    (hmax : MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x) :
    ∃ i : Fin 4,
      (∀ j : Fin 4, j ≠ i → x j < x i) ∧
      HasFDerivAt net.eval (inputGradientCLM (standardBasisGradient i)) x := by
  obtain ⟨i, hi⟩ := hmax
  refine ⟨i, hi, ?_⟩
  exact (max4_hasFDerivAt_of_uniqueWinner x i hi).congr_of_eventuallyEq hgerm

/-- At every unsampled query, with no restriction on the query's maximizing
coordinates, the complete prescribed affine germ coexists with the correct
`MAX4` germ and standard-basis derivative at every uniquely maximized sampled
input. The finite sample itself is arbitrary and may contain ties; no germ or
derivative assertion is made at its tied inputs. -/
theorem finiteData_arbitraryOffSampleWrongOutputAffineGerm63_preservingUniqueSampleDerivatives
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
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
    MaxCaterpillar.FiniteSampleFiber.exists_same63_symmetric_universal_full_query_and_unique_sample_germs
      sample query output gradient hquery houtput
  refine ⟨net, hfit, hgerms, ?_, hlocal, hvalue, hderiv⟩
  intro x hx hmax
  exact sampleGerm_hasTargetGradient63 net x (hgerms x hx hmax) hmax

/-- Value-and-gradient projection of the affine-germ theorem. At every
unsampled query, with no restriction on the query's maximizing coordinates,
arbitrary wrong output and arbitrary gradient coexist with the correct
`MAX4` germ and standard-basis derivative at every uniquely maximized sampled
input. -/
theorem finiteData_arbitraryOffSampleWrongOutputJet63_preservingUniqueSampleDerivatives
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (output : Real) (houtput : output ≠ max4 query) (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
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
      net.eval query = output ∧
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  obtain ⟨net, hfit, hgerms, hsampleDerivatives, _hlocal, hvalue, hderiv⟩ :=
    finiteData_arbitraryOffSampleWrongOutputAffineGerm63_preservingUniqueSampleDerivatives
      sample query hquery output houtput gradient
  exact ⟨net, hfit, hgerms, hsampleDerivatives, hvalue, hderiv⟩

/-- With the query output left free, every input gradient occurs at every
unsampled query in the exact `(6,3)` architecture, with no restriction on the
query's maximizing coordinates. The network preserves the full `MAX4` germ
and correct standard-basis derivative at each uniquely maximized sampled
input; the arbitrary finite sample may also contain ties. -/
theorem finiteData_arbitraryGradient63_preservingUniqueSampleDerivatives
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (gradient : Point4) :
    ∃ net : TwoHiddenNetwork 6 3,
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
      HasFDerivAt net.eval (inputGradientCLM gradient) query := by
  let output : Real := max4 query + 1
  have houtput : output ≠ max4 query := by
    dsimp only [output]
    linarith
  obtain ⟨net, hfit, hgerms, hsampleDerivatives, _hvalue, hderiv⟩ :=
    finiteData_arbitraryOffSampleWrongOutputJet63_preservingUniqueSampleDerivatives
      sample query hquery output houtput gradient
  exact ⟨net, hfit, hgerms, hsampleDerivatives, hderiv⟩

end Max4Jets
