import research.finite_sample_fibers_20261202.GeneralQuadSymmetricSampleGermPermutation
import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import Mathlib.Tactic

/-!
# Universal off-target jets from the symmetric `(6,3)` construction

The unique-query branch is the minimal `K = 0` active-hat proof. The tied
branch is the symmetric capped-ramp proof. Their only case split is the
intrinsic dichotomy between a unique maximizing coordinate and a tied
maximizing pair.

The finite sample is arbitrary and may itself contain ties. Exact values are
preserved everywhere on the sample. Full `MAX4` germs are asserted at every
sample with a unique maximizing coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

/-- Every four-dimensional input has either a unique maximizing coordinate
or two distinct coordinates attaining its maximum. -/
theorem symmetric_uniqueMaximum_or_tiedMaximumPair (z : Point 4) :
    HasUniqueMaximum z ∨ SymmetricHasTiedMaximumPair z := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_Maximum z
  by_cases hu : ∀ j : Fin 4, j ≠ i → z j < z i
  · exact Or.inl ⟨i, hu⟩
  · right
    push_neg at hu
    obtain ⟨j, hji, hij⟩ := hu
    have hji_le : z j ≤ z i := by
      rw [← hi]
      exact le_Maximum z j
    have hji_eq : z j = z i := le_antisymm hji_le hij
    exact ⟨i, j, hji.symm, hi.symm, hji_eq.trans hi.symm⟩

/-- Strong universal theorem. Besides arbitrary output and gradient at the
omitted query, it exports the full prescribed affine query germ. -/
theorem exists_same63_symmetric_universal_full_query_and_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases symmetric_uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · obtain ⟨net, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
      UniqueActiveHatMinimal.exists_uniqueMaximum_full_sample_germs
        S z hzS hunique o ho g
    exact ⟨net, hfit, (fun x hx _ => hgerms x hx), hlocal,
      hvalue, hderiv⟩
  · exact exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
      S z o g hzS htied

/-- Value-and-gradient form with exactly the earlier raw theorem's scope. -/
theorem exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨net, hfit, hgerms, _hlocal, hvalue, hderiv⟩ :=
    exists_same63_symmetric_universal_full_query_and_unique_sample_germs
      S z o g hzS ho
  exact ⟨net, hfit, hgerms, hvalue, hderiv⟩

namespace SymmetricSampleGerm

/-- Coordinate vector for the gradient of the winning input coordinate. -/
def standardBasisGradient (i : Fin 4) : Point 4 :=
  fun j => if j = i then 1 else 0

theorem jetInputGradientCLM_standardBasis (i : Fin 4) :
    jetInputGradientCLM (standardBasisGradient i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i := by
  ext x
  simp [jetInputGradientCLM_apply, standardBasisGradient]

theorem maximum_four_hasFDerivAt_of_unique_winner
    (x : Point 4) (i : Fin 4)
    (hi : ∀ j : Fin 4, j ≠ i → x j < x i) :
    HasFDerivAt (Maximum 4)
      (jetInputGradientCLM (standardBasisGradient i)) x := by
  have hall : ∀ᶠ y in nhds x, ∀ j : Fin 4, j ≠ i → y j < y i := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.eventually_of_forall fun _ hj => (hj hji).elim
    · exact (continuous_apply j).continuousAt.eventually_lt
        (continuous_apply i).continuousAt (hi j hji) |>.mono
          (fun _ hy _ => hy)
  have hlocal : (Maximum 4) =ᶠ[nhds x] fun y => y i := by
    filter_upwards [hall] with y hy
    apply le_antisymm
    · exact (Maximum_le_iff _ _).2 fun j => by
        by_cases hji : j = i
        · simpa [hji]
        · exact (hy j hji).le
    · exact le_Maximum y i
  rw [jetInputGradientCLM_standardBasis]
  exact (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.congr_of_eventuallyEq hlocal

theorem sample_germ_hasFDerivAt_standardBasis
    (net : Network 4 6 3) (x : Point 4)
    (hgerm : net.eval =ᶠ[nhds x] Maximum 4)
    (hmax : HasUniqueMaximum x) :
    ∃ i : Fin 4,
      (∀ j : Fin 4, j ≠ i → x j < x i) ∧
      HasFDerivAt net.eval
        (jetInputGradientCLM (standardBasisGradient i)) x := by
  obtain ⟨i, hi⟩ := hmax
  refine ⟨i, hi, ?_⟩
  exact (maximum_four_hasFDerivAt_of_unique_winner x i hi).congr_of_eventuallyEq
    hgerm

end SymmetricSampleGerm

/-- The preserved sample germs expose the correct basis derivative at every
sample where `MAX4` is differentiable. -/
theorem exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x → ∃ i : Fin 4,
        (∀ j : Fin 4, j ≠ i → x j < x i) ∧
        HasFDerivAt net.eval
          (jetInputGradientCLM
            (SymmetricSampleGerm.standardBasisGradient i)) x) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨net, hfit, hgerms, hvalue, hderiv⟩ :=
    exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
      S z o g hzS ho
  refine ⟨net, hfit, hgerms, ?_, hvalue, hderiv⟩
  intro x hx hmax
  exact SymmetricSampleGerm.sample_germ_hasFDerivAt_standardBasis net x
    (hgerms x hx hmax) hmax

#check @symmetric_uniqueMaximum_or_tiedMaximumPair
#check @exists_same63_symmetric_universal_full_query_and_unique_sample_germs
#check @exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
#check @exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives

#print axioms symmetric_uniqueMaximum_or_tiedMaximumPair
#print axioms exists_same63_symmetric_universal_full_query_and_unique_sample_germs
#print axioms exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
#print axioms exists_same63_symmetric_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives

end MaxCaterpillar.FiniteSampleFiber
