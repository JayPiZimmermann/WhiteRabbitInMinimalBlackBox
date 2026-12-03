import research.finite_sample_fibers_20261202.GeneralQuadRawJointSampleGermPermutation
import research.finite_sample_fibers_20261202.GeneralQuadRawJointUniversalWrongOutput
import research.finite_sample_fibers_20261202.ActiveHatSampleGerms
import Mathlib.Tactic

/-!
# Universal off-target query jets with correct unique-sample germs

Every omitted query is either uniquely maximized or has a tied maximizing
pair. The strict-margin active-hat construction handles the first case, while
the signed raw construction handles the second. Combining them gives one
exact `(6,3)` theorem for every off-target query value and arbitrary query
gradient.

The finite sample remains arbitrary and may contain ties. The complete local
`MAX4` germ, and hence the correct standard-basis derivative, is asserted only
at sampled inputs with a unique maximizing coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

/-- At every omitted query, every off-target output and every input gradient
occur in an exact `(6,3)` finite MAX4 fiber while the full MAX4 germ is
preserved at every uniquely maximized sampled input. -/
theorem exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · obtain ⟨net, hfit, hgerms, hvalue, hderiv⟩ :=
      exists_same63_uniqueMaximum_arbitrary_jet_preserving_sample_germs
        S z hzS hunique o ho g
    exact ⟨net, hfit, (fun x hx _ => hgerms x hx), hvalue, hderiv⟩
  · exact
      exists_same63_tiedMaximum_joint_value_gradient_preserving_unique_sample_germs
        S z o g hzS htied

/-- The preserved sample germs expose the correct standard-basis derivative
at every sampled input where `MAX4` is differentiable. -/
theorem exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x → ∃ i : Fin 4,
        (∀ j : Fin 4, j ≠ i → x j < x i) ∧
        HasFDerivAt net.eval
          (jetInputGradientCLM (standardBasisGradient i)) x) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨net, hfit, hgerms, hvalue, hderiv⟩ :=
    exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
      S z o g hzS ho
  refine ⟨net, hfit, hgerms, ?_, hvalue, hderiv⟩
  intro x hx hmax
  exact sample_germ_hasFDerivAt_standardBasis net x (hgerms x hx hmax) hmax

#check @exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
#check @exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives
#print axioms exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_germs
#print axioms exists_same63_universal_arbitrary_offtarget_jet_preserving_unique_sample_derivatives

end MaxCaterpillar.FiniteSampleFiber
