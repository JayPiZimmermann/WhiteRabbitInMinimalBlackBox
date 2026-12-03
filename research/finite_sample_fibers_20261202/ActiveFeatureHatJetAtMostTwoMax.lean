import research.finite_sample_fibers_20261202.ActiveFeatureHatJetExactlyTwoMax

/-! # Same-(6,3) jets when MAX4 has at most two maximizers -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

/-- The checked query stratum on which the active-hat construction supplies a
full arbitrary first jet: either one or exactly two coordinates maximize. -/
def HasAtMostTwoMaximizers (z : Point 4) : Prop :=
  HasUniqueMaximum z ∨ HasExactlyTwoMaxima z

/-- At any query with at most two maximizing coordinates, every nontrivial
query value and every input gradient occur in the finite MAX4 fiber of the
same `(6,3)` architecture.  The finite dataset is arbitrary. -/
theorem exists_same63_atMostTwoMaximizers_arbitrary_offsample_jet_activeHat
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases hmax with hunique | hdouble
  · exact exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
      S z hzS hunique o ho g
  · exact exists_same63_exactlyTwoMaxima_arbitrary_offsample_jet_activeHat
      S z hzS hdouble o ho g

/-- Output-free arbitrary-gradient form on the same query stratum. -/
theorem exists_same63_atMostTwoMaximizers_arbitrary_gradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let o : ℝ := Maximum 4 z + 1
  have ho : o ≠ Maximum 4 z := by dsimp only [o]; linarith
  obtain ⟨net, hfit, _hvalue, hderiv⟩ :=
    exists_same63_atMostTwoMaximizers_arbitrary_offsample_jet_activeHat
      S z hzS hmax o ho g
  exact ⟨net, hfit, hderiv⟩

#check @exists_same63_atMostTwoMaximizers_arbitrary_offsample_jet_activeHat
#check @exists_same63_atMostTwoMaximizers_arbitrary_gradient
#print axioms exists_same63_atMostTwoMaximizers_arbitrary_offsample_jet_activeHat
#print axioms exists_same63_atMostTwoMaximizers_arbitrary_gradient

end MaxCaterpillar.FiniteSampleFiber
