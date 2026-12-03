import research.two_level_hat64_20261203.TwoLevelHat64Unique
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricUniversalSampleGerms
import MaxCaterpillar.Frontier.Constructions
import Mathlib.Tactic

/-!
# Universal arbitrary affine query germs at widths `(6,4)`

The two-level hat handles unique-max queries without excluding the correct
output.  The symmetric capped-ramp theorem handles tied-max queries already
at `(6,3)` and is padded by one zero neuron in the second hidden layer.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64

open Filter Frontier

theorem padSecond_one_preserves_package
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (base : Network 4 6 3)
    (hfit : base ∈ FiniteSampleSet S (Maximum 4))
    (hgerms : ∀ x ∈ S, HasUniqueMaximum x →
      base.eval =ᶠ[nhds x] Maximum 4)
    (hlocal : base.eval =ᶠ[nhds z] prescribedJet z g o) :
    ∃ net : Network 4 6 4,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let net : Network 4 6 4 := base.padSecond 1
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    dsimp only [net]
    rw [Network.padSecond_eval]
    exact hfit x hx
  have hgerms' : ∀ x ∈ S, HasUniqueMaximum x →
      net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx hmax
    filter_upwards [hgerms x hx hmax] with y hy
    dsimp only [net]
    rw [Network.padSecond_eval, hy]
  have hlocal' : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hlocal] with x hx
    dsimp only [net]
    rw [Network.padSecond_eval, hx]
  exact ⟨net, hfit', hgerms', hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal'⟩

/-- Every finite MAX4 sample and every omitted query admit an arbitrary
affine query germ at widths `(6,4)`, including the correct query output. -/
theorem exists_same64_universal_full_query_and_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) :
    ∃ net : Network 4 6 4,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases symmetric_uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · obtain ⟨net, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
      exists_uniqueMaximum_twoLevel_full_sample_germs
        S z hzS hunique o g
    exact ⟨net, hfit, (fun x hx _ => hgerms x hx), hlocal, hvalue, hderiv⟩
  · obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
      exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
        S z o g hzS htied
    exact padSecond_one_preserves_package S z o g base hfit hgerms hlocal

#check @padSecond_one_preserves_package
#check @exists_same64_universal_full_query_and_unique_sample_germs

#print axioms padSecond_one_preserves_package
#print axioms exists_same64_universal_full_query_and_unique_sample_germs

end MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64
