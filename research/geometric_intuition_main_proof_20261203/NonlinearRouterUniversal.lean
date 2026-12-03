import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouter63
import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricUniversalSampleGerms
import Mathlib.Tactic

/-!
# Universal query-jet consumer for the nonlinear router

Status: Lean source drafted, not yet checked on VCA-CPU.

This file is deliberately separate from the physical nonlinear-router
compiler.  It transports the canonical unique-winner theorem through an
input permutation, then combines three already isolated query strata:

* unique maximum and correct output: the nonlinear router;
* unique maximum and wrong output: the checked active affine hat;
* tied maximum: the checked symmetric tied-query compiler.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Filter Frontier
open SignedTransmitter63

/-- Every unique-maximum query admits its correct MAX4 value and an arbitrary
input gradient in the same `(6,3)` architecture, while every sample retains
its complete MAX4 germ. -/
theorem exists_uniqueMaximum_onTarget_arbitraryGradient
    (S : Finset (Point 4)) (z g : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_coordZero_uniqueMaximum z hmax
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  let g' : Point 4 := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_onTarget_arbitraryGradient
      S' z' g' hzS' hp1 hp2 hp3
  have hlocal' : base.eval =ᶠ[nhds (permutePoint p z)]
      prescribedJet (permutePoint p z) (permutePoint p g) (Maximum 4 z) := by
    simpa only [z', g', hmaxeq] using hlocal
  exact permute_profile_back S z p g base hfit hgerms hlocal'

/-- At every omitted query, widths `(6,3)` realize an arbitrary output and
arbitrary input gradient.  Every sample value is exact, the complete MAX4
germ is preserved at every uniquely maximized sample, and the complete
prescribed affine germ is realized at the query. -/
theorem exists_same63_universal_full_query_and_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o ∧
      n.eval z = o ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  rcases symmetric_uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · by_cases ho : o = Maximum 4 z
    · subst o
      obtain ⟨n, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
        exists_uniqueMaximum_onTarget_arbitraryGradient S z g hzS hunique
      exact ⟨n, hfit, (fun x hx _ => hgerms x hx), hlocal, hvalue, hderiv⟩
    · obtain ⟨n, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
        UniqueActiveHatMinimal.exists_uniqueMaximum_full_sample_germs
          S z hzS hunique o ho g
      exact ⟨n, hfit, (fun x hx _ => hgerms x hx), hlocal, hvalue, hderiv⟩
  · exact exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
      S z o g hzS htied

#check @exists_uniqueMaximum_onTarget_arbitraryGradient
#check @exists_same63_universal_full_query_and_unique_sample_germs

#print axioms exists_uniqueMaximum_onTarget_arbitraryGradient
#print axioms exists_same63_universal_full_query_and_unique_sample_germs

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
