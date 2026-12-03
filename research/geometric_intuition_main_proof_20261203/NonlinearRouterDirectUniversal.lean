import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouterAllOutput63
import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricUniversalSampleGerms
import Mathlib.Tactic

/-!
# Direct two-stratum universal nonlinear-router theorem

The unique-maximum branch now handles every query output directly.  Only the
geometric unique-versus-tied query split remains.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Filter Frontier
open SignedTransmitter63

theorem exists_uniqueMaximum_arbitraryOutputGradient_full_sample_germs
    (S : Finset (Point 4)) (z g : Point 4) (o : ℝ) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o ∧
      n.eval z = o ∧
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
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_arbitraryOutputGradient
      S' z' g' o hzS' hp1 hp2 hp3
  let n : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : n ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hgerms' : ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    exact UniqueActiveHatMinimal.permuteInputs_preserves_sample_germ base p x
      (hgerms (permutePoint p x) hmem)
  have hlocal' : n.eval =ᶠ[nhds z] prescribedJet z g o := by
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually hlocal] with x hx
    dsimp only [n]
    rw [Fiber.permuteInputs_eval]
    change base.eval (permutePoint p x) = prescribedJet z g o x
    rw [hx]
    unfold prescribedJet
    simp only [permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun i => g i * (x i - z i))
  exact ⟨n, hfit', hgerms', hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal'⟩

/-- Direct universal theorem with only the unique-versus-tied query split. -/
theorem exists_same63_direct_universal_full_query_and_unique_sample_germs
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
  · obtain ⟨n, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
      exists_uniqueMaximum_arbitraryOutputGradient_full_sample_germs
        S z g o hzS hunique
    exact ⟨n, hfit, (fun x hx _ => hgerms x hx), hlocal, hvalue, hderiv⟩
  · exact exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
      S z o g hzS htied

#check @exists_uniqueMaximum_arbitraryOutputGradient_full_sample_germs
#check @exists_same63_direct_universal_full_query_and_unique_sample_germs

#print axioms exists_uniqueMaximum_arbitraryOutputGradient_full_sample_germs
#print axioms exists_same63_direct_universal_full_query_and_unique_sample_germs

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
