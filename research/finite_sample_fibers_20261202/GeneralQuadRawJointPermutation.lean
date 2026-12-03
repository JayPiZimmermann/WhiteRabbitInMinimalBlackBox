import research.finite_sample_fibers_20261202.GeneralQuadRawJoint63
import research.finite_sample_fibers_20261202.Same63JetPermutation
import Mathlib.Tactic

/-!
# Arbitrary joint query jets on every tied MAX4 stratum

**Status:** Proved in Lean and checked with `GeneralQuadRawJoint63` by
dependency-aware replay on an authorized VCA-CPU compute node.

The raw `(6,3)` construction treats a maximizing tie in the first coordinate
pair.  Here we transport an arbitrary tied maximizing pair into those two
positions and transport the prescribed gradient back.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

/-- At least two distinct coordinates attain `MAX4`. -/
def HasTiedMaximumPair (z : Point 4) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ z i = Maximum 4 z ∧ z j = Maximum 4 z

/-- Move two distinct coordinates to positions zero and one. -/
def pairFrontPerm (i j : Fin 4) : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 i).trans (Equiv.swap 1 ((Equiv.swap 0 i) j))

theorem pairFrontPerm_maps (i j : Fin 4) (hij : i ≠ j) :
    pairFrontPerm i j i = 0 ∧ pairFrontPerm i j j = 1 := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hsj0 : s j ≠ 0 := by
    intro h
    apply hij
    apply s.injective
    dsimp only [s] at h ⊢
    rw [Equiv.swap_apply_right]
    exact h.symm
  constructor
  · rw [pairFrontPerm, Equiv.trans_apply, Equiv.swap_apply_right]
    change (Equiv.swap 1 (s j)) 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hsj0.symm
  · rw [pairFrontPerm, Equiv.trans_apply, Equiv.swap_apply_right]

/-- If an off-sample query has at least two maximizing coordinates, then the
minimal `(6,3)` architecture can fit any finite MAX4 sample while prescribing
both an arbitrary value and an arbitrary input gradient at that query. -/
theorem exists_same63_tiedMaximum_joint_value_gradient
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (htie : HasTiedMaximumPair z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases htie with ⟨i, j, hij, hzi, hzj⟩
  let p : Equiv.Perm (Fin 4) := pairFrontPerm i j
  have hp := pairFrontPerm_maps i j hij
  have hpi : p i = 0 := hp.1
  have hpj : p j = 1 := hp.2
  have hsymm0 : p.symm 0 = i := by
    apply p.injective
    rw [p.apply_symm_apply, hpi]
  have hsymm1 : p.symm 1 = j := by
    apply p.injective
    rw [p.apply_symm_apply, hpj]
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  let g' : Point 4 := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hz01 : z' 0 = z' 1 := by
    change z (p.symm 0) = z (p.symm 1)
    rw [hsymm0, hsymm1, hzi, hzj]
  have hz2 : z' 2 ≤ z' 0 := by
    change z (p.symm 2) ≤ z (p.symm 0)
    rw [hsymm0, hzi]
    exact le_Maximum z (p.symm 2)
  have hz3 : z' 3 ≤ z' 0 := by
    change z (p.symm 3) ≤ z (p.symm 0)
    rw [hsymm0, hzi]
    exact le_Maximum z (p.symm 3)
  obtain ⟨base, hfit, hvalue, hderiv⟩ :=
    exists_same63_pairMax_joint_value_gradient
      S' z' o g' hzS' hz01 hz2 hz3
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hvalue
  have hcomp := hderiv.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM (permutePoint p g)).comp
        (permutePointCLM p)) z := by
    simpa only [g'] using hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_forall fun x => by
        dsimp only [net]
        rw [Fiber.permuteInputs_eval]
        rfl)
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  exact ⟨net, hfit', hvalue', hderiv'⟩

#check @exists_same63_tiedMaximum_joint_value_gradient

end MaxCaterpillar.FiniteSampleFiber
