import research.finite_sample_fibers_20261202.ActiveAffineHatJet
import research.finite_sample_fibers_20261202.Same63JetUniqueMax

/-! # Active affine-hat jets at every unique MAX4 query -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

theorem exists_permutation_coordZero_uniqueMaximum
    (z : Point 4) (hmax : HasUniqueMaximum z) :
    ∃ p : Equiv.Perm (Fin 4),
      permutePoint p z 1 < permutePoint p z 0 ∧
      permutePoint p z 2 < permutePoint p z 0 ∧
      permutePoint p z 3 < permutePoint p z 0 := by
  obtain ⟨i, hi⟩ := hmax
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hp_ne (j : Fin 4) (hj : j ≠ 0) : p.symm j ≠ i := by
    intro heq
    have hji := congrArg p heq
    have hj0 : j = 0 := by simpa [p] using hji
    exact hj hj0
  have hp0 : permutePoint p z 0 = z i := by simp [p, permutePoint]
  refine ⟨p, ?_, ?_, ?_⟩
  · have h := hi (p.symm 1) (hp_ne 1 (by decide))
    simpa [permutePoint, hp0] using h
  · have h := hi (p.symm 2) (hp_ne 2 (by decide))
    simpa [permutePoint, hp0] using h
  · have h := hi (p.symm 3) (hp_ne 3 (by decide))
    simpa [permutePoint, hp0] using h

/-- Every unique-maximum off-sample query admits every nontrivial value and
every input gradient in the same minimal `(6,3)` architecture.  Losing
coordinates may have arbitrary ties, including an equal triple. -/
theorem exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_permutation_coordZero_uniqueMaximum z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z := Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa [hmaxeq] using ho
  obtain ⟨base, hfit, hvalue, hderiv⟩ :=
    exists_same63_coordZeroUniqueMax_arbitrary_jet_activeHat
      S' z' hzS' hp1 hp2 hp3 o ho' g'
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hvalue
  have hcomp := hderiv.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
    apply hcomp.congr_of_eventuallyEq
    exact Filter.eventually_of_forall fun x => by
      dsimp only [net]
      rw [Fiber.permuteInputs_eval]
      rfl
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  exact ⟨net, hfit', hvalue', hderiv'⟩

/-- Gradient-only form: because the query output is free, choose the nonzero
offset `MAX4(z)+1`. -/
theorem exists_same63_uniqueMaximum_arbitrary_gradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let o : ℝ := Maximum 4 z + 1
  have ho : o ≠ Maximum 4 z := by dsimp only [o]; linarith
  obtain ⟨net, hfit, _hvalue, hderiv⟩ :=
    exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
      S z hzS hmax o ho g
  exact ⟨net, hfit, hderiv⟩

#check @exists_permutation_coordZero_uniqueMaximum
#check @exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
#check @exists_same63_uniqueMaximum_arbitrary_gradient
#print axioms exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
#print axioms exists_same63_uniqueMaximum_arbitrary_gradient

end MaxCaterpillar.FiniteSampleFiber
