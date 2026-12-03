import research.finite_sample_fibers_20261202.Same63JetGeneric
import research.finite_sample_fibers_20261202.SymmetryTransport
import Mathlib.Tactic

/-! Coordinate-permutation transport for the strict-cone same-`(6,3)` jet. -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def permutePointCLM {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Point N →L[ℝ] Point N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p.symm i)

@[simp] theorem permutePointCLM_apply {N : ℕ} (p : Equiv.Perm (Fin N))
    (x : Point N) : permutePointCLM p x = permutePoint p x := by
  funext i
  rfl

theorem permutePoint_hasFDerivAt {N : ℕ} (p : Equiv.Perm (Fin N))
    (x : Point N) :
    HasFDerivAt (permutePoint p) (permutePointCLM p) x := by
  exact (permutePointCLM p).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventually_of_forall fun y => (permutePointCLM_apply p y).symm)

theorem jetInputGradientCLM_comp_permutePointCLM {N : ℕ}
    (p : Equiv.Perm (Fin N)) (g : Point N) :
    (jetInputGradientCLM (permutePoint p g)).comp (permutePointCLM p) =
      jetInputGradientCLM g := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, jetInputGradientCLM_apply,
    permutePointCLM_apply, permutePoint]
  exact Equiv.sum_comp p.symm (fun i => g i * x i)

theorem permutePoint_injective {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Function.Injective (permutePoint p) := by
  intro x y h
  funext i
  have hi := congrFun h (p i)
  simpa [permutePoint] using hi

/-- Coordinate-permuted strict-cone theorem.  The finite dataset is still
completely arbitrary; only the off-sample query must enter the displayed
strict cone after some coordinate permutation. -/
theorem exists_same63_permutedStrictCone_arbitrary_offsample_jet
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (p : Equiv.Perm (Fin 4))
    (h01 : permutePoint p z 1 < permutePoint p z 0)
    (h02 : permutePoint p z 2 < permutePoint p z 0)
    (h23 : permutePoint p z 3 < permutePoint p z 2)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmax : Maximum 4 z' = Maximum 4 z := by
    exact Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa [hmax] using ho
  obtain ⟨base, hfit, hvalue, hderiv⟩ :=
    exists_same63_strictCone_arbitrary_offsample_jet S' z' hzS'
      h01 h02 h23 o ho' g'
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

#check @exists_same63_permutedStrictCone_arbitrary_offsample_jet
#print axioms exists_same63_permutedStrictCone_arbitrary_offsample_jet

end MaxCaterpillar.FiniteSampleFiber
