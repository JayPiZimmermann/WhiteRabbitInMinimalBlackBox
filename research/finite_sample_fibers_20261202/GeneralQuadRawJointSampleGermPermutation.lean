import research.finite_sample_fibers_20261202.GeneralQuadRawJointSampleGerms
import research.finite_sample_fibers_20261202.GeneralQuadRawJointPermutation
import Mathlib.Tactic

/-!
# Permuting the unique-sample germs of the raw `(6,3)` construction

**Status:** Proved in Lean and checked by dependency-aware replay on an
authorized VCA-CPU compute node.

The canonical signed construction places a maximizing query tie in coordinate
positions zero and one. Coordinate permutation removes that convention while
retaining exact sample values on an arbitrary finite sample. At every sampled
input with a unique maximizing coordinate, the complete local `MAX4` germ is
retained as well. No germ claim is made at tied sampled inputs.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

theorem hasUniqueMaximum_permutePoint
    (p : Equiv.Perm (Fin 4)) (x : Point 4)
    (hmax : HasUniqueMaximum x) :
    HasUniqueMaximum (permutePoint p x) := by
  obtain ⟨i, hi⟩ := hmax
  refine ⟨p i, ?_⟩
  intro j hj
  change x (p.symm j) < x (p.symm (p i))
  rw [p.symm_apply_apply]
  apply hi
  intro hji
  apply hj
  calc
    j = p (p.symm j) := (p.apply_symm_apply j).symm
    _ = p i := congrArg p hji

theorem permuteInputs_preserves_unique_sample_germ
    (base : Network 4 6 3) (p : Equiv.Perm (Fin 4)) (x : Point 4)
    (hbase : base.eval =ᶠ[nhds (permutePoint p x)] Maximum 4) :
    (Fiber.permuteInputs base p).eval =ᶠ[nhds x] Maximum 4 := by
  have hperm : Tendsto (permutePoint p) (nhds x)
      (nhds (permutePoint p x)) :=
    (permutePoint_hasFDerivAt p x).continuousAt
  filter_upwards [hperm.eventually hbase] with y hy
  rw [Fiber.permuteInputs_eval]
  change base.eval (permutePoint p y) = Maximum 4 y
  rw [hy]
  exact Fiber.maximum_permute p.symm y

/-- At any off-sample query with a tied maximum, the exact `(6,3)` architecture
simultaneously realizes an arbitrary value and gradient, fits every sample
value, and preserves the complete `MAX4` germ at each uniquely maximized
sample. The finite sample itself remains arbitrary and may contain ties. -/
theorem exists_same63_tiedMaximum_joint_value_gradient_preserving_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (htie : HasTiedMaximumPair z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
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
  obtain ⟨base, hfit, hgerms, hvalue, hderiv⟩ :=
    exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs
      S' z' o g' hzS' hz01 hz2 hz3
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hgerms' : ∀ x ∈ S, HasUniqueMaximum x →
      net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx hmax
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    have hbase := hgerms (permutePoint p x) hmem
      (hasUniqueMaximum_permutePoint p x hmax)
    exact permuteInputs_preserves_unique_sample_germ base p x hbase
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
  exact ⟨net, hfit', hgerms', hvalue', hderiv'⟩

#check @hasUniqueMaximum_permutePoint
#check @permuteInputs_preserves_unique_sample_germ
#check @exists_same63_tiedMaximum_joint_value_gradient_preserving_unique_sample_germs
#print axioms hasUniqueMaximum_permutePoint
#print axioms permuteInputs_preserves_unique_sample_germ
#print axioms exists_same63_tiedMaximum_joint_value_gradient_preserving_unique_sample_germs

end MaxCaterpillar.FiniteSampleFiber
