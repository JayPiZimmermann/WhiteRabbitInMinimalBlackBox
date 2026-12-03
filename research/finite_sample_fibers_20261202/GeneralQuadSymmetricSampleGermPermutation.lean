import research.finite_sample_fibers_20261202.GeneralQuadSymmetricSampleGerms
import research.finite_sample_fibers_20261202.Same63JetPermutation
import Mathlib.Tactic

/-!
# Permuting the symmetric `(6,3)` sample-germ construction

The physical symmetric construction treats a maximizing query tie in the
first two coordinates.  This file transports any tied maximizing pair into
those positions.  Exact sample values are preserved on an arbitrary finite
sample, and the complete `MAX4` germ is preserved conditionally at every
sample with a unique maximizing coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

/-- At least two distinct coordinates attain `MAX4`. -/
def SymmetricHasTiedMaximumPair (z : Point 4) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ z i = Maximum 4 z ∧ z j = Maximum 4 z

/-- Move two distinct coordinates to positions zero and one. -/
def symmetricPairFrontPerm (i j : Fin 4) : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 i).trans (Equiv.swap 1 ((Equiv.swap 0 i) j))

theorem symmetricPairFrontPerm_maps (i j : Fin 4) (hij : i ≠ j) :
    symmetricPairFrontPerm i j i = 0 ∧
      symmetricPairFrontPerm i j j = 1 := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hsj0 : s j ≠ 0 := by
    intro h
    apply hij
    apply s.injective
    dsimp only [s] at h ⊢
    rw [Equiv.swap_apply_right]
    exact h.symm
  constructor
  · rw [symmetricPairFrontPerm, Equiv.trans_apply, Equiv.swap_apply_right]
    change (Equiv.swap 1 (s j)) 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hsj0.symm
  · rw [symmetricPairFrontPerm, Equiv.trans_apply, Equiv.swap_apply_right]

theorem symmetric_hasUniqueMaximum_permutePoint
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

theorem symmetric_permuteInputs_preserves_unique_sample_germ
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

/-- Any tied maximizing query admits an arbitrary local affine jet in the
same `(6,3)` finite-sample fiber.  The query germ and all conditional unique
sample germs are transported, not merely their point values. -/
theorem exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (htie : SymmetricHasTiedMaximumPair z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases htie with ⟨i, j, hij, hzi, hzj⟩
  let p : Equiv.Perm (Fin 4) := symmetricPairFrontPerm i j
  have hp := symmetricPairFrontPerm_maps i j hij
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
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs_symmetric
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
      (symmetric_hasUniqueMaximum_permutePoint p x hmax)
    exact symmetric_permuteInputs_preserves_unique_sample_germ base p x hbase
  have hlocal' : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually hlocal] with x hx
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    change base.eval (permutePoint p x) = prescribedJet z g o x
    rw [hx]
    unfold prescribedJet
    simp only [permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun k => g k * (x k - z k))
  have hvalue' : net.eval z = o := by
    rw [hlocal'.self_of_nhds, prescribedJet_self]
  have hderiv' : HasFDerivAt net.eval (jetInputGradientCLM g) z :=
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal'
  exact ⟨net, hfit', hgerms', hlocal', hvalue', hderiv'⟩

#check @symmetricPairFrontPerm_maps
#check @symmetric_hasUniqueMaximum_permutePoint
#check @symmetric_permuteInputs_preserves_unique_sample_germ
#check @exists_same63_symmetric_tiedMaximum_full_unique_sample_germs

#print axioms symmetricPairFrontPerm_maps
#print axioms symmetric_hasUniqueMaximum_permutePoint
#print axioms symmetric_permuteInputs_preserves_unique_sample_germ
#print axioms exists_same63_symmetric_tiedMaximum_full_unique_sample_germs

end MaxCaterpillar.FiniteSampleFiber
