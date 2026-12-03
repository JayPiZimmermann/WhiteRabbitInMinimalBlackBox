import research.finite_sample_fibers_20261202.ActiveFeatureHatJetDoubleMax
import research.finite_sample_fibers_20261202.ActiveAffineHatJetUniqueMax

/-! # Active feature-hat jets at queries with exactly two MAX4 maximizers

This file transports the checked canonical double-maximum construction by an
input-coordinate permutation.  The finite dataset remains completely
arbitrary.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

/-- Exactly two distinct coordinates attain the maximum value. -/
def HasExactlyTwoMaxima (z : Point 4) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ z i = z j ∧
    ∀ k : Fin 4, k ≠ i → k ≠ j → z k < z i

theorem exists_permutation_coordZeroOne_exactlyTwoMaxima
    (z : Point 4) (hmax : HasExactlyTwoMaxima z) :
    ∃ p : Equiv.Perm (Fin 4),
      permutePoint p z 0 = permutePoint p z 1 ∧
      permutePoint p z 2 < permutePoint p z 0 ∧
      permutePoint p z 3 < permutePoint p z 0 := by
  obtain ⟨i, j, hij, heq, hrest⟩ := hmax
  let p₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hp₀i : p₀ i = 0 := by simp [p₀]
  have hp₀j_ne_zero : p₀ j ≠ 0 := by
    intro hj0
    have hji : j = i := p₀.injective (hj0.trans hp₀i.symm)
    exact hij hji.symm
  let q : Equiv.Perm (Fin 4) := Equiv.swap 1 (p₀ j)
  let p : Equiv.Perm (Fin 4) := p₀.trans q
  have hq_zero : q 0 = 0 := by
    dsimp only [q]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hp₀j_ne_zero.symm
  have hpi : p i = 0 := by
    dsimp only [p, Equiv.trans_apply]
    rw [hp₀i, hq_zero]
  have hpj : p j = 1 := by
    dsimp only [p, Equiv.trans_apply, q]
    rw [Equiv.swap_apply_right]
  have hpsymm_zero : p.symm 0 = i := by
    apply p.injective
    rw [p.apply_symm_apply, hpi]
  have hpsymm_one : p.symm 1 = j := by
    apply p.injective
    rw [p.apply_symm_apply, hpj]
  have hnot (r : Fin 4) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
      p.symm r ≠ i ∧ p.symm r ≠ j := by
    constructor
    · intro hri
      have := congrArg p hri
      simp only [p.apply_symm_apply, hpi] at this
      exact hr0 this
    · intro hrj
      have := congrArg p hrj
      simp only [p.apply_symm_apply, hpj] at this
      exact hr1 this
  refine ⟨p, ?_, ?_, ?_⟩
  · change z (p.symm 0) = z (p.symm 1)
    rw [hpsymm_zero, hpsymm_one, heq]
  · have hn := hnot 2 (by decide) (by decide)
    have h := hrest (p.symm 2) hn.1 hn.2
    change z (p.symm 2) < z (p.symm 0)
    rw [hpsymm_zero]
    exact h
  · have hn := hnot 3 (by decide) (by decide)
    have h := hrest (p.symm 3) hn.1 hn.2
    change z (p.symm 3) < z (p.symm 0)
    rw [hpsymm_zero]
    exact h

/-- Every off-sample query with exactly two maximizing coordinates admits
every nontrivial value and every input gradient in the same `(6,3)`
architecture. -/
theorem exists_same63_exactlyTwoMaxima_arbitrary_offsample_jet_activeHat
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasExactlyTwoMaxima z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp01, hp2, hp3⟩ :=
    exists_permutation_coordZeroOne_exactlyTwoMaxima z hmax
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
    exists_same63_coordZeroOneDoubleMax_arbitrary_jet_activeHat
      S' z' hzS' hp01 hp2 hp3 o ho' g'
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

/-- Output-free gradient form for exactly two maximizing coordinates. -/
theorem exists_same63_exactlyTwoMaxima_arbitrary_gradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasExactlyTwoMaxima z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let o : ℝ := Maximum 4 z + 1
  have ho : o ≠ Maximum 4 z := by dsimp only [o]; linarith
  obtain ⟨net, hfit, _hvalue, hderiv⟩ :=
    exists_same63_exactlyTwoMaxima_arbitrary_offsample_jet_activeHat
      S z hzS hmax o ho g
  exact ⟨net, hfit, hderiv⟩

#check @exists_permutation_coordZeroOne_exactlyTwoMaxima
#check @exists_same63_exactlyTwoMaxima_arbitrary_offsample_jet_activeHat
#check @exists_same63_exactlyTwoMaxima_arbitrary_gradient
#print axioms exists_permutation_coordZeroOne_exactlyTwoMaxima
#print axioms exists_same63_exactlyTwoMaxima_arbitrary_offsample_jet_activeHat
#print axioms exists_same63_exactlyTwoMaxima_arbitrary_gradient

end MaxCaterpillar.FiniteSampleFiber
