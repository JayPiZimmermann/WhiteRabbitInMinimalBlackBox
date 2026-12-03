import research.finite_sample_fibers_20261202.Same63JetPermutation
import Mathlib.Tactic

/-! The strict-cone same-`(6,3)` jet for every unique-maximum query without
an equal coordinate triple. -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

def HasUniqueMaximum (z : Point 4) : Prop :=
  ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i → z j < z i

def HasNoEqualCoordinateTriple (z : Point 4) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ¬(z i = z j ∧ z j = z k)

theorem permutePoint_trans {N : ℕ} (p q : Equiv.Perm (Fin N))
    (x : Point N) :
    permutePoint (p.trans q) x = permutePoint q (permutePoint p x) := by
  rfl

theorem exists_tail_strict_permutation
    (y : Point 4)
    (h1 : y 1 < y 0) (h2 : y 2 < y 0) (h3 : y 3 < y 0)
    (hno : ¬(y 1 = y 2 ∧ y 2 = y 3)) :
    ∃ q : Equiv.Perm (Fin 4),
      permutePoint q y 1 < permutePoint q y 0 ∧
      permutePoint q y 2 < permutePoint q y 0 ∧
      permutePoint q y 3 < permutePoint q y 2 := by
  rcases lt_trichotomy (y 3) (y 2) with h32 | h32 | h23
  · exact ⟨Equiv.refl _, by simpa [permutePoint] using And.intro h1 (And.intro h2 h32)⟩
  · have h12 : y 1 ≠ y 2 := by
      intro heq
      exact hno ⟨heq, h32.symm⟩
    rcases lt_or_gt_of_ne h12 with h12lt | h21lt
    · refine ⟨Equiv.swap 1 3, ?_⟩
      simpa [permutePoint, Equiv.swap_apply_def] using
        And.intro h3 (And.intro h2 h12lt)
    · refine ⟨Equiv.swap 1 2, ?_⟩
      norm_num [permutePoint, Equiv.swap_apply_def]
      exact And.intro h2 (And.intro h1 (h32.symm ▸ h21lt))
  · refine ⟨Equiv.swap 2 3, ?_⟩
    simpa [permutePoint, Equiv.swap_apply_def] using
      And.intro h1 (And.intro h3 h23)

theorem exists_permutation_strictCone_of_uniqueMaximum_noEqualTriple
    (z : Point 4) (hmax : HasUniqueMaximum z)
    (hno : HasNoEqualCoordinateTriple z) :
    ∃ p : Equiv.Perm (Fin 4),
      permutePoint p z 1 < permutePoint p z 0 ∧
      permutePoint p z 2 < permutePoint p z 0 ∧
      permutePoint p z 3 < permutePoint p z 2 := by
  obtain ⟨i, hi⟩ := hmax
  let p₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let y : Point 4 := permutePoint p₀ z
  have hp_ne (j : Fin 4) (hj : j ≠ 0) : p₀.symm j ≠ i := by
    intro heq
    have hji := congrArg p₀ heq
    have hj0 : j = 0 := by
      simpa [p₀] using hji
    exact hj hj0
  have hy0 : y 0 = z i := by simp [y, p₀, permutePoint]
  have hy1 : y 1 < y 0 := by
    have h := hi (p₀.symm 1) (hp_ne 1 (by decide))
    simpa [y, permutePoint, hy0] using h
  have hy2 : y 2 < y 0 := by
    have h := hi (p₀.symm 2) (hp_ne 2 (by decide))
    simpa [y, permutePoint, hy0] using h
  have hy3 : y 3 < y 0 := by
    have h := hi (p₀.symm 3) (hp_ne 3 (by decide))
    simpa [y, permutePoint, hy0] using h
  have htail : ¬(y 1 = y 2 ∧ y 2 = y 3) := by
    have hab : p₀.symm 1 ≠ p₀.symm 2 := by
      intro heq
      exact (by decide : (1 : Fin 4) ≠ 2) (p₀.symm.injective heq)
    have hac : p₀.symm 1 ≠ p₀.symm 3 := by
      intro heq
      exact (by decide : (1 : Fin 4) ≠ 3) (p₀.symm.injective heq)
    have hbc : p₀.symm 2 ≠ p₀.symm 3 := by
      intro heq
      exact (by decide : (2 : Fin 4) ≠ 3) (p₀.symm.injective heq)
    have hn := hno (p₀.symm 1) (p₀.symm 2) (p₀.symm 3) hab hac hbc
    intro h
    apply hn
    simpa [y, permutePoint] using h
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    exists_tail_strict_permutation y hy1 hy2 hy3 htail
  refine ⟨p₀.trans q, ?_⟩
  simpa only [permutePoint_trans, y] using And.intro hq1 (And.intro hq2 hq3)

/-- For every finite dataset, the arbitrary off-sample first jet exists in
the same biased `(6,3)` architecture at every query with a unique maximum and
no equal coordinate triple, subject only to the current nonzero value-shift
hypothesis. -/
theorem exists_same63_uniqueMaximum_noEqualTriple_arbitrary_offsample_jet
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) (hno : HasNoEqualCoordinateTriple z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_strictCone_of_uniqueMaximum_noEqualTriple z hmax hno
  exact exists_same63_permutedStrictCone_arbitrary_offsample_jet
    S z hzS p hp1 hp2 hp3 o ho g

#check @exists_permutation_strictCone_of_uniqueMaximum_noEqualTriple
#check @exists_same63_uniqueMaximum_noEqualTriple_arbitrary_offsample_jet
#print axioms exists_permutation_strictCone_of_uniqueMaximum_noEqualTriple
#print axioms exists_same63_uniqueMaximum_noEqualTriple_arbitrary_offsample_jet

end MaxCaterpillar.FiniteSampleFiber
