import research.finite_sample_fibers_20261202.GeneralQuadRawJointPermutation
import research.finite_sample_fibers_20261202.ActiveAffineHatJetUniqueMax
import Mathlib.Tactic

/-!
# Universal arbitrary off-target jets at exact widths `(6,3)`

**Status:** Proved in Lean and checked with the permutation wrapper by
dependency-aware replay on an authorized VCA-CPU compute node.

Every MAX4 query either has a unique maximizing coordinate or has two
distinct maximizing coordinates.  The active affine-hat construction treats
the first case for every output different from MAX4, while the signed raw
construction treats the second case for every output.  Combining them removes
all query-stratum assumptions for arbitrary off-target value-and-gradient
prescription.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

/-- Every four-dimensional input has either a unique maximizing coordinate or
two distinct coordinates attaining its maximum. -/
theorem uniqueMaximum_or_tiedMaximumPair (z : Point 4) :
    HasUniqueMaximum z ∨ HasTiedMaximumPair z := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_Maximum z
  by_cases hu : ∀ j : Fin 4, j ≠ i → z j < z i
  · exact Or.inl ⟨i, hu⟩
  · right
    push_neg at hu
    obtain ⟨j, hji, hij⟩ := hu
    have hji_le : z j ≤ z i := by
      rw [← hi]
      exact le_Maximum z j
    have hji_eq : z j = z i := le_antisymm hji_le hij
    exact ⟨i, j, hji.symm, hi.symm, hji_eq.trans hi.symm⟩

/-- At every omitted query, every off-target output and every input gradient
occur in the finite MAX4 fiber of the exact `(6,3)` architecture.  There is no
hypothesis on the number of maximizing coordinates. -/
theorem exists_same63_universal_arbitrary_offtarget_jet
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (ho : o ≠ Maximum 4 z) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · exact exists_same63_uniqueMaximum_arbitrary_offsample_jet_activeHat
      S z hzS hunique o ho g
  · exact exists_same63_tiedMaximum_joint_value_gradient
      S z o g hzS htied

#check @uniqueMaximum_or_tiedMaximumPair
#check @exists_same63_universal_arbitrary_offtarget_jet
#print axioms uniqueMaximum_or_tiedMaximumPair
#print axioms exists_same63_universal_arbitrary_offtarget_jet

end MaxCaterpillar.FiniteSampleFiber
