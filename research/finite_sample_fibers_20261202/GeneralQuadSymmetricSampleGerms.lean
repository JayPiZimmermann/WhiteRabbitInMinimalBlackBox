import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJoint63
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricStrictRouteGerms
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricLocalMaxGerm
import Mathlib.Tactic

/-!
# Symmetric joint query freedom with unique-sample MAX germs

This consumer keeps the symmetric capped-ramp construction and strengthens
its finite-sample conclusion locally.  Every sample is fitted in value.  At a
sample with a unique maximizing coordinate, the routed member of the first
coordinate pair and the ordinary second-pair maximum retain all branches
except one dominated coordinate.  The generic local branch-elimination lemma
then gives the complete `MAX4` germ without a four-winner case split.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier
open SymmetricCompiler

/-- Canonical tied-query symmetric construction with full MAX4 germs at all
uniquely maximized sampled inputs. The finite sample itself is arbitrary and
may contain ties. -/
theorem exists_same63_pairMax_joint_germ_preserving_unique_sample_germs_symmetric
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 2
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have hh := hL₀ x (Finset.mem_insert_of_mem hx)
    dsimp only [L]
    constructor <;> linarith [hh.1, hh.2]
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hT : 1 < z 1 - L := by dsimp only [L]; linarith [hLz.1]
  have hL3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨C, w, b, _hC, hprobeZ, hprobeS⟩ :=
    exists_signedPairProbe S z hzS hz01
  let q : Point 4 → ℝ := signedPairProbe C w b
  let a : Point 4 → ℝ := fun x => x 0 - L
  let k : Point 4 → ℝ := fun x => x 1 - L
  let h : Point 4 → ℝ := height z g
  let F : Point 4 → ℝ := fun x => 2 + |a x| + |k x| + |h x|
  have hq : ∀ x ∈ S, q x ≠ 0 := fun x hx => (hprobeS x hx).1
  obtain ⟨M, _hM, hdom⟩ := exists_scale_abs_lt_mul_abs_finite S q F hq
  let n : Network 4 6 3 := net L M C w b z g o
  have hroute : ∀ x ∈ S,
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 1 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 0 ≤ x 1) ∨
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 0 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 1 ≤ x 0) := by
    intro x hx
    have hFpos : 0 < F x := by dsimp only [F]; positivity
    have hbig : 2 + |a x| + |k x| + |h x| < M * |q x| := by
      have hd := hdom x hx
      rw [abs_of_pos hFpos] at hd
      exact hd
    have hbnds := symmetric_abs_domination_modes
      (a := a x) (b := k x) (h := h x) (B := M * |q x|) hbig
    have hqne := hq x hx
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hQ : M * q x = -(M * |q x|) := by
        rw [abs_of_neg hqneg]
        ring
      have hcarrier : 0 < k x := by
        dsimp only [k]
        exact sub_pos.mpr (hLS x hx).1
      have hu : k x + 1 < symmetricRampU (k x) (h x) (M * q x) := by
        rw [symmetricRampU, hQ]
        linarith [hbnds.1]
      have hv0 : symmetricRampV (a x) (h x) (M * q x) < 0 := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.1
      have hva : symmetricRampV (a x) (h x) (M * q x) < a x := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.2.1
      have hgerm := symmetric_leftStrict_eventually_route
        L M C w b z g x hcarrier hu hv0 hva
      have hdle : x 0 ≤ x 1 := by
        by_contra hn
        have hp : 0 < pairGap01 x := by rw [pairGap01]; linarith
        have hs := (hprobeS x hx).2.1 hp
        dsimp only [q] at hqneg
        linarith
      exact Or.inl ⟨hgerm, hdle⟩
    · have hQ : M * q x = M * |q x| := by rw [abs_of_pos hqpos]
      have hdle : x 1 ≤ x 0 := by
        by_contra hn
        have hp : pairGap01 x < 0 := by rw [pairGap01]; linarith
        have hs := (hprobeS x hx).2.2 hp
        dsimp only [q] at hqpos
        linarith
      have hcarrier : 0 < a x := by
        change 0 < x 0 - L
        exact sub_pos.mpr ((hLS x hx).1.trans_le hdle)
      have hv : a x + 1 < symmetricRampV (a x) (h x) (M * q x) := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.2.2.1
      have hu0 : symmetricRampU (k x) (h x) (M * q x) < 0 := by
        rw [symmetricRampU, hQ]
        exact hbnds.2.2.2.2.1
      have hub : symmetricRampU (k x) (h x) (M * q x) < k x := by
        rw [symmetricRampU, hQ]
        exact hbnds.2.2.2.2.2
      have hgerm := symmetric_rightStrict_eventually_route
        L M C w b z g x hcarrier hv hu0 hub
      exact Or.inr ⟨hgerm, hdle⟩
  have hfit : n ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    change (net L M C w b z g o).eval x = Maximum 4 x
    rcases hroute x hx with hleft | hright
    · have hP := hleft.1.1.self_of_nhds
      have hcut := hleft.1.2.self_of_nhds
      change relu (1 - gate L M C w b z g x) = 0 at hcut
      have hA : pairA L M C w b z g x = max (x 0) (x 1) - L := by
        rw [hP, max_eq_right hleft.2]
      have hB := rawJointPairB_eq_max_sub (hLS x hx).2.le
      have hBn : 0 ≤ max (x 2) (x 3) - L := by
        have hx3 : x 3 ≤ max (x 2) (x 3) := le_max_right _ _
        linarith [(hLS x hx).2]
      rw [net_eval, hA, hB, hcut, mul_zero, add_zero,
        relu_of_nonneg hBn, Maximum_four]
      have hm := relu_sub_add
        (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
      rw [max_sub_sub_right] at hm
      rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at hm
      linarith
    · have hP := hright.1.1.self_of_nhds
      have hcut := hright.1.2.self_of_nhds
      change relu (1 - gate L M C w b z g x) = 0 at hcut
      have hA : pairA L M C w b z g x = max (x 0) (x 1) - L := by
        rw [hP, max_eq_left hright.2]
      have hB := rawJointPairB_eq_max_sub (hLS x hx).2.le
      have hBn : 0 ≤ max (x 2) (x 3) - L := by
        have hx3 : x 3 ≤ max (x 2) (x 3) := le_max_right _ _
        linarith [(hLS x hx).2]
      rw [net_eval, hA, hB, hcut, mul_zero, add_zero,
        relu_of_nonneg hBn, Maximum_four]
      have hm := relu_sub_add
        (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
      rw [max_sub_sub_right] at hm
      rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at hm
      linarith
  have hgerms : ∀ x ∈ S, HasUniqueMaximum x →
      n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx hmax
    rcases hroute x hx with hleft | hright
    · apply symmetricNet_eventually_eq_maximum_of_routed_pair
        L M C w b z g o x 0 1 (by decide) ?_ hleft.2
        hleft.1.1 hleft.1.2 (hLS x hx).2 hmax
      intro y
      rw [Maximum_four]
      unfold retainedFirstPairMaximum
      ac_rfl
    · apply symmetricNet_eventually_eq_maximum_of_routed_pair
        L M C w b z g o x 1 0 (by decide) ?_ hright.2
        hright.1.1 hright.1.2 (hLS x hx).2 hmax
      intro y
      rw [Maximum_four]
      unfold retainedFirstPairMaximum
      ac_rfl
  have hlocal : n.eval =ᶠ[nhds z] prescribedJet z g o :=
    net_eventually_eq_prescribedJet L M C w b z g o
      hprobeZ hz01 hz2 hz3 hT hL3
  exact ⟨n, hfit, hgerms, hlocal⟩

/-- Value and derivative form of the same symmetric witness. -/
theorem exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs_symmetric
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o ∧
      n.eval z = o ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  obtain ⟨n, hfit, hgerms, hlocal⟩ :=
    exists_same63_pairMax_joint_germ_preserving_unique_sample_germs_symmetric
      S z o g hzS hz01 hz2 hz3
  refine ⟨n, hfit, hgerms, hlocal, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @exists_same63_pairMax_joint_germ_preserving_unique_sample_germs_symmetric
#check @exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs_symmetric
#print axioms exists_same63_pairMax_joint_germ_preserving_unique_sample_germs_symmetric
#print axioms exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs_symmetric

end MaxCaterpillar.FiniteSampleFiber
