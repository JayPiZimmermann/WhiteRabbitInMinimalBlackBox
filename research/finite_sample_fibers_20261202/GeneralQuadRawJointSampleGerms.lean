import research.finite_sample_fibers_20261202.GeneralQuadRawJoint63
import research.finite_sample_fibers_20261202.GeneralQuadRawJointSampleGermGeometry
import research.finite_sample_fibers_20261202.ActiveHatSampleGerms
import Mathlib.Tactic

/-!
# Joint query freedom with correct germs at uniquely maximized samples

**Status:** Proved in Lean and checked on the authorized VCA-CPU compute node.

The signed raw `(6,3)` construction has strict sample routing margins.  At a
sample with a unique MAX4 winner, those margins freeze the routed first-pair
coordinate, the ordinary second-pair maximum, the outer winner, and the
sample-killing marker on a whole neighborhood.  Consequently the same network
that realizes an arbitrary off-sample value and gradient at a tied-max query
preserves the complete MAX4 germ at every uniquely maximized training point.

No assertion is made about the germ at a tied training point; such points are
still fitted exactly in value.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

/-- Assemble the strict-route geometry into a complete MAX4 germ at a point
with a unique maximizing coordinate. -/
theorem rawJoint63Net_eventually_eq_maximum_of_unique_strict_route
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (hL3 : L < x 3)
    (hroute :
      (RawJointLeftStrictAt L M C w b z g x ∧ x 0 ≤ x 1) ∨
      (RawJointRightStrictAt L M C w b z g x ∧ x 1 ≤ x 0))
    (hmax : HasUniqueMaximum x) :
    (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds x] Maximum 4 := by
  obtain ⟨i, hi⟩ := hmax
  have hall : ∀ᶠ y in nhds x, ∀ j : Fin 4, j ≠ i → y j < y i := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.eventually_of_forall fun _ hj => (hj hji).elim
    · exact (continuous_apply j).continuousAt.eventually_lt
        (continuous_apply i).continuousAt (hi j hji) |>.mono
          (fun y hy _ => hy)
  have hMaximum : Maximum 4 =ᶠ[nhds x] (fun y => y i) := by
    filter_upwards [hall] with y hy
    apply le_antisymm
    · exact (Maximum_le_iff _ _).2 fun j => by
        by_cases hji : j = i
        · simpa [hji]
        · exact (hy j hji).le
    · exact le_Maximum y i
  rcases hroute with ⟨hleft, h01⟩ | ⟨hright, h10⟩
  · obtain ⟨hP, hH⟩ :=
      rawJoint_leftStrict_eventually_pairA_and_correction_zero hleft
    fin_cases i
    · have h10' : x 1 < x 0 := by simpa using hi 1 (by decide)
      exact ((not_lt_of_ge h01) h10').elim
    · have hnet := rawJoint63Net_eventually_eq_firstPairCoordinate
        L M C w b z g o x 1 hP hH
        (hi 2 (by decide)) (hi 3 (by decide)) hL3
      exact hnet.trans hMaximum.symm
    · have hnet := rawJoint63Net_eventually_eq_coordinateTwo
        L M C w b z g o x 1 hP hH
        (hi 1 (by decide)) (hi 3 (by decide)) hL3
      exact hnet.trans hMaximum.symm
    · have hnet := rawJoint63Net_eventually_eq_coordinateThree
        L M C w b z g o x 1 hP hH
        (hi 1 (by decide)) (hi 2 (by decide)) hL3
      exact hnet.trans hMaximum.symm
  · obtain ⟨hP, hH⟩ :=
      rawJoint_rightStrict_eventually_pairA_and_correction_zero hright
    fin_cases i
    · have hnet := rawJoint63Net_eventually_eq_firstPairCoordinate
        L M C w b z g o x 0 hP hH
        (hi 2 (by decide)) (hi 3 (by decide)) hL3
      exact hnet.trans hMaximum.symm
    · have h01' : x 0 < x 1 := by simpa using hi 0 (by decide)
      exact ((not_lt_of_ge h10) h01').elim
    · have hnet := rawJoint63Net_eventually_eq_coordinateTwo
        L M C w b z g o x 0 hP hH
        (hi 0 (by decide)) (hi 3 (by decide)) hL3
      exact hnet.trans hMaximum.symm
    · have hnet := rawJoint63Net_eventually_eq_coordinateThree
        L M C w b z g o x 0 hP hH
        (hi 0 (by decide)) (hi 2 (by decide)) hL3
      exact hnet.trans hMaximum.symm

/-- The full joint raw construction can be chosen to preserve the complete
MAX4 germ at every uniquely maximized training point.  The sample itself is
otherwise arbitrary and may contain ties. -/
theorem exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 3
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hT : 2 < z 1 - L := by
    dsimp only [L]
    linarith [hLz.1]
  have hL3 : L < z 3 := by
    dsimp only [L]
    linarith [hLz.2]
  obtain ⟨C, w, b, _hC, hprobeZ, hprobeS⟩ :=
    exists_signedPairProbe S z hzS hz01
  let q : Point 4 → ℝ := signedPairProbe C w b
  let F : Point 4 → ℝ := fun x =>
    1 + |(x 1 - L) / 2| + |(x 1 - L) / 2| +
      |(x 1 - L) / 2 + rawJointAffine z g x| +
      |(x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x|
  have hq : ∀ x ∈ S, q x ≠ 0 := by
    intro x hx
    exact (hprobeS x hx).1
  obtain ⟨M, _hM, hdom⟩ :=
    exists_scale_abs_lt_mul_abs_finite S q F hq
  let net : Network 4 6 3 := rawJoint63Net L M C w b z g o
  have hcell : ∀ x ∈ S,
      ((RawJointLeftStrictAt L M C w b z g x ∧ x 0 ≤ x 1) ∨
       (RawJointRightStrictAt L M C w b z g x ∧ x 1 ≤ x 0)) := by
    intro x hx
    have hFpos : 0 < F x := by
      dsimp only [F]
      positivity
    have hbig :
        1 + |(x 1 - L) / 2| + |(x 1 - L) / 2| +
          |(x 1 - L) / 2 + rawJointAffine z g x| +
          |(x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x| <
            M * |q x| := by
      have hd := hdom x hx
      rw [abs_of_pos hFpos] at hd
      exact hd
    have hqne := hq x hx
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hbig' := hbig
      rw [abs_of_neg hqneg] at hbig'
      have ha1 : rawJointA1 L M C w b x < -1 := by
        rw [rawJointA1]
        change (x 1 - L) / 2 + M * q x < -1
        linarith [le_abs_self ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha2 : 1 < rawJointA2 L M C w b x := by
        rw [rawJointA2]
        change 1 < (x 1 - L) / 2 - M * q x
        linarith [neg_le_abs_self ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha3 : rawJointA3 L M C w b z g x < -1 := by
        rw [rawJointA3]
        change (x 1 - L) / 2 + M * q x + rawJointAffine z g x < -1
        linarith [le_abs_self ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha4 : 1 < rawJointA4 L M C w b z g x := by
        rw [rawJointA4]
        change 1 < (x 1 - L) / 2 - M * q x +
          (x 0 - x 1) - rawJointAffine z g x
        linarith [neg_le_abs_self ((x 1 - L) / 2 +
          (x 0 - x 1) - rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x)]
      have hdle : x 0 ≤ x 1 := by
        by_contra hnot
        have hdpos : 0 < pairGap01 x := by
          rw [pairGap01]
          linarith
        have hp := (hprobeS x hx).2.1 hdpos
        dsimp only [q] at hqneg
        linarith
      exact Or.inl ⟨⟨ha1, ha2, ha3, ha4⟩, hdle⟩
    · have hbig' := hbig
      rw [abs_of_pos hqpos] at hbig'
      have ha1 : 1 < rawJointA1 L M C w b x := by
        rw [rawJointA1]
        change 1 < (x 1 - L) / 2 + M * q x
        linarith [neg_le_abs_self ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha2 : rawJointA2 L M C w b x < -1 := by
        rw [rawJointA2]
        change (x 1 - L) / 2 - M * q x < -1
        linarith [le_abs_self ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha3 : 1 < rawJointA3 L M C w b z g x := by
        rw [rawJointA3]
        change 1 < (x 1 - L) / 2 + M * q x + rawJointAffine z g x
        linarith [neg_le_abs_self ((x 1 - L) / 2 + rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + (x 0 - x 1) - rawJointAffine z g x)]
      have ha4 : rawJointA4 L M C w b z g x < -1 := by
        rw [rawJointA4]
        change (x 1 - L) / 2 - M * q x +
          (x 0 - x 1) - rawJointAffine z g x < -1
        linarith [le_abs_self ((x 1 - L) / 2 +
          (x 0 - x 1) - rawJointAffine z g x),
          abs_nonneg ((x 1 - L) / 2),
          abs_nonneg ((x 1 - L) / 2 + rawJointAffine z g x)]
      have hdle : x 1 ≤ x 0 := by
        by_contra hnot
        have hdneg : pairGap01 x < 0 := by
          rw [pairGap01]
          linarith
        have hp := (hprobeS x hx).2.2 hdneg
        dsimp only [q] at hqpos
        linarith
      exact Or.inr ⟨⟨ha1, ha2, ha3, ha4⟩, hdle⟩
  have hroute : ∀ x ∈ S,
      rawJointPairA L M C w b z g x = max (x 0) (x 1) - L ∧
      1 ≤ rawJointGate L M C w b z g x := by
    intro x hx
    rcases hcell x hx with hneg | hpos
    · refine ⟨?_, one_le_rawJointGate_of_A1_le_neg_one hneg.1.1.le⟩
      rw [rawJointPairA_of_probe_neg
        (by linarith [hneg.1.1]) (by linarith [hneg.1.2.1])
        (by linarith [hneg.1.2.2.1]) (by linarith [hneg.1.2.2.2]),
        max_eq_right hneg.2]
    · refine ⟨?_, one_le_rawJointGate_of_A4_le_neg_one hpos.1.2.2.2.le⟩
      rw [rawJointPairA_of_probe_pos
        (by linarith [hpos.1.1]) (by linarith [hpos.1.2.1])
        (by linarith [hpos.1.2.2.1]) (by linarith [hpos.1.2.2.2]),
        max_eq_left hpos.2]
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    change (rawJoint63Net L M C w b z g o).eval x = Maximum 4 x
    have hA := (hroute x hx).1
    have hG := (hroute x hx).2
    have hB := rawJointPairB_eq_max_sub (hLS x hx).2.le
    have hBn : 0 ≤ rawJointPairB L x := rawJointPairB_nonneg L x
    rw [rawJoint63Net_eval, relu_of_nonneg hBn, hA, hB,
      relu_of_nonpos (by linarith : 1 - rawJointGate L M C w b z g x ≤ 0),
      mul_zero, add_zero, Maximum_four]
    have h := relu_sub_add
      (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
    rw [max_sub_sub_right] at h
    rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at h
    linarith
  have hgerms : ∀ x ∈ S, HasUniqueMaximum x →
      net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx hmax
    change (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds x] Maximum 4
    exact rawJoint63Net_eventually_eq_maximum_of_unique_strict_route
      L M C w b z g o x (hLS x hx).2 (hcell x hx) hmax
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    exact rawJoint63Net_eventually_eq_prescribedJet
      L M C w b z g o hprobeZ hz01 hz2 hz3 hT hL3
  have hvalue : net.eval z = o := by
    rw [hlocal.self_of_nhds, prescribedJet_self]
  refine ⟨net, hfit, hgerms, hvalue, ?_⟩
  exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-- At every uniquely maximized sample, the preserved germ gives the correct
standard-basis input derivative of MAX4. -/
theorem exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_derivatives
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x → ∃ i : Fin 4,
        (∀ j : Fin 4, j ≠ i → x j < x i) ∧
        HasFDerivAt net.eval
          (jetInputGradientCLM (standardBasisGradient i)) x) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨net, hfit, hgerm, hvalue, hderiv⟩ :=
    exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs
      S z o g hzS hz01 hz2 hz3
  refine ⟨net, hfit, hgerm, ?_, hvalue, hderiv⟩
  intro x hx hmax
  exact sample_germ_hasFDerivAt_standardBasis net x (hgerm x hx hmax) hmax

#check @exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs
#check @exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_derivatives
#print axioms exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_germs
#print axioms exists_same63_pairMax_joint_value_gradient_preserving_unique_sample_derivatives

end MaxCaterpillar.FiniteSampleFiber
