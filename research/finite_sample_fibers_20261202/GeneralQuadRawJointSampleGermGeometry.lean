import research.finite_sample_fibers_20261202.GeneralQuadRawJoint63
import Mathlib.Tactic

/-!
# Local sample germs of the signed `(6,3)` joint-jet core

The checked signed compressor has two strict sample-routing modes.  This file
extracts their local, rather than merely pointwise, consequences.  In either
mode the correction head vanishes on a neighborhood and the compressed first
pair is one coordinate.  The outer readout is therefore a maximizing-coordinate
germ whenever that coordinate strictly beats the second pair, or whenever the
second pair has a unique strict winner.

This is an API for downstream finite-sample consumers.  It does not assert
that the raw construction is differentiable at every possible MAX4 tie.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

def RawJointLeftStrictAt
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) : Prop :=
  rawJointA1 L M C w b x < -1 ∧
    1 < rawJointA2 L M C w b x ∧
    rawJointA3 L M C w b z g x < -1 ∧
    1 < rawJointA4 L M C w b z g x

def RawJointRightStrictAt
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) : Prop :=
  1 < rawJointA1 L M C w b x ∧
    rawJointA2 L M C w b x < -1 ∧
    1 < rawJointA3 L M C w b z g x ∧
    rawJointA4 L M C w b z g x < -1

theorem continuous_rawJointAffine (z g : Point 4) :
    Continuous (rawJointAffine z g) := by
  unfold rawJointAffine prescribedJet
  exact continuous_const.add
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem continuous_signedPairProbe (C : ℝ) (w : Point 4) (b : ℝ) :
    Continuous (signedPairProbe C w b) := by
  exact
    (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_jetProbe w b)

theorem continuous_rawJointA1
    (L M C : ℝ) (w : Point 4) (b : ℝ) :
    Continuous (rawJointA1 L M C w b) := by
  unfold rawJointA1
  exact (((continuous_apply 1).sub continuous_const).div_const 2).add
    (continuous_const.mul (continuous_signedPairProbe C w b))

theorem continuous_rawJointA2
    (L M C : ℝ) (w : Point 4) (b : ℝ) :
    Continuous (rawJointA2 L M C w b) := by
  unfold rawJointA2
  exact (((continuous_apply 1).sub continuous_const).div_const 2).sub
    (continuous_const.mul (continuous_signedPairProbe C w b))

theorem continuous_rawJointA3
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) :
    Continuous (rawJointA3 L M C w b z g) := by
  unfold rawJointA3
  exact ((((continuous_apply 1).sub continuous_const).div_const 2).add
    (continuous_const.mul (continuous_signedPairProbe C w b))).add
      (continuous_rawJointAffine z g)

theorem continuous_rawJointA4
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) :
    Continuous (rawJointA4 L M C w b z g) := by
  unfold rawJointA4
  exact (((((continuous_apply 1).sub continuous_const).div_const 2).sub
    (continuous_const.mul (continuous_signedPairProbe C w b))).add
      ((continuous_apply 0).sub (continuous_apply 1))).sub
        (continuous_rawJointAffine z g)

theorem continuous_rawJointPairB (L : ℝ) :
    Continuous (rawJointPairB L) := by
  unfold rawJointPairB
  exact
    (continuous_relu.comp ((continuous_apply 2).sub (continuous_apply 3))).add
      (continuous_relu.comp ((continuous_apply 3).sub continuous_const))

theorem rawJointLeftStrictAt_eventually
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : RawJointLeftStrictAt L M C w b z g x) :
    ∀ᶠ y in nhds x, RawJointLeftStrictAt L M C w b z g y := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have he1 : ∀ᶠ y in nhds x, rawJointA1 L M C w b y < -1 :=
    (continuous_rawJointA1 L M C w b).continuousAt.eventually_lt
      continuousAt_const h1
  have he2 : ∀ᶠ y in nhds x, 1 < rawJointA2 L M C w b y :=
    continuousAt_const.eventually_lt
      (continuous_rawJointA2 L M C w b).continuousAt h2
  have he3 : ∀ᶠ y in nhds x, rawJointA3 L M C w b z g y < -1 :=
    (continuous_rawJointA3 L M C w b z g).continuousAt.eventually_lt
      continuousAt_const h3
  have he4 : ∀ᶠ y in nhds x, 1 < rawJointA4 L M C w b z g y :=
    continuousAt_const.eventually_lt
      (continuous_rawJointA4 L M C w b z g).continuousAt h4
  filter_upwards [he1, he2, he3, he4] with y hy1 hy2 hy3 hy4
  exact ⟨hy1, hy2, hy3, hy4⟩

theorem rawJointRightStrictAt_eventually
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : RawJointRightStrictAt L M C w b z g x) :
    ∀ᶠ y in nhds x, RawJointRightStrictAt L M C w b z g y := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have he1 : ∀ᶠ y in nhds x, 1 < rawJointA1 L M C w b y :=
    continuousAt_const.eventually_lt
      (continuous_rawJointA1 L M C w b).continuousAt h1
  have he2 : ∀ᶠ y in nhds x, rawJointA2 L M C w b y < -1 :=
    (continuous_rawJointA2 L M C w b).continuousAt.eventually_lt
      continuousAt_const h2
  have he3 : ∀ᶠ y in nhds x, 1 < rawJointA3 L M C w b z g y :=
    continuousAt_const.eventually_lt
      (continuous_rawJointA3 L M C w b z g).continuousAt h3
  have he4 : ∀ᶠ y in nhds x, rawJointA4 L M C w b z g y < -1 :=
    (continuous_rawJointA4 L M C w b z g).continuousAt.eventually_lt
      continuousAt_const h4
  filter_upwards [he1, he2, he3, he4] with y hy1 hy2 hy3 hy4
  exact ⟨hy1, hy2, hy3, hy4⟩

/-- In the negative-probe routing mode, the compressed pair is locally the
second coordinate and the localized output correction is locally zero. -/
theorem rawJoint_leftStrict_eventually_pairA_and_correction_zero
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : RawJointLeftStrictAt L M C w b z g x) :
    rawJointPairA L M C w b z g =ᶠ[nhds x] (fun y => y 1 - L) ∧
      (fun y => relu (1 - rawJointGate L M C w b z g y)) =ᶠ[nhds x]
        (fun _ => 0) := by
  have he := rawJointLeftStrictAt_eventually h
  constructor
  · filter_upwards [he] with y hy
    exact rawJointPairA_of_probe_neg
      (by linarith [hy.1]) (by linarith [hy.2.1])
      (by linarith [hy.2.2.1]) (by linarith [hy.2.2.2])
  · filter_upwards [he] with y hy
    rw [relu_of_nonpos]
    have hgate := one_le_rawJointGate_of_A1_le_neg_one (z := z) (g := g)
      (show rawJointA1 L M C w b y ≤ -1 by linarith [hy.1])
    linarith

/-- In the positive-probe routing mode, the compressed pair is locally the
first coordinate and the localized output correction is locally zero. -/
theorem rawJoint_rightStrict_eventually_pairA_and_correction_zero
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : RawJointRightStrictAt L M C w b z g x) :
    rawJointPairA L M C w b z g =ᶠ[nhds x] (fun y => y 0 - L) ∧
      (fun y => relu (1 - rawJointGate L M C w b z g y)) =ᶠ[nhds x]
        (fun _ => 0) := by
  have he := rawJointRightStrictAt_eventually h
  constructor
  · filter_upwards [he] with y hy
    exact rawJointPairA_of_probe_pos
      (by linarith [hy.1]) (by linarith [hy.2.1])
      (by linarith [hy.2.2.1]) (by linarith [hy.2.2.2])
  · filter_upwards [he] with y hy
    rw [relu_of_nonpos]
    have hgate := one_le_rawJointGate_of_A4_le_neg_one
      (show rawJointA4 L M C w b z g y ≤ -1 by linarith [hy.2.2.2])
    linarith

/-- If a routed first-pair coordinate strictly beats both coordinates of the
second pair, the full physical network has that coordinate germ. -/
theorem rawJoint63Net_eventually_eq_firstPairCoordinate
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (j : Fin 4)
    (hP : rawJointPairA L M C w b z g =ᶠ[nhds x] (fun y => y j - L))
    (hH : (fun y => relu (1 - rawJointGate L M C w b z g y))
      =ᶠ[nhds x] (fun _ => 0))
    (hj2 : x 2 < x j) (hj3 : x 3 < x j) (hL3 : L < x 3) :
    (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds x] (fun y => y j) := by
  have hBx : rawJointPairB L x < x j - L := by
    rw [rawJointPairB_eq_max_sub hL3.le]
    exact sub_lt_sub_right (max_lt hj2 hj3) L
  have houter : ∀ᶠ y in nhds x,
      rawJointPairB L y < y j - L :=
    (continuous_rawJointPairB L).continuousAt.eventually_lt
      ((continuous_apply j).sub continuous_const).continuousAt hBx
  filter_upwards [hP, hH, houter] with y hyP hyH hyOuter
  rw [rawJoint63Net_eval, hyP, hyH, mul_zero, add_zero,
    relu_of_nonneg (rawJointPairB_nonneg L y),
    relu_of_nonneg (by linarith : 0 ≤ y j - L - rawJointPairB L y)]
  ring

/-- If coordinate two strictly beats the routed first-pair coordinate and
coordinate three, the full network has coordinate-two germ. -/
theorem rawJoint63Net_eventually_eq_coordinateTwo
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (j : Fin 4)
    (hP : rawJointPairA L M C w b z g =ᶠ[nhds x] (fun y => y j - L))
    (hH : (fun y => relu (1 - rawJointGate L M C w b z g y))
      =ᶠ[nhds x] (fun _ => 0))
    (hj : x j < x 2) (h23 : x 3 < x 2) (hL3 : L < x 3) :
    (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds x] (fun y => y 2) := by
  have he23 : ∀ᶠ y in nhds x, y 3 < y 2 :=
    (continuous_apply 3).continuousAt.eventually_lt
      (continuous_apply 2).continuousAt h23
  have heL3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt hL3
  have hej : ∀ᶠ y in nhds x, y j < y 2 :=
    (continuous_apply j).continuousAt.eventually_lt
      (continuous_apply 2).continuousAt hj
  filter_upwards [hP, hH, he23, heL3, hej] with y hyP hyH hy23 hyL3 hyj
  have hB : rawJointPairB L y = y 2 - L := by
    rw [rawJointPairB, relu_of_nonneg (by linarith : 0 ≤ y 2 - y 3),
      relu_of_nonneg (by linarith : 0 ≤ y 3 - L)]
    ring
  rw [rawJoint63Net_eval, hyP, hyH, hB, mul_zero, add_zero,
    relu_of_nonneg (by linarith : 0 ≤ y 2 - L),
    relu_of_nonpos (by linarith : y j - L - (y 2 - L) ≤ 0)]
  ring

/-- If coordinate three strictly beats the routed first-pair coordinate and
coordinate two, the full network has coordinate-three germ. -/
theorem rawJoint63Net_eventually_eq_coordinateThree
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (j : Fin 4)
    (hP : rawJointPairA L M C w b z g =ᶠ[nhds x] (fun y => y j - L))
    (hH : (fun y => relu (1 - rawJointGate L M C w b z g y))
      =ᶠ[nhds x] (fun _ => 0))
    (hj : x j < x 3) (h32 : x 2 < x 3) (hL3 : L < x 3) :
    (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds x] (fun y => y 3) := by
  have he32 : ∀ᶠ y in nhds x, y 2 < y 3 :=
    (continuous_apply 2).continuousAt.eventually_lt
      (continuous_apply 3).continuousAt h32
  have heL3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt hL3
  have hej : ∀ᶠ y in nhds x, y j < y 3 :=
    (continuous_apply j).continuousAt.eventually_lt
      (continuous_apply 3).continuousAt hj
  filter_upwards [hP, hH, he32, heL3, hej] with y hyP hyH hy32 hyL3 hyj
  have hB : rawJointPairB L y = y 3 - L := by
    rw [rawJointPairB, relu_of_nonpos (by linarith : y 2 - y 3 ≤ 0),
      relu_of_nonneg (by linarith : 0 ≤ y 3 - L)]
    ring
  rw [rawJoint63Net_eval, hyP, hyH, hB, mul_zero, add_zero,
    relu_of_nonneg (by linarith : 0 ≤ y 3 - L),
    relu_of_nonpos (by linarith : y j - L - (y 3 - L) ≤ 0)]
  ring

#check @rawJoint_leftStrict_eventually_pairA_and_correction_zero
#check @rawJoint_rightStrict_eventually_pairA_and_correction_zero
#check @rawJoint63Net_eventually_eq_firstPairCoordinate
#check @rawJoint63Net_eventually_eq_coordinateTwo
#check @rawJoint63Net_eventually_eq_coordinateThree

#print axioms rawJoint_leftStrict_eventually_pairA_and_correction_zero
#print axioms rawJoint_rightStrict_eventually_pairA_and_correction_zero
#print axioms rawJoint63Net_eventually_eq_firstPairCoordinate
#print axioms rawJoint63Net_eventually_eq_coordinateTwo
#print axioms rawJoint63Net_eventually_eq_coordinateThree

end MaxCaterpillar.FiniteSampleFiber
