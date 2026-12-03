import research.finite_sample_fibers_20261202.GeneralQuadRawJointProbe
import research.finite_sample_fibers_20261202.GeneralQuadTieSmoothSelected
import Mathlib.Tactic

/-!
# Arbitrary off-sample value and gradient at exact widths `(6,3)`

**Status:** Proved in Lean and checked by dependency-aware replay on an
authorized VCA-CPU compute node.

The first four first-hidden-layer features form a signed raw compressor for
the first coordinate pair.  A query-centered signed probe sends every sample
into one of two exact MAX modes, while all four raw affine forms are positive
near the query.  The remaining two first-hidden-layer features represent the
second coordinate pair.

The third second-hidden-layer neuron is the localized gate
`relu (1 - (f₁ + f₄))`.  It vanishes on the sample and is identically one
near the query.  This gives arbitrary output and arbitrary gradient without
increasing the minimal `(6,3)` architecture.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def rawJointCorrectionSlope (g : Point 4) : Point 4 :=
  ![g 0, g 1 - 1, g 2, g 3]

@[simp] theorem rawJointCorrectionSlope_zero (g : Point 4) :
    rawJointCorrectionSlope g 0 = g 0 := rfl

@[simp] theorem rawJointCorrectionSlope_one (g : Point 4) :
    rawJointCorrectionSlope g 1 = g 1 - 1 := rfl

@[simp] theorem rawJointCorrectionSlope_two (g : Point 4) :
    rawJointCorrectionSlope g 2 = g 2 := rfl

@[simp] theorem rawJointCorrectionSlope_three (g : Point 4) :
    rawJointCorrectionSlope g 3 = g 3 := rfl

def rawJointAffine (z g : Point 4) (x : Point 4) : ℝ :=
  prescribedJet z (rawJointCorrectionSlope g) 1 x

def rawJointA1 (L M C : ℝ) (w : Point 4) (b : ℝ)
    (x : Point 4) : ℝ :=
  (x 1 - L) / 2 + M * signedPairProbe C w b x

def rawJointA2 (L M C : ℝ) (w : Point 4) (b : ℝ)
    (x : Point 4) : ℝ :=
  (x 1 - L) / 2 - M * signedPairProbe C w b x

def rawJointA3 (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  (x 1 - L) / 2 + M * signedPairProbe C w b x + rawJointAffine z g x

def rawJointA4 (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  (x 1 - L) / 2 - M * signedPairProbe C w b x +
    (x 0 - x 1) - rawJointAffine z g x

def rawJointPairA (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  -relu (-rawJointA1 L M C w b x) + relu (rawJointA2 L M C w b x) +
    relu (rawJointA3 L M C w b z g x) -
      relu (-rawJointA4 L M C w b z g x)

def rawJointGate (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  relu (-rawJointA1 L M C w b x) +
    relu (-rawJointA4 L M C w b z g x)

def rawJointPairB (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 2 - x 3) + relu (x 3 - L)

theorem rawJointPairA_of_probe_neg
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (ha1 : rawJointA1 L M C w b x ≤ 0)
    (ha2 : 0 ≤ rawJointA2 L M C w b x)
    (ha3 : rawJointA3 L M C w b z g x ≤ 0)
    (ha4 : 0 ≤ rawJointA4 L M C w b z g x) :
    rawJointPairA L M C w b z g x = x 1 - L := by
  rw [rawJointPairA, relu_of_nonneg (neg_nonneg.mpr ha1),
    relu_of_nonneg ha2, relu_of_nonpos ha3,
    relu_of_nonpos (neg_nonpos.mpr ha4)]
  rw [rawJointA1, rawJointA2]
  ring

theorem rawJointPairA_of_probe_pos
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (ha1 : 0 ≤ rawJointA1 L M C w b x)
    (ha2 : rawJointA2 L M C w b x ≤ 0)
    (ha3 : 0 ≤ rawJointA3 L M C w b z g x)
    (ha4 : rawJointA4 L M C w b z g x ≤ 0) :
    rawJointPairA L M C w b z g x = x 0 - L := by
  rw [rawJointPairA, relu_of_nonpos (neg_nonpos.mpr ha1),
    relu_of_nonpos ha2, relu_of_nonneg ha3,
    relu_of_nonneg (neg_nonneg.mpr ha4)]
  rw [rawJointA3, rawJointA4]
  ring

theorem rawJointPairA_of_central
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (ha1 : 0 ≤ rawJointA1 L M C w b x)
    (ha2 : 0 ≤ rawJointA2 L M C w b x)
    (ha3 : 0 ≤ rawJointA3 L M C w b z g x)
    (ha4 : 0 ≤ rawJointA4 L M C w b z g x) :
    rawJointPairA L M C w b z g x =
      x 1 - L + rawJointAffine z g x := by
  rw [rawJointPairA, relu_of_nonpos (neg_nonpos.mpr ha1),
    relu_of_nonneg ha2, relu_of_nonneg ha3,
    relu_of_nonpos (neg_nonpos.mpr ha4)]
  rw [rawJointA2, rawJointA3]
  ring

theorem rawJointGate_eq_zero_of_central
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (ha1 : 0 ≤ rawJointA1 L M C w b x)
    (ha4 : 0 ≤ rawJointA4 L M C w b z g x) :
    rawJointGate L M C w b z g x = 0 := by
  rw [rawJointGate, relu_of_nonpos (neg_nonpos.mpr ha1),
    relu_of_nonpos (neg_nonpos.mpr ha4)]
  ring

theorem one_le_rawJointGate_of_A1_le_neg_one
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : rawJointA1 L M C w b x ≤ -1) :
    1 ≤ rawJointGate L M C w b z g x := by
  rw [rawJointGate, relu_of_nonneg (by linarith : 0 ≤ -rawJointA1 L M C w b x)]
  linarith [relu_nonneg (-rawJointA4 L M C w b z g x)]

theorem one_le_rawJointGate_of_A4_le_neg_one
    {L M C : ℝ} {w : Point 4} {b : ℝ} {z g x : Point 4}
    (h : rawJointA4 L M C w b z g x ≤ -1) :
    1 ≤ rawJointGate L M C w b z g x := by
  rw [rawJointGate, relu_of_nonneg (by linarith : 0 ≤ -rawJointA4 L M C w b z g x)]
  linarith [relu_nonneg (-rawJointA1 L M C w b x)]

private def rawJointHBias (z g : Point 4) : ℝ :=
  1 - ∑ i, rawJointCorrectionSlope g i * z i

/-- The physical network.  The first four preactivations are respectively
`-a₁,a₂,a₃,-a₄`; the last two are the ordinary second-pair
features. -/
def rawJoint63Net
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ) :
    Network 4 6 3 where
  W₁ := ![
    ![-M * (C + w 0),
      -(1 / 2 + M * (-C + w 1)), -M * w 2, -M * w 3],
    ![-M * (C + w 0),
      1 / 2 - M * (-C + w 1), -M * w 2, -M * w 3],
    ![M * (C + w 0) + rawJointCorrectionSlope g 0,
      1 / 2 + M * (-C + w 1) + rawJointCorrectionSlope g 1,
      M * w 2 + rawJointCorrectionSlope g 2,
      M * w 3 + rawJointCorrectionSlope g 3],
    ![M * (C + w 0) - 1 + rawJointCorrectionSlope g 0,
      -(1 / 2 - M * (-C + w 1) - 1 - rawJointCorrectionSlope g 1),
      M * w 2 + rawJointCorrectionSlope g 2,
      M * w 3 + rawJointCorrectionSlope g 3],
    ![0, 0, 1, -1], ![0, 0, 0, 1]]
  b₁ := ![
    L / 2 - M * b,
    -L / 2 - M * b,
    -L / 2 + M * b + rawJointHBias z g,
    L / 2 + M * b + rawJointHBias z g,
    0, -L]
  W₂ := ![
    ![-1, 1, 1, -1, -1, -1],
    ![0, 0, 0, 0, 1, 1],
    ![-1, 0, 0, -1, 0, 0]]
  b₂ := ![0, 0, 1]
  w₃ := ![1, 1, o - z 0 - 1]
  b₃ := L

theorem rawJoint63Net_eval
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) :
    (rawJoint63Net L M C w b z g o).eval x =
      relu (rawJointPairA L M C w b z g x - rawJointPairB L x) +
      relu (rawJointPairB L x) +
      (o - z 0 - 1) * relu (1 - rawJointGate L M C w b z g x) + L := by
  simp only [Network.eval, rawJoint63Net, rawJointPairA, rawJointPairB,
    rawJointGate, rawJointA1, rawJointA2, rawJointA3, rawJointA4,
    signedPairProbe, pairGap01, jetProbe, rawJointAffine, prescribedJet,
    rawJointHBias,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [rawJointCorrectionSlope_zero, rawJointCorrectionSlope_one,
    rawJointCorrectionSlope_two, rawJointCorrectionSlope_three]
  ring_nf

theorem rawJointPairB_eq_max_sub
    {L : ℝ} {x : Point 4} (hL : L ≤ x 3) :
    rawJointPairB L x = max (x 2) (x 3) - L := by
  rw [rawJointPairB, relu_of_nonneg (sub_nonneg.mpr hL)]
  have h := relu_sub_add (x 3) (x 2)
  rw [max_comm] at h
  linarith

theorem rawJointPairB_nonneg (L : ℝ) (x : Point 4) :
    0 ≤ rawJointPairB L x := by
  exact add_nonneg (relu_nonneg _) (relu_nonneg _)

theorem carrier_add_rawJointAffine_eq_prescribedJet
    (L : ℝ) (z g : Point 4) (o : ℝ) (hz01 : z 0 = z 1) :
    (fun x => x 1 - L + rawJointAffine z g x + (o - z 0 - 1) + L) =
      prescribedJet z g o := by
  funext x
  simp only [rawJointAffine, prescribedJet,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [rawJointCorrectionSlope_zero, rawJointCorrectionSlope_one,
    rawJointCorrectionSlope_two, rawJointCorrectionSlope_three]
  rw [hz01]
  ring

/-- In the central activation cell the physical network has the requested
affine germ.  The first coordinate pair need only be tied and maximizing;
the other two coordinates may be lower. -/
theorem rawJoint63Net_eventually_eq_prescribedJet
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (hprobe : signedPairProbe C w b z = 0)
    (hz01 : z 0 = z 1) (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0)
    (hT : 2 < z 1 - L) (hL3 : L < z 3) :
    (rawJoint63Net L M C w b z g o).eval =ᶠ[nhds z]
      prescribedJet z g o := by
  have hAff : rawJointAffine z g z = 1 := by
    exact prescribedJet_self z (rawJointCorrectionSlope g) 1
  have ha1z : 0 < rawJointA1 L M C w b z := by
    rw [rawJointA1, hprobe, mul_zero, add_zero]
    linarith
  have ha2z : 0 < rawJointA2 L M C w b z := by
    rw [rawJointA2, hprobe, mul_zero, sub_zero]
    linarith
  have ha3z : 0 < rawJointA3 L M C w b z g z := by
    rw [rawJointA3, hprobe, mul_zero, add_zero, hAff]
    linarith
  have ha4z : 0 < rawJointA4 L M C w b z g z := by
    rw [rawJointA4, hprobe, mul_zero, sub_zero, hz01, sub_self, hAff]
    linarith
  have hqcont : Continuous (signedPairProbe C w b) := by
    exact (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_jetProbe w b)
  have hTcont : Continuous (fun x : Point 4 => (x 1 - L) / 2) := by
    exact ((continuous_apply 1).sub continuous_const).div_const 2
  have hAffcont : Continuous (rawJointAffine z g) := by
    unfold rawJointAffine prescribedJet
    exact continuous_const.add
      (continuous_finset_sum _ fun i _ =>
        continuous_const.mul ((continuous_apply i).sub continuous_const))
  have hc1 : Continuous (rawJointA1 L M C w b) := by
    exact hTcont.add (continuous_const.mul hqcont)
  have hc2 : Continuous (rawJointA2 L M C w b) := by
    exact hTcont.sub (continuous_const.mul hqcont)
  have hc3 : Continuous (rawJointA3 L M C w b z g) := by
    exact (hTcont.add (continuous_const.mul hqcont)).add hAffcont
  have hc4 : Continuous (rawJointA4 L M C w b z g) := by
    exact ((hTcont.sub (continuous_const.mul hqcont)).add
      ((continuous_apply 0).sub (continuous_apply 1))).sub hAffcont
  have he1 : ∀ᶠ x in nhds z, 0 < rawJointA1 L M C w b x :=
    continuousAt_const.eventually_lt hc1.continuousAt ha1z
  have he2 : ∀ᶠ x in nhds z, 0 < rawJointA2 L M C w b x :=
    continuousAt_const.eventually_lt hc2.continuousAt ha2z
  have he3 : ∀ᶠ x in nhds z, 0 < rawJointA3 L M C w b z g x :=
    continuousAt_const.eventually_lt hc3.continuousAt ha3z
  have he4 : ∀ᶠ x in nhds z, 0 < rawJointA4 L M C w b z g x :=
    continuousAt_const.eventually_lt hc4.continuousAt ha4z
  have hBz : rawJointPairB L z = max (z 2) (z 3) - L :=
    rawJointPairB_eq_max_sub hL3.le
  have hPz : rawJointPairA L M C w b z g z = z 1 - L + 1 := by
    rw [rawJointPairA_of_central ha1z.le ha2z.le ha3z.le ha4z.le, hAff]
  have hDz : 0 < rawJointPairA L M C w b z g z - rawJointPairB L z := by
    rw [hPz, hBz, ← hz01]
    have hm : max (z 2) (z 3) ≤ z 0 := max_le hz2 hz3
    linarith
  have hcD : Continuous (fun x =>
      rawJointPairA L M C w b z g x - rawJointPairB L x) := by
    have hPA : Continuous (rawJointPairA L M C w b z g) := by
      unfold rawJointPairA
      exact (((continuous_relu.comp hc1.neg).neg.add
        (continuous_relu.comp hc2)).add
        (continuous_relu.comp hc3)).sub
        (continuous_relu.comp hc4.neg)
    have hPB : Continuous (rawJointPairB L) := by
      unfold rawJointPairB
      exact (continuous_relu.comp ((continuous_apply 2).sub
        (continuous_apply 3))).add
        (continuous_relu.comp ((continuous_apply 3).sub continuous_const))
    exact hPA.sub hPB
  have heD : ∀ᶠ x in nhds z,
      0 < rawJointPairA L M C w b z g x - rawJointPairB L x :=
    continuousAt_const.eventually_lt hcD.continuousAt hDz
  filter_upwards [he1, he2, he3, he4, heD] with x hx1 hx2 hx3 hx4 hxD
  rw [rawJoint63Net_eval, relu_of_nonneg hxD.le,
    relu_of_nonneg (rawJointPairB_nonneg L x),
    rawJointPairA_of_central hx1.le hx2.le hx3.le hx4.le,
    rawJointGate_eq_zero_of_central hx1.le hx4.le, sub_zero,
    relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have hEq := congrFun (carrier_add_rawJointAffine_eq_prescribedJet
    L z g o hz01) x
  linarith

/-- **Full joint off-sample theorem at the minimal architecture.**  If the
query has a tied maximizing pair, then every finite MAX4 sample can be fitted
while prescribing both an arbitrary query value and an arbitrary query
gradient. -/
theorem exists_same63_pairMax_joint_value_gradient
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 3
  have hLS : ∀ x ∈ S, L ≤ x 3 := by
    intro x hx
    have h := (hL₀ x (Finset.mem_insert_of_mem hx)).2
    dsimp only [L]
    linarith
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
  have hroute : ∀ x ∈ S,
      rawJointPairA L M C w b z g x = max (x 0) (x 1) - L ∧
      1 ≤ rawJointGate L M C w b z g x := by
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
    have habs1 : 0 ≤ |(x 1 - L) / 2| := abs_nonneg _
    have habs3 : 0 ≤ |(x 1 - L) / 2 + rawJointAffine z g x| := abs_nonneg _
    have habs4 : 0 ≤ |(x 1 - L) / 2 +
        (x 0 - x 1) - rawJointAffine z g x| := abs_nonneg _
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hbig' := hbig
      rw [abs_of_neg hqneg] at hbig'
      have ha1 : rawJointA1 L M C w b x ≤ -1 := by
        rw [rawJointA1]
        change (x 1 - L) / 2 + M * q x ≤ -1
        linarith [le_abs_self ((x 1 - L) / 2)]
      have ha2 : 0 ≤ rawJointA2 L M C w b x := by
        rw [rawJointA2]
        change 0 ≤ (x 1 - L) / 2 - M * q x
        linarith [neg_le_abs_self ((x 1 - L) / 2)]
      have ha3 : rawJointA3 L M C w b z g x ≤ 0 := by
        rw [rawJointA3]
        change (x 1 - L) / 2 + M * q x + rawJointAffine z g x ≤ 0
        linarith [le_abs_self ((x 1 - L) / 2 + rawJointAffine z g x)]
      have ha4 : 0 ≤ rawJointA4 L M C w b z g x := by
        rw [rawJointA4]
        change 0 ≤ (x 1 - L) / 2 - M * q x +
          (x 0 - x 1) - rawJointAffine z g x
        linarith [neg_le_abs_self ((x 1 - L) / 2 +
          (x 0 - x 1) - rawJointAffine z g x)]
      have hdle : x 0 ≤ x 1 := by
        by_contra hnot
        have hdpos : 0 < pairGap01 x := by
          rw [pairGap01]
          linarith
        have := (hprobeS x hx).2.1 hdpos
        dsimp only [q] at hqneg
        linarith
      refine ⟨?_, one_le_rawJointGate_of_A1_le_neg_one ha1⟩
      rw [rawJointPairA_of_probe_neg (ha1.trans (by norm_num)) ha2 ha3 ha4,
        max_eq_right hdle]
    · have hbig' := hbig
      rw [abs_of_pos hqpos] at hbig'
      have ha1 : 0 ≤ rawJointA1 L M C w b x := by
        rw [rawJointA1]
        change 0 ≤ (x 1 - L) / 2 + M * q x
        linarith [neg_le_abs_self ((x 1 - L) / 2)]
      have ha2 : rawJointA2 L M C w b x ≤ 0 := by
        rw [rawJointA2]
        change (x 1 - L) / 2 - M * q x ≤ 0
        linarith [le_abs_self ((x 1 - L) / 2)]
      have ha3 : 0 ≤ rawJointA3 L M C w b z g x := by
        rw [rawJointA3]
        change 0 ≤ (x 1 - L) / 2 + M * q x + rawJointAffine z g x
        linarith [neg_le_abs_self ((x 1 - L) / 2 + rawJointAffine z g x)]
      have ha4 : rawJointA4 L M C w b z g x ≤ -1 := by
        rw [rawJointA4]
        change (x 1 - L) / 2 - M * q x +
          (x 0 - x 1) - rawJointAffine z g x ≤ -1
        linarith [le_abs_self ((x 1 - L) / 2 +
          (x 0 - x 1) - rawJointAffine z g x)]
      have hdle : x 1 ≤ x 0 := by
        by_contra hnot
        have hdneg : pairGap01 x < 0 := by
          rw [pairGap01]
          linarith
        have := (hprobeS x hx).2.2 hdneg
        dsimp only [q] at hqpos
        linarith
      refine ⟨?_, one_le_rawJointGate_of_A4_le_neg_one ha4⟩
      rw [rawJointPairA_of_probe_pos ha1 ha2 ha3 (ha4.trans (by norm_num)),
        max_eq_left hdle]
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    change (rawJoint63Net L M C w b z g o).eval x = Maximum 4 x
    have hA := (hroute x hx).1
    have hG := (hroute x hx).2
    have hB := rawJointPairB_eq_max_sub (hLS x hx)
    have hBn : 0 ≤ rawJointPairB L x := rawJointPairB_nonneg L x
    rw [rawJoint63Net_eval, relu_of_nonneg hBn, hA, hB,
      relu_of_nonpos (by linarith : 1 - rawJointGate L M C w b z g x ≤ 0),
      mul_zero, add_zero, Maximum_four]
    have h := relu_sub_add
      (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
    rw [max_sub_sub_right] at h
    rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at h
    linarith
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    exact rawJoint63Net_eventually_eq_prescribedJet
      L M C w b z g o hprobeZ hz01 hz2 hz3 hT hL3
  have hvalue : net.eval z = o := by
    rw [hlocal.self_of_nhds, prescribedJet_self]
  refine ⟨net, hfit, hvalue, ?_⟩
  exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @exists_same63_pairMax_joint_value_gradient
#print axioms exists_same63_pairMax_joint_value_gradient

/-!
The final existence theorem is proved after choosing the probe and the two
finite domination scales.  It is intentionally kept in this file so its
paper-facing quantifiers remain visible.
-/

end MaxCaterpillar.FiniteSampleFiber
