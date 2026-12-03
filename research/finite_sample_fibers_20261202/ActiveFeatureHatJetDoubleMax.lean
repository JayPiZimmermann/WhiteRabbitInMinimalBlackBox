import research.finite_sample_fibers_20261202.ActiveAffineHatJet
import Mathlib.Tactic

/-! # Same-`(6,3)` active feature hats for a double maximum -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def maxPairA (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 0 - x 1) + relu (x 1 - L)

def maxPairB (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 2 - x 3) + relu (x 3 - L)

def coreFeatureCorrection (L : ℝ) (k : Fin 4 → ℝ) (kb : ℝ)
    (x : Point 4) : ℝ :=
  k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
    k 2 * relu (x 2 - x 3) + k 3 * relu (x 3 - L) + kb

def activeFeatureHat (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb : ℝ)
    (x : Point 4) : ℝ :=
  relu (3 + coreFeatureCorrection L k kb x -
    relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
    relu (1 - M * jetProbe w b x + affineCorrection a ab x))

noncomputable def activeFeatureHat63Net
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], fun i => M * w i + a i, fun i => -M * w i + a i]
  b₁ := ![0, -L, 0, -L, 1 + M * b + ab, 1 - M * b + ab]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![k 0, k 1, k 2, k 3, -1, -1]]
  b₂ := ![0, 0, 3 + kb]
  w₃ := ![1, 1, c]
  b₃ := L

theorem activeFeatureHat63Net_eval
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) (x : Point 4) :
    (activeFeatureHat63Net L w b M a ab k kb c).eval x =
      (lowerThresholdMax63 L).eval x +
        c * activeFeatureHat L w b M a ab k kb x := by
  have hplus :
      (M * w 0 + a 0) * x 0 + ((M * w 1 + a 1) * x 1 +
        ((M * w 2 + a 2) * x 2 + (M * w 3 + a 3) * x 3)) +
          (1 + M * b + ab) =
        1 + M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hminus :
      (-M * w 0 + a 0) * x 0 + ((-M * w 1 + a 1) * x 1 +
        ((-M * w 2 + a 2) * x 2 + (-M * w 3 + a 3) * x 3)) +
          (1 - M * b + ab) =
        1 - M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, activeFeatureHat63Net, lowerThresholdMax63,
    activeFeatureHat, coreFeatureCorrection, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

theorem activeFeatureHat_eq_zero_of_large
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) (x : Point 4)
    (hM : 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| ≤ M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeFeatureHat L w b M a ab k kb x = 0 := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x),
      abs_nonneg (coreFeatureCorrection L k kb x)]
  rcases le_total 0 (jetProbe w b x) with ht | ht
  · have ht1 : 1 ≤ jetProbe w b x := by simpa [abs_of_nonneg ht] using hsep
    have hmul := mul_le_mul_of_nonneg_left ht1 hM0
    have hraw : 3 + coreFeatureCorrection L k kb x ≤
        1 + M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x),
        le_abs_self (coreFeatureCorrection L k kb x)]
    have hrelu : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    have hother := relu_nonneg
      (1 - M * jetProbe w b x + affineCorrection a ab x)
    rw [activeFeatureHat, relu_of_nonpos]
    linarith
  · have ht1 : 1 ≤ -jetProbe w b x := by simpa [abs_of_nonpos ht] using hsep
    have hmul := mul_le_mul_of_nonneg_left ht1 hM0
    have hraw : 3 + coreFeatureCorrection L k kb x ≤
        1 - M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x),
        le_abs_self (coreFeatureCorrection L k kb x)]
    have hrelu : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    have hother := relu_nonneg
      (1 + M * jetProbe w b x + affineCorrection a ab x)
    rw [activeFeatureHat, relu_of_nonpos]
    linarith

theorem activeFeatureHat_eventually_eq
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) (z : Point 4)
    (hprobe : jetProbe w b z = 0) (ha : affineCorrection a ab z = 0)
    (hk : coreFeatureCorrection L k kb z = 0) :
    activeFeatureHat L w b M a ab k kb =ᶠ[nhds z]
      fun x => 1 + coreFeatureCorrection L k kb x -
        2 * affineCorrection a ab x := by
  have hac : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  have hkc : Continuous (coreFeatureCorrection L k kb) := by
    exact (((continuous_const.mul (continuous_relu.comp
      ((continuous_apply 0).sub (continuous_apply 1)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 1).sub continuous_const)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 2).sub (continuous_apply 3))))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 3).sub continuous_const))) |>.add continuous_const
  have hp : ∀ᶠ x in nhds z,
      0 < 1 + M * jetProbe w b x + affineCorrection a ab x := by
    have hc : Continuous (fun x : Point 4 =>
        1 + M * jetProbe w b x + affineCorrection a ab x) :=
      (continuous_const.add (continuous_const.mul (continuous_jetProbe w b))).add hac
    exact continuousAt_const.eventually_lt hc.continuousAt (by rw [hprobe, ha]; norm_num)
  have hm : ∀ᶠ x in nhds z,
      0 < 1 - M * jetProbe w b x + affineCorrection a ab x := by
    have hc : Continuous (fun x : Point 4 =>
        1 - M * jetProbe w b x + affineCorrection a ab x) :=
      (continuous_const.sub (continuous_const.mul (continuous_jetProbe w b))).add hac
    exact continuousAt_const.eventually_lt hc.continuousAt (by rw [hprobe, ha]; norm_num)
  have ho : ∀ᶠ x in nhds z,
      0 < 1 + coreFeatureCorrection L k kb x - 2 * affineCorrection a ab x := by
    have hc : Continuous (fun x : Point 4 =>
        1 + coreFeatureCorrection L k kb x - 2 * affineCorrection a ab x) := by
      exact (continuous_const.add hkc).sub (continuous_const.mul hac)
    exact continuousAt_const.eventually_lt hc.continuousAt (by rw [hk, ha]; norm_num)
  filter_upwards [hp, hm, ho] with x hpx hmx hox
  rw [activeFeatureHat, relu_of_nonneg hpx.le, relu_of_nonneg hmx.le,
    relu_of_nonneg]
  · ring
  · linarith

theorem eventually_lowerThresholdMax63_eq_pairA
    (L : ℝ) (z : Point 4) (h01 : z 0 = z 1)
    (h20 : z 2 < z 0) (h30 : z 3 < z 0)
    (h1L : L < z 1) (h3L : L < z 3) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds z] fun x => maxPairA L x + L := by
  have hAz : maxPairA L z = z 0 - L := by
    rw [maxPairA, h01, sub_self,
      relu_of_nonneg (by linarith : 0 ≤ z 1 - L)]
    norm_num [relu]
  have hBz : maxPairB L z = max (z 2) (z 3) - L := by
    rw [maxPairB, relu_of_nonneg (by linarith : 0 ≤ z 3 - L)]
    have h := relu_sub_add (z 3) (z 2)
    rw [max_comm] at h
    linarith
  have hmaxlt : max (z 2) (z 3) < z 0 :=
    (max_lt_iff).mpr ⟨h20, h30⟩
  have hAB : maxPairB L z < maxPairA L z := by rw [hAz, hBz]; linarith
  have hAc : Continuous (maxPairA L) :=
    (continuous_relu.comp ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_relu.comp ((continuous_apply 1).sub continuous_const))
  have hBc : Continuous (maxPairB L) :=
    (continuous_relu.comp ((continuous_apply 2).sub (continuous_apply 3))).add
      (continuous_relu.comp ((continuous_apply 3).sub continuous_const))
  have hev : ∀ᶠ x in nhds z, maxPairB L x < maxPairA L x :=
    hBc.continuousAt.eventually_lt hAc.continuousAt hAB
  filter_upwards [hev] with x hx
  rw [lowerThresholdMax63_eval]
  change max (maxPairA L x) (maxPairB L x) + L = maxPairA L x + L
  rw [max_eq_left hx.le]

def doubleMaxAffineSlope (c : ℝ) (g : Point 4) : Point 4 :=
  fun i => -g i / (2 * c)

def doubleMaxAffineBias (c : ℝ) (g z : Point 4) : ℝ :=
  -∑ i, doubleMaxAffineSlope c g i * z i

def doubleMaxCoreCoeffs (c : ℝ) : Fin 4 → ℝ := ![-1 / c, -1 / c, 0, 0]

@[simp] theorem doubleMaxCoreCoeffs_zero (c : ℝ) :
    doubleMaxCoreCoeffs c 0 = -1 / c := rfl
@[simp] theorem doubleMaxCoreCoeffs_one (c : ℝ) :
    doubleMaxCoreCoeffs c 1 = -1 / c := rfl
@[simp] theorem doubleMaxCoreCoeffs_two (c : ℝ) :
    doubleMaxCoreCoeffs c 2 = 0 := rfl
@[simp] theorem doubleMaxCoreCoeffs_three (c : ℝ) :
    doubleMaxCoreCoeffs c 3 = 0 := rfl

def doubleMaxCoreBias (L c : ℝ) (z : Point 4) : ℝ := maxPairA L z / c

theorem affineCorrection_doubleMax_self (c : ℝ) (g z : Point 4) :
    affineCorrection (doubleMaxAffineSlope c g) (doubleMaxAffineBias c g z) z = 0 := by
  simp [affineCorrection, doubleMaxAffineBias]

theorem coreFeatureCorrection_doubleMax
    (L c : ℝ) (hc : c ≠ 0) (z x : Point 4) :
    coreFeatureCorrection L (doubleMaxCoreCoeffs c)
        (doubleMaxCoreBias L c z) x =
      -(maxPairA L x - maxPairA L z) / c := by
  unfold coreFeatureCorrection doubleMaxCoreBias
  rw [doubleMaxCoreCoeffs_zero, doubleMaxCoreCoeffs_one,
    doubleMaxCoreCoeffs_two, doubleMaxCoreCoeffs_three]
  simp only [zero_mul, add_zero, maxPairA]
  field_simp [hc]
  ring

theorem affineCorrection_doubleMax
    (c : ℝ) (hc : c ≠ 0) (g z x : Point 4) :
    affineCorrection (doubleMaxAffineSlope c g)
        (doubleMaxAffineBias c g z) x =
      -(∑ i, g i * (x i - z i)) / (2 * c) := by
  simp only [affineCorrection, doubleMaxAffineSlope, doubleMaxAffineBias]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  field_simp [hc]
  ring

theorem doubleMax_local_algebra
    (c A Az L o G : ℝ) (hc : c ≠ 0) (ho : Az + L + c = o) :
    A + L + c * (1 - (A - Az) / c - 2 * (-G / (2 * c))) = o + G := by
  calc
    A + L + c * (1 - (A - Az) / c - 2 * (-G / (2 * c))) =
        Az + L + c + G := by
      field_simp [hc]
      ring
    _ = o + G := by rw [ho]

/-- Canonical double-maximum theorem: coordinates zero and one are the two
maximizers.  Their internal ReLU cusp is cancelled exactly by the active
feature hat, leaving the arbitrary prescribed affine jet. -/
theorem exists_same63_coordZeroOneDoubleMax_arbitrary_jet_activeHat
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 0 = z 1) (h20 : z 2 < z 0) (h30 : z 3 < z 0)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, h01, max_self]
    rw [max_eq_left]
    exact max_le (by linarith) (by linarith)
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let a : Point 4 := doubleMaxAffineSlope c g
  let ab : ℝ := doubleMaxAffineBias c g z
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  let k : Fin 4 → ℝ := doubleMaxCoreCoeffs c
  let kb : ℝ := doubleMaxCoreBias L c z
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 2 + ∑ x in S,
    (|affineCorrection a ab x| + |coreFeatureCorrection L k kb x|)
  let net : Network 4 6 3 := activeFeatureHat63Net L w b M a ab k kb c
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hterm : |affineCorrection a ab x| + |coreFeatureCorrection L k kb x| ≤
        ∑ y in S, (|affineCorrection a ab y| +
          |coreFeatureCorrection L k kb y|) :=
      Finset.single_le_sum (fun y _ => add_nonneg
        (abs_nonneg (affineCorrection a ab y))
        (abs_nonneg (coreFeatureCorrection L k kb y))) hx
    have hhat : activeFeatureHat L w b M a ab k kb x = 0 := by
      apply activeFeatureHat_eq_zero_of_large
      · dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hhat, mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x (hLS x hx).1 (hLS x hx).2]
  have hbase := eventually_lowerThresholdMax63_eq_pairA L z h01 h20 h30 hLz1 hLz3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_doubleMax_self c g z
  have hk0 : coreFeatureCorrection L k kb z = 0 := by
    dsimp only [k, kb]
    rw [coreFeatureCorrection_doubleMax L c hc z z]
    ring
  have hhatlocal := activeFeatureHat_eventually_eq
    L w b M a ab k kb z hcenter' ha0 hk0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhatlocal] with x hbx hhx
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hbx, hhx]
    have hkx : coreFeatureCorrection L k kb x =
        -(maxPairA L x - maxPairA L z) / c := by
      dsimp only [k, kb]
      exact coreFeatureCorrection_doubleMax L c hc z x
    rw [hkx]
    have hax : affineCorrection a ab x =
        -(∑ i, g i * (x i - z i)) / (2 * c) := by
      dsimp only [a, ab]
      exact affineCorrection_doubleMax c hc g z x
    rw [hax]
    simp only [prescribedJet]
    have hAz : maxPairA L z + L = z 0 := by
      rw [maxPairA, h01, sub_self,
        relu_of_nonneg (by linarith : 0 ≤ z 1 - L)]
      norm_num [relu]
    have hvalue : maxPairA L z + L + c = o := by
      dsimp only [c]
      rw [hmaxz, hAz]
      ring
    convert doubleMax_local_algebra c (maxPairA L x) (maxPairA L z)
      L o (∑ i, g i * (x i - z i)) hc hvalue using 1 <;> ring
  refine ⟨net, hfit, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @activeFeatureHat63Net_eval
#check @activeFeatureHat_eq_zero_of_large
#check @activeFeatureHat_eventually_eq
#check @exists_same63_coordZeroOneDoubleMax_arbitrary_jet_activeHat
#print axioms activeFeatureHat63Net_eval
#print axioms activeFeatureHat_eq_zero_of_large
#print axioms activeFeatureHat_eventually_eq
#print axioms exists_same63_coordZeroOneDoubleMax_arbitrary_jet_activeHat

end MaxCaterpillar.FiniteSampleFiber
