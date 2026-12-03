import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricUniversalSampleGerms
import Mathlib.Tactic

/-!
# An on-target signed transmitter at widths `(6,3)`

The first four first-hidden-layer neurons form the finite-data pairwise-MAX
core.  Two separator neurons feed two second-hidden-layer transmitters with
opposite output signs.  On the sample both transmitters are active, so their
shared offset cancels and the usual MAX carrier is recovered.  At a unique
query the same two gates can either both be inactive (zero gradient) or
collide with proportional first-order forms (half the winning gradient).
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.SignedTransmitter63

open BigOperators Filter Frontier

def pairA (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 0 - x 1) + relu (x 1 - L)

def pairB (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 2 - x 3) + relu (x 3 - L)

def transmitterH (w : Point 4) (b M k : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  k - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
    relu (1 - M * jetProbe w b x + affineCorrection a ab x)

noncomputable def net
    (L m : ℝ) (w : Point 4) (b M k : ℝ)
    (a : Point 4) (ab : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], fun i => M * w i + a i, fun i => -M * w i + a i]
  b₁ := ![0, -L, 0, -L, 1 + M * b + ab, 1 - M * b + ab]
  W₂ := ![![-1, -1, 1, 1, 0, 0], ![1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 1]]
  b₂ := ![0, L - m - k, -k]
  w₃ := ![1, 1, -1]
  b₃ := m

theorem net_eval
    (L m : ℝ) (w : Point 4) (b M k : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) :
    (net L m w b M k a ab).eval x =
      relu (pairB L x - pairA L x) +
      relu (pairA L x - (m - L) - transmitterH w b M k a ab x) -
      relu (-transmitterH w b M k a ab x) + m := by
  have hplus :
      (M * w 0 + a 0) * x 0 + ((M * w 1 + a 1) * x 1 +
        ((M * w 2 + a 2) * x 2 + (M * w 3 + a 3) * x 3)) +
          (1 + M * b + ab) =
        1 + M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hminus :
      (-M * w 0 + a 0) * x 0 + ((-M * w 1 + a 1) * x 1 +
        ((-M * w 2 + a 2) * x 2 + (-M * w 3 + a 3) * x 3)) +
          (1 - M * b + ab) =
        1 - M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, net, pairA, pairB, transmitterH,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

theorem continuous_pairA (L : ℝ) : Continuous (pairA L) := by
  exact (continuous_relu.comp ((continuous_apply 0).sub
    (continuous_apply 1))).add
    (continuous_relu.comp ((continuous_apply 1).sub continuous_const))

theorem continuous_pairB (L : ℝ) : Continuous (pairB L) := by
  exact (continuous_relu.comp ((continuous_apply 2).sub
    (continuous_apply 3))).add
    (continuous_relu.comp ((continuous_apply 3).sub continuous_const))

theorem continuous_transmitterH
    (w : Point 4) (b M k : ℝ) (a : Point 4) (ab : ℝ) :
    Continuous (transmitterH w b M k a ab) := by
  have ha : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  exact (continuous_const.sub (continuous_relu.comp
    ((continuous_const.add
      (continuous_const.mul (continuous_jetProbe w b))).add ha))).sub
    (continuous_relu.comp
      ((continuous_const.sub
        (continuous_const.mul (continuous_jetProbe w b))).add ha))

theorem transmitterH_lt_neg_abs
    (w : Point 4) (b M k : ℝ) (a : Point 4) (ab : ℝ)
    (x : Point 4) (A' : ℝ)
    (hk : k ≤ 3)
    (hM : 4 + |affineCorrection a ab x| + |A'| < M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    transmitterH w b M k a ab x < -|A'| := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x), abs_nonneg A']
  rcases le_total 0 (jetProbe w b x) with hq | hq
  · have hq1 : 1 ≤ jetProbe w b x := by
      simpa [abs_of_nonneg hq] using hsep
    have hmul := mul_le_mul_of_nonneg_left hq1 hM0
    have hraw : k + |A'| <
        1 + M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x)]
    have hr : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    unfold transmitterH
    linarith [relu_nonneg
      (1 - M * jetProbe w b x + affineCorrection a ab x)]
  · have hq1 : 1 ≤ -jetProbe w b x := by
      simpa [abs_of_nonpos hq] using hsep
    have hmul := mul_le_mul_of_nonneg_left hq1 hM0
    have hraw : k + |A'| <
        1 - M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x)]
    have hr : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    unfold transmitterH
    linarith [relu_nonneg
      (1 + M * jetProbe w b x + affineCorrection a ab x)]

theorem net_eventually_eq_maximum_at_sample
    (L m : ℝ) (w : Point 4) (b M k : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4)
    (hL1 : L < x 1) (hL3 : L < x 3)
    (hH : transmitterH w b M k a ab x <
      -|pairA L x - (m - L)|) :
    (net L m w b M k a ab).eval =ᶠ[nhds x] Maximum 4 := by
  let A' : Point 4 → ℝ := fun y => pairA L y - (m - L)
  let H : Point 4 → ℝ := transmitterH w b M k a ab
  have hHx0 : H x < 0 := lt_of_lt_of_le hH (neg_nonpos.mpr (abs_nonneg _))
  have hnegabs : -|A' x| ≤ A' x := by
    rcases le_total 0 (A' x) with hp | hn
    · rw [abs_of_nonneg hp]
      linarith
    · rw [abs_of_nonpos hn]
      ring_nf
      exact le_rfl
  have hHxA : H x < A' x := hH.trans_le hnegabs
  have hHcont : Continuous H := continuous_transmitterH w b M k a ab
  have hAcont : Continuous A' :=
    (continuous_pairA L).sub continuous_const
  have heH0 : ∀ᶠ y in nhds x, H y < 0 :=
    hHcont.continuousAt.eventually_lt continuousAt_const hHx0
  have heHA : ∀ᶠ y in nhds x, H y < A' y :=
    hHcont.continuousAt.eventually_lt hAcont.continuousAt hHxA
  have he1 : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hL1
  have he3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt hL3
  filter_upwards [heH0, heHA, he1, he3] with y hyH0 hyHA hy1 hy3
  have hA : pairA L y = max (y 0) (y 1) - L := by
    unfold pairA
    rw [relu_of_nonneg (sub_nonneg.mpr hy1.le)]
    have hm := relu_sub_add (y 1) (y 0)
    rw [max_comm (y 1) (y 0)] at hm
    linarith
  have hB : pairB L y = max (y 2) (y 3) - L := by
    unfold pairB
    rw [relu_of_nonneg (sub_nonneg.mpr hy3.le)]
    have hm := relu_sub_add (y 3) (y 2)
    rw [max_comm (y 3) (y 2)] at hm
    linarith
  rw [net_eval, relu_of_nonneg (sub_nonneg.mpr hyHA.le),
    relu_of_nonneg (neg_nonneg.mpr hyH0.le), hA, hB, Maximum_four]
  have hm := relu_sub_add
    (max (y 0) (y 1) - L) (max (y 2) (y 3) - L)
  rw [max_sub_sub_right] at hm
  dsimp only [A']
  linarith

def halfCoordinateZero : Point 4 := ![1 / 2, 0, 0, 0]

def halfSlope : Point 4 := ![-1 / 4, 0, 0, 0]

def halfBias (z : Point 4) : ℝ := z 0 / 4

theorem affineCorrection_half (z x : Point 4) :
    affineCorrection halfSlope (halfBias z) x = -(x 0 - z 0) / 4 := by
  simp [affineCorrection, halfSlope, halfBias, Fin.sum_univ_succ]
  ring

theorem affineCorrection_zero (x : Point 4) :
    affineCorrection (0 : Point 4) 0 x = 0 := by
  simp [affineCorrection]

def localProfile (z : Point 4) (k : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  relu ((x 0 - z 0) - (k - 2 - 2 * affineCorrection a ab x)) -
    relu (-(k - 2 - 2 * affineCorrection a ab x)) + z 0

/-- Generic signed-transmitter compiler.  The public on-target gradients below
are obtained by simplifying this local profile. -/
theorem exists_coordZeroUniqueMax_profile
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (k : ℝ) (hk : k ≤ 3) (a : Point 4) (ab : ℝ)
    (ha0 : affineCorrection a ab z = 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] localProfile z k a ab := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let term : Point 4 → ℝ := fun x =>
    |affineCorrection a ab x| + |pairA L x - (z 0 - L)|
  let M : ℝ := 5 + ∑ x in S, term x
  let n : Network 4 6 3 := net L (z 0) w b M k a ab
  have hgerms : ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hterm0 : ∀ y ∈ S, 0 ≤ term y := by
      intro y _
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hterm : term x ≤ ∑ y in S, term y :=
      Finset.single_le_sum hterm0 hx
    have hstrict :
        4 + |affineCorrection a ab x| +
            |pairA L x - (z 0 - L)| < M := by
      dsimp only [M, term] at hterm ⊢
      linarith
    have hH := transmitterH_lt_neg_abs w b M k a ab x
      (pairA L x - (z 0 - L)) hk hstrict (hmargin' x hx)
    exact net_eventually_eq_maximum_at_sample L (z 0) w b M k a ab x
      (hLS x hx).1 (hLS x hx).2 hH
  have hfit : n ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact (hgerms x hx).self_of_nhds
  have he01 : ∀ᶠ x in nhds z, x 1 < x 0 :=
    (continuous_apply 1).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h01
  have he1L : ∀ᶠ x in nhds z, L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hLz1
  have hA : pairA L =ᶠ[nhds z] fun x => x 0 - L := by
    filter_upwards [he01, he1L] with x hx01 hx1L
    unfold pairA
    rw [relu_of_nonneg (sub_nonneg.mpr hx01.le),
      relu_of_nonneg (sub_nonneg.mpr hx1L.le)]
    ring
  have hBz : pairB L z = max (z 2) (z 3) - L := by
    unfold pairB
    rw [relu_of_nonneg (sub_nonneg.mpr hLz3.le)]
    have hm := relu_sub_add (z 3) (z 2)
    rw [max_comm (z 3) (z 2)] at hm
    linarith
  have hAz : pairA L z = z 0 - L := hA.self_of_nhds
  have hBAz : pairB L z - pairA L z < 0 := by
    rw [hBz, hAz]
    have hm : max (z 2) (z 3) < z 0 := max_lt h02 h03
    linarith
  have heBA : ∀ᶠ x in nhds z, pairB L x - pairA L x < 0 :=
    (continuous_pairB L).sub (continuous_pairA L) |>.continuousAt.eventually_lt
      continuousAt_const hBAz
  have hplusCont : Continuous (fun x : Point 4 =>
      1 + M * jetProbe w b x + affineCorrection a ab x) :=
    (continuous_const.add
      (continuous_const.mul (continuous_jetProbe w b))).add
      ((continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const)
  have hminusCont : Continuous (fun x : Point 4 =>
      1 - M * jetProbe w b x + affineCorrection a ab x) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_jetProbe w b))).add
      ((continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const)
  have heplus : ∀ᶠ x in nhds z,
      0 < 1 + M * jetProbe w b x + affineCorrection a ab x :=
    continuousAt_const.eventually_lt hplusCont.continuousAt
      (by rw [hcenter', ha0]; norm_num)
  have heminus : ∀ᶠ x in nhds z,
      0 < 1 - M * jetProbe w b x + affineCorrection a ab x :=
    continuousAt_const.eventually_lt hminusCont.continuousAt
      (by rw [hcenter', ha0]; norm_num)
  have hlocal : n.eval =ᶠ[nhds z] localProfile z k a ab := by
    filter_upwards [hA, heBA, heplus, heminus] with x hxA hxBA hxp hxm
    rw [show n = net L (z 0) w b M k a ab from rfl, net_eval,
      relu_of_nonpos hxBA.le, zero_add, hxA]
    have hH : transmitterH w b M k a ab x =
        k - 2 - 2 * affineCorrection a ab x := by
      unfold transmitterH
      rw [relu_of_nonneg hxp.le, relu_of_nonneg hxm.le]
      ring
    rw [hH]
    unfold localProfile
    congr 2
    all_goals ring
  exact ⟨n, hfit, hgerms, hlocal⟩

theorem relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, relu_of_nonpos (neg_nonpos.mpr ht)]
    ring
  · rw [relu_of_nonpos ht, relu_of_nonneg (neg_nonneg.mpr ht)]
    ring

theorem half_profile_eq (z : Point 4) :
    localProfile z 2 halfSlope (halfBias z) =
      prescribedJet z halfCoordinateZero (z 0) := by
  funext x
  rw [localProfile, affineCorrection_half]
  simp only [prescribedJet, halfCoordinateZero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, add_zero]
  rw [show x 0 - z 0 - (2 - 2 - 2 * (-(x 0 - z 0) / 4)) =
      (x 0 - z 0) / 2 by ring,
    show -(2 - 2 - 2 * (-(x 0 - z 0) / 4)) =
      -((x 0 - z 0) / 2) by ring,
    relu_sub_relu_neg]
  ring

theorem zero_profile_eventually_eq (z : Point 4) :
    localProfile z 3 (0 : Point 4) 0 =ᶠ[nhds z]
      prescribedJet z 0 (z 0) := by
  have he : ∀ᶠ x in nhds z, |x 0 - z 0| < 1 := by
    have hcont : Continuous (fun x : Point 4 => |x 0 - z 0|) :=
      ((continuous_apply 0).sub continuous_const).abs
    exact hcont.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [he] with x hx
  rw [localProfile, affineCorrection_zero]
  simp only [zero_mul, sub_zero, prescribedJet, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [relu_of_nonpos, relu_of_nonpos] <;> linarith [le_abs_self (x 0 - z 0),
    neg_le_abs_self (x 0 - z 0)]

/-- Correct output and half the winning-coordinate gradient at a canonical
unique-maximum query, while preserving complete MAX4 germs on the sample. -/
theorem exists_coordZeroUniqueMax_ontarget_halfGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z halfCoordinateZero (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM halfCoordinateZero) z := by
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  have ha0 : affineCorrection halfSlope (halfBias z) z = 0 := by
    rw [affineCorrection_half]
    ring
  obtain ⟨n, hfit, hgerms, hlocal⟩ :=
    exists_coordZeroUniqueMax_profile S z hzS h01 h02 h03
      2 (by norm_num) halfSlope (halfBias z) ha0
  have hlocal' : n.eval =ᶠ[nhds z]
      prescribedJet z halfCoordinateZero (Maximum 4 z) := by
    rw [hmaxz]
    exact hlocal.trans (Filter.eventually_of_forall fun x =>
      congrFun (half_profile_eq z) x)
  exact ⟨n, hfit, hgerms, hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z halfCoordinateZero (Maximum 4 z)).congr_of_eventuallyEq
      hlocal'⟩

/-- Correct output and zero query gradient in the same architecture. -/
theorem exists_coordZeroUniqueMax_ontarget_zeroGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z 0 (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM 0) z := by
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  obtain ⟨n, hfit, hgerms, hlocal⟩ :=
    exists_coordZeroUniqueMax_profile S z hzS h01 h02 h03
      3 (by norm_num) 0 0 (affineCorrection_zero z)
  have hlocal' : n.eval =ᶠ[nhds z]
      prescribedJet z 0 (Maximum 4 z) := by
    rw [hmaxz]
    exact hlocal.trans (zero_profile_eventually_eq z)
  exact ⟨n, hfit, hgerms, hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z 0 (Maximum 4 z)).congr_of_eventuallyEq
      hlocal'⟩

/-- Half of the coordinate covector supported on `i`. -/
def halfBasis (i : Fin 4) : Point 4 :=
  fun j => if j = i then 1 / 2 else 0

/-- A reusable symmetry bridge which transports both sample germs and the
query affine germ. -/
theorem permute_profile_back
    (S : Finset (Point 4)) (z : Point 4) (p : Equiv.Perm (Fin 4))
    (g : Point 4) (base : Network 4 6 3)
    (hfit : base ∈ FiniteSampleSet (permuteSample p S) (Maximum 4))
    (hgerms : ∀ x ∈ permuteSample p S,
      base.eval =ᶠ[nhds x] Maximum 4)
    (hlocal : base.eval =ᶠ[nhds (permutePoint p z)]
      prescribedJet (permutePoint p z) (permutePoint p g) (Maximum 4 z)) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  let n : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : n ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hgerms' : ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hmem : permutePoint p x ∈ permuteSample p S :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    exact UniqueActiveHatMinimal.permuteInputs_preserves_sample_germ base p x
      (hgerms (permutePoint p x) hmem)
  have hlocal' : n.eval =ᶠ[nhds z]
      prescribedJet z g (Maximum 4 z) := by
    have hperm : Tendsto (permutePoint p) (nhds z)
        (nhds (permutePoint p z)) :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually hlocal] with x hx
    dsimp only [n]
    rw [Fiber.permuteInputs_eval]
    change base.eval (permutePoint p x) =
      prescribedJet z g (Maximum 4 z) x
    rw [hx]
    unfold prescribedJet
    simp only [permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun i => g i * (x i - z i))
  exact ⟨n, hfit', hgerms', hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g (Maximum 4 z)).congr_of_eventuallyEq
      hlocal'⟩

/-- At any specified unique winning coordinate, the on-target query gradient
can be exactly half of the true MAX4 gradient. -/
theorem exists_uniqueWinner_ontarget_halfGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (i : Fin 4) (hi : ∀ j, j ≠ i → z j < z i) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z (halfBasis i) (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM (halfBasis i)) z := by
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  have hp_ne (j : Fin 4) (hj : j ≠ 0) : p.symm j ≠ i := by
    intro heq
    have hji := congrArg p heq
    have hj0 : j = 0 := by simpa [p] using hji
    exact hj hj0
  have hp0 : z' 0 = z i := by simp [z', p, permutePoint]
  have hp1 : z' 1 < z' 0 := by
    have h := hi (p.symm 1) (hp_ne 1 (by decide))
    simpa [z', permutePoint, hp0] using h
  have hp2 : z' 2 < z' 0 := by
    have h := hi (p.symm 2) (hp_ne 2 (by decide))
    simpa [z', permutePoint, hp0] using h
  have hp3 : z' 3 < z' 0 := by
    have h := hi (p.symm 3) (hp_ne 3 (by decide))
    simpa [z', permutePoint, hp0] using h
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  have hgrad : permutePoint p (halfBasis i) = halfCoordinateZero := by
    funext j
    have hpzero : p.symm 0 = i := by simp [p]
    have hiff : p.symm j = i ↔ j = 0 := by
      constructor
      · intro h
        exact p.symm.injective (h.trans hpzero.symm)
      · intro h
        subst j
        exact hpzero
    change (if p.symm j = i then 1 / 2 else 0) = halfCoordinateZero j
    by_cases hj : j = 0
    · subst j
      rw [if_pos hpzero]
      rfl
    · rw [if_neg (fun h => hj (hiff.mp h))]
      fin_cases j <;> simp [halfCoordinateZero] at hj ⊢
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_ontarget_halfGradient
      S' z' hzS' hp1 hp2 hp3
  have hlocal' : base.eval =ᶠ[nhds (permutePoint p z)]
      prescribedJet (permutePoint p z) (permutePoint p (halfBasis i))
        (Maximum 4 z) := by
    simpa only [z', hmaxeq, hgrad] using hlocal
  exact permute_profile_back S z p (halfBasis i) base
    hfit hgerms hlocal'

/-- Coordinate-free version: every unique-maximum query admits an on-target
network whose gradient is half the true winning-coordinate gradient. -/
theorem exists_uniqueMaximum_ontarget_halfGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    ∃ i : Fin 4, (∀ j, j ≠ i → z j < z i) ∧
      ∃ n : Network 4 6 3,
        n ∈ FiniteSampleSet S (Maximum 4) ∧
        (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
        n.eval =ᶠ[nhds z] prescribedJet z (halfBasis i) (Maximum 4 z) ∧
        n.eval z = Maximum 4 z ∧
        HasFDerivAt n.eval (jetInputGradientCLM (halfBasis i)) z := by
  obtain ⟨i, hi⟩ := hmax
  exact ⟨i, hi, exists_uniqueWinner_ontarget_halfGradient S z hzS i hi⟩

/-- Every unique-maximum query also admits the correct output with a locally
constant response, hence zero input gradient. -/
theorem exists_uniqueMaximum_ontarget_zeroGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z 0 (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM 0) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_coordZero_uniqueMaximum z hmax
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_ontarget_zeroGradient
      S' z' hzS' hp1 hp2 hp3
  have hlocal' : base.eval =ᶠ[nhds (permutePoint p z)]
      prescribedJet (permutePoint p z) (permutePoint p 0) (Maximum 4 z) := by
    simpa only [z', hmaxeq, permutePoint, Pi.zero_apply] using hlocal
  exact permute_profile_back S z p 0 base hfit hgerms hlocal'

/-- At every omitted query, including every tie pattern, widths `(6,3)` can
return the correct MAX4 value while being locally constant. Exact sample
values are preserved on an arbitrary finite sample; the uniform sample-germ
claim is restricted to uniquely maximized sample points because that is the
scope of the tied-query construction used in the second branch. -/
theorem exists_universalQuery_ontarget_zeroGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z 0 (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM 0) z := by
  rcases symmetric_uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · obtain ⟨n, hfit, hgerms, hlocal, hvalue, hderiv⟩ :=
      exists_uniqueMaximum_ontarget_zeroGradient S z hzS hunique
    exact ⟨n, hfit, (fun x hx _ => hgerms x hx), hlocal, hvalue, hderiv⟩
  · exact exists_same63_symmetric_tiedMaximum_full_unique_sample_germs
      S z (Maximum 4 z) 0 hzS htied

#check @exists_coordZeroUniqueMax_ontarget_halfGradient
#check @exists_coordZeroUniqueMax_ontarget_zeroGradient
#check @exists_uniqueMaximum_ontarget_halfGradient
#check @exists_uniqueMaximum_ontarget_zeroGradient
#check @exists_universalQuery_ontarget_zeroGradient

#print axioms exists_coordZeroUniqueMax_ontarget_halfGradient
#print axioms exists_coordZeroUniqueMax_ontarget_zeroGradient
#print axioms exists_uniqueMaximum_ontarget_halfGradient
#print axioms exists_uniqueMaximum_ontarget_zeroGradient
#print axioms exists_universalQuery_ontarget_zeroGradient

end MaxCaterpillar.FiniteSampleFiber.SignedTransmitter63
