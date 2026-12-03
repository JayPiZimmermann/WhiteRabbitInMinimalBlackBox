import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouter63Base
import Mathlib.Tactic

/-!
# Canonical unique-winner nonlinear-router compiler

Verification status: see `Verification/BUILD.txt` and
`Verification/CLAIMS.txt` in the standalone package.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Filter Frontier
open SignedTransmitter63

def routerPlusRaw (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  c + M * jetProbe w b x + affineCorrection a ab x

def routerMinusRaw (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  c - M * jetProbe w b x + affineCorrection a ab x

theorem continuous_routerPlusRaw (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) :
    Continuous (routerPlusRaw c M w b a ab) := by
  have ha : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  exact (continuous_const.add
    (continuous_const.mul (continuous_jetProbe w b))).add ha

theorem continuous_routerMinusRaw (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) :
    Continuous (routerMinusRaw c M w b a ab) := by
  have ha : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  exact (continuous_const.sub
    (continuous_const.mul (continuous_jetProbe w b))).add ha

theorem net_eventually_eq_maximum_at_sample
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4)
    (hL1 : L < x 1) (hL3 : L < x 3)
    (hmode :
      (pairA L x < routerPlusRaw c M w b a ab x ∧
        routerMinusRaw c M w b a ab x < 0) ∨
      (pairA L x < routerMinusRaw c M w b a ab x ∧
        routerPlusRaw c M w b a ab x < 0)) :
    (net L c M w b a ab).eval =ᶠ[nhds x] Maximum 4 := by
  have he1 : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hL1
  have he3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt hL3
  rcases hmode with hmode | hmode
  · have hePlus : ∀ᶠ y in nhds x,
        pairA L y < routerPlusRaw c M w b a ab y :=
      (continuous_pairA L).continuousAt.eventually_lt
        (continuous_routerPlusRaw c M w b a ab).continuousAt hmode.1
    have heMinus : ∀ᶠ y in nhds x,
        routerMinusRaw c M w b a ab y < 0 :=
      (continuous_routerMinusRaw c M w b a ab).continuousAt.eventually_lt
        continuousAt_const hmode.2
    filter_upwards [he1, he3, hePlus, heMinus] with y hy1 hy3 hyPlus hyMinus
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
    have hApos : 0 ≤ pairA L y := by
      exact add_nonneg (relu_nonneg _) (relu_nonneg _)
    have hPlusEval : routerPlus c M w b a ab y =
        relu (routerPlusRaw c M w b a ab y) := rfl
    have hMinusEval : routerMinus c M w b a ab y =
        relu (routerMinusRaw c M w b a ab y) := rfl
    rw [net_eval, hPlusEval, hMinusEval,
      relu_of_nonneg (le_of_lt (lt_of_le_of_lt hApos hyPlus)),
      relu_of_nonpos hyMinus.le,
      relu_of_nonpos (sub_nonpos.mpr hyPlus.le),
      sub_zero, relu_of_nonneg hApos, add_zero, hA, hB, Maximum_four]
    have hm := relu_sub_add
      (max (y 0) (y 1) - L) (max (y 2) (y 3) - L)
    rw [max_sub_sub_right] at hm
    linarith
  · have heMinus : ∀ᶠ y in nhds x,
        pairA L y < routerMinusRaw c M w b a ab y :=
      (continuous_pairA L).continuousAt.eventually_lt
        (continuous_routerMinusRaw c M w b a ab).continuousAt hmode.1
    have hePlus : ∀ᶠ y in nhds x,
        routerPlusRaw c M w b a ab y < 0 :=
      (continuous_routerPlusRaw c M w b a ab).continuousAt.eventually_lt
        continuousAt_const hmode.2
    filter_upwards [he1, he3, heMinus, hePlus] with y hy1 hy3 hyMinus hyPlus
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
    have hApos : 0 ≤ pairA L y := by
      exact add_nonneg (relu_nonneg _) (relu_nonneg _)
    have hPlusEval : routerPlus c M w b a ab y =
        relu (routerPlusRaw c M w b a ab y) := rfl
    have hMinusEval : routerMinus c M w b a ab y =
        relu (routerMinusRaw c M w b a ab y) := rfl
    rw [net_eval, hPlusEval, hMinusEval,
      relu_of_nonneg (le_of_lt (lt_of_le_of_lt hApos hyMinus)),
      relu_of_nonpos hyPlus.le,
      relu_of_nonpos (sub_nonpos.mpr hyMinus.le),
      sub_zero, relu_of_nonneg hApos, add_zero, hA, hB, Maximum_four]
    have hm := relu_sub_add
      (max (y 0) (y 1) - L) (max (y 2) (y 3) - L)
    rw [max_sub_sub_right] at hm
    linarith

theorem exists_coordZeroUniqueMax_onTarget_arbitraryGradient
    (S : Finset (Point 4)) (z g : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g (Maximum 4 z) ∧
      n.eval z = Maximum 4 z ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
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
  let c : ℝ := (z 0 - L) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let a : Point 4 := queryCorrectionSlope g
  let ab : ℝ := queryCorrectionBias z g
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_queryCorrection_self z g
  let F : Point 4 → ℝ := fun x =>
    2 + |c| + |affineCorrection a ab x| + |pairA L x|
  have hq : ∀ x ∈ S, jetProbe w b x ≠ 0 := by
    intro x hx
    exact abs_pos.mp (lt_of_lt_of_le (by norm_num) (hmargin' x hx))
  obtain ⟨M, _hM, hdom⟩ :=
    exists_scale_abs_lt_mul_abs_finite S (jetProbe w b) F hq
  let n : Network 4 6 3 := net L c M w b a ab
  have hgerms : ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hFpos : 0 < F x := by dsimp only [F]; positivity
    have hbig :
        2 + |c| + |affineCorrection a ab x| + |pairA L x| <
          M * |jetProbe w b x| := by
      have hd := hdom x hx
      rw [abs_of_pos hFpos] at hd
      exact hd
    have hmode :
        (pairA L x < routerPlusRaw c M w b a ab x ∧
          routerMinusRaw c M w b a ab x < 0) ∨
        (pairA L x < routerMinusRaw c M w b a ab x ∧
          routerPlusRaw c M w b a ab x < 0) := by
      rcases lt_or_gt_of_ne (hq x hx) with hneg | hpos
      · right
        rw [abs_of_neg hneg] at hbig
        unfold routerPlusRaw routerMinusRaw
        constructor <;> linarith [le_abs_self c,
          le_abs_self (affineCorrection a ab x), le_abs_self (pairA L x),
          neg_le_abs_self c, neg_le_abs_self (affineCorrection a ab x),
          neg_le_abs_self (pairA L x)]
      · left
        rw [abs_of_pos hpos] at hbig
        unfold routerPlusRaw routerMinusRaw
        constructor <;> linarith [le_abs_self c,
          le_abs_self (affineCorrection a ab x), le_abs_self (pairA L x),
          neg_le_abs_self c, neg_le_abs_self (affineCorrection a ab x),
          neg_le_abs_self (pairA L x)]
    exact net_eventually_eq_maximum_at_sample L c M w b a ab x
      (hLS x hx).1 (hLS x hx).2 hmode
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
  have hplusZ : routerPlusRaw c M w b a ab z = c := by
    unfold routerPlusRaw
    rw [hcenter', ha0]
    ring
  have hminusZ : routerMinusRaw c M w b a ab z = c := by
    unfold routerMinusRaw
    rw [hcenter', ha0]
    ring
  have hePlusPos : ∀ᶠ x in nhds z, 0 < routerPlusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      (continuous_routerPlusRaw c M w b a ab).continuousAt (by rw [hplusZ]; exact hc)
  have heMinusPos : ∀ᶠ x in nhds z, 0 < routerMinusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      (continuous_routerMinusRaw c M w b a ab).continuousAt (by rw [hminusZ]; exact hc)
  have hAminusPlusZ : 0 < pairA L z - routerPlusRaw c M w b a ab z := by
    rw [hAz, hplusZ]
    dsimp only [c]
    linarith
  have hAminusMinusZ : 0 < pairA L z - routerMinusRaw c M w b a ab z := by
    rw [hAz, hminusZ]
    dsimp only [c]
    linarith
  have heAPlus : ∀ᶠ x in nhds z,
      0 < pairA L x - routerPlusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      ((continuous_pairA L).sub
        (continuous_routerPlusRaw c M w b a ab)).continuousAt hAminusPlusZ
  have heAMinus : ∀ᶠ x in nhds z,
      0 < pairA L x - routerMinusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      ((continuous_pairA L).sub
        (continuous_routerMinusRaw c M w b a ab)).continuousAt hAminusMinusZ
  have hlocal : n.eval =ᶠ[nhds z] prescribedJet z g (Maximum 4 z) := by
    filter_upwards [hA, heBA, hePlusPos, heMinusPos, heAPlus, heAMinus] with
      x hxA hxBA hxp hxm hxAP hxAM
    have hPlusEval : routerPlus c M w b a ab x =
        relu (routerPlusRaw c M w b a ab x) := rfl
    have hMinusEval : routerMinus c M w b a ab x =
        relu (routerMinusRaw c M w b a ab x) := rfl
    rw [show n = net L c M w b a ab from rfl, net_eval,
      relu_of_nonpos hxBA.le, zero_add, hPlusEval, hMinusEval,
      relu_of_nonneg hxp.le, relu_of_nonneg hxm.le,
      relu_of_nonneg hxAM.le, relu_of_nonneg hxAP.le, hxA]
    have hmaxz : Maximum 4 z = z 0 := by
      rw [Maximum_four, max_eq_left h01.le,
        max_eq_left (max_le h02.le h03.le)]
    rw [hmaxz]
    dsimp only [a, ab, c]
    unfold routerPlusRaw routerMinusRaw
    exact queryCorrection_output_identity L (M * jetProbe w b x) z g x
  exact ⟨n, hfit, hgerms, hlocal,
    by rw [hlocal.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g (Maximum 4 z)).congr_of_eventuallyEq hlocal⟩

#check @exists_coordZeroUniqueMax_onTarget_arbitraryGradient
#print axioms exists_coordZeroUniqueMax_onTarget_arbitraryGradient

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
