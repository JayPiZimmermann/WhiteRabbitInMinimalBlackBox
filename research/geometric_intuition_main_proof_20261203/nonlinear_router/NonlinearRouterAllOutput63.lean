import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouter63
import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouterAllOutputAlgebra
import Mathlib.Tactic

/-!
# Direct unique-query arbitrary-output nonlinear router

This separate consumer keeps the checked on-target sources and receipt
unchanged.  It only moves the common router height.

Verification status: see `Verification/BUILD.txt` and
`Verification/CLAIMS.txt` in the standalone package.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Filter Frontier
open SignedTransmitter63

theorem exists_coordZeroUniqueMax_arbitraryOutputGradient
    (S : Finset (Point 4)) (z g : Point 4) (o : ℝ) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o ∧
      n.eval z = o ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := min (L₀ - 1) (min (o - 1) (2 * z 0 - o - 1))
  have hLL₀ : L ≤ L₀ - 1 := by
    exact min_le_left _ _
  have hLo : L ≤ o - 1 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hLtwo : L ≤ 2 * z 0 - o - 1 := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by linarith [hLz.1]
  have hLz3 : L < z 3 := by linarith [hLz.2]
  let c : ℝ := (2 * z 0 - L - o) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hAc : 0 < (z 0 - L) - c := by dsimp only [c]; linarith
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
    exact hAc
  have hAminusMinusZ : 0 < pairA L z - routerMinusRaw c M w b a ab z := by
    rw [hAz, hminusZ]
    exact hAc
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
  have hlocal : n.eval =ᶠ[nhds z] prescribedJet z g o := by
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
    dsimp only [a, ab, c]
    unfold routerPlusRaw routerMinusRaw
    exact queryCorrection_arbitraryOutput_identity L
      (M * jetProbe w b x) o z g x
  exact ⟨n, hfit, hgerms, hlocal,
    by rw [hlocal.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal⟩

#check @exists_coordZeroUniqueMax_arbitraryOutputGradient
#print axioms exists_coordZeroUniqueMax_arbitraryOutputGradient

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
