import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterContinuousScale
import Mathlib.Tactic

/-!
# Semantic interface for the continuous unique-query router

The original direct nonlinear-router proof selected a sufficiently large scale
existentially.  For the component theorem the scale is an explicit continuous
function of the requested query jet.  This file separates the two semantic
facts needed downstream:

* one strict finite-sample domination inequality preserves the complete MAX4
  germ at every sample;
* the centered router realizes the complete prescribed affine germ at a
  coordinate-zero unique-max query.

Status: Lean statement drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open BigOperators Filter Frontier
open SignedTransmitter63
open NonlinearRouter63

/-- A single strict domination inequality forces one router feature above the
MAX carrier and the other below zero.  Consequently the physical `(6,3)`
network preserves the full MAX4 germ at every sampled point. -/
theorem net_fits_and_preserves_sample_germs_of_domination
    (S : Finset (Point 4)) (L c M : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4)
    (hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hq : ∀ x ∈ S, jetProbe w b x ≠ 0)
    (hdom : ∀ x ∈ S, term L c z g x < M * |jetProbe w b x|) :
    let n := NonlinearRouter63.net L c M w b (slope g) (bias z g)
    n ∈ FiniteSampleSet S (Maximum 4) ∧
      ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
  dsimp only
  let a : Point 4 := slope g
  let ab : ℝ := bias z g
  let n : Network 4 6 3 := NonlinearRouter63.net L c M w b a ab
  have hgerms : ∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hbig :
        2 + |c| + |affineCorrection a ab x| + |pairA L x| <
          M * |jetProbe w b x| := by
      simpa [term, a, ab, slope, bias] using hdom x hx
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
  refine ⟨?_, hgerms⟩
  intro x hx
  exact (hgerms x hx).self_of_nhds

/-- At a coordinate-zero unique-max query, the centered pair of router
features exposes exactly the requested output and gradient.  This part of the
argument is independent of every sampled point and of the size of the routing
scale. -/
theorem net_eventually_eq_prescribedJet_at_coordZeroUniqueMax
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (hL1 : L < z 1) (hL3 : L < z 3)
    (hcenter : jetProbe w b z = 0)
    (hc : 0 < height L z o)
    (hAc : 0 < (z 0 - L) - height L z o) :
    (NonlinearRouter63.net L (height L z o) M w b
      (slope g) (bias z g)).eval =ᶠ[nhds z] prescribedJet z g o := by
  let c : ℝ := height L z o
  let a : Point 4 := slope g
  let ab : ℝ := bias z g
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab, slope, bias]
    exact affineCorrection_queryCorrection_self z g
  have he01 : ∀ᶠ x in nhds z, x 1 < x 0 :=
    (continuous_apply 1).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h01
  have he1L : ∀ᶠ x in nhds z, L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hL1
  have hA : pairA L =ᶠ[nhds z] fun x => x 0 - L := by
    filter_upwards [he01, he1L] with x hx01 hx1L
    unfold pairA
    rw [relu_of_nonneg (sub_nonneg.mpr hx01.le),
      relu_of_nonneg (sub_nonneg.mpr hx1L.le)]
    ring
  have hBz : pairB L z = max (z 2) (z 3) - L := by
    unfold pairB
    rw [relu_of_nonneg (sub_nonneg.mpr hL3.le)]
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
    rw [hcenter, ha0]
    ring
  have hminusZ : routerMinusRaw c M w b a ab z = c := by
    unfold routerMinusRaw
    rw [hcenter, ha0]
    ring
  have hePlusPos : ∀ᶠ x in nhds z, 0 < routerPlusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      (continuous_routerPlusRaw c M w b a ab).continuousAt
        (by rw [hplusZ]; exact hc)
  have heMinusPos : ∀ᶠ x in nhds z, 0 < routerMinusRaw c M w b a ab x :=
    continuousAt_const.eventually_lt
      (continuous_routerMinusRaw c M w b a ab).continuousAt
        (by rw [hminusZ]; exact hc)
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
  filter_upwards [hA, heBA, hePlusPos, heMinusPos, heAPlus, heAMinus] with
    x hxA hxBA hxp hxm hxAP hxAM
  have hPlusEval : routerPlus c M w b a ab x =
      relu (routerPlusRaw c M w b a ab x) := rfl
  have hMinusEval : routerMinus c M w b a ab x =
      relu (routerMinusRaw c M w b a ab x) := rfl
  rw [NonlinearRouter63.net_eval,
    relu_of_nonpos hxBA.le, zero_add, hPlusEval, hMinusEval,
    relu_of_nonneg hxp.le, relu_of_nonneg hxm.le,
    relu_of_nonneg hxAM.le, relu_of_nonneg hxAP.le, hxA]
  dsimp only [a, ab, c, slope, bias]
  unfold routerPlusRaw routerMinusRaw height
  exact queryCorrection_arbitraryOutput_identity L
    (M * jetProbe w b x) o z g x

/-- Combined semantic consumer for the continuous family. -/
theorem net_fits_preserves_sample_germs_and_realizes_queryJet
    (S : Finset (Point 4)) (L M : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4) (o : ℝ)
    (hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hq : ∀ x ∈ S, jetProbe w b x ≠ 0)
    (hdom : ∀ x ∈ S,
      term L (height L z o) z g x < M * |jetProbe w b x|)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (hL1 : L < z 1) (hL3 : L < z 3)
    (hcenter : jetProbe w b z = 0)
    (hc : 0 < height L z o)
    (hAc : 0 < (z 0 - L) - height L z o) :
    let n := NonlinearRouter63.net L (height L z o) M w b
      (slope g) (bias z g)
    n ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, n.eval =ᶠ[nhds x] Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o := by
  dsimp only
  have hs := net_fits_and_preserves_sample_germs_of_domination
    S L (height L z o) M w b z g hLS hq hdom
  exact ⟨hs.1, hs.2,
    net_eventually_eq_prescribedJet_at_coordZeroUniqueMax
      L M w b z g o h01 h02 h03 hL1 hL3 hcenter hc hAc⟩

#check @net_fits_and_preserves_sample_germs_of_domination
#check @net_eventually_eq_prescribedJet_at_coordZeroUniqueMax
#check @net_fits_preserves_sample_germs_and_realizes_queryJet

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
