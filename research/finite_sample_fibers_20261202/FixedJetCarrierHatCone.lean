import research.finite_sample_fibers_20261202.FixedJetCarrierEscapeAlgebra
import Mathlib.Tactic

/-!
# A linear error cone for the two-carrier escape

The two separator gates have a common negative parameter slope on a thin
fixed slab around their affine center.  Their ReLU outputs can therefore only
decrease, while the outer carrier correction grows linearly.  This file
isolates that scalar inequality and then instantiates it for the native active
feature hat.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

def carrierHatBasePenalty (K A M p : ℝ) : ℝ :=
  |3 + K| + relu (1 + M * p + A) + relu (1 - M * p + A)

theorem carrier_hat_scalar_cone
    (K A M p B Q h t : ℝ)
    (ht : 0 ≤ t)
    (hQ : (3 / 4 : ℝ) ≤ Q)
    (hh : h ≤ -(3 / 4 : ℝ))
    (hslab : |B * p| ≤ (1 / 8 : ℝ)) :
    (3 / 4 : ℝ) * t - carrierHatBasePenalty K A M p ≤
      relu (3 + (K + t * Q) -
        relu (1 + (M + t * B) * p + (A + (t / 2) * h)) -
        relu (1 - (M + t * B) * p + (A + (t / 2) * h))) := by
  have hBp : B * p ≤ (1 / 8 : ℝ) := le_trans (le_abs_self _) hslab
  have hnBp : -(B * p) ≤ (1 / 8 : ℝ) :=
    le_trans (neg_le_abs_self _) hslab
  have hsplus : B * p + h / 2 ≤ 0 := by linarith
  have hsminus : -(B * p) + h / 2 ≤ 0 := by linarith
  have htplus : t * (B * p + h / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht hsplus
  have htminus : t * (-(B * p) + h / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht hsminus
  have hplusarg :
      1 + (M + t * B) * p + (A + (t / 2) * h) ≤ 1 + M * p + A := by
    nlinarith
  have hminusarg :
      1 - (M + t * B) * p + (A + (t / 2) * h) ≤ 1 - M * p + A := by
    nlinarith
  have hplus : relu (1 + (M + t * B) * p + (A + (t / 2) * h)) ≤
      relu (1 + M * p + A) := by
    unfold relu
    exact max_le_max le_rfl hplusarg
  have hminus : relu (1 - (M + t * B) * p + (A + (t / 2) * h)) ≤
      relu (1 - M * p + A) := by
    unfold relu
    exact max_le_max le_rfl hminusarg
  have hQt : (3 / 4 : ℝ) * t ≤ t * Q := by
    nlinarith
  have hK : -|3 + K| ≤ 3 + K := neg_abs_le_self _
  let R : ℝ := 3 + (K + t * Q) -
    relu (1 + (M + t * B) * p + (A + (t / 2) * h)) -
    relu (1 - (M + t * B) * p + (A + (t / 2) * h))
  have hraw : (3 / 4 : ℝ) * t - carrierHatBasePenalty K A M p ≤ R := by
    dsimp only [R, carrierHatBasePenalty]
    linarith
  change (3 / 4 : ℝ) * t - carrierHatBasePenalty K A M p ≤ max 0 R
  exact hraw.trans (le_max_right 0 R)

theorem activeFeatureHat_carrierEscape_cone
    (L : ℝ) (w : Point 4) (b M B : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb : ℝ)
    (z x : Point 4) (t : ℝ)
    (ht : 0 ≤ t)
    (hQ : (3 / 4 : ℝ) ≤ carrierEscapeFeature L z x)
    (hh : carrierEscapeGerm z x ≤ -(3 / 4 : ℝ))
    (hslab : |B * jetProbe w b x| ≤ (1 / 8 : ℝ)) :
    (3 / 4 : ℝ) * t - carrierHatBasePenalty
        (coreFeatureCorrection L k kb x)
        (affineCorrection a ab x) M (jetProbe w b x) ≤
      activeFeatureHat L w b (M + t * B)
        (carrierEscapeSlope a t) (carrierEscapeAffineBias ab t z)
        (carrierEscapeCoreCoeffs k t) (carrierEscapeCoreBias L kb t z) x := by
  rw [activeFeatureHat, coreFeatureCorrection_carrierEscape,
    affineCorrection_carrierEscape]
  exact carrier_hat_scalar_cone
    (coreFeatureCorrection L k kb x) (affineCorrection a ab x)
    M (jetProbe w b x) B (carrierEscapeFeature L z x)
    (carrierEscapeGerm z x) t ht hQ hh hslab

def carrierHatConeRegion
    (L : ℝ) (w : Point 4) (b M B : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb C : ℝ)
    (z : Point 4) : Set (Point 4) :=
  {x | (3 / 4 : ℝ) < carrierEscapeFeature L z x ∧
    carrierEscapeGerm z x < -(3 / 4 : ℝ) ∧
    |B * jetProbe w b x| < (1 / 8 : ℝ) ∧
    carrierHatBasePenalty
      (coreFeatureCorrection L k kb x)
      (affineCorrection a ab x) M (jetProbe w b x) < C}

theorem continuous_carrierEscapeFeature (L : ℝ) (z : Point 4) :
    Continuous (carrierEscapeFeature L z) := by
  exact ((continuous_relu.comp ((continuous_apply 1).sub continuous_const)).sub
    continuous_const).add
    ((continuous_relu.comp ((continuous_apply 3).sub continuous_const)).sub
      continuous_const)

theorem continuous_carrierEscapeGerm (z : Point 4) :
    Continuous (carrierEscapeGerm z) := by
  exact ((continuous_apply 1).sub continuous_const).add
    ((continuous_apply 3).sub continuous_const)

theorem continuous_carrierHatBasePenalty
    (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb : ℝ) :
    Continuous (fun x => carrierHatBasePenalty
      (coreFeatureCorrection L k kb x)
      (affineCorrection a ab x) M (jetProbe w b x)) := by
  have hK : Continuous (coreFeatureCorrection L k kb) := by
    exact (((continuous_const.mul (continuous_relu.comp
      ((continuous_apply 0).sub (continuous_apply 1)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 1).sub continuous_const)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 2).sub (continuous_apply 3))))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 3).sub continuous_const))) |>.add continuous_const
  have hA : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  have hp : Continuous (jetProbe w b) := continuous_jetProbe w b
  exact ((continuous_const.add hK).abs.add
    (continuous_relu.comp
      ((continuous_const.add (continuous_const.mul hp)).add hA))).add
    (continuous_relu.comp
      ((continuous_const.sub (continuous_const.mul hp)).add hA))

theorem isOpen_carrierHatConeRegion
    (L : ℝ) (w : Point 4) (b M B : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb C : ℝ)
    (z : Point 4) :
    IsOpen (carrierHatConeRegion L w b M B a ab k kb C z) := by
  exact (isOpen_lt continuous_const (continuous_carrierEscapeFeature L z)).and
    ((isOpen_lt (continuous_carrierEscapeGerm z) continuous_const).and
      ((isOpen_lt (continuous_const.mul (continuous_jetProbe w b)).abs
        continuous_const).and
      (isOpen_lt
        (continuous_carrierHatBasePenalty L w b M a ab k kb)
        continuous_const)))

theorem activeFeatureHat_carrierEscape_cone_on_region
    (L : ℝ) (w : Point 4) (b M B : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb C : ℝ)
    (z x : Point 4) (t : ℝ)
    (ht : 0 ≤ t)
    (hx : x ∈ carrierHatConeRegion L w b M B a ab k kb C z) :
    (3 / 4 : ℝ) * t - C ≤
      activeFeatureHat L w b (M + t * B)
        (carrierEscapeSlope a t) (carrierEscapeAffineBias ab t z)
        (carrierEscapeCoreCoeffs k t) (carrierEscapeCoreBias L kb t z) x := by
  have hcone := activeFeatureHat_carrierEscape_cone
    L w b M B a ab k kb z x t ht hx.1.le hx.2.1.le hx.2.2.1.le
  linarith [hx.2.2.2]

#check @carrier_hat_scalar_cone
#check @activeFeatureHat_carrierEscape_cone
#check @isOpen_carrierHatConeRegion
#check @activeFeatureHat_carrierEscape_cone_on_region
#print axioms carrier_hat_scalar_cone
#print axioms activeFeatureHat_carrierEscape_cone
#print axioms activeFeatureHat_carrierEscape_cone_on_region

end MaxCaterpillar.FiniteSampleFiber
