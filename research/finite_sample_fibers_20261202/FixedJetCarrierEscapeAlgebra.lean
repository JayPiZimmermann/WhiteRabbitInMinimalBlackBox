import research.finite_sample_fibers_20261202.ActiveFeatureHatJetDoubleMax
import Mathlib.Tactic

/-!
# A two-carrier fixed-jet escape gauge

The two threshold carriers are affine at every input whose first and third
carrier coordinates lie above the common threshold.  Adding the same scalar
to their core coefficients, and half of their affine germ to each separator
gate, therefore leaves `core - 2 * affine` unchanged there.  Away from that
region the threshold curvature remains available for a large-risk escape.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

def carrierEscapeFeature (L : ℝ) (z x : Point 4) : ℝ :=
  (relu (x 1 - L) - relu (z 1 - L)) +
    (relu (x 3 - L) - relu (z 3 - L))

def carrierEscapeGerm (z x : Point 4) : ℝ :=
  (x 1 - z 1) + (x 3 - z 3)

def carrierEscapeSlope (a : Point 4) (t : ℝ) : Point 4 :=
  fun i => a i + if i = 1 ∨ i = 3 then t / 2 else 0

def carrierEscapeAffineBias (ab t : ℝ) (z : Point 4) : ℝ :=
  ab - (t / 2) * (z 1 + z 3)

def carrierEscapeCoreCoeffs (k : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  fun i => k i + if i = 1 ∨ i = 3 then t else 0

def carrierEscapeCoreBias (L kb t : ℝ) (z : Point 4) : ℝ :=
  kb - t * (relu (z 1 - L) + relu (z 3 - L))

theorem affineCorrection_carrierEscape
    (a : Point 4) (ab t : ℝ) (z x : Point 4) :
    affineCorrection (carrierEscapeSlope a t)
        (carrierEscapeAffineBias ab t z) x =
      affineCorrection a ab x + (t / 2) * carrierEscapeGerm z x := by
  simp only [affineCorrection, carrierEscapeSlope, carrierEscapeAffineBias,
    carrierEscapeGerm, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl,
    false_or, true_or]
  norm_num
  simp only [if_neg (show (0 : Fin 4) ≠ 3 by decide),
    if_neg (show ¬ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3) by decide)]
  ring

theorem coreFeatureCorrection_carrierEscape
    (L : ℝ) (k : Fin 4 → ℝ) (kb t : ℝ) (z x : Point 4) :
    coreFeatureCorrection L (carrierEscapeCoreCoeffs k t)
        (carrierEscapeCoreBias L kb t z) x =
      coreFeatureCorrection L k kb x + t * carrierEscapeFeature L z x := by
  simp only [coreFeatureCorrection, carrierEscapeCoreCoeffs,
    carrierEscapeCoreBias, carrierEscapeFeature,
    false_or, true_or]
  norm_num
  simp only [if_neg (show (0 : Fin 4) ≠ 3 by decide),
    if_neg (show ¬ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 3) by decide)]
  ring

theorem carrierEscapeFeature_eq_germ
    (L : ℝ) (z x : Point 4)
    (hz1 : L ≤ z 1) (hz3 : L ≤ z 3)
    (hx1 : L ≤ x 1) (hx3 : L ≤ x 3) :
    carrierEscapeFeature L z x = carrierEscapeGerm z x := by
  rw [carrierEscapeFeature, carrierEscapeGerm,
    relu_of_nonneg (sub_nonneg.mpr hx1),
    relu_of_nonneg (sub_nonneg.mpr hz1),
    relu_of_nonneg (sub_nonneg.mpr hx3),
    relu_of_nonneg (sub_nonneg.mpr hz3)]
  ring

theorem carrierEscape_preserves_core_minus_two_affine
    (L : ℝ) (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb t : ℝ)
    (z x : Point 4)
    (hz1 : L ≤ z 1) (hz3 : L ≤ z 3)
    (hx1 : L ≤ x 1) (hx3 : L ≤ x 3) :
    coreFeatureCorrection L (carrierEscapeCoreCoeffs k t)
          (carrierEscapeCoreBias L kb t z) x -
        2 * affineCorrection (carrierEscapeSlope a t)
          (carrierEscapeAffineBias ab t z) x =
      coreFeatureCorrection L k kb x - 2 * affineCorrection a ab x := by
  rw [coreFeatureCorrection_carrierEscape,
    affineCorrection_carrierEscape,
    carrierEscapeFeature_eq_germ L z x hz1 hz3 hx1 hx3]
  ring

theorem carrierEscape_corrections_at_query
    (L : ℝ) (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb t : ℝ)
    (z : Point 4)
    (ha : affineCorrection a ab z = 0)
    (hk : coreFeatureCorrection L k kb z = 0) :
    affineCorrection (carrierEscapeSlope a t)
          (carrierEscapeAffineBias ab t z) z = 0 ∧
      coreFeatureCorrection L (carrierEscapeCoreCoeffs k t)
          (carrierEscapeCoreBias L kb t z) z = 0 := by
  constructor
  · rw [affineCorrection_carrierEscape, ha]
    simp [carrierEscapeGerm]
  · rw [coreFeatureCorrection_carrierEscape, hk]
    simp [carrierEscapeFeature]

#check @carrierEscape_preserves_core_minus_two_affine
#print axioms carrierEscape_preserves_core_minus_two_affine

end MaxCaterpillar.FiniteSampleFiber
