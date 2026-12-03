import research.finite_sample_fibers_20261202.Max63LocalizedHat

/-! The finite-data baseline overestimates MAX globally. Positive localized
perturbations therefore cannot cancel against baseline error, which is useful
for Gaussian error-probability and mean-squared-error lower bounds. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber
open Frontier

theorem maximum_le_lowerThresholdMax63 (L : ℝ) (x : Point 4) :
    Maximum 4 x ≤ (lowerThresholdMax63 L).eval x := by
  rw [lowerThresholdMax63_eval, Maximum_four, ← max_add_add_right]
  apply max_le_max
  · have hh := relu_sub_add (x 1) (x 0)
    rw [max_comm] at hh
    have hb : x 1 - L ≤ relu (x 1 - L) := le_max_right _ _
    linarith
  · have hh := relu_sub_add (x 3) (x 2)
    rw [max_comm] at hh
    have hb : x 3 - L ≤ relu (x 3 - L) := le_max_right _ _
    linarith

theorem localizedHatMax63_error_ge (L : ℝ) (w : Fin 4 → ℝ)
    (b c : ℝ) (x : Point 4) :
    c * relu (1 - |affineProbe w b x|) ≤
      (localizedHatMax63 L w b c).eval x - Maximum 4 x := by
  rw [localizedHatMax63_eval]
  have h := maximum_le_lowerThresholdMax63 L x
  linarith

theorem localizedHatMax63_abs_error_ge (L : ℝ) (w : Fin 4 → ℝ)
    (b c : ℝ) (x : Point 4) :
    c * relu (1 - |affineProbe w b x|) ≤
      |(localizedHatMax63 L w b c).eval x - Maximum 4 x| :=
  (localizedHatMax63_error_ge L w b c x).trans (le_abs_self _)

/-- A fixed affine slab has uniformly large error as c grows; its definition
is independent of c. Its Gaussian probability is handled separately. -/
theorem localizedHatMax63_abs_error_ge_half_on_slab (L : ℝ) (w : Fin 4 → ℝ)
    (b c : ℝ) (hc : 0 ≤ c) (x : Point 4)
    (hx : |affineProbe w b x| ≤ 1 / 2) :
    c / 2 ≤ |(localizedHatMax63 L w b c).eval x - Maximum 4 x| := by
  have hh : (1 / 2 : ℝ) ≤ relu (1 - |affineProbe w b x|) := by
    have hp : 1 - |affineProbe w b x| ≤ relu (1 - |affineProbe w b x|) :=
      le_max_right _ _
    linarith
  have hm := mul_le_mul_of_nonneg_left hh hc
  have he := localizedHatMax63_abs_error_ge L w b c x
  nlinarith only [hm, he]

#check @maximum_le_lowerThresholdMax63
#check @localizedHatMax63_error_ge
#check @localizedHatMax63_abs_error_ge_half_on_slab
#print axioms maximum_le_lowerThresholdMax63
#print axioms localizedHatMax63_error_ge
#print axioms localizedHatMax63_abs_error_ge_half_on_slab

end MaxCaterpillar.FiniteSampleFiber
