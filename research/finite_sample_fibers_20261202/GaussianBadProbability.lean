import research.finite_sample_fibers_20261202.GaussianBadRegion
import research.finite_sample_fibers_20261202.GaussianMeasure

/-!
# Standard-Gaussian probability of large finite-sample error

This file instantiates the full-support bad-region theorem with independent
standard normal coordinates.  For each finite dataset and chosen unsampled
point, one fixed positive Gaussian probability `p` works for the entire
one-parameter family: error at least `|c|/2` occurs with probability at least
`p`.  The value of `p` may depend on the dataset and chosen point.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open MeasureTheory Set

/-- A fixed positive standard-Gaussian mass sees an error growing linearly in
the perturbation coefficient, while the finite MAX dataset remains fit. -/
theorem max63_standardGaussian_fixed_mass_linear_error
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ → Network 4 6 3) (p : ENNReal),
      0 < p ∧
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      ∀ c, p ≤ standardGaussian 4
        {x | |c| / 2 ≤ |(family c).eval x - Maximum 4 x|} := by
  obtain ⟨L, w, b, U, hUo, hxU, _, hfit, herr⟩ :=
    max63_exists_open_badRegion sample x₀ hx₀
  refine ⟨localizedHatMax63 L w b, standardGaussian 4 U,
    hUo.measure_pos (standardGaussian 4) ⟨x₀, hxU⟩, hfit, ?_⟩
  intro c
  exact measure_mono (fun x hx => herr c x hx)

/-- For every nonnegative error threshold, some exact finite-data interpolant
exceeds that threshold on a set of strictly positive standard-Gaussian
probability. -/
theorem max63_standardGaussian_largeError_positive_probability
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ net : Network 4 6 3,
      (∀ x ∈ sample, net.eval x = Maximum 4 x) ∧
      0 < standardGaussian 4
        {x | a < |net.eval x - Maximum 4 x|} := by
  obtain ⟨family, p, hp, hfit, hprob⟩ :=
    max63_standardGaussian_fixed_mass_linear_error sample x₀ hx₀
  let c : ℝ := 2 * a + 1
  refine ⟨family c, hfit c, ?_⟩
  have hcpos : 0 < c := by dsimp only [c]; linarith
  have hac : a < |c| / 2 := by
    rw [abs_of_pos hcpos]
    dsimp only [c]
    linarith
  have hsub :
      {x | |c| / 2 ≤ |(family c).eval x - Maximum 4 x|} ⊆
        {x | a < |(family c).eval x - Maximum 4 x|} := by
    intro x hx
    exact hac.trans_le hx
  exact hp.trans_le ((hprob c).trans (measure_mono hsub))

#check @max63_standardGaussian_fixed_mass_linear_error
#check @max63_standardGaussian_largeError_positive_probability
#print axioms max63_standardGaussian_fixed_mass_linear_error
#print axioms max63_standardGaussian_largeError_positive_probability

end MaxCaterpillar.FiniteSampleFiber
