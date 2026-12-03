import research.finite_sample_fibers_20261202.GaussianBadProbability
import research.finite_sample_fibers_20261202.Max63GlobalError

/-!
# A global affine slab of large standard-Gaussian error

The threshold baseline is everywhere above `MAX₄`.  For nonnegative localized
coefficients, this removes the coordinate lower-bound conditions used in
`GaussianBadRegion`: the full affine slab `|probe| < 1/2` has error at least
`c/2`.  Its positive Gaussian mass is fixed for the entire coefficient ray.

The mass and the certified ball radius still depend on the dataset and chosen
off-sample point.  This file does not claim a uniform lower bound over all
finite datasets or that the bad-error probability approaches one.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory Set ProbabilityTheory

def globalProbeSlab (w : Fin 4 → ℝ) (b : ℝ) : Set (Point 4) :=
  {x | |affineProbe w b x| < (1 : ℝ) / 2}

theorem isOpen_globalProbeSlab (w : Fin 4 → ℝ) (b : ℝ) :
    IsOpen (globalProbeSlab w b) := by
  exact isOpen_lt (continuous_affineProbe w b).abs continuous_const

theorem center_mem_globalProbeSlab (w : Fin 4 → ℝ) (b : ℝ) (x₀ : Point 4)
    (hcenter : affineProbe w b x₀ = 0) :
    x₀ ∈ globalProbeSlab w b := by
  change |affineProbe w b x₀| < (1 : ℝ) / 2
  rw [hcenter, abs_zero]
  norm_num

theorem globalProbeSlab_disjoint_sample
    (sample : Finset (Point 4)) (w : Fin 4 → ℝ) (b : ℝ)
    (hsep : ∀ x ∈ sample, 1 ≤ |affineProbe w b x|) :
    Disjoint (↑sample : Set (Point 4)) (globalProbeSlab w b) := by
  rw [Set.disjoint_left]
  intro x hxS hxU
  have hle := hsep x hxS
  have hlt : |affineProbe w b x| < (1 : ℝ) / 2 := hxU
  linarith

/-- The full slab, without coordinate restrictions, has error at least `c/2`
for every nonnegative coefficient. -/
theorem localizedHatMax63_error_lower_on_globalSlab
    (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ) (hc : 0 ≤ c)
    (x : Point 4) (hx : x ∈ globalProbeSlab w b) :
    c / 2 ≤ |(localizedHatMax63 L w b c).eval x - Maximum 4 x| := by
  change |affineProbe w b x| < (1 : ℝ) / 2 at hx
  exact localizedHatMax63_abs_error_ge_half_on_slab L w b c hc x hx.le

/-- A fixed positive standard-Gaussian mass sees linearly growing error on
the nonnegative coefficient ray, while every finite observation remains fit. -/
theorem max63_standardGaussian_globalSlab_fixed_mass
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ → Network 4 6 3) (U : Set (Point 4)) (p : ENNReal),
      IsOpen U ∧ x₀ ∈ U ∧ Disjoint (↑sample : Set (Point 4)) U ∧
      p = standardGaussian 4 U ∧ 0 < p ∧
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      (∀ c, 0 ≤ c → U ⊆
        {x | c / 2 ≤ |(family c).eval x - Maximum 4 x|}) ∧
      ∀ c, 0 ≤ c → p ≤ standardGaussian 4
        {x | c / 2 ≤ |(family c).eval x - Maximum 4 x|} := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold sample
  obtain ⟨w, b, hcenter, hsep⟩ :=
    exists_affine_finite_point_separator sample x₀ hx₀
  let U : Set (Point 4) := globalProbeSlab w b
  have hxU : x₀ ∈ U := center_mem_globalProbeSlab w b x₀ hcenter
  refine ⟨localizedHatMax63 L w b, U, standardGaussian 4 U,
    isOpen_globalProbeSlab w b, hxU,
    globalProbeSlab_disjoint_sample sample w b hsep, rfl,
    (isOpen_globalProbeSlab w b).measure_pos (standardGaussian 4) ⟨x₀, hxU⟩,
    ?_, ?_, ?_⟩
  · intro c x hx
    rw [localizedHatMax63_agrees L w b c x (hsep x hx)]
    have h := hL x hx
    exact lowerThresholdMax63_eval_of_lower_bounds L x h.1 h.2
  · intro c hc x hx
    exact localizedHatMax63_error_lower_on_globalSlab L w b c hc x hx
  · intro c hc
    exact measure_mono fun x hx =>
      localizedHatMax63_error_lower_on_globalSlab L w b c hc x hx

/-- The fixed bad mass has a certified positive lower bound equal to a product
of four one-dimensional Gaussian interval probabilities. -/
theorem max63_standardGaussian_globalSlab_product_lower_bound
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ → Network 4 6 3) (U : Set (Point 4)) (r : ℝ),
      0 < r ∧ Metric.ball x₀ r ⊆ U ∧
      0 < ∏ i : Fin 4, gaussianReal 0 1 (Metric.ball (x₀ i) r) ∧
      (∏ i : Fin 4, gaussianReal 0 1 (Metric.ball (x₀ i) r)) ≤
        standardGaussian 4 U ∧
      (∀ c y, y ∈ sample → (family c).eval y = Maximum 4 y) ∧
      ∀ c, 0 ≤ c → U ⊆
        {y | c / 2 ≤ |(family c).eval y - Maximum 4 y|} := by
  obtain ⟨family, U, _, hUo, hxU, _, _, _, hfit, hpoint, _⟩ :=
    max63_standardGaussian_globalSlab_fixed_mass sample x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU)
  refine ⟨family, U, r, hr, hball, ?_, ?_, hfit, ?_⟩
  · rw [← standardGaussian_ball 4 x₀ hr]
    exact standardGaussian_ball_pos 4 x₀ hr
  · rw [← standardGaussian_ball 4 x₀ hr]
    exact measure_mono hball
  · exact hpoint

#check @globalProbeSlab
#check @localizedHatMax63_error_lower_on_globalSlab
#check @max63_standardGaussian_globalSlab_fixed_mass
#check @max63_standardGaussian_globalSlab_product_lower_bound
#print axioms localizedHatMax63_error_lower_on_globalSlab
#print axioms max63_standardGaussian_globalSlab_fixed_mass
#print axioms max63_standardGaussian_globalSlab_product_lower_bound

end MaxCaterpillar.FiniteSampleFiber
