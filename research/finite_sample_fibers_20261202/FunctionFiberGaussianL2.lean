import research.finite_sample_fibers_20261202.FunctionFiberTopology
import research.finite_sample_fibers_20261202.GaussianGlobalSlab

/-!
# Gaussian L2 separation inside the function-level sample fiber

The localized-hat line remains a genuine unbounded line when functions are
compared by squared `L²` distance under independent standard Gaussian inputs.
This file proves an exact distance formula; it does not install a global
metric-space instance on the entire realization quotient.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory Set Frontier

/-- Squared `L²(standardGaussian N)` distance. -/
noncomputable def gaussianSquaredDistance {N : ℕ}
    (f g : Point N → ℝ) : ℝ :=
  ∫ x, (f x - g x) ^ 2 ∂standardGaussian N

/-- The bounded localized hat used by the finite-data perturbation. -/
noncomputable def localizedHat (w : Fin 4 → ℝ) (b : ℝ) (x : Point 4) : ℝ :=
  relu (1 - |affineProbe w b x|)

theorem continuous_localizedHat (w : Fin 4 → ℝ) (b : ℝ) :
    Continuous (localizedHat w b) := by
  exact continuous_relu.comp (continuous_const.sub (continuous_affineProbe w b).abs)

theorem localizedHat_nonneg (w : Fin 4 → ℝ) (b : ℝ) (x : Point 4) :
    0 ≤ localizedHat w b x := relu_nonneg _

theorem localizedHat_le_one (w : Fin 4 → ℝ) (b : ℝ) (x : Point 4) :
    localizedHat w b x ≤ 1 := by
  unfold localizedHat relu
  exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

theorem integrable_localizedHat_sq (w : Fin 4 → ℝ) (b : ℝ) :
    Integrable (fun x => (localizedHat w b x) ^ 2) (standardGaussian 4) := by
  apply Integrable.mono (integrable_const (1 : ℝ))
  · exact (continuous_localizedHat w b).pow 2 |>.aestronglyMeasurable
  · filter_upwards with x
    have h0 := localizedHat_nonneg w b x
    have h1 := localizedHat_le_one w b x
    have hsq : localizedHat w b x ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self h0 h1]
    simpa only [Real.norm_eq_abs, abs_sq, abs_one] using hsq

/-- The squared Gaussian norm of a separator hat is strictly positive because
the hat is nonzero on an open slab of positive Gaussian probability. -/
theorem integral_localizedHat_sq_pos (w : Fin 4 → ℝ) (b : ℝ)
    (x₀ : Point 4) (hcenter : affineProbe w b x₀ = 0) :
    0 < ∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4 := by
  rw [integral_pos_iff_support_of_nonneg
    (fun x => sq_nonneg (localizedHat w b x)) (integrable_localizedHat_sq w b)]
  have hx : x₀ ∈ globalProbeSlab w b :=
    center_mem_globalProbeSlab w b x₀ hcenter
  have hpos : 0 < standardGaussian 4 (globalProbeSlab w b) :=
    (isOpen_globalProbeSlab w b).measure_pos (standardGaussian 4) ⟨x₀, hx⟩
  apply hpos.trans_le
  apply measure_mono
  intro x hxslab
  change (localizedHat w b x) ^ 2 ≠ 0
  have hlt : |affineProbe w b x| < (1 : ℝ) / 2 := hxslab
  have hh : 0 < localizedHat w b x := by
    rw [localizedHat, relu_of_nonneg (by linarith : 0 ≤ 1 - |affineProbe w b x|)]
    linarith
  exact pow_ne_zero 2 hh.ne'

/-- Exact Gaussian squared-distance formula for one localized-hat family. -/
theorem localizedHatMax63_gaussianSquaredDistance
    (L : ℝ) (w : Fin 4 → ℝ) (b c d : ℝ) :
    gaussianSquaredDistance (localizedHatMax63 L w b c).eval
        (localizedHatMax63 L w b d).eval =
      (c - d) ^ 2 *
        (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) := by
  unfold gaussianSquaredDistance
  have hpoint : ∀ x,
      ((localizedHatMax63 L w b c).eval x -
          (localizedHatMax63 L w b d).eval x) ^ 2 =
        (c - d) ^ 2 * (localizedHat w b x) ^ 2 := by
    intro x
    rw [localizedHatMax63_eval, localizedHatMax63_eval]
    change (_ + c * localizedHat w b x - (_ + d * localizedHat w b x)) ^ 2 = _
    ring
  simp_rw [hpoint]
  exact integral_mul_left _ _

/-- Every finite Max4 `(6,3)` sample fiber contains a quotient-level real
line whose Gaussian squared distances are exactly a positive multiple of
Euclidean squared distance.  In particular this functional line is unbounded
in Gaussian `L²`, after all function-preserving parameter symmetries have been
quotiented out. -/
theorem max63_gaussianL2_line_in_functionSampleFiber
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ →
          ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)))
        (A : ℝ),
      0 < A ∧ Function.Injective family ∧
      (∀ c d,
        gaussianSquaredDistance (classRealization (family c).val)
            (classRealization (family d).val) = (c - d) ^ 2 * A) := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold sample
  obtain ⟨w, b, hcenter, hsep⟩ :=
    exists_affine_finite_point_separator sample x₀ hx₀
  let nets : ℝ → Network 4 6 3 := localizedHatMax63 L w b
  have hfit : ∀ c x, x ∈ sample → (nets c).eval x = Maximum 4 x := by
    intro c x hx
    rw [localizedHatMax63_agrees L w b c x (hsep x hx)]
    have hl := hL x hx
    exact lowerThresholdMax63_eval_of_lower_bounds L x hl.1 hl.2
  let family : ℝ →
      ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)) :=
    fun c => ⟨realizationClass (nets c), hfit c⟩
  let A : ℝ := ∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4
  refine ⟨family, A, integral_localizedHat_sq_pos w b x₀ hcenter, ?_, ?_⟩
  · intro c d hcd
    have heval := congrArg (fun q => classEval q.val x₀) hcd
    change (nets c).eval x₀ = (nets d).eval x₀ at heval
    rw [localizedHatMax63_at_center L w b c x₀ hcenter,
      localizedHatMax63_at_center L w b d x₀ hcenter] at heval
    linarith
  · intro c d
    change gaussianSquaredDistance (nets c).eval (nets d).eval = (c - d) ^ 2 * A
    exact localizedHatMax63_gaussianSquaredDistance L w b c d

#check @gaussianSquaredDistance
#check @integrable_localizedHat_sq
#check @integral_localizedHat_sq_pos
#check @localizedHatMax63_gaussianSquaredDistance
#check @max63_gaussianL2_line_in_functionSampleFiber

#print axioms integrable_localizedHat_sq
#print axioms integral_localizedHat_sq_pos
#print axioms localizedHatMax63_gaussianSquaredDistance
#print axioms max63_gaussianL2_line_in_functionSampleFiber

end MaxCaterpillar.FiniteSampleFiber
