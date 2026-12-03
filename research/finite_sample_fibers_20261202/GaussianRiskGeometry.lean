import research.finite_sample_fibers_20261202.FunctionFiberGaussianL2
import research.finite_sample_fibers_20261202.GaussianNetworkIntegrability
import research.finite_sample_fibers_20261202.FullSupportRisk

/-!
# Exact Gaussian-risk geometry of the localized MAX4 line

The risk along a localized-hat family is an exact quadratic polynomial.  Its
leading coefficient is the strictly positive squared Gaussian norm of the
hat.  This strengthens a one-sided unboundedness statement to an exact
description of every risk sublevel along the line.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open MeasureTheory Set Frontier

/-- The `L²(standardGaussian N)` pseudodistance associated with the checked
squared-distance functional. -/
noncomputable def gaussianL2Distance {N : ℕ}
    (f g : Point N → ℝ) : ℝ :=
  Real.sqrt (gaussianSquaredDistance f g)

/-- The localized-hat line is a scaled Euclidean isometry in Gaussian `L²`. -/
theorem localizedHatMax63_gaussianL2Distance
    (L : ℝ) (w : Fin 4 → ℝ) (b c d : ℝ) :
    gaussianL2Distance (localizedHatMax63 L w b c).eval
        (localizedHatMax63 L w b d).eval =
      Real.sqrt (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) *
        dist c d := by
  unfold gaussianL2Distance
  rw [localizedHatMax63_gaussianSquaredDistance]
  rw [Real.sqrt_mul (sq_nonneg (c - d)), Real.sqrt_sq_eq_abs]
  rw [Real.dist_eq]
  ring

/-- After quotienting all parameterizations that realize the same function,
every finite MAX4 sample fiber still contains a scaled isometric copy of the
real line in Gaussian `L²`. -/
theorem max63_gaussianL2_scaledIsometry_in_functionSampleFiber
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ →
          ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)))
        (scale : ℝ),
      0 < scale ∧ Function.Injective family ∧
      (∀ c d,
        gaussianL2Distance (classRealization (family c).val)
            (classRealization (family d).val) = scale * dist c d) := by
  obtain ⟨family, A, hA, hinj, hdist⟩ :=
    max63_gaussianL2_line_in_functionSampleFiber sample x₀ hx₀
  refine ⟨family, Real.sqrt A, Real.sqrt_pos.2 hA, hinj, ?_⟩
  intro c d
  unfold gaussianL2Distance
  rw [hdist c d, Real.sqrt_mul (sq_nonneg (c - d)), Real.sqrt_sq_eq_abs,
    Real.dist_eq]
  ring

/-- Exact quadratic formula for Gaussian squared risk along the localized-hat
line.  The linear coefficient is recovered from the risks at amplitudes `1`
and `-1`, avoiding any separate integrability assumption for a cross term. -/
theorem localizedHatMax63_gaussianRisk_quadratic
    (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ) :
    squaredRisk (standardGaussian 4) (localizedHatMax63 L w b c).eval
        (Maximum 4) =
      c ^ 2 * (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) +
      (c / 2) *
        (squaredRisk (standardGaussian 4) (localizedHatMax63 L w b 1).eval
            (Maximum 4) -
          squaredRisk (standardGaussian 4) (localizedHatMax63 L w b (-1)).eval
            (Maximum 4)) +
      squaredRisk (standardGaussian 4) (localizedHatMax63 L w b 0).eval
        (Maximum 4) := by
  let q : ℝ → Point 4 → ℝ := fun d x =>
    ((localizedHatMax63 L w b d).eval x - Maximum 4 x) ^ 2
  have hq (d : ℝ) : Integrable (q d) (standardGaussian 4) :=
    Network.integrable_sq_error_maximum_standardGaussian
      (localizedHatMax63 L w b d)
  have hh : Integrable (fun x => (localizedHat w b x) ^ 2)
      (standardGaussian 4) := integrable_localizedHat_sq w b
  have hpoint : ∀ x,
      q c x =
        c ^ 2 * (localizedHat w b x) ^ 2 +
        ((c / 2) * (q 1 x - q (-1) x) + q 0 x) := by
    intro x
    dsimp only [q]
    rw [localizedHatMax63_eval, localizedHatMax63_eval,
      localizedHatMax63_eval, localizedHatMax63_eval]
    unfold localizedHat
    change (_ + c * localizedHat w b x - Maximum 4 x) ^ 2 = _
    unfold localizedHat
    ring
  unfold squaredRisk
  change (∫ x, q c x ∂standardGaussian 4) =
    c ^ 2 * (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) +
      (c / 2) * ((∫ x, q 1 x ∂standardGaussian 4) -
        (∫ x, q (-1) x ∂standardGaussian 4)) +
      (∫ x, q 0 x ∂standardGaussian 4)
  calc
    (∫ x, q c x ∂standardGaussian 4) =
        ∫ x, c ^ 2 * (localizedHat w b x) ^ 2 +
          ((c / 2) * (q 1 x - q (-1) x) + q 0 x) ∂standardGaussian 4 :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = _ := by
      have hcross : Integrable (fun x => (c / 2) * (q 1 x - q (-1) x))
          (standardGaussian 4) := ((hq 1).sub (hq (-1))).const_mul (c / 2)
      have houter := integral_add
        (μ := standardGaussian 4) (hh.const_mul (c ^ 2)) (hcross.add (hq 0))
      change (∫ x, c ^ 2 * (localizedHat w b x) ^ 2 +
          ((c / 2) * (q 1 x - q (-1) x) + q 0 x) ∂standardGaussian 4) =
        (∫ x, c ^ 2 * (localizedHat w b x) ^ 2 ∂standardGaussian 4) +
          ∫ x, (c / 2) * (q 1 x - q (-1) x) + q 0 x ∂standardGaussian 4
        at houter
      have hinner := integral_add (μ := standardGaussian 4) hcross (hq 0)
      change (∫ x, (c / 2) * (q 1 x - q (-1) x) + q 0 x
          ∂standardGaussian 4) =
        (∫ x, (c / 2) * (q 1 x - q (-1) x) ∂standardGaussian 4) +
          ∫ x, q 0 x ∂standardGaussian 4 at hinner
      rw [houter, hinner, integral_mul_left, integral_mul_left,
        integral_sub (hq 1) (hq (-1))]
      ring

/-- The quadratic coefficient can also be read exactly from the symmetric
second difference of the Gaussian risks. -/
theorem localizedHatMax63_gaussianRisk_secondDifference
    (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) :
    squaredRisk (standardGaussian 4) (localizedHatMax63 L w b 1).eval
          (Maximum 4) +
        squaredRisk (standardGaussian 4) (localizedHatMax63 L w b (-1)).eval
          (Maximum 4) -
        2 * squaredRisk (standardGaussian 4) (localizedHatMax63 L w b 0).eval
          (Maximum 4) =
      2 * (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) := by
  have hp := localizedHatMax63_gaussianRisk_quadratic L w b 1
  have hm := localizedHatMax63_gaussianRisk_quadratic L w b (-1)
  norm_num at hp hm ⊢
  linarith

/-- Every finite MAX4 sample admits, in the globally minimal `(6,3)`
architecture, an exact-interpolating line whose standard-Gaussian risk is a
quadratic polynomial with strictly positive leading coefficient. -/
theorem max63_finiteSample_exact_gaussianRisk_quadratic
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ → Network 4 6 3) (A B C : ℝ),
      0 < A ∧
      (∀ c, family c ∈ FiniteSampleSet sample (Maximum 4)) ∧
      (∀ c,
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) =
          A * c ^ 2 + B * c + C) := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold sample
  obtain ⟨w, b, hcenter, hsep⟩ :=
    exists_affine_finite_point_separator sample x₀ hx₀
  let family : ℝ → Network 4 6 3 := localizedHatMax63 L w b
  let A : ℝ := ∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4
  let B : ℝ :=
    (squaredRisk (standardGaussian 4) (family 1).eval (Maximum 4) -
      squaredRisk (standardGaussian 4) (family (-1)).eval (Maximum 4)) / 2
  let C : ℝ := squaredRisk (standardGaussian 4) (family 0).eval (Maximum 4)
  refine ⟨family, A, B, C,
    integral_localizedHat_sq_pos w b x₀ hcenter, ?_, ?_⟩
  · intro c x hx
    change (localizedHatMax63 L w b c).eval x = Maximum 4 x
    rw [localizedHatMax63_agrees L w b c x (hsep x hx)]
    have hl := hL x hx
    exact lowerThresholdMax63_eval_of_lower_bounds L x hl.1 hl.2
  · intro c
    have h := localizedHatMax63_gaussianRisk_quadratic L w b c
    dsimp only [family, A, B, C]
    rw [h]
    ring

/-- A real quadratic with positive leading coefficient has every sublevel
contained in a bounded interval.  The deliberately coarse radius avoids a
square root and is useful for later order-theoretic consumers. -/
theorem positiveQuadratic_sublevel_boundedInterval
    (A B C M : ℝ) (hA : 0 < A) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ c : ℝ, A * c ^ 2 + B * c + C ≤ M → |c| ≤ R := by
  let R : ℝ := max 1 ((|B| + |M| + |C| + 1) / A)
  refine ⟨R, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro c hc
  by_contra hnot
  have hRc : R < |c| := lt_of_not_ge hnot
  have hc1 : 1 < |c| := (le_max_left _ _).trans_lt hRc
  have hcoef : (|B| + |M| + |C| + 1) / A < |c| :=
    (le_max_right _ _).trans_lt hRc
  have hlarge : |B| + |M| + |C| + 1 < A * |c| := by
    simpa only [mul_comm] using (div_lt_iff hA).mp hcoef
  have hBc : B * c ≥ -(|B| * |c|) := by
    have habs : |B * c| = |B| * |c| := abs_mul B c
    nlinarith [neg_abs_le_self (B * c)]
  have hM : M ≤ |M| := le_abs_self M
  have hC : -|C| ≤ C := neg_abs_le_self C
  have hcpos : 0 < |c| := lt_trans zero_lt_one hc1
  have hmul := mul_lt_mul_of_pos_right hlarge hcpos
  have habssq : |c| * |c| = c ^ 2 := by
    rw [← sq, sq_abs, pow_two]
  rw [mul_assoc, habssq] at hmul
  have htailpos : 0 < |M| + |C| + 1 := by positivity
  have hgain := mul_lt_mul_of_pos_left hc1 htailpos
  have hMtail : M < (|M| + |C| + 1) * |c| - |C| := by
    linarith
  have hsplit :
      (|M| + |C| + 1) * |c| - |C| =
        (|B| + |M| + |C| + 1) * |c| - |B| * |c| - |C| := by
    ring
  have hlead :
      (|B| + |M| + |C| + 1) * |c| - |B| * |c| - |C| <
        A * c ^ 2 - |B| * |c| - |C| := by
    linarith
  have hfinish : A * c ^ 2 - |B| * |c| - |C| ≤
      A * c ^ 2 + B * c + C := by
    linarith
  have : M < A * c ^ 2 + B * c + C := by
    rw [hsplit] at hMtail
    exact hMtail.trans (hlead.trans_le hfinish)
  linarith

/-- Exact fiber geometry plus positive leading coefficient gives bounded
Gaussian-risk sublevels along the same minimal-architecture interpolation
line. -/
theorem max63_finiteSample_gaussianRisk_sublevels_bounded
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (family : ℝ → Network 4 6 3) (A B C : ℝ),
      0 < A ∧
      (∀ c, family c ∈ FiniteSampleSet sample (Maximum 4)) ∧
      (∀ c,
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) =
          A * c ^ 2 + B * c + C) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ c : ℝ,
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) ≤ M →
          |c| ≤ R) := by
  obtain ⟨family, A, B, C, hA, hfit, hrisk⟩ :=
    max63_finiteSample_exact_gaussianRisk_quadratic sample x₀ hx₀
  refine ⟨family, A, B, C, hA, hfit, hrisk, ?_⟩
  intro M
  obtain ⟨R, hR, hsub⟩ := positiveQuadratic_sublevel_boundedInterval A B C M hA
  refine ⟨R, hR, ?_⟩
  intro c hc
  exact hsub c (by simpa only [← hrisk c] using hc)

#check @localizedHatMax63_gaussianRisk_quadratic
#check @localizedHatMax63_gaussianRisk_secondDifference
#check @max63_finiteSample_exact_gaussianRisk_quadratic
#check @positiveQuadratic_sublevel_boundedInterval
#check @max63_finiteSample_gaussianRisk_sublevels_bounded
#check @gaussianL2Distance
#check @localizedHatMax63_gaussianL2Distance
#check @max63_gaussianL2_scaledIsometry_in_functionSampleFiber

#print axioms localizedHatMax63_gaussianRisk_quadratic
#print axioms localizedHatMax63_gaussianRisk_secondDifference
#print axioms max63_finiteSample_exact_gaussianRisk_quadratic
#print axioms positiveQuadratic_sublevel_boundedInterval
#print axioms max63_finiteSample_gaussianRisk_sublevels_bounded
#print axioms localizedHatMax63_gaussianL2Distance
#print axioms max63_gaussianL2_scaledIsometry_in_functionSampleFiber

end MaxCaterpillar.FiniteSampleFiber
