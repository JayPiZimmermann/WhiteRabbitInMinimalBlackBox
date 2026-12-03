import research.finite_sample_fibers_20261202.GaussianBadRegion
import research.finite_sample_fibers_20261202.GaussianMeasure
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic

/-!
Population-risk consequences of a localized functional degree of freedom.

The generic statements deliberately assume integrability.  The Bochner
integral is defined to be zero for a non-integrable integrand, so omitting
that hypothesis would make a population-risk lower bound false as a Lean
statement.  Full support is used only in the concrete localized-hat theorem,
to turn a nonempty open region into one of positive measure.
-/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open MeasureTheory Set Frontier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Expected squared prediction error with respect to `μ`. -/
noncomputable def squaredRisk (μ : Measure X) (prediction target : X → ℝ) : ℝ :=
  ∫ x, (prediction x - target x) ^ 2 ∂μ

/-- A pointwise squared-error lower bound on a measurable region gives the
corresponding population-risk lower bound.  Finiteness of `μ` makes the
constant comparison function integrable. -/
theorem squaredRisk_lower_bound_on [IsFiniteMeasure μ]
    {prediction target : X → ℝ} {U : Set X} {a : ℝ}
    (hU : MeasurableSet U)
    (hrisk : Integrable (fun x ↦ (prediction x - target x) ^ 2) μ)
    (hbound : ∀ x ∈ U, a ≤ (prediction x - target x) ^ 2) :
    a * (μ U).toReal ≤ squaredRisk μ prediction target := by
  rw [squaredRisk]
  calc
    a * (μ U).toReal = ∫ _ in U, a ∂μ := by
      rw [set_integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ ∫ x in U, (prediction x - target x) ^ 2 ∂μ := by
      apply set_integral_mono_on (integrable_const a).integrableOn
        hrisk.integrableOn hU
      exact hbound
    _ ≤ ∫ x, (prediction x - target x) ^ 2 ∂μ := by
      apply integral_mono_measure Measure.restrict_le_self
      · exact Filter.eventually_of_forall fun x ↦ sq_nonneg _
      · exact hrisk

/-- If the residual of a one-parameter family is `c * hat` on `U`, and the
absolute value of `hat` is uniformly at least `η` there, then squared risk is
at least `(cη)² μ(U)`. -/
theorem squaredRisk_residual_line_lower_bound [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target hat : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hη : 0 ≤ η)
    (hhat : ∀ x ∈ U, η ≤ |hat x|)
    (hresidual : ∀ c x, x ∈ U → family c x - target x = c * hat x)
    (hrisk : ∀ c, Integrable (fun x ↦ (family c x - target x) ^ 2) μ)
    (c : ℝ) :
    (c * η) ^ 2 * (μ U).toReal ≤ squaredRisk μ (family c) target := by
  apply squaredRisk_lower_bound_on hU (hrisk c)
  intro x hx
  rw [hresidual c x hx]
  apply sq_le_sq.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (hhat x hx) (abs_nonneg c)

/-- Under positive mass of `U` and a genuinely nonzero local direction, the
one-parameter squared-risk family has no finite upper bound. -/
theorem squaredRisk_residual_line_not_bddAbove [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target hat : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hμU : 0 < μ U)
    (hη : 0 < η)
    (hhat : ∀ x ∈ U, η ≤ |hat x|)
    (hresidual : ∀ c x, x ∈ U → family c x - target x = c * hat x)
    (hrisk : ∀ c, Integrable (fun x ↦ (family c x - target x) ^ 2) μ) :
    ¬ BddAbove (Set.range fun c ↦ squaredRisk μ (family c) target) := by
  let A : ℝ := η ^ 2 * (μ U).toReal
  have hμUreal : 0 < (μ U).toReal :=
    ENNReal.toReal_pos hμU.ne' (measure_ne_top μ U)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, max 1 (B / A) < c := exists_gt _
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hcBA : B / A < c := (le_max_right _ _).trans_lt hc
  have hBcA : B < c * A := (div_lt_iff hA).mp hcBA
  have hcsq : c < c ^ 2 := by nlinarith
  have hlower := squaredRisk_residual_line_lower_bound hU hη.le hhat
    hresidual hrisk c
  have hupper : squaredRisk μ (family c) target ≤ B := hB ⟨c, rfl⟩
  have hform : (c * η) ^ 2 * (μ U).toReal = A * c ^ 2 := by
    dsimp [A]
    ring
  rw [hform] at hlower
  nlinarith

/-- Absolute-error version of the same quadratic risk lower bound. -/
theorem squaredRisk_error_cone_lower_bound [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hη : 0 ≤ η)
    (herror : ∀ c x, x ∈ U → |c| * η ≤ |family c x - target x|)
    (hrisk : ∀ c, Integrable (fun x ↦ (family c x - target x) ^ 2) μ)
    (c : ℝ) :
    (c * η) ^ 2 * (μ U).toReal ≤ squaredRisk μ (family c) target := by
  apply squaredRisk_lower_bound_on hU (hrisk c)
  intro x hx
  apply sq_le_sq.mpr
  simpa only [abs_mul, abs_of_nonneg hη] using herror c x hx

/-- A positive-mass conical error region makes the real-valued expected
squared risks unbounded, provided every displayed risk is integrable. -/
theorem squaredRisk_error_cone_not_bddAbove [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hμU : 0 < μ U)
    (hη : 0 < η)
    (herror : ∀ c x, x ∈ U → |c| * η ≤ |family c x - target x|)
    (hrisk : ∀ c, Integrable (fun x ↦ (family c x - target x) ^ 2) μ) :
    ¬ BddAbove (Set.range fun c ↦ squaredRisk μ (family c) target) := by
  let A : ℝ := η ^ 2 * (μ U).toReal
  have hμUreal : 0 < (μ U).toReal :=
    ENNReal.toReal_pos hμU.ne' (measure_ne_top μ U)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, max 1 (B / A) < c := exists_gt _
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hcBA : B / A < c := (le_max_right _ _).trans_lt hc
  have hBcA : B < c * A := (div_lt_iff hA).mp hcBA
  have hcsq : c < c ^ 2 := by nlinarith
  have hlower := squaredRisk_error_cone_lower_bound hU hη.le herror hrisk c
  have hupper : squaredRisk μ (family c) target ≤ B := hB ⟨c, rfl⟩
  have hform : (c * η) ^ 2 * (μ U).toReal = A * c ^ 2 := by
    dsimp [A]
    ring
  rw [hform] at hlower
  nlinarith

/-- The extended-nonnegative expected squared error.  Unlike the Bochner
integral above, this remains mathematically meaningful without an
integrability hypothesis: its value may be `∞`. -/
noncomputable def extendedSquaredRisk (μ : Measure X)
    (prediction target : X → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal ((prediction x - target x) ^ 2) ∂μ

/-- A local lower bound for extended squared risk.  No measurability or
integrability premise on the prediction is needed for this monotonicity
statement. -/
theorem extendedSquaredRisk_lower_bound_on
    {prediction target : X → ℝ} {U : Set X} {a : ℝ}
    (hU : MeasurableSet U)
    (hbound : ∀ x ∈ U, a ≤ (prediction x - target x) ^ 2) :
    ENNReal.ofReal a * μ U ≤ extendedSquaredRisk μ prediction target := by
  rw [extendedSquaredRisk]
  calc
    ENNReal.ofReal a * μ U = ∫⁻ _ in U, ENNReal.ofReal a ∂μ := by
      rw [set_lintegral_const]
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ((prediction x - target x) ^ 2) ∂μ := by
      apply set_lintegral_mono' hU
      intro x hx
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal ((prediction x - target x) ^ 2) ∂μ :=
      set_lintegral_le_lintegral U _

/-- A conical absolute-error lower bound gives a quadratic lower bound for
extended squared risk. -/
theorem extendedSquaredRisk_error_cone_lower_bound
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hη : 0 ≤ η)
    (herror : ∀ c x, x ∈ U → |c| * η ≤ |family c x - target x|)
    (c : ℝ) :
    ENNReal.ofReal ((c * η) ^ 2) * μ U ≤
      extendedSquaredRisk μ (family c) target := by
  apply extendedSquaredRisk_lower_bound_on hU
  intro x hx
  apply sq_le_sq.mpr
  simpa only [abs_mul, abs_of_nonneg hη] using herror c x hx

/-- If the conical error region has positive finite mass, extended squared
risk exceeds every prescribed finite real threshold along the family. -/
theorem extendedSquaredRisk_error_cone_unbounded [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η : ℝ}
    (hU : MeasurableSet U)
    (hμU : 0 < μ U)
    (hη : 0 < η)
    (herror : ∀ c x, x ∈ U → |c| * η ≤ |family c x - target x|) :
    ∀ R : ℝ, ∃ c : ℝ,
      ENNReal.ofReal R < extendedSquaredRisk μ (family c) target := by
  intro R
  let A : ℝ := η ^ 2 * (μ U).toReal
  have hμUtop : μ U ≠ ⊤ := measure_ne_top μ U
  have hμUreal : 0 < (μ U).toReal := ENNReal.toReal_pos hμU.ne' hμUtop
  have hA : 0 < A := by
    dsimp [A]
    positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, max 1 (R / A) < c := exists_gt _
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hcRA : R / A < c := (le_max_right _ _).trans_lt hc
  have hRcA : R < c * A := (div_lt_iff hA).mp hcRA
  have hcsq : c < c ^ 2 := by nlinarith
  have hRc2A : R < c ^ 2 * A :=
    hRcA.trans (mul_lt_mul_of_pos_right hcsq hA)
  have hreal : R < (c * η) ^ 2 * (μ U).toReal := by
    calc
      R < c ^ 2 * A := hRc2A
      _ = (c * η) ^ 2 * (μ U).toReal := by dsimp [A]; ring
  have hpos : 0 < (c * η) ^ 2 * (μ U).toReal := by positivity
  have hENN : ENNReal.ofReal R <
      ENNReal.ofReal ((c * η) ^ 2 * (μ U).toReal) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hreal
  have hrewrite : ENNReal.ofReal ((c * η) ^ 2 * (μ U).toReal) =
      ENNReal.ofReal ((c * η) ^ 2) * μ U := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hμUtop]
  refine ⟨c, hENN.trans_le ?_⟩
  rw [hrewrite]
  exact extendedSquaredRisk_error_cone_lower_bound hU hη.le herror c

/-- For every finite MAX-labelled design, the standard Gaussian extended
squared risk of fitting biased `(6,3)` networks is unbounded.  The same
positive-measure open region works for all parameter values `c`. -/
theorem max63_standardGaussian_extendedSquaredRisk_unbounded
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      ∀ R : ℝ, ∃ c : ℝ,
        ENNReal.ofReal R <
          extendedSquaredRisk (standardGaussian 4) (family c).eval (Maximum 4) := by
  obtain ⟨L, w, b, U, hUo, hxU, _, hfit, herror⟩ :=
    max63_exists_open_badRegion sample x₀ hx₀
  let family : ℝ → Network 4 6 3 := localizedHatMax63 L w b
  refine ⟨family, hfit, ?_⟩
  apply extendedSquaredRisk_error_cone_unbounded hUo.measurableSet
    (standardGaussian_open_pos 4 U hUo ⟨x₀, hxU⟩) (by norm_num : (0 : ℝ) < 1 / 2)
  intro c x hx
  have h := herror c x hx
  dsimp only [family]
  nlinarith

/-- Real-valued Gaussian MSE counterpart.  The implication keeps the exact
integrability obligation visible; a Gaussian moment module can discharge it
without changing the geometric argument. -/
theorem max63_standardGaussian_squaredRisk_unbounded_of_integrable
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      ((∀ c, Integrable
          (fun x ↦ ((family c).eval x - Maximum 4 x) ^ 2)
          (standardGaussian 4)) →
        ¬ BddAbove (Set.range fun c ↦
          squaredRisk (standardGaussian 4) (family c).eval (Maximum 4))) := by
  obtain ⟨L, w, b, U, hUo, hxU, _, hfit, herror⟩ :=
    max63_exists_open_badRegion sample x₀ hx₀
  let family : ℝ → Network 4 6 3 := localizedHatMax63 L w b
  refine ⟨family, hfit, ?_⟩
  intro hrisk
  apply squaredRisk_error_cone_not_bddAbove hUo.measurableSet
    (standardGaussian_open_pos 4 U hUo ⟨x₀, hxU⟩) (by norm_num : (0 : ℝ) < 1 / 2)
    (hrisk := hrisk)
  intro c x hx
  have h := herror c x hx
  dsimp only [family]
  nlinarith

#check @squaredRisk_lower_bound_on
#check @squaredRisk_residual_line_lower_bound
#check @squaredRisk_residual_line_not_bddAbove
#check @extendedSquaredRisk_lower_bound_on
#check @extendedSquaredRisk_error_cone_unbounded
#check @max63_standardGaussian_extendedSquaredRisk_unbounded
#check @max63_standardGaussian_squaredRisk_unbounded_of_integrable
#print axioms squaredRisk_residual_line_not_bddAbove
#print axioms extendedSquaredRisk_error_cone_unbounded
#print axioms max63_standardGaussian_extendedSquaredRisk_unbounded
#print axioms max63_standardGaussian_squaredRisk_unbounded_of_integrable

end MaxCaterpillar.FiniteSampleFiber
