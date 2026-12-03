import research.finite_sample_fibers_20261202.FullSupportRisk
import Mathlib.Tactic

/-!
# Population-risk escape from an affine error cone

This module isolates the measure-theoretic conclusion needed when a network
family only satisfies a lower bound of the form `|t| * η - C` on one fixed
positive-mass region.  Unlike `squaredRisk_error_cone_not_bddAbove`, the
estimate permits a fixed additive loss.  This is useful for deformations whose
moving coefficient eventually dominates a fixed background network.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A nonnegative affine absolute-error lower bound on a measurable region
gives the corresponding quadratic population-risk lower bound. -/
theorem squaredRisk_affine_error_cone_lower_bound [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η C t : ℝ}
    (hU : MeasurableSet U)
    (hcone_nonneg : 0 ≤ |t| * η - C)
    (herror : ∀ x ∈ U, |t| * η - C ≤ |family t x - target x|)
    (hrisk : Integrable (fun x ↦ (family t x - target x) ^ 2) μ) :
    (|t| * η - C) ^ 2 * (μ U).toReal ≤
      squaredRisk μ (family t) target := by
  apply squaredRisk_lower_bound_on hU hrisk
  intro x hx
  apply sq_le_sq.mpr
  rw [abs_of_nonneg hcone_nonneg]
  exact herror x hx

/-- A fixed positive-mass region on which the residual is bounded below by
`|t| * η - C` forces the real-valued squared risks to be unbounded. -/
theorem squaredRisk_affine_error_cone_not_bddAbove [IsFiniteMeasure μ]
    {family : ℝ → X → ℝ} {target : X → ℝ} {U : Set X} {η C : ℝ}
    (hU : MeasurableSet U)
    (hμU : 0 < μ U)
    (hη : 0 < η)
    (herror : ∀ t x, x ∈ U →
      |t| * η - C ≤ |family t x - target x|)
    (hrisk : ∀ t, Integrable (fun x ↦
      (family t x - target x) ^ 2) μ) :
    ¬ BddAbove (Set.range fun t ↦ squaredRisk μ (family t) target) := by
  let A : ℝ := (μ U).toReal
  have hA : 0 < A := by
    dsimp only [A]
    exact ENNReal.toReal_pos hμU.ne' (measure_ne_top μ U)
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  let D : ℝ := max 1 (B / A) + 1
  have hD1 : 1 < D := by
    dsimp only [D]
    linarith [le_max_left (1 : ℝ) (B / A)]
  have hDBA : B / A < D := by
    dsimp only [D]
    linarith [le_max_right (1 : ℝ) (B / A)]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, max 0 ((C + D) / η) < t := exists_gt _
  have htpos : 0 < t := (le_max_left _ _).trans_lt ht
  have htthreshold : (C + D) / η < t :=
    (le_max_right _ _).trans_lt ht
  have hconeD : D < |t| * η - C := by
    rw [abs_of_pos htpos]
    have hCD : C + D < t * η := (div_lt_iff hη).mp htthreshold
    linarith
  have hcone1 : 1 < |t| * η - C := hD1.trans hconeD
  have hconeBA : B / A < |t| * η - C := hDBA.trans hconeD
  have hcone_sq : |t| * η - C < (|t| * η - C) ^ 2 := by
    nlinarith
  have hBsqA : B < (|t| * η - C) ^ 2 * A := by
    have hdivsq : B / A < (|t| * η - C) ^ 2 :=
      hconeBA.trans hcone_sq
    exact (div_lt_iff hA).mp hdivsq
  have hlower := squaredRisk_affine_error_cone_lower_bound
    (μ := μ) (family := family) (target := target) (U := U)
    (η := η) (C := C) (t := t) hU (by linarith : 0 ≤ |t| * η - C)
    (herror t) (hrisk t)
  have hupper : squaredRisk μ (family t) target ≤ B := hB ⟨t, rfl⟩
  dsimp only [A] at hBsqA
  linarith

#check @squaredRisk_affine_error_cone_lower_bound
#check @squaredRisk_affine_error_cone_not_bddAbove
#print axioms squaredRisk_affine_error_cone_lower_bound
#print axioms squaredRisk_affine_error_cone_not_bddAbove

end MaxCaterpillar.FiniteSampleFiber
