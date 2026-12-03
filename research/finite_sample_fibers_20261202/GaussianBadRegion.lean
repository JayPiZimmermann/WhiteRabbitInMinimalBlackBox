import research.finite_sample_fibers_20261202.Max63OffSampleFreedom
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# A positive-mass region of arbitrarily large finite-sample error

The localized `(6,3)` perturbation is not only nonzero at one chosen input.
It is uniformly large on a fixed nonempty open neighborhood which is disjoint
from the finite sample.  Consequently every measure positive on nonempty open
sets assigns positive mass to a region of large error.  A separate module can
instantiate this theorem with the standard Gaussian product measure.

The positive mass obtained here depends on the finite sample and chosen
off-sample point.  No uniform-in-dataset Gaussian probability or assertion
that the bad probability can approach one is made.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory Set Frontier

/-- The region where the threshold baseline computes `MAX₄` and the localized
hat has height at least one half. -/
def localizedBadRegion (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) : Set (Point 4) :=
  {x | L < x 1 ∧ L < x 3 ∧ |affineProbe w b x| < (1 : ℝ) / 2}

theorem continuous_affineProbe (w : Fin 4 → ℝ) (b : ℝ) :
    Continuous (affineProbe w b) := by
  unfold affineProbe
  exact (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_apply i)).add continuous_const

theorem isOpen_localizedBadRegion (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) :
    IsOpen (localizedBadRegion L w b) := by
  have h₁ : IsOpen {x : Point 4 | L < x 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h₃ : IsOpen {x : Point 4 | L < x 3} :=
    isOpen_lt continuous_const (continuous_apply 3)
  have hp : IsOpen {x : Point 4 | |affineProbe w b x| < (1 : ℝ) / 2} :=
    isOpen_lt (continuous_affineProbe w b).abs continuous_const
  simpa only [localizedBadRegion, Set.mem_inter_iff] using h₁.inter (h₃.inter hp)

theorem mem_localizedBadRegion_of_center
    (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) (x₀ : Point 4)
    (hL₁ : L < x₀ 1) (hL₃ : L < x₀ 3)
    (hcenter : affineProbe w b x₀ = 0) :
    x₀ ∈ localizedBadRegion L w b := by
  refine ⟨hL₁, hL₃, ?_⟩
  rw [hcenter, abs_zero]
  norm_num

theorem localizedBadRegion_disjoint_sample
    (sample : Finset (Point 4)) (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ)
    (hsep : ∀ x ∈ sample, 1 ≤ |affineProbe w b x|) :
    Disjoint (↑sample : Set (Point 4)) (localizedBadRegion L w b) := by
  rw [Set.disjoint_left]
  intro x hxS hxU
  have hlt : |affineProbe w b x| < (1 : ℝ) / 2 := hxU.2.2
  have hle := hsep x hxS
  linarith

/-- On the bad region, the absolute MAX error is at least half the absolute
perturbation coefficient. -/
theorem localizedHatMax63_error_lower_on_badRegion
    (L : ℝ) (w : Fin 4 → ℝ) (b c : ℝ) (x : Point 4)
    (hx : x ∈ localizedBadRegion L w b) :
    |(localizedHatMax63 L w b c).eval x - Maximum 4 x| ≥ |c| / 2 := by
  have hbase : (lowerThresholdMax63 L).eval x = Maximum 4 x :=
    lowerThresholdMax63_eval_of_lower_bounds L x hx.1.le hx.2.1.le
  rw [localizedHatMax63_eval, hbase]
  have hcancel : Maximum 4 x + c * relu (1 - |affineProbe w b x|) -
      Maximum 4 x = c * relu (1 - |affineProbe w b x|) := by ring
  rw [hcancel]
  have harg : 0 ≤ 1 - |affineProbe w b x| := by
    linarith [hx.2.2]
  rw [relu_of_nonneg harg, abs_mul, abs_of_nonneg harg]
  have hhalf : (1 : ℝ) / 2 ≤ 1 - |affineProbe w b x| := by
    linarith [hx.2.2]
  nlinarith [abs_nonneg c]

/-- Any requested strict error threshold is exceeded throughout the same open
region once the perturbation coefficient has sufficiently large magnitude. -/
theorem localizedBadRegion_subset_largeError
    (L : ℝ) (w : Fin 4 → ℝ) (b c a : ℝ) (hc : 2 * a < |c|) :
    localizedBadRegion L w b ⊆
      {x | a < |(localizedHatMax63 L w b c).eval x - Maximum 4 x|} := by
  intro x hx
  have herr := localizedHatMax63_error_lower_on_badRegion L w b c x hx
  have ha : a < |c| / 2 := by linarith
  exact ha.trans_le herr

/-- The open bad region and its uniform error bound exist for every finite
MAX dataset and every chosen point outside it, in the same biased `(6,3)`
architecture. -/
theorem max63_exists_open_badRegion
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ (L : ℝ) (w : Fin 4 → ℝ) (b : ℝ) (U : Set (Point 4)),
      IsOpen U ∧ x₀ ∈ U ∧ Disjoint (↑sample : Set (Point 4)) U ∧
      (∀ c x, x ∈ sample →
        (localizedHatMax63 L w b c).eval x = Maximum 4 x) ∧
      (∀ c x, x ∈ U →
        |(localizedHatMax63 L w b c).eval x - Maximum 4 x| ≥ |c| / 2) := by
  classical
  obtain ⟨B, hB⟩ := exists_max63_lower_threshold (insert x₀ sample)
  obtain ⟨w, b, hcenter, hsep⟩ :=
    exists_affine_finite_point_separator sample x₀ hx₀
  let L : ℝ := B - 1
  let U : Set (Point 4) := localizedBadRegion L w b
  have hxB := hB x₀ (Finset.mem_insert_self _ _)
  have hxU : x₀ ∈ U := by
    apply mem_localizedBadRegion_of_center L w b x₀
    · dsimp only [L]
      linarith [hxB.1]
    · dsimp only [L]
      linarith [hxB.2]
    · exact hcenter
  refine ⟨L, w, b, U, isOpen_localizedBadRegion L w b, hxU,
    localizedBadRegion_disjoint_sample sample L w b hsep, ?_, ?_⟩
  · intro c x hx
    rw [localizedHatMax63_agrees L w b c x (hsep x hx)]
    have hxB' := hB x (Finset.mem_insert_of_mem hx)
    apply lowerThresholdMax63_eval_of_lower_bounds L x <;>
      dsimp only [L] <;> linarith
  · exact fun c x hx => localizedHatMax63_error_lower_on_badRegion L w b c x hx

/-- Every full-support input measure, including the standard Gaussian once
its full-support instance is supplied, gives positive probability to a fixed
open region on which arbitrarily large error can be forced. -/
theorem max63_largeError_positive_measure
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample)
    (μ : Measure (Point 4)) [μ.IsOpenPosMeasure] (a : ℝ) :
    ∃ (family : ℝ → Network 4 6 3) (U : Set (Point 4)) (p : ENNReal),
      IsOpen U ∧ x₀ ∈ U ∧ Disjoint (↑sample : Set (Point 4)) U ∧
      p = μ U ∧ 0 < p ∧
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      (∀ c, 2 * a < |c| →
        U ⊆ {x | a < |(family c).eval x - Maximum 4 x|}) := by
  obtain ⟨L, w, b, U, hUo, hxU, hdisj, hfit, herr⟩ :=
    max63_exists_open_badRegion sample x₀ hx₀
  refine ⟨localizedHatMax63 L w b, U, μ U, hUo, hxU, hdisj, rfl,
    hUo.measure_pos μ ⟨x₀, hxU⟩, hfit, ?_⟩
  intro c hc x hx
  have hbound := herr c x hx
  have ha : a < |c| / 2 := by linarith
  exact ha.trans_le hbound

#check @localizedBadRegion
#check @isOpen_localizedBadRegion
#check @localizedHatMax63_error_lower_on_badRegion
#check @max63_exists_open_badRegion
#check @max63_largeError_positive_measure
#print axioms localizedHatMax63_error_lower_on_badRegion
#print axioms max63_exists_open_badRegion
#print axioms max63_largeError_positive_measure

end MaxCaterpillar.FiniteSampleFiber
