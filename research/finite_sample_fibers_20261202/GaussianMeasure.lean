import MaxCaterpillar.Definitions
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Standard Gaussian inputs

This file fixes the Gaussian convention used for finite-sample generalization:
the coordinates of `Point N = Fin N → ℝ` are independent `N(0,1)` random
variables.  The resulting measure is a probability measure and gives positive
mass to every nonempty open set.  The latter is the exact property needed to
turn an open region of bad approximation into positive Gaussian probability.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators MeasureTheory ProbabilityTheory Set

/-- The product law of `N` independent centered real Gaussians of variance one. -/
noncomputable def standardGaussian (N : ℕ) : Measure (Point N) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 1)

instance gaussianReal_zero_one_isOpenPosMeasure :
    (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance standardGaussian_isOpenPosMeasure (N : ℕ) :
    (standardGaussian N).IsOpenPosMeasure := by
  unfold standardGaussian
  infer_instance

instance standardGaussian_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (standardGaussian N) where
  measure_univ := by
    rw [standardGaussian, Measure.pi_univ]
    simp

@[simp] theorem standardGaussian_univ (N : ℕ) :
    standardGaussian N Set.univ = 1 :=
  measure_univ

/-- A sup-norm ball under the standard product Gaussian has the exact product
of its one-dimensional Gaussian interval probabilities. -/
theorem standardGaussian_ball (N : ℕ) (x : Point N) {r : ℝ} (hr : 0 < r) :
    standardGaussian N (Metric.ball x r) =
      ∏ i : Fin N, gaussianReal 0 1 (Metric.ball (x i) r) := by
  exact Measure.pi_ball (fun _ : Fin N => gaussianReal 0 1) x hr

/-- Every nonempty open ball has strictly positive standard-Gaussian mass. -/
theorem standardGaussian_ball_pos (N : ℕ) (x : Point N) {r : ℝ} (hr : 0 < r) :
    0 < standardGaussian N (Metric.ball x r) := by
  exact (Metric.isOpen_ball.measure_pos (standardGaussian N))
    (Metric.nonempty_ball.mpr hr)

/-- Any set containing a nonempty open ball has positive standard-Gaussian
probability.  This is a convenient quantitative interface for bad regions:
the displayed ball radius records the certified neighborhood size. -/
theorem standardGaussian_pos_of_ball_subset (N : ℕ) (s : Set (Point N))
    (x : Point N) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ s) :
    0 < standardGaussian N s := by
  exact (standardGaussian_ball_pos N x hr).trans_le (measure_mono hsub)

/-- Specialization of open-positive mass to the standard Gaussian. -/
theorem standardGaussian_open_pos (N : ℕ) (s : Set (Point N))
    (hs : IsOpen s) (hne : s.Nonempty) :
    0 < standardGaussian N s :=
  hs.measure_pos (standardGaussian N) hne

/-- Every nonempty open set contains a certified ball, whose exact product
Gaussian probability is a positive lower bound for the set's probability. -/
theorem standardGaussian_open_has_product_lower_bound (N : ℕ)
    (s : Set (Point N)) (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ (x : Point N) (r : ℝ), x ∈ s ∧ 0 < r ∧
      (∏ i : Fin N, gaussianReal 0 1 (Metric.ball (x i) r)) ≤
        standardGaussian N s ∧
      0 < ∏ i : Fin N, gaussianReal 0 1 (Metric.ball (x i) r) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  refine ⟨x, r, hx, hr, ?_, ?_⟩
  · rw [← standardGaussian_ball N x hr]
    exact measure_mono hball
  · rw [← standardGaussian_ball N x hr]
    exact standardGaussian_ball_pos N x hr

#check @standardGaussian
#check @standardGaussian_ball
#check @standardGaussian_ball_pos
#check @standardGaussian_pos_of_ball_subset
#check @standardGaussian_open_pos
#check @standardGaussian_open_has_product_lower_bound

#print axioms standardGaussian_ball
#print axioms standardGaussian_ball_pos
#print axioms standardGaussian_pos_of_ball_subset
#print axioms standardGaussian_open_pos
#print axioms standardGaussian_open_has_product_lower_bound

end MaxCaterpillar.FiniteSampleFiber
