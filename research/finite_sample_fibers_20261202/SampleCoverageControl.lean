import MaxCaterpillar.Frontier.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Finite-sample coverage controls Lipschitz interpolation error

These results separate two facts about finite-data fibers:

* without a uniform bound on the realized function's Lipschitz constant,
  exact interpolation can coexist with arbitrarily large off-sample error;
* with such a bound, large error can occur only where the data are far away.

The measure statements are distribution-independent and therefore apply to
standard Gaussian input as soon as that measure is instantiated.  They make
no claim that a finite sample covers all of an unbounded input space.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open Set MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

/-- If two Lipschitz functions agree at one sample, their values elsewhere
can differ by at most the sum of their Lipschitz constants times the distance
to that sample. -/
theorem dist_le_lipschitzSum_mul_dist_of_eq
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) {x s : X} (hfit : f s = g s) :
    dist (f x) (g x) ≤ ((K : ℝ) + (L : ℝ)) * dist x s := by
  calc
    dist (f x) (g x) ≤ dist (f x) (f s) + dist (f s) (g x) :=
      dist_triangle _ _ _
    _ = dist (f x) (f s) + dist (g s) (g x) := by rw [hfit]
    _ ≤ (K : ℝ) * dist x s + (L : ℝ) * dist s x :=
      add_le_add (hf.dist_le_mul x s) (hg.dist_le_mul s x)
    _ = ((K : ℝ) + (L : ℝ)) * dist x s := by rw [dist_comm s x]; ring

/-- Real-valued absolute-error version of
`dist_le_lipschitzSum_mul_dist_of_eq`. -/
theorem abs_sub_le_lipschitzSum_mul_dist_of_eq
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) {x s : X} (hfit : f s = g s) :
    |f x - g x| ≤ ((K : ℝ) + (L : ℝ)) * dist x s := by
  simpa only [Real.dist_eq] using
    dist_le_lipschitzSum_mul_dist_of_eq hf hg hfit

/-- A large-error point must be far from every exact-fit sample, in the
scaled sense determined by the two Lipschitz constants. -/
theorem largeError_subset_scaledUncovered
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (sample : Finset X)
    (hfit : ∀ s ∈ sample, f s = g s) (M : ℝ) :
    {x | M < |f x - g x|} ⊆
      {x | ∀ s ∈ sample, M < ((K : ℝ) + (L : ℝ)) * dist x s} := by
  intro x hx s hs
  change M < |f x - g x| at hx
  exact hx.trans_le
    (abs_sub_le_lipschitzSum_mul_dist_of_eq hf hg (hfit s hs))

/-- Distribution-independent bad-mass bound.  For a Gaussian measure, the
right side is precisely the Gaussian mass left uncovered at scale `M/(K+L)`
(written without division so that the zero-constant case is included). -/
theorem measure_largeError_le_scaledUncovered
    [MeasurableSpace X]
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (sample : Finset X)
    (hfit : ∀ s ∈ sample, f s = g s)
    (μ : Measure X) (M : ℝ) :
    μ {x | M < |f x - g x|} ≤
      μ {x | ∀ s ∈ sample, M < ((K : ℝ) + (L : ℝ)) * dist x s} :=
  measure_mono (largeError_subset_scaledUncovered hf hg sample hfit M)

/-- If every point of a high-probability region is within distance `r` of a
sample, then error above `(K+L)r` is confined to the complement. -/
theorem largeError_subset_compl_of_cover
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (sample : Finset X)
    (hfit : ∀ s ∈ sample, f s = g s) (A : Set X) (r M : ℝ)
    (hcover : ∀ x ∈ A, ∃ s ∈ sample, dist x s ≤ r)
    (hthreshold : ((K : ℝ) + (L : ℝ)) * r ≤ M) :
    {x | M < |f x - g x|} ⊆ Aᶜ := by
  intro x hx hxA
  change M < |f x - g x| at hx
  obtain ⟨s, hs, hxs⟩ := hcover x hxA
  have herr := abs_sub_le_lipschitzSum_mul_dist_of_eq
    hf hg (x := x) (hfit s hs)
  have hnonneg : 0 ≤ (K : ℝ) + (L : ℝ) := add_nonneg K.2 L.2
  have := herr.trans (mul_le_mul_of_nonneg_left hxs hnonneg)
  exact (not_lt_of_ge (this.trans hthreshold)) hx

/-- The corresponding probability/measure statement for any input law,
including standard Gaussian input. -/
theorem measure_largeError_le_compl_of_cover
    [MeasurableSpace X]
    {f g : X → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (sample : Finset X)
    (hfit : ∀ s ∈ sample, f s = g s) (A : Set X) (r M : ℝ)
    (hcover : ∀ x ∈ A, ∃ s ∈ sample, dist x s ≤ r)
    (hthreshold : ((K : ℝ) + (L : ℝ)) * r ≤ M)
    (μ : Measure X) :
    μ {x | M < |f x - g x|} ≤ μ Aᶜ :=
  measure_mono
    (largeError_subset_compl_of_cover hf hg sample hfit A r M hcover hthreshold)

section Maximum

variable {N : ℕ} [NeZero N]

/-- Coordinatewise maximum is 1-Lipschitz for the canonical sup metric on
`Point N = Fin N → ℝ`. -/
theorem lipschitzWith_maximum : LipschitzWith 1 (Maximum N) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  obtain ⟨i, hi⟩ := Frontier.exists_eq_Maximum x
  obtain ⟨j, hj⟩ := Frontier.exists_eq_Maximum y
  have hxi : dist (x i) (y i) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).mp le_rfl i
  have hxj : dist (x j) (y j) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).mp le_rfl j
  rw [Real.dist_eq] at hxi hxj
  apply abs_le.mpr
  constructor
  · have hxy : y j - x j ≤ |x j - y j| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hneg : -(Maximum N x - Maximum N y) ≤ dist x y := by
      calc
        -(Maximum N x - Maximum N y) = Maximum N y - Maximum N x := by ring
        _ = y j - Maximum N x := by rw [hj]
        _ ≤ y j - x j := sub_le_sub_left (Frontier.le_Maximum x j) _
        _ ≤ |x j - y j| := hxy
        _ ≤ dist x y := hxj
    linarith
  · calc
      Maximum N x - Maximum N y = x i - Maximum N y := by rw [hi]
      _ ≤ x i - y i := sub_le_sub_left (Frontier.le_Maximum y i) _
      _ ≤ |x i - y i| := le_abs_self _
      _ ≤ dist x y := hxi

/-- For a function interpolating MAX on a finite sample, its pointwise MAX
error is controlled by `(L+1)` times distance to any chosen sample. -/
theorem abs_eval_sub_maximum_le_of_sample
    {f : Point N → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (sample : Finset (Point N))
    (hfit : ∀ s ∈ sample, f s = Maximum N s)
    {x s : Point N} (hs : s ∈ sample) :
    |f x - Maximum N x| ≤ ((L : ℝ) + 1) * dist x s := by
  simpa using abs_sub_le_lipschitzSum_mul_dist_of_eq
    hf lipschitzWith_maximum (hfit s hs)

/-- Exact MAX-interpolation specialization of the uncovered-mass bound. -/
theorem measure_largeMaxError_le_scaledUncovered
    {f : Point N → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (sample : Finset (Point N))
    (hfit : ∀ s ∈ sample, f s = Maximum N s)
    (μ : Measure (Point N)) (M : ℝ) :
    μ {x | M < |f x - Maximum N x|} ≤
      μ {x | ∀ s ∈ sample, M < ((L : ℝ) + 1) * dist x s} := by
  simpa using measure_largeError_le_scaledUncovered
    hf lipschitzWith_maximum sample hfit μ M

#check @lipschitzWith_maximum
#check @abs_eval_sub_maximum_le_of_sample
#check @measure_largeMaxError_le_scaledUncovered
#print axioms lipschitzWith_maximum
#print axioms abs_eval_sub_maximum_le_of_sample
#print axioms measure_largeMaxError_le_scaledUncovered

end Maximum

#check @dist_le_lipschitzSum_mul_dist_of_eq
#check @largeError_subset_scaledUncovered
#check @measure_largeError_le_compl_of_cover
#print axioms dist_le_lipschitzSum_mul_dist_of_eq
#print axioms largeError_subset_scaledUncovered
#print axioms measure_largeError_le_compl_of_cover

end MaxCaterpillar.FiniteSampleFiber
