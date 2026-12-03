import research.finite_sample_fibers_20261202.Max63LocalizedHat
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-!
# A same-architecture local jet mechanism for the biased MAX4 core

This module isolates the exact `(6,3)` construction behind a possible
off-sample value-and-input-gradient theorem.  The first four neurons in the
first hidden layer are the lower-threshold MAX4 core.  The remaining two
neurons form a two-sided affine penalty.  The unused neuron in the second
hidden layer carries an affine expression in the four core features minus
that penalty.

The public lemmas below are deliberately conditional.  In particular, they
do not assert that every query point admits the required local reconstruction,
and they do not turn the `c = 0` boundary into an architecture impossibility.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Topology

/-- The affine expression in the four occupied first-hidden-layer features. -/
noncomputable def lowerThresholdCoreProbe (L : ℝ) (q : Fin 4 → ℝ)
    (qb : ℝ) (x : Point 4) : ℝ :=
  q 0 * relu (x 0 - x 1) +
  q 1 * relu (x 1 - L) +
  q 2 * relu (x 2 - x 3) +
  q 3 * relu (x 3 - L) + qb

/-- A two-sided penalty which is zero on the open slab `|ell| < delta`. -/
noncomputable def twoSidedAffinePenalty (w : Point 4) (b δ : ℝ)
    (x : Point 4) : ℝ :=
  relu (affineProbe w b x - δ) + relu (-affineProbe w b x - δ)

/-- The exact `(6,3)` network used by the local-jet mechanism. -/
noncomputable def same63JetExtension (L : ℝ) (w : Point 4) (b δ : ℝ)
    (q : Fin 4 → ℝ) (qb M c : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], w, fun i => -w i]
  b₁ := ![0, -L, 0, -L, b - δ, -b - δ]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![q 0, q 1, q 2, q 3, -M, -M]]
  b₂ := ![0, 0, qb]
  w₃ := ![1, 1, c]
  b₃ := L

theorem same63JetExtension_eval (L : ℝ) (w : Point 4) (b δ : ℝ)
    (q : Fin 4 → ℝ) (qb M c : ℝ) (x : Point 4) :
    (same63JetExtension L w b δ q qb M c).eval x =
      (lowerThresholdMax63 L).eval x +
        c * relu (lowerThresholdCoreProbe L q qb x -
          M * twoSidedAffinePenalty w b δ x) := by
  have hpos :
      w 0 * x 0 + (w 1 * x 1 + (w 2 * x 2 + w 3 * x 3)) + (b - δ) =
        affineProbe w b x - δ := by
    simp only [affineProbe, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hneg :
      -w 0 * x 0 + (-w 1 * x 1 + (-w 2 * x 2 + -w 3 * x 3)) +
          (-b - δ) =
        -affineProbe w b x - δ := by
    simp only [affineProbe, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, same63JetExtension, lowerThresholdMax63,
    lowerThresholdCoreProbe, twoSidedAffinePenalty, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hpos, hneg]
  ring

/-- If the spare second-hidden preactivation is nonpositive, the extension
agrees exactly with the lower-threshold core. -/
theorem same63JetExtension_agrees_of_nonpos
    (L : ℝ) (w : Point 4) (b δ : ℝ) (q : Fin 4 → ℝ)
    (qb M c : ℝ) (x : Point 4)
    (hx : lowerThresholdCoreProbe L q qb x -
      M * twoSidedAffinePenalty w b δ x ≤ 0) :
    (same63JetExtension L w b δ q qb M c).eval x =
      (lowerThresholdMax63 L).eval x := by
  rw [same63JetExtension_eval,
    show relu (lowerThresholdCoreProbe L q qb x -
      M * twoSidedAffinePenalty w b δ x) = 0 from max_eq_left hx,
    mul_zero, add_zero]

/-- Exact local-affine conclusion.  The hypotheses expose the two facts that
the later generic theorem must establish: local affine reconstruction by the
core and strict positivity of its normalized value-one preactivation. -/
theorem same63JetExtension_eventually_eq_affine
    (L : ℝ) (w : Point 4) (b δ : ℝ) (q : Fin 4 → ℝ)
    (qb M c : ℝ) (z : Point 4) (o : ℝ)
    (a h : Point 4)
    (hbase : (lowerThresholdMax63 L).eval =ᶠ[nhds z]
      fun x => (lowerThresholdMax63 L).eval z +
        ∑ i, a i * (x i - z i))
    (hpenalty : twoSidedAffinePenalty w b δ =ᶠ[nhds z] fun _ => 0)
    (hprobe : lowerThresholdCoreProbe L q qb =ᶠ[nhds z]
      fun x => 1 + ∑ i, h i * (x i - z i))
    (hpositive : ∀ᶠ x in nhds z,
      0 < lowerThresholdCoreProbe L q qb x -
        M * twoSidedAffinePenalty w b δ x)
    (hvalue : o = (lowerThresholdMax63 L).eval z + c) :
    (same63JetExtension L w b δ q qb M c).eval =ᶠ[nhds z]
      fun x => o + ∑ i, (a i + c * h i) * (x i - z i) := by
  filter_upwards [hbase, hpenalty, hprobe, hpositive] with x hb hp hq hpos
  rw [same63JetExtension_eval, relu_of_nonneg hpos.le, hb, hp, hq, hvalue]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  ring

/-! ## Explicit full-rank core chart in one strict activation cone -/

/-- Coefficients expressing an arbitrary affine slope through the four active
core features in the cone `x₀ > x₁`, `x₂ > x₃`. -/
def strictConeCoreCoeffs (h : Point 4) : Fin 4 → ℝ :=
  ![h 0, h 0 + h 1, h 2, h 2 + h 3]

@[simp] theorem strictConeCoreCoeffs_zero (h : Point 4) :
    strictConeCoreCoeffs h 0 = h 0 := rfl
@[simp] theorem strictConeCoreCoeffs_one (h : Point 4) :
    strictConeCoreCoeffs h 1 = h 0 + h 1 := rfl
@[simp] theorem strictConeCoreCoeffs_two (h : Point 4) :
    strictConeCoreCoeffs h 2 = h 2 := rfl
@[simp] theorem strictConeCoreCoeffs_three (h : Point 4) :
    strictConeCoreCoeffs h 3 = h 2 + h 3 := rfl

/-- Bias which normalizes the reconstructed affine function to value one at
the query point. -/
noncomputable def strictConeCoreBias (L : ℝ) (z h : Point 4) : ℝ :=
  1 - ∑ i, h i * z i + L * ∑ i, h i

theorem strictConeCoreProbe_eq
    (L : ℝ) (z h x : Point 4)
    (h01 : x 1 ≤ x 0) (h1L : L ≤ x 1)
    (h23 : x 3 ≤ x 2) (h3L : L ≤ x 3) :
    lowerThresholdCoreProbe L (strictConeCoreCoeffs h)
        (strictConeCoreBias L z h) x =
      1 + ∑ i, h i * (x i - z i) := by
  simp [lowerThresholdCoreProbe,
    relu_of_nonneg (sub_nonneg.mpr h01),
    relu_of_nonneg (sub_nonneg.mpr h1L),
    relu_of_nonneg (sub_nonneg.mpr h23),
    relu_of_nonneg (sub_nonneg.mpr h3L),
    strictConeCoreBias, Fin.sum_univ_succ,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  ring

#check @same63JetExtension_eval
#check @same63JetExtension_agrees_of_nonpos
#check @same63JetExtension_eventually_eq_affine
#check @strictConeCoreProbe_eq
#print axioms same63JetExtension_eval
#print axioms same63JetExtension_agrees_of_nonpos
#print axioms same63JetExtension_eventually_eq_affine
#print axioms strictConeCoreProbe_eq

end MaxCaterpillar.FiniteSampleFiber
