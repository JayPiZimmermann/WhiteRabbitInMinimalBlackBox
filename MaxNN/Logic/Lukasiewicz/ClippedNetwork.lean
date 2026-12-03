import MaxNN.Core.Network
import MaxNN.Logic.Lukasiewicz.Basic
import Mathlib.Algebra.Order.Floor
import Mathlib.Logic.Equiv.Fin

/-!
# Networks with clipped activation at every non-input node

The paper's `σ`-network applies `σ(z)=min(1,max(0,z))` at every hidden node
and at the output node.  This differs from the canonical `ReLUNet`, whose
output affine map is not activated.  `ClippedNet` records that distinction in
its evaluation semantics while retaining the same hidden-depth convention.
-/

set_option autoImplicit false

namespace MaxNN
namespace Lukasiewicz

open BigOperators

/-- A layered finite network applying the clipped activation at every affine
node, including the output node.  The index is the number of hidden layers. -/
inductive ClippedNet : ℕ → ℕ → ℕ → Type where
  | output {m n : ℕ} (T : Affine m n) : ClippedNet m n 0
  | layer {m h n k : ℕ} (T : Affine m h) (N : ClippedNet h n k) :
      ClippedNet m n (k + 1)

namespace ClippedNet

/-- Evaluation with clipping after every affine map, output included. -/
noncomputable def eval : {m n k : ℕ} → ClippedNet m n k →
    (Fin m → ℝ) → Fin n → ℝ
  | _, _, _, output T, x => fun i => (clip (T.eval x i)).real
  | _, _, _, layer T N, x => N.eval fun i => (clip (T.eval x i)).real

theorem eval_output {m n : ℕ} (T : Affine m n) (x : Fin m → ℝ) :
    (output T).eval x = fun i => (clip (T.eval x i)).real := rfl

theorem eval_layer {m h n k : ℕ} (T : Affine m h)
    (N : ClippedNet h n k) (x : Fin m → ℝ) :
    (layer T N).eval x = N.eval fun i => (clip (T.eval x i)).real := rfl

/-- Every output of a clipped network lies in the truth-value interval. -/
theorem eval_mem_Icc : ∀ {m n k : ℕ} (N : ClippedNet m n k)
    (x : Fin m → ℝ) (i : Fin n), N.eval x i ∈ Set.Icc (0 : ℝ) 1 := by
  intro m n k N
  induction N with
  | output T =>
      intro x i
      exact (clip (T.eval x i)).property
  | layer T _N ih =>
      intro x i
      exact ih _ i

end ClippedNet

/-! ## Scalar identities -/

/-- Clipping is a difference of two ReLUs. -/
theorem clip_real_eq_relu_sub (z : ℝ) :
    (clip z).real = relu z - relu (z - 1) := by
  rw [clip_real]
  rcases le_total z 0 with hz | hz
  · rw [relu_of_nonpos hz, relu_of_nonpos (by linarith),
      min_eq_right zero_le_one]
    ring
  · rcases le_total z 1 with hz1 | hz1
    · rw [relu_of_nonneg hz, relu_of_nonpos (sub_nonpos.mpr hz1),
        min_eq_right hz1, sub_zero]
    · rw [relu_of_nonneg hz, relu_of_nonneg (sub_nonneg.mpr hz1),
        min_eq_left hz1]
      ring

/-- Above one, the clipped activation is one. -/
theorem clip_real_eq_one {z : ℝ} (hz : 1 ≤ z) : (clip z).real = 1 := by
  rw [clip_real, relu_of_nonneg (le_trans zero_le_one hz), min_eq_left hz]

/-- At nonpositive inputs, the clipped activation is zero. -/
theorem clip_real_eq_zero {z : ℝ} (hz : z ≤ 0) : (clip z).real = 0 := by
  rw [clip_real, relu_of_nonpos hz, min_eq_right]
  norm_num

/-- Finite clipped decomposition of a ReLU on a certified bounded interval.
The `r=0` boundary is included: then the upper-bound hypothesis forces the
ReLU value and the empty sum both to vanish. -/
theorem relu_eq_sum_clip_sub_nat : ∀ (r : ℕ) (z : ℝ), z ≤ r →
    relu z = ∑ i in Finset.range r, (clip (z - i)).real := by
  intro r
  induction r with
  | zero =>
      intro z hz
      rw [Finset.range_zero, Finset.sum_empty, relu_of_nonpos]
      exact_mod_cast hz
  | succ r ih =>
      intro z hz
      rw [Finset.sum_range_succ]
      rcases le_total z r with hzr | hrz
      · rw [← ih z hzr, clip_real_eq_zero]
        · ring
        · exact sub_nonpos.mpr hzr
      · have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg r) hrz
        rw [relu_of_nonneg hz0]
        have hprefix :
            (∑ i in Finset.range r, (clip (z - i)).real) = r := by
          calc
            _ = ∑ _i in Finset.range r, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply clip_real_eq_one
              have hir : (i : ℕ) < r := Finset.mem_range.mp hi
              have hir' : (i : ℝ) + 1 ≤ r := by
                exact_mod_cast (show i + 1 ≤ r from hir)
              linarith
            _ = r := by simp
        rw [hprefix]
        have hlast_nonneg : 0 ≤ z - r := sub_nonneg.mpr hrz
        have hlast_le : z - r ≤ 1 := by
          norm_num at hz ⊢
          linarith
        rw [clip_real, relu_of_nonneg hlast_nonneg, min_eq_right hlast_le]
        ring

/-! ## Affine cube bounds -/

/-- Lower endpoint obtained by letting cube coordinates vary independently. -/
noncomputable def affineCubeLower {m n : ℕ} (T : Affine m n) (i : Fin n) : ℝ :=
  T.b i + ∑ j, min (T.A i j) 0

/-- Upper endpoint obtained by letting cube coordinates vary independently. -/
noncomputable def affineCubeUpper {m n : ℕ} (T : Affine m n) (i : Fin n) : ℝ :=
  T.b i + ∑ j, max (T.A i j) 0

private theorem min_le_mul_cube (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    min a 0 ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · rw [min_eq_right ha]
    exact mul_nonneg ha hx0
  · rw [min_eq_left ha]
    simpa using (mul_le_mul_of_nonpos_left hx1 ha)

private theorem mul_cube_le_max (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a * x ≤ max a 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha]
    exact mul_le_of_le_one_right ha hx1
  · rw [max_eq_right ha]
    exact mul_nonpos_of_nonpos_of_nonneg ha hx0

/-- The paper's interval formula bounds an affine map on the unit cube. -/
theorem affine_eval_mem_cubeInterval {m n : ℕ} (T : Affine m n)
    (x : Fin m → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    T.eval x i ∈ Set.Icc (affineCubeLower T i) (affineCubeUpper T i) := by
  constructor
  · unfold Affine.eval affineCubeLower
    have hsum : (∑ j, min (T.A i j) 0) ≤ ∑ j, T.A i j * x j := by
      apply Finset.sum_le_sum
      intro j _
      exact min_le_mul_cube (T.A i j) (x j) (hx j).1 (hx j).2
    linarith
  · unfold Affine.eval affineCubeUpper
    have hsum : (∑ j, T.A i j * x j) ≤ ∑ j, max (T.A i j) 0 := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_cube_le_max (T.A i j) (x j) (hx j).1 (hx j).2
    linarith

end Lukasiewicz
end MaxNN
