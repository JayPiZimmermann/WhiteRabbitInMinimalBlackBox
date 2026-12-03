import research.finite_sample_fibers_20261202.NguyenInputSeparation
import Mathlib.Tactic

/-!
# An affine probe separating one point from a finite sample

For a finite set of points not containing `x₀`, this file constructs one
affine functional which vanishes at `x₀` and has absolute value at least one
on the sample.  The construction first applies the finite-row projection
theorem from `NguyenInputSeparation`, then rescales the finitely many nonzero
projection gaps.
-/

set_option autoImplicit false

namespace MaxCaterpillar
namespace FiniteSampleFiber

open BigOperators

/-- A point outside a finite sample can be separated from every sampled point
by one affine functional, with a uniform unit margin on the finite sample. -/
theorem exists_affine_finite_point_separator {N : ℕ}
    (S : Finset (Point N)) (x₀ : Point N) (hx₀ : x₀ ∉ S) :
    ∃ (w : Fin N → ℝ) (b : ℝ),
      (∑ i, w i * x₀ i) + b = 0 ∧
      ∀ x ∈ S, 1 ≤ |(∑ i, w i * x i) + b| := by
  classical
  let T : Finset (Point N) := insert x₀ S
  let A : Matrix (Fin T.card) (Fin N) ℝ :=
    fun r i ↦ (T.equivFin.symm r).1 i
  have hA : Function.Injective A := by
    intro r s hrs
    apply T.equivFin.symm.injective
    apply Subtype.ext
    funext i
    exact congrFun hrs i
  obtain ⟨u, hu⟩ :=
    Nguyen.exists_mulVec_injective_of_rows_injective A hA
  let q : Point N → ℝ := fun x ↦ ∑ i, u i * x i
  have hq : ∀ x ∈ S, q x ≠ q x₀ := by
    intro x hx hxeq
    have hxT : x ∈ T := by
      simp [T, hx]
    have hx₀T : x₀ ∈ T := by
      simp [T]
    let ix : Fin T.card := T.equivFin ⟨x, hxT⟩
    let i₀ : Fin T.card := T.equivFin ⟨x₀, hx₀T⟩
    have hmul : A.mulVec u ix = A.mulVec u i₀ := by
      simpa [A, ix, i₀, q, Matrix.mulVec, Matrix.dotProduct, mul_comm] using hxeq
    have hi : ix = i₀ := hu hmul
    have hsub : (⟨x, hxT⟩ : T) = ⟨x₀, hx₀T⟩ := by
      exact T.equivFin.injective hi
    have hxx₀ : x = x₀ := congrArg Subtype.val hsub
    exact hx₀ (hxx₀ ▸ hx)
  let K : ℝ := 1 + ∑ x in S, (|q x - q x₀|)⁻¹
  have hKpos : 0 < K := by
    have hsum : 0 ≤ ∑ x in S, (|q x - q x₀|)⁻¹ := by
      exact Finset.sum_nonneg fun x _ ↦ inv_nonneg.mpr (abs_nonneg _)
    dsimp only [K]
    linarith
  refine ⟨fun i ↦ K * u i, -(K * q x₀), ?_, ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, q]
    ring
  · intro x hx
    have hgap : q x - q x₀ ≠ 0 := sub_ne_zero.mpr (hq x hx)
    have habsgap : |q x - q x₀| ≠ 0 :=
      ne_of_gt (abs_pos.mpr hgap)
    have hinv_le_sum :
        (|q x - q x₀|)⁻¹ ≤ ∑ y in S, (|q y - q x₀|)⁻¹ := by
      exact Finset.single_le_sum
        (fun y _ ↦ inv_nonneg.mpr (abs_nonneg (q y - q x₀))) hx
    have hinv_le_K : (|q x - q x₀|)⁻¹ ≤ K := by
      dsimp only [K]
      linarith
    have hunit : 1 ≤ K * |q x - q x₀| := by
      calc
        1 = |q x - q x₀|⁻¹ * |q x - q x₀| :=
          (inv_mul_cancel habsgap).symm
        _ ≤ K * |q x - q x₀| :=
          mul_le_mul_of_nonneg_right hinv_le_K (abs_nonneg _)
    have haffine :
        (∑ i, (K * u i) * x i) + -(K * q x₀) = K * (q x - q x₀) := by
      simp only [mul_assoc, ← Finset.mul_sum, q]
      ring
    rw [haffine, abs_mul, abs_of_pos hKpos]
    exact hunit

#check @exists_affine_finite_point_separator
#print axioms exists_affine_finite_point_separator

end FiniteSampleFiber
end MaxCaterpillar
