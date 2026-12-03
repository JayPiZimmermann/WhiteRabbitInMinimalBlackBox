import research.finite_sample_fibers_20261202.NguyenReLUTranslateSpan
import Mathlib.Data.Polynomial.RingDivision

/-!
# A linear projection separating finitely many distinct samples

Nguyen's proof of Lemma 5.2 uses that a finite matrix with distinct rows has a
weight vector whose scalar preactivations are pairwise distinct.  This file
proves that assertion constructively up to choosing a real number outside the
finite root set of a nonzero polynomial.

For `d` input coordinates, use the moment-curve weight vector
`w(t)_k = t^k`.  Every difference between two distinct rows gives a nonzero
polynomial in `t`; the product over all ordered pairs is nonzero, so some real
`t` avoids all collisions at once.
-/

set_option autoImplicit false

namespace MaxCaterpillar
namespace FiniteSampleFiber
namespace Nguyen

open Polynomial
open scoped BigOperators

/-- The polynomial obtained by evaluating a row against moment-curve
weights. -/
noncomputable def rowPolynomial {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) : ℝ[X] :=
  ∑ k : Fin d, C (A i k) * Polynomial.X ^ k.val

theorem rowPolynomial_coeff {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (k : Fin d) :
    (rowPolynomial A i).coeff k.val = A i k := by
  classical
  simp [rowPolynomial, Polynomial.coeff_C_mul_X_pow, Fin.ext_iff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    have hval : k.val ≠ b.val := by
      intro h
      exact hbk (Fin.ext h.symm)
    simp [hval]
  · simp

theorem rowPolynomial_ne_of_rows_ne {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ) {i j : Fin N}
    (hij : A i ≠ A j) :
    rowPolynomial A i - rowPolynomial A j ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, A i k ≠ A j k := by
    by_contra h
    push_neg at h
    exact hij (funext h)
  intro hzero
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k.val) hzero
  simp [rowPolynomial_coeff] at hcoeff
  exact hk (sub_eq_zero.mp hcoeff)

/-- The product of all pairwise row-difference polynomials. -/
noncomputable def rowSeparationPolynomial {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ) : ℝ[X] :=
  ∏ ij in (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun ij ↦ ij.1 ≠ ij.2),
    (rowPolynomial A ij.1 - rowPolynomial A ij.2)

theorem rowSeparationPolynomial_ne_zero {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ)
    (hrows : Function.Injective A) :
    rowSeparationPolynomial A ≠ 0 := by
  classical
  unfold rowSeparationPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
  exact rowPolynomial_ne_of_rows_ne A (hrows.ne hne)

theorem eval_rowPolynomial {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (t : ℝ) :
    (rowPolynomial A i).eval t =
      A.mulVec (fun k : Fin d ↦ t ^ k.val) i := by
  classical
  rw [rowPolynomial, Polynomial.eval_finset_sum]
  simp [Matrix.mulVec, Matrix.dotProduct]

/-- Distinct finite rows admit one scalar linear projection which remains
pairwise distinct.  This is the exact finite-data separation fact used in
Nguyen's Lemma 5.2 before applying the translate-span Lemma 4.4. -/
theorem exists_mulVec_injective_of_rows_injective {N d : ℕ}
    (A : Matrix (Fin N) (Fin d) ℝ)
    (hrows : Function.Injective A) :
    ∃ w : Fin d → ℝ, Function.Injective (A.mulVec w) := by
  classical
  let P := rowSeparationPolynomial A
  have hP : P ≠ 0 := rowSeparationPolynomial_ne_zero A hrows
  obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset P.roots.toFinset
  have hPeval : P.eval t ≠ 0 := by
    intro heval
    have hroot : t ∈ P.roots := (Polynomial.mem_roots hP).2 heval
    exact ht (by simpa using hroot)
  refine ⟨(fun k : Fin d ↦ t ^ k.val), ?_⟩
  intro i j heq
  by_contra hij
  have hpairs : (i, j) ∈
      (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun ij ↦ ij.1 ≠ ij.2) := by
    simp [hij]
  have hfactor :
      (rowPolynomial A i - rowPolynomial A j).eval t = 0 := by
    rw [Polynomial.eval_sub, eval_rowPolynomial, eval_rowPolynomial, heq,
      sub_self]
  have hprod : P.eval t = 0 := by
    simp only [P, rowSeparationPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpairs hfactor
  exact hPeval hprod

/-- One genuine ReLU neuron can escape any proper current finite-sample
feature subspace when the input rows are distinct.  This combines the
finite-data separating projection with the ReLU translate-span theorem. -/
theorem exists_relu_neuron_not_mem_of_rows_injective {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (hrows : Function.Injective A)
    (S : Submodule ℝ (Fin (m + 1) → ℝ)) (hS : S ≠ ⊤) :
    ∃ (w : Fin d → ℝ) (b : ℝ),
      (fun i ↦ relu (A.mulVec w i + b)) ∉ S := by
  obtain ⟨w, hw⟩ := exists_mulVec_injective_of_rows_injective A hrows
  obtain ⟨b, hb⟩ := exists_relu_translate_not_mem_of_ne_top
    (A.mulVec w) hw S hS
  exact ⟨w, b, hb⟩

/-- Adding the selected genuine ReLU neuron strictly raises the finite-sample
feature rank.  This is the one-neuron induction step in Nguyen's Lemma 5.2. -/
theorem exists_relu_neuron_strict_rank_raise {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (hrows : Function.Injective A)
    (S : Submodule ℝ (Fin (m + 1) → ℝ)) (hS : S ≠ ⊤) :
    ∃ (w : Fin d → ℝ) (b : ℝ),
      S < S ⊔ Submodule.span ℝ {(fun i ↦ relu (A.mulVec w i + b))} ∧
      FiniteDimensional.finrank ℝ S <
        FiniteDimensional.finrank ℝ
          (↑(S ⊔ Submodule.span ℝ
            {(fun i ↦ relu (A.mulVec w i + b))})) := by
  obtain ⟨w, hw⟩ := exists_mulVec_injective_of_rows_injective A hrows
  obtain ⟨b, hlt, hrank⟩ := exists_relu_translate_strict_rank_raise
    (A.mulVec w) hw S hS
  exact ⟨w, b, hlt, hrank⟩

#check @rowPolynomial_coeff
#check @rowSeparationPolynomial_ne_zero
#check @eval_rowPolynomial
#check @exists_mulVec_injective_of_rows_injective
#check @exists_relu_neuron_not_mem_of_rows_injective
#check @exists_relu_neuron_strict_rank_raise

#print axioms rowPolynomial_coeff
#print axioms rowSeparationPolynomial_ne_zero
#print axioms eval_rowPolynomial
#print axioms exists_mulVec_injective_of_rows_injective
#print axioms exists_relu_neuron_not_mem_of_rows_injective
#print axioms exists_relu_neuron_strict_rank_raise

end Nguyen
end FiniteSampleFiber
end MaxCaterpillar
