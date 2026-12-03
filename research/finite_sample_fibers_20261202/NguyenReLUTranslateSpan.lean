import research.finite_sample_fibers_20261202.Nguyen
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A ReLU translate-span dependency for Nguyen's width theorem

This proves the ReLU specialization of Nguyen's Lemma 4.4.  The ordered case
exhibits a square lower-triangular family of translates with positive diagonal;
sorting and reindexing then handle arbitrary pairwise-distinct coordinates.

This is a genuine dependency of the rank-raising Lemma 5.2 used by Theorems
5.1 and 6.1.
-/

set_option autoImplicit false

namespace MaxCaterpillar
namespace FiniteSampleFiber
namespace Nguyen

open Set
open OrderDual (toDual)

/-- Biases selecting an explicit triangular family of translated ReLU
vectors.  The first bias makes the first diagonal entry equal to one; each
later bias places a ReLU breakpoint at the preceding coordinate. -/
noncomputable def triangularBias {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  Fin.cases (1 - v 0) (fun k ↦ -v k.castSucc)

/-- The matrix whose columns are the selected coordinatewise ReLU
translates. -/
noncomputable def reluTranslateMatrix {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j ↦ relu (v i + triangularBias v j)

theorem reluTranslateMatrix_blockTriangular {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : StrictMono v) :
    (reluTranslateMatrix v).BlockTriangular toDual := by
  intro i j hij
  change i < j at hij
  revert hij
  refine Fin.cases ?_ (fun k hij ↦ ?_) j
  · intro hij
    exact (Fin.not_lt_zero i hij).elim
  · have hik : i ≤ k.castSucc := by
      exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hij)
    have hvik : v i ≤ v k.castSucc := hv.monotone hik
    simp only [reluTranslateMatrix, triangularBias, Fin.cases_succ]
    unfold relu
    exact max_eq_left (by linarith)

theorem reluTranslateMatrix_diag_pos {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : StrictMono v) (j : Fin (m + 1)) :
    0 < reluTranslateMatrix v j j := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · norm_num [reluTranslateMatrix, triangularBias, relu, max_eq_right]
  · have hstep : v k.castSucc < v k.succ := hv (Fin.castSucc_lt_succ k)
    simp only [reluTranslateMatrix, triangularBias, Fin.cases_succ]
    unfold relu
    rw [max_eq_right (by linarith)]
    linarith

theorem reluTranslateMatrix_det_pos {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : StrictMono v) :
    0 < (reluTranslateMatrix v).det := by
  rw [Matrix.det_of_lowerTriangular _ (reluTranslateMatrix_blockTriangular v hv)]
  exact Finset.prod_pos fun j _ ↦ reluTranslateMatrix_diag_pos v hv j

/-- Strictly ordered ReLU feature coordinates have full translate span.  This
is the ordered-coordinate form of Nguyen's Lemma 4.4 specialized to ordinary
ReLU, stated for every finite positive sample size. -/
theorem relu_translate_span_eq_top_of_strictMono {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : StrictMono v) :
    Submodule.span ℝ
      (Set.range (fun b : ℝ ↦ fun i ↦ relu (v i + b))) = ⊤ := by
  let M := reluTranslateMatrix v
  have hdet : M.det ≠ 0 := (reluTranslateMatrix_det_pos v hv).ne'
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hrange : LinearMap.range
      (Matrix.toLin (Pi.basisFun ℝ (Fin (m + 1)))
        (Pi.basisFun ℝ (Fin (m + 1))) M) = ⊤ :=
    Matrix.range_toLin_eq_top (Pi.basisFun ℝ (Fin (m + 1))) M hunit
  rw [Matrix.toLin_eq_toLin', Matrix.range_toLin'] at hrange
  apply top_unique
  rw [← hrange]
  apply Submodule.span_mono (R := ℝ)
  rintro f ⟨j, rfl⟩
  refine ⟨triangularBias v j, ?_⟩
  funext i
  rfl

/-- Pairwise-distinct ReLU feature coordinates have full translate span.  This
is Nguyen's Lemma 4.4 specialized to ordinary ReLU and positive finite sample
size.  Sorting reduces the arbitrary coordinate order to the triangular
strictly increasing case above, and span induction transports the result back
through the sorting permutation. -/
theorem relu_translate_span_eq_top_of_injective {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : Function.Injective v) :
    Submodule.span ℝ
      (Set.range (fun b : ℝ ↦ fun i ↦ relu (v i + b))) = ⊤ := by
  let p : Equiv.Perm (Fin (m + 1)) := Tuple.sort v
  let w : Fin (m + 1) → ℝ := v ∘ p
  have hwmono : Monotone w := Tuple.monotone_sort v
  have hwinj : Function.Injective w := hv.comp p.injective
  have hwstrict : StrictMono w := hwmono.strictMono_of_injective hwinj
  have hspanw : Submodule.span ℝ
      (Set.range (fun b : ℝ ↦ fun i ↦ relu (w i + b))) = ⊤ :=
    relu_translate_span_eq_top_of_strictMono w hwstrict
  apply top_unique
  intro y _
  let f : Fin (m + 1) → ℝ := fun i ↦ y (p i)
  have hf : f ∈ Submodule.span ℝ
      (Set.range (fun b : ℝ ↦ fun i ↦ relu (w i + b))) := by
    rw [hspanw]
    exact Submodule.mem_top
  have hreindex : (fun i ↦ f (p.symm i)) ∈
      Submodule.span ℝ (Set.range (fun b : ℝ ↦ fun i ↦ relu (v i + b))) := by
    refine Submodule.span_induction hf ?_ ?_ ?_ ?_
    · rintro g ⟨b, rfl⟩
      apply Submodule.subset_span
      refine ⟨b, ?_⟩
      funext i
      simp [w, p, Function.comp_def]
    · simpa only [Pi.zero_apply] using
        (Submodule.zero_mem
          (Submodule.span ℝ (Set.range (fun b : ℝ ↦ fun i ↦ relu (v i + b)))))
    · intro g h hg hh
      simpa only [Pi.add_apply] using
        (Submodule.add_mem _ hg hh)
    · intro a g hg
      simpa only [Pi.smul_apply] using
        (Submodule.smul_mem _ a hg)
  simpa [f, p] using hreindex

/-- If the current feature column space is proper, one bias translate of any
pairwise-distinct ReLU preactivation column escapes it.  This is the exact
rank-raising choice used iteratively in Nguyen's proof of Lemma 5.2. -/
theorem exists_relu_translate_not_mem_of_ne_top {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : Function.Injective v)
    (S : Submodule ℝ (Fin (m + 1) → ℝ)) (hS : S ≠ ⊤) :
    ∃ b : ℝ, (fun i ↦ relu (v i + b)) ∉ S := by
  by_contra h
  push_neg at h
  have hrange : Set.range (fun b : ℝ ↦ fun i ↦ relu (v i + b)) ⊆ S := by
    rintro _ ⟨b, rfl⟩
    exact h b
  have htop_le : (⊤ : Submodule ℝ (Fin (m + 1) → ℝ)) ≤ S := by
    rw [← relu_translate_span_eq_top_of_injective v hv]
    exact Submodule.span_le.mpr hrange
  exact hS (top_unique htop_le)

/-- Adding the escaping ReLU translate strictly enlarges the current feature
column space, hence strictly raises its finite dimension. -/
theorem exists_relu_translate_strict_rank_raise {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : Function.Injective v)
    (S : Submodule ℝ (Fin (m + 1) → ℝ)) (hS : S ≠ ⊤) :
    ∃ b : ℝ,
      S < S ⊔ Submodule.span ℝ {(fun i ↦ relu (v i + b))} ∧
      FiniteDimensional.finrank ℝ S <
        FiniteDimensional.finrank ℝ
          (↑(S ⊔ Submodule.span ℝ {(fun i ↦ relu (v i + b))})) := by
  obtain ⟨b, hb⟩ := exists_relu_translate_not_mem_of_ne_top v hv S hS
  have hlt : S < S ⊔ Submodule.span ℝ {(fun i ↦ relu (v i + b))} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hmem : (fun i ↦ relu (v i + b)) ∈
        S ⊔ Submodule.span ℝ {(fun i ↦ relu (v i + b))} := by
      apply (le_sup_right :
        Submodule.span ℝ {(fun i ↦ relu (v i + b))} ≤
          S ⊔ Submodule.span ℝ {(fun i ↦ relu (v i + b))})
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [← heq] at hmem
    exact hb hmem
  exact ⟨b, hlt, Submodule.finrank_lt_finrank_of_lt hlt⟩

#check @reluTranslateMatrix_blockTriangular
#check @reluTranslateMatrix_det_pos
#check @relu_translate_span_eq_top_of_strictMono
#check @relu_translate_span_eq_top_of_injective
#check @exists_relu_translate_not_mem_of_ne_top
#check @exists_relu_translate_strict_rank_raise

#print axioms reluTranslateMatrix_blockTriangular
#print axioms reluTranslateMatrix_det_pos
#print axioms relu_translate_span_eq_top_of_strictMono
#print axioms relu_translate_span_eq_top_of_injective
#print axioms exists_relu_translate_not_mem_of_ne_top
#print axioms exists_relu_translate_strict_rank_raise

end Nguyen
end FiniteSampleFiber
end MaxCaterpillar
