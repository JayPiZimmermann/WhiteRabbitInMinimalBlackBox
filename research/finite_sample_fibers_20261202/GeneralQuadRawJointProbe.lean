import research.finite_sample_fibers_20261202.FinitePointSeparator
import research.finite_sample_fibers_20261202.OffSampleClampJet
import Mathlib.Tactic

/-!
# A signed finite probe for the raw `(6,3)` MAX4 core

**Status:** Proved in Lean and checked by dependency-aware replay on an
authorized VCA-CPU compute node.

The probe constructed here vanishes at an omitted query, is nonzero on every
sample, and preserves the sign of the first pair gap whenever that gap is
nonzero.  At sampled pair ties either sign is allowed.  This is the finite
geometric input needed to give the signed four-feature pair core a prescribed
central affine germ without changing its sampled MAX values.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

/-- A single positive scale strictly dominates an arbitrary scalar function
relative to a nonvanishing probe on a finite set. -/
theorem exists_scale_abs_lt_mul_abs_finite
    {α : Type*} [DecidableEq α] (T : Finset α) (q F : α → ℝ)
    (hq : ∀ x ∈ T, q x ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ T, |F x| < M * |q x| := by
  let M : ℝ := 1 + ∑ x in T, |F x| * |q x|⁻¹
  have hsum : 0 ≤ ∑ x in T, |F x| * |q x|⁻¹ := by
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
  have hM : 0 < M := by
    dsimp only [M]
    linarith
  refine ⟨M, hM, ?_⟩
  intro x hx
  have habs : 0 < |q x| := abs_pos.mpr (hq x hx)
  have hterm : |F x| * |q x|⁻¹ ≤
      ∑ y in T, |F y| * |q y|⁻¹ := by
    exact Finset.single_le_sum
      (fun y (_ : y ∈ T) => show (0 : ℝ) ≤ |F y| * |q y|⁻¹ from
        mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))) hx
  have hratio : |F x| * |q x|⁻¹ < M := by
    dsimp only [M]
    linarith
  have hmul := mul_lt_mul_of_pos_right hratio habs
  have hcancel : (|F x| * |q x|⁻¹) * |q x| = |F x| := by
    rw [mul_assoc, inv_mul_cancel habs.ne', mul_one]
  rw [hcancel] at hmul
  exact hmul

def pairGap01 (x : Point 4) : ℝ := x 0 - x 1

def signedPairProbe
    (C : ℝ) (w : Point 4) (b : ℝ) (x : Point 4) : ℝ :=
  C * pairGap01 x + jetProbe w b x

/-- A large multiple of the pair gap, perturbed by a generic affine
separator, preserves every strict sampled sign and removes every sampled
zero. -/
theorem exists_signedPairProbe
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hz01 : z 0 = z 1) :
    ∃ (C : ℝ) (w : Point 4) (b : ℝ),
      0 < C ∧
      signedPairProbe C w b z = 0 ∧
      ∀ x ∈ S,
        signedPairProbe C w b x ≠ 0 ∧
        (0 < pairGap01 x → 0 < signedPairProbe C w b x) ∧
        (pairGap01 x < 0 → signedPairProbe C w b x < 0) := by
  classical
  obtain ⟨w, b, hz, hsep⟩ :=
    exists_affine_finite_point_separator S z hzS
  let C : ℝ :=
    1 + ∑ x in S, |jetProbe w b x| * |pairGap01 x|⁻¹
  have hsum :
      0 ≤ ∑ x in S, |jetProbe w b x| * |pairGap01 x|⁻¹ := by
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
  have hC : 0 < C := by
    dsimp only [C]
    linarith
  refine ⟨C, w, b, hC, ?_, ?_⟩
  · rw [signedPairProbe, pairGap01, hz01, sub_self, mul_zero, zero_add]
    exact hz
  · intro x hx
    have hprobe : jetProbe w b x ≠ 0 := by
      apply abs_pos.mp
      exact lt_of_lt_of_le zero_lt_one (hsep x hx)
    by_cases hgap : pairGap01 x = 0
    · have hvalue : signedPairProbe C w b x = jetProbe w b x := by
        rw [signedPairProbe, hgap, mul_zero, zero_add]
      refine ⟨hvalue.symm ▸ hprobe, ?_, ?_⟩
      · intro h
        rw [hgap] at h
        exact ((lt_irrefl 0) h).elim
      · intro h
        rw [hgap] at h
        exact ((lt_irrefl 0) h).elim
    · have habsGap : 0 < |pairGap01 x| := abs_pos.mpr hgap
      have hterm :
          |jetProbe w b x| * |pairGap01 x|⁻¹ ≤
            ∑ y in S, |jetProbe w b y| * |pairGap01 y|⁻¹ := by
        exact Finset.single_le_sum
          (fun y (_ : y ∈ S) => show (0 : ℝ) ≤
              |jetProbe w b y| * |pairGap01 y|⁻¹ from
            mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))) hx
      have hratio : |jetProbe w b x| * |pairGap01 x|⁻¹ < C := by
        dsimp only [C]
        linarith
      have hdom : |jetProbe w b x| < C * |pairGap01 x| := by
        have hmul := mul_lt_mul_of_pos_right hratio habsGap
        have hcancel :
            (|jetProbe w b x| * |pairGap01 x|⁻¹) *
                |pairGap01 x| = |jetProbe w b x| := by
          rw [mul_assoc, inv_mul_cancel habsGap.ne', mul_one]
        rw [hcancel] at hmul
        exact hmul
      have hpos : 0 < pairGap01 x → 0 < signedPairProbe C w b x := by
        intro hgapPos
        rw [signedPairProbe]
        rw [abs_of_pos hgapPos] at hdom
        linarith [neg_le_abs_self (jetProbe w b x)]
      have hneg : pairGap01 x < 0 → signedPairProbe C w b x < 0 := by
        intro hgapNeg
        rw [signedPairProbe]
        rw [abs_of_neg hgapNeg] at hdom
        linarith [le_abs_self (jetProbe w b x)]
      have hne : signedPairProbe C w b x ≠ 0 := by
        rcases lt_or_gt_of_ne hgap with hgapNeg | hgapPos
        · exact ne_of_lt (hneg hgapNeg)
        · exact ne_of_gt (hpos hgapPos)
      exact ⟨hne, hpos, hneg⟩

#check @exists_signedPairProbe
#check @exists_scale_abs_lt_mul_abs_finite
#print axioms exists_signedPairProbe
#print axioms exists_scale_abs_lt_mul_abs_finite

end MaxCaterpillar.FiniteSampleFiber
