import MaxNN.Core.Relu
import Mathlib

/-!
# The standard Łukasiewicz algebra on the unit interval

This module formalizes the semantic algebra used in Zhang--Bölcskei,
arXiv:2602.00266v2, Definition 2 and Definition 3.  Truth values are actual
members of `[0,1]`; the closure obligations of the three operations are part
of their definitions.  Both strong disjunction `oplus` and strong conjunction
`odot` are primitive at the paper-facing interface, even though they are
interdefinable.

The numbered lemmas `ax1`--`ax9'` follow the paper's displayed list.  They
establish soundness of those equations in the standard algebra only.  No
syntactic completeness result is assumed here.
-/

set_option autoImplicit false

namespace MaxNN.Lukasiewicz

/-- A truth value in the standard Łukasiewicz algebra. -/
abbrev TruthValue := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}

/-- The real value underlying an interval truth value. -/
abbrev TruthValue.real (x : TruthValue) : ℝ := x.1

/-- Boolean false, regarded as an interval truth value. -/
def falsum : TruthValue := ⟨0, le_rfl, zero_le_one⟩

/-- Boolean true, regarded as an interval truth value. -/
def verum : TruthValue := ⟨1, zero_le_one, le_rfl⟩

/-- Łukasiewicz negation `¬x = 1 - x`. -/
def neg (x : TruthValue) : TruthValue :=
  ⟨1 - x.1, sub_nonneg.mpr x.2.2, by linarith [x.2.1]⟩

/-- Strong disjunction `x ⊕ y = min 1 (x+y)`. -/
noncomputable def oplus (x y : TruthValue) : TruthValue :=
  ⟨min 1 (x.1 + y.1),
    le_min zero_le_one (add_nonneg x.2.1 y.2.1), min_le_left _ _⟩

/-- Strong conjunction `x ⊙ y = max 0 (x+y-1)`. -/
noncomputable def odot (x y : TruthValue) : TruthValue :=
  ⟨max 0 (x.1 + y.1 - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [x.2.2, y.2.2])⟩

@[simp] theorem falsum_real : falsum.real = 0 := rfl
@[simp] theorem verum_real : verum.real = 1 := rfl
@[simp] theorem neg_real (x : TruthValue) : (neg x).real = 1 - x.real := rfl
@[simp] theorem oplus_real (x y : TruthValue) :
    (oplus x y).real = min 1 (x.real + y.real) := rfl
@[simp] theorem odot_real (x y : TruthValue) :
    (odot x y).real = max 0 (x.real + y.real - 1) := rfl

theorem truthValue_ext {x y : TruthValue} (h : x.real = y.real) : x = y :=
  Subtype.ext h

theorem real_nonneg (x : TruthValue) : 0 ≤ x.real := x.2.1

theorem real_le_one (x : TruthValue) : x.real ≤ 1 := x.2.2

private lemma min_one_add_min (a b : ℝ) (ha : 0 ≤ a) :
    min 1 (a + min 1 b) = min 1 (a + b) := by
  rcases le_total b 1 with hb | hb
  · rw [min_eq_right hb]
  · rw [min_eq_left hb, min_eq_left, min_eq_left]
    · linarith
    · linarith

/-- Strong conjunction is the De Morgan dual of strong disjunction. -/
theorem odot_eq_neg_oplus_neg (x y : TruthValue) :
    odot x y = neg (oplus (neg x) (neg y)) := by
  apply truthValue_ext
  simp only [odot_real, neg_real, oplus_real]
  rcases le_total (x.real + y.real) 1 with h | h
  · rw [max_eq_left, min_eq_left]
    · ring
    · linarith
    · linarith
  · rw [max_eq_right, min_eq_right]
    · ring
    · linarith
    · linarith

/-- Strong disjunction is the De Morgan dual of strong conjunction. -/
theorem oplus_eq_neg_odot_neg (x y : TruthValue) :
    oplus x y = neg (odot (neg x) (neg y)) := by
  apply truthValue_ext
  simp only [oplus_real, neg_real, odot_real]
  rcases le_total (x.real + y.real) 1 with h | h
  · rw [min_eq_right h, max_eq_right]
    linarith
    linarith
  · rw [min_eq_left h, max_eq_left]
    linarith
    linarith

/-! ## The standard MV equations (paper Definition 3) -/

theorem ax1 (x y : TruthValue) : oplus x y = oplus y x := by
  apply truthValue_ext
  rw [oplus_real, oplus_real, add_comm]

theorem ax1' (x y : TruthValue) : odot x y = odot y x := by
  apply truthValue_ext
  rw [odot_real, odot_real, add_comm]

theorem ax7 (x : TruthValue) : x = neg (neg x) := by
  apply truthValue_ext
  simp only [neg_real]
  ring

@[simp] theorem neg_neg (x : TruthValue) : neg (neg x) = x := (ax7 x).symm

theorem ax2 (x y z : TruthValue) :
    oplus x (oplus y z) = oplus (oplus x y) z := by
  apply truthValue_ext
  simp only [oplus_real]
  calc
    min 1 (x.real + min 1 (y.real + z.real)) =
        min 1 (x.real + (y.real + z.real)) :=
      min_one_add_min x.real (y.real + z.real) (real_nonneg x)
    _ = min 1 (z.real + (x.real + y.real)) := by ring
    _ = min 1 (z.real + min 1 (x.real + y.real)) :=
      (min_one_add_min z.real (x.real + y.real) (real_nonneg z)).symm
    _ = min 1 (min 1 (x.real + y.real) + z.real) := by rw [add_comm]

theorem ax2' (x y z : TruthValue) :
    odot x (odot y z) = odot (odot x y) z := by
  rw [odot_eq_neg_oplus_neg, odot_eq_neg_oplus_neg,
    odot_eq_neg_oplus_neg, odot_eq_neg_oplus_neg]
  simp only [neg_neg]
  rw [ax2]

theorem ax3 (x : TruthValue) : oplus x (neg x) = verum := by
  apply truthValue_ext
  simp only [oplus_real, neg_real, verum_real]
  rw [show x.real + (1 - x.real) = 1 by ring, min_self]

theorem ax3' (x : TruthValue) : odot x (neg x) = falsum := by
  apply truthValue_ext
  simp only [odot_real, neg_real, falsum_real]
  rw [show x.real + (1 - x.real) - 1 = 0 by ring, max_self]

theorem ax4 (x : TruthValue) : oplus x verum = verum := by
  apply truthValue_ext
  simp only [oplus_real, verum_real]
  rw [min_eq_left]
  linarith [x.2.1]

theorem ax4' (x : TruthValue) : odot x falsum = falsum := by
  apply truthValue_ext
  simp only [odot_real, falsum_real, add_zero]
  rw [max_eq_left]
  linarith [x.2.2]

theorem ax5 (x : TruthValue) : oplus x falsum = x := by
  apply truthValue_ext
  simp only [oplus_real, falsum_real, add_zero]
  rw [min_eq_right x.2.2]

theorem ax5' (x : TruthValue) : odot x verum = x := by
  apply truthValue_ext
  simp only [odot_real, verum_real]
  rw [show x.real + 1 - 1 = x.real by ring, max_eq_right x.2.1]

theorem ax6 (x y : TruthValue) :
    neg (oplus x y) = odot (neg x) (neg y) := by
  rw [odot_eq_neg_oplus_neg]
  simp only [neg_neg]

theorem ax6' (x y : TruthValue) :
    neg (odot x y) = oplus (neg x) (neg y) := by
  rw [odot_eq_neg_oplus_neg]
  simp only [neg_neg]

theorem ax8 : neg falsum = verum := by
  apply Subtype.ext
  norm_num [neg, falsum, verum]

theorem ax9 (x y : TruthValue) :
    oplus (odot x (neg y)) y = oplus (odot y (neg x)) x := by
  apply truthValue_ext
  simp only [oplus_real, odot_real, neg_real]
  rcases le_total x.real y.real with h | h
  · rw [max_eq_left, max_eq_right]
    · rw [zero_add]
      congr 1
      ring
    · linarith
    · linarith
  · rw [max_eq_right, max_eq_left]
    · rw [zero_add]
      congr 1
      ring
    · linarith
    · linarith

theorem ax9' (x y : TruthValue) :
    odot (oplus x (neg y)) y = odot (oplus y (neg x)) x := by
  have h := congrArg neg (ax9 (neg x) (neg y))
  simpa only [ax6, ax6', neg_neg] using h

/-! ## Scalar ReLU and truncation bridges -/

/-- Paper's clipped activation `σ(r)=min(1,max(0,r))`. -/
noncomputable def clip (r : ℝ) : TruthValue :=
  ⟨min 1 (MaxNN.relu r),
    le_min zero_le_one (MaxNN.relu_nonneg r), min_le_left _ _⟩

@[simp] theorem clip_real (r : ℝ) :
    (clip r).real = min 1 (MaxNN.relu r) := rfl

theorem clip_eq_of_mem (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    clip r = (⟨r, hr⟩ : TruthValue) := by
  apply truthValue_ext
  rw [clip_real, MaxNN.relu_of_nonneg hr.1, min_eq_right hr.2]

theorem clip_of_nonpos {r : ℝ} (hr : r ≤ 0) : clip r = falsum := by
  apply truthValue_ext
  rw [clip_real, MaxNN.relu_of_nonpos hr]
  norm_num [TruthValue.real, falsum]

theorem clip_of_one_le {r : ℝ} (hr : 1 ≤ r) : clip r = verum := by
  apply truthValue_ext
  rw [clip_real, MaxNN.relu_of_nonneg (le_trans zero_le_one hr), min_eq_left]
  · norm_num [TruthValue.real, verum]
  · exact hr

theorem clip_real_nonneg (r : ℝ) : 0 ≤ (clip r).real := (clip r).2.1

theorem clip_real_le_one (r : ℝ) : (clip r).real ≤ 1 := (clip r).2.2

/-- Strong disjunction is clipped addition. -/
theorem oplus_eq_clip_add (x y : TruthValue) :
    oplus x y = clip (x.real + y.real) := by
  apply truthValue_ext
  rw [oplus_real, clip_real, MaxNN.relu_of_nonneg]
  exact add_nonneg (real_nonneg x) (real_nonneg y)

/-- Strong conjunction is a ReLU of the shifted sum, already in `[0,1]`. -/
theorem odot_eq_clip_sub_one (x y : TruthValue) :
    odot x y = clip (x.real + y.real - 1) := by
  apply truthValue_ext
  rw [odot_real, clip_real]
  rw [min_eq_right]
  rw [MaxNN.relu]
  exact max_le zero_le_one (by linarith [real_le_one x, real_le_one y])

theorem odot_real_eq_relu (x y : TruthValue) :
    (odot x y).real = MaxNN.relu (x.real + y.real - 1) := rfl

theorem oplus_real_eq_one_sub_relu (x y : TruthValue) :
    (oplus x y).real = 1 - MaxNN.relu (1 - x.real - y.real) := by
  rw [oplus_real]
  rcases le_total (x.real + y.real) 1 with h | h
  · rw [min_eq_right h, MaxNN.relu_of_nonneg]
    · ring
    · linarith
  · rw [min_eq_left h, MaxNN.relu_of_nonpos]
    · ring
    · linarith

end MaxNN.Lukasiewicz
