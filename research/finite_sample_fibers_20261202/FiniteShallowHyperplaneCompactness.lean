import research.finite_sample_fibers_20261202.ShallowNetwork
import Mathlib.Analysis.NormedSpace.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Compactness of normalized shallow hyperplanes

An affine gate is represented by its input weight and bias.  After positive
rescaling, this pair lies on the unit sphere.  A finite family of such pairs
therefore has a convergent subsequence.  Away from the limiting hyperplanes,
the signs of all gate preactivations eventually freeze along that subsequence.

This is only the compactness/sign-stability component of a prospective
pointwise-closure theorem.  It does not prove convergence of output weights or
the constant-jump property across limiting hyperplanes.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Metric Set Frontier

variable {N h : ℕ}

/-- Input weights and bias of one affine gate. -/
abbrev AffineGateForm (N : ℕ) := Point N × ℝ

/-- Evaluation of an affine gate form at an input. -/
def affineGateValue (p : AffineGateForm N) (x : Point N) : ℝ :=
  lin p.1 x + p.2

/-- Unit-normalized affine gate forms.  The product norm is sufficient: any
nonzero affine form can be positively rescaled into this sphere. -/
abbrev NormalizedAffineGateForm (N : ℕ) :=
  Metric.sphere (0 : AffineGateForm N) 1

/-- A fixed-width family of normalized affine gates. -/
abbrev NormalizedAffineGateFamily (N h : ℕ) :=
  Fin h → NormalizedAffineGateForm N

/-- A harmless normalized representative for the zero affine form. -/
def unitBiasAffineGateForm (N : ℕ) : AffineGateForm N := (0, 1)

theorem unitBiasAffineGateForm_mem_sphere :
    unitBiasAffineGateForm N ∈ Metric.sphere (0 : AffineGateForm N) 1 := by
  simp [unitBiasAffineGateForm, Metric.mem_sphere, Prod.norm_def]

/-- Positive normalization of a nonzero affine form, with a canonical choice
for the zero form. -/
noncomputable def normalizeAffineGateForm (p : AffineGateForm N) :
    NormalizedAffineGateForm N := by
  by_cases hp : p = 0
  · exact ⟨unitBiasAffineGateForm N, unitBiasAffineGateForm_mem_sphere⟩
  · let r : ℝ := norm p
    refine ⟨r⁻¹ • p, ?_⟩
    simp [Metric.mem_sphere, norm_smul,
      r, inv_mul_cancel (norm_ne_zero_iff.mpr hp)]

/-- Normalize every first-hidden-layer affine form of a shallow network. -/
noncomputable def ShallowNetwork.normalizedAffineGateFamily
    (net : ShallowNetwork N h) : NormalizedAffineGateFamily N h :=
  fun j => normalizeAffineGateForm (net.W j, net.b j)

theorem affineGateValue_smul (t : ℝ) (p : AffineGateForm N) (x : Point N) :
    affineGateValue (t • p) x = t * affineGateValue p x := by
  simp only [affineGateValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    lin_smul_left]
  ring

/-- Positive normalization preserves the weak activation sign.  For the zero
form, both the raw gate and the canonical unit-bias representative are active. -/
theorem normalizeAffineGateForm_nonneg_iff
    (p : AffineGateForm N) (x : Point N) :
    0 ≤ affineGateValue (normalizeAffineGateForm p).1 x ↔
      0 ≤ affineGateValue p x := by
  by_cases hp : p = 0
  · subst p
    simp [normalizeAffineGateForm, unitBiasAffineGateForm, affineGateValue, lin]
  · simp only [normalizeAffineGateForm, hp, dite_false]
    rw [affineGateValue_smul]
    have hr : 0 < (norm p)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hp)
    constructor <;> intro h <;> nlinarith

/-- The scale removed from an affine gate during normalization. -/
def affineGateScale (p : AffineGateForm N) : ℝ := norm p

/-- The normalized affine value, multiplied by the removed positive scale,
is exactly the original affine value.  This also covers the zero form. -/
theorem affineGateScale_mul_normalized_value
    (p : AffineGateForm N) (x : Point N) :
    affineGateScale p * affineGateValue (normalizeAffineGateForm p).1 x =
      affineGateValue p x := by
  by_cases hp : p = 0
  · subst p
    simp [affineGateScale, normalizeAffineGateForm, unitBiasAffineGateForm,
      affineGateValue, lin]
  · simp only [affineGateScale, normalizeAffineGateForm, hp, dite_false]
    rw [affineGateValue_smul]
    field_simp [norm_ne_zero_iff.mpr hp]
    ring

/-- Absorbing the removed positive scale into the output coefficient preserves
one ReLU neuron's scalar contribution exactly, including a zero affine form. -/
theorem mul_relu_affineGateValue_eq_normalized
    (w : ℝ) (p : AffineGateForm N) (x : Point N) :
    w * relu (affineGateValue p x) =
      (w * affineGateScale p) *
        relu (affineGateValue (normalizeAffineGateForm p).1 x) := by
  by_cases hp : p = 0
  · subst p
    simp [affineGateScale, normalizeAffineGateForm, unitBiasAffineGateForm,
      affineGateValue, lin, relu]
  · have hn : 0 < affineGateScale p := norm_pos_iff.mpr hp
    have hr := relu_mul_pos hn
      (affineGateValue (normalizeAffineGateForm p).1 x)
    rw [affineGateScale_mul_normalized_value] at hr
    rw [hr]
    ring

/-- Output coefficient after normalizing a shallow neuron's affine form. -/
noncomputable def ShallowNetwork.normalizedOutputCoefficient
    (net : ShallowNetwork N h) (j : Fin h) : ℝ :=
  net.w j * affineGateScale (net.W j, net.b j)

/-- Network-facing semantic normalization identity for one hidden neuron. -/
theorem ShallowNetwork.mul_relu_raw_eq_normalized
    (net : ShallowNetwork N h) (j : Fin h) (x : Point N) :
    net.w j * relu ((∑ i, net.W j i * x i) + net.b j) =
      net.normalizedOutputCoefficient j *
        relu (affineGateValue (net.normalizedAffineGateFamily j).1 x) := by
  simpa only [ShallowNetwork.normalizedOutputCoefficient,
    ShallowNetwork.normalizedAffineGateFamily, affineGateValue, lin] using
      (mul_relu_affineGateValue_eq_normalized (net.w j) (net.W j, net.b j) x)

theorem continuous_affineGateValue (x : Point N) :
    Continuous (fun p : AffineGateForm N => affineGateValue p x) := by
  apply Continuous.add
  · apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).mul continuous_const
  · exact continuous_snd

/-- A sequence of fixed-width normalized hyperplane families has a convergent
subsequence. -/
theorem normalizedAffineGateFamily_tendsto_subseq
    (forms : ℕ → NormalizedAffineGateFamily N h) :
    ∃ limit : NormalizedAffineGateFamily N h,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (forms ∘ φ) atTop (nhds limit) :=
  CompactSpace.tendsto_subseq forms

/-- Evaluation of one chosen normalized gate converges whenever its whole
finite family converges. -/
theorem tendsto_affineGateValue_apply
    {forms : ℕ → NormalizedAffineGateFamily N h}
    {limit : NormalizedAffineGateFamily N h}
    (hforms : Tendsto forms atTop (nhds limit)) (j : Fin h) (x : Point N) :
    Tendsto (fun m => affineGateValue (forms m j).1 x) atTop
      (nhds (affineGateValue (limit j).1 x)) := by
  have ceval : Continuous
      (fun p : NormalizedAffineGateFamily N h => (p j).1) := by
    exact continuous_subtype_val.comp (continuous_apply j)
  have hj : Tendsto (fun m => (forms m j).1) atTop (nhds (limit j).1) :=
    (ceval.tendsto limit).comp hforms
  exact ((continuous_affineGateValue x).tendsto (limit j).1).comp hj

/-- At an input which is not on the limiting wall, a gate eventually has the
same strict sign as its limiting affine form. -/
theorem eventually_affineGateValue_same_sign
    {forms : ℕ → NormalizedAffineGateFamily N h}
    {limit : NormalizedAffineGateFamily N h}
    (hforms : Tendsto forms atTop (nhds limit)) (j : Fin h) (x : Point N)
    (hoff : affineGateValue (limit j).1 x ≠ 0) :
    ∀ᶠ m in atTop,
      (0 < affineGateValue (forms m j).1 x ↔
        0 < affineGateValue (limit j).1 x) := by
  have ht := tendsto_affineGateValue_apply hforms j x
  rcases lt_or_gt_of_ne hoff with hneg | hpos
  · filter_upwards [eventually_lt_of_tendsto_lt hneg ht] with m hm
    exact iff_of_false (not_lt_of_ge hm.le) (not_lt_of_ge hneg.le)
  · filter_upwards [eventually_gt_of_tendsto_gt hpos ht] with m hm
    exact iff_of_true hm hpos

/-- Since the width is finite, sign stability holds simultaneously for every
gate at any point off all limiting walls. -/
theorem eventually_all_affineGateValues_same_sign
    {forms : ℕ → NormalizedAffineGateFamily N h}
    {limit : NormalizedAffineGateFamily N h}
    (hforms : Tendsto forms atTop (nhds limit)) (x : Point N)
    (hoff : ∀ j, affineGateValue (limit j).1 x ≠ 0) :
    ∀ᶠ m in atTop, ∀ j,
      (0 < affineGateValue (forms m j).1 x ↔
        0 < affineGateValue (limit j).1 x) :=
  Filter.eventually_all.2 fun j =>
    eventually_affineGateValue_same_sign hforms j x (hoff j)

#check @normalizedAffineGateFamily_tendsto_subseq
#check @normalizeAffineGateForm_nonneg_iff
#check @affineGateScale_mul_normalized_value
#check @mul_relu_affineGateValue_eq_normalized
#check @ShallowNetwork.mul_relu_raw_eq_normalized
#check @tendsto_affineGateValue_apply
#check @eventually_affineGateValue_same_sign
#check @eventually_all_affineGateValues_same_sign

#print axioms normalizedAffineGateFamily_tendsto_subseq
#print axioms normalizeAffineGateForm_nonneg_iff
#print axioms affineGateScale_mul_normalized_value
#print axioms mul_relu_affineGateValue_eq_normalized
#print axioms ShallowNetwork.mul_relu_raw_eq_normalized
#print axioms tendsto_affineGateValue_apply
#print axioms eventually_affineGateValue_same_sign
#print axioms eventually_all_affineGateValues_same_sign

end MaxCaterpillar.FiniteSampleFiber
