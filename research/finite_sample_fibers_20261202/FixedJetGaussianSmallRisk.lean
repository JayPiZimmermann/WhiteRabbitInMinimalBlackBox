import research.finite_sample_fibers_20261202.Max63SampleJetPath
import research.finite_sample_fibers_20261202.DistributionThresholdApproximation
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.Tactic

/-!
# Arbitrarily small Gaussian risk at a fixed malicious first jet

The active feature hat may be squeezed towards its separating affine
hyperplane while its value and first derivative at the query stay fixed.
This file supplies the measure-zero and dominated-convergence ingredients.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory ProbabilityTheory Set Fiber

/-! ## A nonconstant affine probe has a Gaussian-null zero set -/

theorem standardGaussian_jetProbe_zero_of_coordZero_ne
    (w : Point 4) (b : ℝ) (hw : w 0 ≠ 0) :
    standardGaussian 4 {x | jetProbe w b x = 0} = 0 := by
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (0 : Fin 4)
  let e : Point 4 ≃ᵐ ((Fin 3 → ℝ) × ℝ) := e₀.trans MeasurableEquiv.prodComm
  let ν : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)
  have he : MeasurePreserving e (standardGaussian 4)
      (ν.prod (gaussianReal 0 1)) := by
    exact Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin 4 => gaussianReal 0 1) (0 : Fin 4))
  let s : Set ((Fin 3 → ℝ) × ℝ) :=
    {p | jetProbe w b (e.symm p) = 0}
  have hs : MeasurableSet s := by
    exact (measurableSet_singleton (0 : ℝ)).preimage
      ((continuous_jetProbe w b).measurable.comp e.symm.measurable)
  have hsnull : (ν.prod (gaussianReal 0 1)) s = 0 := by
    rw [Measure.measure_prod_null hs]
    apply Filter.eventually_of_forall
    intro y
    let r : ℝ :=
      -(b + ∑ j : Fin 3, w ((0 : Fin 4).succAbove j) * y j) / w 0
    have hsub : Prod.mk y ⁻¹' s ⊆ {r} := by
      intro t ht
      change jetProbe w b (e.symm (y, t)) = 0 at ht
      have hformula : jetProbe w b (e.symm (y, t)) =
          w 0 * t + (∑ j : Fin 3,
            w ((0 : Fin 4).succAbove j) * y j) + b := by
        change jetProbe w b (e₀.symm (t, y)) = _
        simp only [e₀, MeasurableEquiv.piFinSuccAbove_symm_apply, jetProbe]
        rw [Fin.sum_univ_succAbove _ (0 : Fin 4)]
        simp
      change t = r
      rw [hformula] at ht
      dsimp only [r]
      apply (eq_div_iff hw).2
      linarith
    exact measure_mono_null hsub
      ((gaussianReal_absolutelyContinuous 0 one_ne_zero)
        (by simp : (volume : Measure ℝ) {r} = 0))
  have hpre : e ⁻¹' s = {x | jetProbe w b x = 0} := by
    ext x
    simp only [s, mem_preimage, mem_setOf_eq, e.symm_apply_apply]
  rw [← hpre, he.measure_preimage hs, hsnull]

/-! ## Squeezing the active hat -/

theorem activeFeatureHat_eventually_zero_atTop
    (L : ℝ) (w : Point 4) (b : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) (x : Point 4)
    (hp : jetProbe w b x ≠ 0) :
    ∀ᶠ M : ℝ in atTop,
      activeFeatureHat L w b M a ab k kb x = 0 := by
  let Q : ℝ :=
    (2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x|) / |jetProbe w b x|
  filter_upwards [eventually_ge_atTop Q] with M hM
  have hpabs : 0 < |jetProbe w b x| := abs_pos.mpr hp
  have hprod : 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| ≤ M * |jetProbe w b x| := by
    have := mul_le_mul_of_nonneg_right hM (le_of_lt hpabs)
    rw [div_mul_cancel _ (ne_of_gt hpabs)] at this
    exact this
  rcases le_total 0 (jetProbe w b x) with hp0 | hp0
  · have hraw : 3 + coreFeatureCorrection L k kb x ≤
        1 + M * jetProbe w b x + affineCorrection a ab x := by
      rw [abs_of_nonneg hp0] at hprod
      linarith [neg_le_abs_self (affineCorrection a ab x),
        le_abs_self (coreFeatureCorrection L k kb x)]
    rw [activeFeatureHat, relu_of_nonpos]
    have hplus : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    linarith [relu_nonneg
      (1 - M * jetProbe w b x + affineCorrection a ab x)]
  · have hraw : 3 + coreFeatureCorrection L k kb x ≤
        1 - M * jetProbe w b x + affineCorrection a ab x := by
      rw [abs_of_nonpos hp0] at hprod
      linarith [neg_le_abs_self (affineCorrection a ab x),
        le_abs_self (coreFeatureCorrection L k kb x)]
    rw [activeFeatureHat, relu_of_nonpos]
    have hminus : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
      le_max_right _ _
    linarith [relu_nonneg
      (1 + M * jetProbe w b x + affineCorrection a ab x)]

theorem activeFeatureHat_abs_le_linearGrowth
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) (x : Point 4) :
    |activeFeatureHat L w b M a ab k kb x| ≤
      (3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
        (2 + |L|)) * (1 + ∑ i : Fin 4, |x i|) := by
  have hhat : activeFeatureHat L w b M a ab k kb x ≤
      |3 + coreFeatureCorrection L k kb x| := by
    rw [activeFeatureHat]
    apply max_le (abs_nonneg _)
    have houter :
        3 + coreFeatureCorrection L k kb x -
            relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
            relu (1 - M * jetProbe w b x + affineCorrection a ab x) ≤
          3 + coreFeatureCorrection L k kb x := by
      linarith [relu_nonneg
        (1 + M * jetProbe w b x + affineCorrection a ab x),
        relu_nonneg
        (1 - M * jetProbe w b x + affineCorrection a ab x)]
    exact houter.trans (le_abs_self _)
  have hcore : |coreFeatureCorrection L k kb x| ≤
      |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
        ((2 + |L|) * (1 + ∑ i : Fin 4, |x i|)) := by
    unfold coreFeatureCorrection
    have hre (u : ℝ) : relu u ≤ |u| := by
      exact max_le (abs_nonneg _) (le_abs_self _)
    have hr01 : relu (x 0 - x 1) ≤ |x 0| + |x 1| :=
      (hre _).trans (abs_sub _ _)
    have hr1 : relu (x 1 - L) ≤ |x 1| + |L| :=
      (hre _).trans (abs_sub _ _)
    have hr23 : relu (x 2 - x 3) ≤ |x 2| + |x 3| :=
      (hre _).trans (abs_sub _ _)
    have hr3 : relu (x 3 - L) ≤ |x 3| + |L| :=
      (hre _).trans (abs_sub _ _)
    have hgauge : 0 ≤ 1 + ∑ i : Fin 4, |x i| :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl] at hgauge ⊢
    let G : ℝ := 1 + (|x 0| + (|x 1| + (|x 2| + |x 3|)))
    let B : ℝ := (2 + |L|) * G
    have hG : 1 ≤ G := by
      dsimp only [G]
      linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
        abs_nonneg (x 3)]
    have hB : 0 ≤ B := by
      dsimp only [B]
      exact mul_nonneg (by positivity) (hG.trans' zero_le_one)
    have h01B : relu (x 0 - x 1) ≤ B := by
      dsimp only [B, G]
      nlinarith [abs_nonneg L, abs_nonneg (x 0), abs_nonneg (x 1),
        abs_nonneg (x 2), abs_nonneg (x 3)]
    have h1B : relu (x 1 - L) ≤ B := by
      dsimp only [B, G]
      nlinarith [abs_nonneg L, abs_nonneg (x 0), abs_nonneg (x 1),
        abs_nonneg (x 2), abs_nonneg (x 3)]
    have h23B : relu (x 2 - x 3) ≤ B := by
      dsimp only [B, G]
      nlinarith [abs_nonneg L, abs_nonneg (x 0), abs_nonneg (x 1),
        abs_nonneg (x 2), abs_nonneg (x 3)]
    have h3B : relu (x 3 - L) ≤ B := by
      dsimp only [B, G]
      nlinarith [abs_nonneg L, abs_nonneg (x 0), abs_nonneg (x 1),
        abs_nonneg (x 2), abs_nonneg (x 3)]
    have habs :
        |k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
          k 2 * relu (x 2 - x 3) + k 3 * relu (x 3 - L) + kb| ≤
          |k 0| * relu (x 0 - x 1) + |k 1| * relu (x 1 - L) +
          |k 2| * relu (x 2 - x 3) + |k 3| * relu (x 3 - L) + |kb| := by
      calc
        |k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
            k 2 * relu (x 2 - x 3) + k 3 * relu (x 3 - L) + kb| ≤
            |k 0 * relu (x 0 - x 1)| + |k 1 * relu (x 1 - L)| +
            |k 2 * relu (x 2 - x 3)| + |k 3 * relu (x 3 - L)| + |kb| := by
              linarith [abs_add
                (k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
                  k 2 * relu (x 2 - x 3) + k 3 * relu (x 3 - L)) kb,
                abs_add
                  (k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
                    k 2 * relu (x 2 - x 3)) (k 3 * relu (x 3 - L)),
                abs_add
                  (k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L))
                  (k 2 * relu (x 2 - x 3)),
                abs_add (k 0 * relu (x 0 - x 1)) (k 1 * relu (x 1 - L))]
        _ = |k 0| * relu (x 0 - x 1) + |k 1| * relu (x 1 - L) +
            |k 2| * relu (x 2 - x 3) + |k 3| * relu (x 3 - L) + |kb| := by
              simp only [abs_mul, abs_of_nonneg (relu_nonneg _)]
    calc
      |k 0 * relu (x 0 - x 1) + k 1 * relu (x 1 - L) +
          k 2 * relu (x 2 - x 3) + k 3 * relu (x 3 - L) + kb| ≤
          |k 0| * relu (x 0 - x 1) + |k 1| * relu (x 1 - L) +
          |k 2| * relu (x 2 - x 3) + |k 3| * relu (x 3 - L) + |kb| := habs
      _ ≤ |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) * B := by
        nlinarith [mul_le_mul_of_nonneg_left h01B (abs_nonneg (k 0)),
          mul_le_mul_of_nonneg_left h1B (abs_nonneg (k 1)),
          mul_le_mul_of_nonneg_left h23B (abs_nonneg (k 2)),
          mul_le_mul_of_nonneg_left h3B (abs_nonneg (k 3))]
      _ = |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
          ((2 + |L|) *
            (1 + (|x 0| + (|x 1| + (|x 2| + |x 3|))))) := by rfl
  have hnonneg : 0 ≤ activeFeatureHat L w b M a ab k kb x := relu_nonneg _
  rw [abs_of_nonneg hnonneg]
  have hgauge : 1 ≤ 1 + ∑ i : Fin 4, |x i| := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
  have hcoef : 0 ≤ |k 0| + |k 1| + |k 2| + |k 3| := by positivity
  have hL : 0 ≤ 2 + |L| := by positivity
  calc
    activeFeatureHat L w b M a ab k kb x ≤
        |3 + coreFeatureCorrection L k kb x| := hhat
    _ ≤ 3 + |coreFeatureCorrection L k kb x| := by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using
        abs_add (3 : ℝ) (coreFeatureCorrection L k kb x)
    _ ≤ 3 + (|kb| +
        (|k 0| + |k 1| + |k 2| + |k 3|) *
          ((2 + |L|) * (1 + ∑ i : Fin 4, |x i|))) := by linarith
    _ ≤ (3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
        (2 + |L|)) * (1 + ∑ i : Fin 4, |x i|) := by
      nlinarith [abs_nonneg kb]

theorem continuous_activeFeatureHat
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) :
    Continuous (activeFeatureHat L w b M a ab k kb) := by
  have hac : Continuous (affineCorrection a ab) :=
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  have hkc : Continuous (coreFeatureCorrection L k kb) := by
    exact (((continuous_const.mul (continuous_relu.comp
      ((continuous_apply 0).sub (continuous_apply 1)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 1).sub continuous_const)))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 2).sub (continuous_apply 3))))).add
      (continuous_const.mul (continuous_relu.comp
        ((continuous_apply 3).sub continuous_const))) |>.add continuous_const
  exact continuous_relu.comp <|
    ((continuous_const.add hkc).sub
      (continuous_relu.comp
        ((continuous_const.add
          (continuous_const.mul (continuous_jetProbe w b))).add hac))).sub
      (continuous_relu.comp
        ((continuous_const.sub
          (continuous_const.mul (continuous_jetProbe w b))).add hac))

theorem activeFeatureHat_sq_integral_tendsto_zero
    (L : ℝ) (w : Point 4) (b : ℝ) (hw : w 0 ≠ 0)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb : ℝ) :
    Tendsto (fun M : ℝ => ∫ x,
      (activeFeatureHat L w b M a ab k kb x) ^ 2 ∂standardGaussian 4)
      atTop (nhds 0) := by
  let F : ℝ → Point 4 → ℝ := fun M x =>
    (activeFeatureHat L w b M a ab k kb x) ^ 2
  let C : ℝ := 3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
    (2 + |L|)
  let bound : Point 4 → ℝ := fun x =>
    C ^ 2 * (1 + ∑ i : Fin 4, |x i|) ^ 2
  have hmeas : ∀ᶠ M : ℝ in atTop,
      AEStronglyMeasurable (F M) (standardGaussian 4) := by
    exact eventually_of_forall fun M =>
      ((continuous_activeFeatureHat L w b M a ab k kb).pow 2).aestronglyMeasurable
  have hbound : ∀ᶠ M : ℝ in atTop, ∀ᵐ x : Point 4 ∂standardGaussian 4,
      ‖F M x‖ ≤ bound x := by
    apply eventually_of_forall
    intro M
    apply ae_of_all
    intro x
    dsimp only [F, bound, C]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := activeFeatureHat_abs_le_linearGrowth L w b M a ab k kb x
    have hcoef : 0 ≤
        3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) * (2 + |L|) := by
      positivity
    have hgauge : 0 ≤ 1 + ∑ i : Fin 4, |x i| :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
    have habs : |activeFeatureHat L w b M a ab k kb x| ≤
        |(3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) * (2 + |L|)) *
          (1 + ∑ i : Fin 4, |x i|)| := by
      rw [abs_of_nonneg (mul_nonneg hcoef hgauge)]
      exact h
    exact (sq_le_sq.mpr habs).trans_eq (by ring)
  have hpoint : ∀ᵐ x : Point 4 ∂standardGaussian 4,
      Tendsto (fun M : ℝ => F M x) atTop (nhds 0) := by
    have hae : ∀ᵐ x : Point 4 ∂standardGaussian 4,
        jetProbe w b x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, mem_setOf_eq] using
        standardGaussian_jetProbe_zero_of_coordZero_ne w b hw
    filter_upwards [hae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [activeFeatureHat_eventually_zero_atTop
      L w b a ab k kb x hx] with M hM
    simp [F, hM]
  have ht := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound
      ((standardGaussian_integrable_linearGrowth_sq 4).const_mul (C ^ 2))
      hpoint
  simpa only [F, bound, integral_zero] using ht

#check @standardGaussian_jetProbe_zero_of_coordZero_ne
#check @activeFeatureHat_eventually_zero_atTop
#check @activeFeatureHat_sq_integral_tendsto_zero
#print axioms standardGaussian_jetProbe_zero_of_coordZero_ne
#print axioms activeFeatureHat_sq_integral_tendsto_zero

end MaxCaterpillar.FiniteSampleFiber
