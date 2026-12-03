import research.finite_sample_fibers_20261202.Core
import research.finite_sample_fibers_20261202.FullSupportRisk
import research.finite_sample_fibers_20261202.NetworkLinearGrowth
import Mathlib.MeasureTheory.Integral.Bochner

/-!
# Continuity of population risk under one reusable moment hypothesis

For a fixed finite two-hidden-layer architecture, the realization depends
continuously on the network parameters at every input.  The deterministic
linear-growth estimate supplies a locally uniform dominator.  Consequently,
squared population risk against `MAX_N` is continuous for every input measure
which integrates the standard quadratic growth gauge.

This isolates the measure-independent analytic tool used by the Gaussian
sample-component argument.  Gaussianity enters that argument only through
integrability of the gauge and, separately, through full support.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter MeasureTheory Frontier Fiber

/-- The transported Euclidean parameter topology is first countable. -/
local instance networkFirstCountableTopologyForRisk
    (N h₁ h₂ : ℕ) : FirstCountableTopology (Network N h₁ h₂) where
  nhds_generated_countable net := by
    rw [(networkHomeomorphParameters N h₁ h₂).nhds_eq_comap]
    infer_instance

private lemma norm_point_le_sum_abs_generic {N : ℕ} (x : Point N) :
    ‖x‖ ≤ ∑ i : Fin N, |x i| := by
  apply (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => abs_nonneg (x i))).mpr
  intro i
  simpa only [Real.norm_eq_abs] using
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j))
      (Finset.mem_univ i)

private theorem Network.abs_eval_sub_le_sum_abs_growth_generic
    {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (target : Point N → ℝ)
    (B : ℝ)
    (htarget : ∀ x, |target x| ≤ B * (1 + ∑ i : Fin N, |x i|))
    (x : Point N) :
    |net.eval x - target x| ≤
      (|net.eval 0| + net.evalLipschitzConstant + B) *
        (1 + ∑ i : Fin N, |x i|) := by
  let C : ℝ := |net.eval 0| + net.evalLipschitzConstant
  let s : ℝ := ∑ i : Fin N, |x i|
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (abs_nonneg _) net.evalLipschitzConstant_nonneg
  have hnorm : ‖x‖ ≤ s := norm_point_le_sum_abs_generic x
  have hnet := net.abs_eval_le_linear_growth x
  have ht := htarget x
  have htri : |net.eval x - target x| ≤
      |net.eval x| + |target x| := abs_sub _ _
  calc
    |net.eval x - target x| ≤ |net.eval x| + |target x| := htri
    _ ≤ C * (1 + ‖x‖) + B * (1 + s) := add_le_add hnet ht
    _ ≤ C * (1 + s) + B * (1 + s) := by nlinarith
    _ = (C + B) * (1 + s) := by ring

theorem continuous_network_firstRowLipschitz_generic
    {N h₁ h₂ : ℕ} (j : Fin h₁) :
    Continuous (fun net : Network N h₁ h₂ => net.firstRowLipschitz j) := by
  unfold Network.firstRowLipschitz
  exact continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp
      ((continuous_apply j).comp continuous_W₁)).abs)

theorem continuous_network_secondRowLipschitz_generic
    {N h₁ h₂ : ℕ} (q : Fin h₂) :
    Continuous (fun net : Network N h₁ h₂ => net.secondRowLipschitz q) := by
  unfold Network.secondRowLipschitz
  exact continuous_finset_sum _ fun j _ =>
    (((continuous_apply j).comp
      ((continuous_apply q).comp continuous_W₂)).abs).mul
        (continuous_network_firstRowLipschitz_generic j)

theorem continuous_network_evalLipschitzConstant_generic
    {N h₁ h₂ : ℕ} :
    Continuous (fun net : Network N h₁ h₂ => net.evalLipschitzConstant) := by
  unfold Network.evalLipschitzConstant
  exact continuous_finset_sum _ fun q _ =>
    (((continuous_apply q).comp continuous_w₃).abs).mul
      (continuous_network_secondRowLipschitz_generic q)

/-- Squared risk against any fixed continuous target of at most linear growth
is continuous in every parameter of a fixed finite architecture as soon as
the input law integrates the standard quadratic growth gauge. -/
theorem continuous_network_squaredRisk_of_integrable_gauge
    {N h₁ h₂ : ℕ} (μ : Measure (Point N)) (target : Point N → ℝ)
    (htargetContinuous : Continuous target) (B : ℝ) (hB : 0 ≤ B)
    (htargetGrowth : ∀ x,
      |target x| ≤ B * (1 + ∑ i : Fin N, |x i|))
    (hgauge : Integrable
      (fun x : Point N => (1 + ∑ i : Fin N, |x i|) ^ 2) μ) :
    Continuous (fun net : Network N h₁ h₂ =>
      squaredRisk μ net.eval target) := by
  rw [continuous_iff_continuousAt]
  intro net₀
  let C : Network N h₁ h₂ → ℝ := fun net =>
    |net.eval 0| + net.evalLipschitzConstant + B
  have hCcont : Continuous C := by
    exact (((continuous_eval 0).abs.add
      continuous_network_evalLipschitzConstant_generic).add continuous_const)
  let D : ℝ := C net₀ + 1
  have hCnonneg (net : Network N h₁ h₂) : 0 ≤ C net := by
    dsimp only [C]
    linarith [abs_nonneg (net.eval 0), net.evalLipschitzConstant_nonneg]
  have hD : 0 ≤ D := by
    change 0 ≤ C net₀ + 1
    linarith [hCnonneg net₀]
  have hCD : C net₀ < D := by dsimp only [D]; linarith
  have hCev : ∀ᶠ net in nhds net₀, C net < D :=
    hCcont.continuousAt.eventually_lt continuousAt_const hCD
  let F : Network N h₁ h₂ → Point N → ℝ := fun net x =>
    (net.eval x - target x) ^ 2
  change ContinuousAt (fun net => ∫ x, F net x ∂μ) net₀
  apply continuousAt_of_dominated
      (μ := μ)
      (F := F)
      (bound := fun x => D ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2)
  · exact Filter.eventually_of_forall fun net =>
      (((continuous_network_realization net).sub htargetContinuous).pow 2)
        |>.aestronglyMeasurable
  · filter_upwards [hCev] with net hnet
    exact Filter.eventually_of_forall fun x => by
      dsimp only [F]
      have hgauge_nonneg : 0 ≤ 1 + ∑ i : Fin N, |x i| :=
        add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
      have hres := Network.abs_eval_sub_le_sum_abs_growth_generic
        net target B htargetGrowth x
      have hmul : C net * (1 + ∑ i : Fin N, |x i|) ≤
          D * (1 + ∑ i : Fin N, |x i|) :=
        mul_le_mul_of_nonneg_right hnet.le hgauge_nonneg
      have habs : |net.eval x - target x| ≤
          D * (1 + ∑ i : Fin N, |x i|) := by
        simpa only [C] using hres.trans hmul
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        (net.eval x - target x) ^ 2 ≤
            (D * (1 + ∑ i : Fin N, |x i|)) ^ 2 :=
          sq_le_sq.mpr (by
            simpa only [abs_of_nonneg (mul_nonneg hD hgauge_nonneg)] using habs)
        _ = D ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2 := by ring
  · exact hgauge.const_mul (D ^ 2)
  · exact Filter.eventually_of_forall fun x =>
      show ContinuousAt (fun net : Network N h₁ h₂ => F net x) net₀ from
      (((continuous_eval x).sub continuous_const).pow 2).continuousAt

/-- `MAX_N` is the canonical unit-growth specialization of the preceding
target-generic continuity theorem. -/
theorem continuous_network_squaredRisk_maximum_of_integrable_gauge
    {N h₁ h₂ : ℕ} [NeZero N] (μ : Measure (Point N))
    (hgauge : Integrable
      (fun x : Point N => (1 + ∑ i : Fin N, |x i|) ^ 2) μ) :
    Continuous (fun net : Network N h₁ h₂ =>
      squaredRisk μ net.eval (Maximum N)) := by
  apply continuous_network_squaredRisk_of_integrable_gauge
      μ (Maximum N) continuous_maximum 1 zero_le_one
  · intro x
    rw [one_mul]
    calc
      |Maximum N x| ≤ ‖x‖ := abs_maximum_le_norm x
      _ ≤ ∑ i : Fin N, |x i| := norm_point_le_sum_abs_generic x
      _ ≤ 1 + ∑ i : Fin N, |x i| := by linarith
  · exact hgauge

#check @continuous_network_squaredRisk_of_integrable_gauge
#check @continuous_network_squaredRisk_maximum_of_integrable_gauge
#print axioms continuous_network_squaredRisk_of_integrable_gauge
#print axioms continuous_network_squaredRisk_maximum_of_integrable_gauge

end MaxCaterpillar.FiniteSampleFiber
