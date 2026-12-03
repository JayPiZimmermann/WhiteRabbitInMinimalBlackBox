import research.finite_sample_fibers_20261202.ActiveFeatureHatJetAtMostTwoMax
import Mathlib.Tactic

/-! # Strict-margin sample-germ helpers, independent of the headline proof -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

/-- A strict cutoff margin makes the feature-carrying active hat vanish on a
whole neighborhood of the separated point. -/
theorem activeFeatureHat_eventually_eq_zero_of_strict_core
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) (x : Point 4)
    (hM : 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| < M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeFeatureHat L w b M a ab k kb =ᶠ[nhds x] 0 := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x),
      abs_nonneg (coreFeatureCorrection L k kb x)]
  have houter :
      3 + coreFeatureCorrection L k kb x -
          relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
          relu (1 - M * jetProbe w b x + affineCorrection a ab x) < 0 := by
    rcases le_total 0 (jetProbe w b x) with ht | ht
    · have ht1 : 1 ≤ jetProbe w b x := by
        simpa [abs_of_nonneg ht] using hsep
      have hmul := mul_le_mul_of_nonneg_left ht1 hM0
      have hraw : 3 + coreFeatureCorrection L k kb x <
          1 + M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x),
          le_abs_self (coreFeatureCorrection L k kb x)]
      have hrelu : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 - M * jetProbe w b x + affineCorrection a ab x)]
    · have ht1 : 1 ≤ -jetProbe w b x := by
        simpa [abs_of_nonpos ht] using hsep
      have hmul := mul_le_mul_of_nonneg_left ht1 hM0
      have hraw : 3 + coreFeatureCorrection L k kb x <
          1 - M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x),
          le_abs_self (coreFeatureCorrection L k kb x)]
      have hrelu : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 + M * jetProbe w b x + affineCorrection a ab x)]
  have hc : Continuous (fun y : Point 4 =>
      3 + coreFeatureCorrection L k kb y -
          relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
          relu (1 - M * jetProbe w b y + affineCorrection a ab y)) := by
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
    have hp : Continuous (fun y : Point 4 =>
        1 + M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.add (continuous_const.mul (continuous_jetProbe w b))).add hac
    have hm : Continuous (fun y : Point 4 =>
        1 - M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.sub (continuous_const.mul (continuous_jetProbe w b))).add hac
    exact ((continuous_const.add hkc).sub (continuous_relu.comp hp)).sub
      (continuous_relu.comp hm)
  have hev : ∀ᶠ y in nhds x,
      3 + coreFeatureCorrection L k kb y -
          relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
          relu (1 - M * jetProbe w b y + affineCorrection a ab y) < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const houter
  filter_upwards [hev] with y hy
  rw [activeFeatureHat, relu_of_nonpos hy.le]
  rfl

/-- Strict lower thresholds preserve the complete local MAX4 germ. -/
theorem lowerThresholdMax63_eventually_eq_maximum_core
    (L : ℝ) (x : Point 4) (h1 : L < x 1) (h3 : L < x 3) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds x] Maximum 4 := by
  have he1 : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1
  have he3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3
  filter_upwards [he1, he3] with y hy1 hy3
  exact lowerThresholdMax63_eval_of_lower_bounds L y hy1.le hy3.le

/-- Input permutations transport local MAX4 agreement at every sample. -/
theorem permuteInputs_preserves_maximum_sample_germs_core
    (S : Finset (Point 4)) (base : Network 4 6 3)
    (p : Equiv.Perm (Fin 4))
    (hbase : ∀ y ∈ permuteSample p S,
      base.eval =ᶠ[nhds y] Maximum 4) :
    ∀ x ∈ S, (Fiber.permuteInputs base p).eval =ᶠ[nhds x] Maximum 4 := by
  intro x hx
  have hmem : permutePoint p x ∈ permuteSample p S :=
    (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
  have hperm : Tendsto (permutePoint p) (nhds x)
      (nhds (permutePoint p x)) :=
    (permutePoint_hasFDerivAt p x).continuousAt
  filter_upwards [hperm.eventually (hbase (permutePoint p x) hmem)] with y hy
  rw [Fiber.permuteInputs_eval]
  change base.eval (permutePoint p y) = Maximum 4 y
  rw [hy]
  exact Fiber.maximum_permute p.symm y

#check @activeFeatureHat_eventually_eq_zero_of_strict_core
#check @lowerThresholdMax63_eventually_eq_maximum_core
#check @permuteInputs_preserves_maximum_sample_germs_core
#print axioms activeFeatureHat_eventually_eq_zero_of_strict_core
#print axioms lowerThresholdMax63_eventually_eq_maximum_core
#print axioms permuteInputs_preserves_maximum_sample_germs_core

end MaxCaterpillar.FiniteSampleFiber
