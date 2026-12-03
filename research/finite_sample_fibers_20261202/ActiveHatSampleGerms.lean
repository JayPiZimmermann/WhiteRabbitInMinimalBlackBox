import research.finite_sample_fibers_20261202.ActiveFeatureHatJetAtMostTwoMax
import Mathlib.Tactic

/-!
# Sample-germ preservation for the same `(6,3)` active-hat construction

The strict cutoff margin used here makes the active correction vanish on a
neighborhood of every sampled point, not merely at the sampled point itself.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

/-- A strict cutoff margin makes the affine active hat identically zero near
the separated point. -/
theorem activeAffineHat_eventually_eq_zero_of_strict
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (x : Point 4)
    (hM : 2 + |affineCorrection a ab x| < M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeAffineHat w b M a ab =ᶠ[nhds x] 0 := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x)]
  have houter :
      3 - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) < 0 := by
    rcases le_total 0 (jetProbe w b x) with ht | ht
    · have ht1 : 1 ≤ jetProbe w b x := by
        simpa [abs_of_nonneg ht] using hsep
      have hmul := mul_le_mul_of_nonneg_left ht1 hM0
      have hraw : 3 < 1 + M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 - M * jetProbe w b x + affineCorrection a ab x)]
    · have ht1 : 1 ≤ -jetProbe w b x := by
        simpa [abs_of_nonpos ht] using hsep
      have hmul := mul_le_mul_of_nonneg_left ht1 hM0
      have hraw : 3 < 1 - M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 + M * jetProbe w b x + affineCorrection a ab x)]
  have hc : Continuous (fun y : Point 4 =>
      3 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y)) := by
    have hac : Continuous (affineCorrection a ab) :=
      (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const
    have hp : Continuous (fun y : Point 4 =>
        1 + M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.add (continuous_const.mul (continuous_jetProbe w b))).add hac
    have hm : Continuous (fun y : Point 4 =>
        1 - M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.sub (continuous_const.mul (continuous_jetProbe w b))).add hac
    exact (continuous_const.sub (continuous_relu.comp hp)).sub
      (continuous_relu.comp hm)
  have hev : ∀ᶠ y in nhds x,
      3 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y) < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const houter
  filter_upwards [hev] with y hy
  rw [activeAffineHat, relu_of_nonpos hy.le]
  rfl

/-- The analogous strict-margin statement for the feature-carrying active
hat used at a double maximum. -/
theorem activeFeatureHat_eventually_eq_zero_of_strict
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

/-- Strict lower thresholds make the base network agree with MAX4 on a whole
neighborhood, including around tied sampled inputs. -/
theorem lowerThresholdMax63_eventually_eq_maximum
    (L : ℝ) (x : Point 4) (h1 : L < x 1) (h3 : L < x 3) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds x] Maximum 4 := by
  have he1 : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1
  have he3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3
  filter_upwards [he1, he3] with y hy1 hy3
  exact lowerThresholdMax63_eval_of_lower_bounds L y hy1.le hy3.le

/-- At a canonical unique-maximum query, the strict-margin `(6,3)` active-hat
network realizes the prescribed off-sample first jet while agreeing with MAX4
on a neighborhood of every sampled point. -/
theorem exists_same63_coordZeroUniqueMax_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let a : Point 4 := activeAffineHatSlope c g
  let ab : ℝ := activeAffineHatBias c g z
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 3 + ∑ x in S, |affineCorrection a ab x|
  let net : Network 4 6 3 := activeAffineHat63Net L w b M a ab c
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hterm : |affineCorrection a ab x| ≤
        ∑ y in S, |affineCorrection a ab y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (affineCorrection a ab y)) hx
    have hhat : activeAffineHat w b M a ab x = 0 := by
      apply activeAffineHat_eq_zero_of_large
      · dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hhat, mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x
        (hLS x hx).1.le (hLS x hx).2.le]
  have hsample : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hterm : |affineCorrection a ab x| ≤
        ∑ y in S, |affineCorrection a ab y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (affineCorrection a ab y)) hx
    have hstrict : 2 + |affineCorrection a ab x| < M := by
      dsimp only [M]
      linarith
    have hhat := activeAffineHat_eventually_eq_zero_of_strict
      w b M a ab x hstrict (hmargin' x hx)
    have hbase := lowerThresholdMax63_eventually_eq_maximum
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhat] with y hby hhy
    change activeAffineHat w b M a ab y = 0 at hhy
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hby, hhy, mul_zero, add_zero]
  have hbase := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hLz1 hLz3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_activeAffineHat_self c g z
  have hhatlocal := activeAffineHat_eventually_eq w b M a ab z hcenter' ha0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhatlocal] with x hbx hhx
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hbx, hhx]
    simp only [prescribedJet, affineCorrection, a, ab,
      activeAffineHatSlope, activeAffineHatBias, coordinateZeroSlope,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, add_zero,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    have hc' : o - z 0 ≠ 0 := by simpa [c, hmaxz] using hc
    rw [hmaxz]
    field_simp [hc']
    ring
  refine ⟨net, hfit, hsample, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-- At a canonical double-maximum query, the strict-margin feature hat has
the same sample-germ preservation property. -/
theorem exists_same63_coordZeroOneDoubleMax_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 0 = z 1) (h20 : z 2 < z 0) (h30 : z 3 < z 0)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, h01, max_self]
    rw [max_eq_left]
    exact max_le (by linarith) (by linarith)
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let a : Point 4 := doubleMaxAffineSlope c g
  let ab : ℝ := doubleMaxAffineBias c g z
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  let k : Fin 4 → ℝ := doubleMaxCoreCoeffs c
  let kb : ℝ := doubleMaxCoreBias L c z
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 3 + ∑ x in S,
    (|affineCorrection a ab x| + |coreFeatureCorrection L k kb x|)
  let net : Network 4 6 3 := activeFeatureHat63Net L w b M a ab k kb c
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hterm : |affineCorrection a ab x| +
        |coreFeatureCorrection L k kb x| ≤
        ∑ y in S, (|affineCorrection a ab y| +
          |coreFeatureCorrection L k kb y|) :=
      Finset.single_le_sum (fun y _ => add_nonneg
        (abs_nonneg (affineCorrection a ab y))
        (abs_nonneg (coreFeatureCorrection L k kb y))) hx
    have hhat : activeFeatureHat L w b M a ab k kb x = 0 := by
      apply activeFeatureHat_eq_zero_of_large
      · dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hhat, mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x
        (hLS x hx).1.le (hLS x hx).2.le]
  have hsample : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hterm : |affineCorrection a ab x| +
        |coreFeatureCorrection L k kb x| ≤
        ∑ y in S, (|affineCorrection a ab y| +
          |coreFeatureCorrection L k kb y|) :=
      Finset.single_le_sum (fun y _ => add_nonneg
        (abs_nonneg (affineCorrection a ab y))
        (abs_nonneg (coreFeatureCorrection L k kb y))) hx
    have hstrict : 2 + |affineCorrection a ab x| +
        |coreFeatureCorrection L k kb x| < M := by
      dsimp only [M]
      linarith
    have hhat := activeFeatureHat_eventually_eq_zero_of_strict
      L w b M a ab k kb x hstrict (hmargin' x hx)
    have hbase := lowerThresholdMax63_eventually_eq_maximum
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhat] with y hby hhy
    change activeFeatureHat L w b M a ab k kb y = 0 at hhy
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hby, hhy, mul_zero, add_zero]
  have hbase := eventually_lowerThresholdMax63_eq_pairA
    L z h01 h20 h30 hLz1 hLz3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_doubleMax_self c g z
  have hk0 : coreFeatureCorrection L k kb z = 0 := by
    dsimp only [k, kb]
    rw [coreFeatureCorrection_doubleMax L c hc z z]
    ring
  have hhatlocal := activeFeatureHat_eventually_eq
    L w b M a ab k kb z hcenter' ha0 hk0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhatlocal] with x hbx hhx
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hbx, hhx]
    have hkx : coreFeatureCorrection L k kb x =
        -(maxPairA L x - maxPairA L z) / c := by
      dsimp only [k, kb]
      exact coreFeatureCorrection_doubleMax L c hc z x
    rw [hkx]
    have hax : affineCorrection a ab x =
        -(∑ i, g i * (x i - z i)) / (2 * c) := by
      dsimp only [a, ab]
      exact affineCorrection_doubleMax c hc g z x
    rw [hax]
    simp only [prescribedJet]
    have hAz : maxPairA L z + L = z 0 := by
      rw [maxPairA, h01, sub_self,
        relu_of_nonneg (by linarith : 0 ≤ z 1 - L)]
      norm_num [relu]
    have hvalue : maxPairA L z + L + c = o := by
      dsimp only [c]
      rw [hmaxz, hAz]
      ring
    convert doubleMax_local_algebra c (maxPairA L x) (maxPairA L z)
      L o (∑ i, g i * (x i - z i)) hc hvalue using 1 <;> ring
  refine ⟨net, hfit, hsample, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

theorem permuteInputs_preserves_maximum_sample_germs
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

/-- Coordinate-permutation transport of the strict-margin unique-maximum
construction. -/
theorem exists_same63_uniqueMaximum_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_permutation_coordZero_uniqueMaximum z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z := Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa [hmaxeq] using ho
  obtain ⟨base, hfit, hsample, hvalue, hderiv⟩ :=
    exists_same63_coordZeroUniqueMax_arbitrary_jet_preserving_sample_germs
      S' z' hzS' hp1 hp2 hp3 o ho' g'
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hsample' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    exact permuteInputs_preserves_maximum_sample_germs S base p hsample
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hvalue
  have hcomp := hderiv.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
    apply hcomp.congr_of_eventuallyEq
    exact Filter.eventually_of_forall fun x => by
      dsimp only [net]
      rw [Fiber.permuteInputs_eval]
      rfl
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  exact ⟨net, hfit', hsample', hvalue', hderiv'⟩

/-- Coordinate-permutation transport of the strict-margin double-maximum
construction. -/
theorem exists_same63_exactlyTwoMaxima_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasExactlyTwoMaxima z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp01, hp2, hp3⟩ :=
    exists_permutation_coordZeroOne_exactlyTwoMaxima z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z := Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa [hmaxeq] using ho
  obtain ⟨base, hfit, hsample, hvalue, hderiv⟩ :=
    exists_same63_coordZeroOneDoubleMax_arbitrary_jet_preserving_sample_germs
      S' z' hzS' hp01 hp2 hp3 o ho' g'
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hsample' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    exact permuteInputs_preserves_maximum_sample_germs S base p hsample
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hvalue
  have hcomp := hderiv.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
    apply hcomp.congr_of_eventuallyEq
    exact Filter.eventually_of_forall fun x => by
      dsimp only [net]
      rw [Fiber.permuteInputs_eval]
      rfl
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  exact ⟨net, hfit', hsample', hvalue', hderiv'⟩

/-- Main strict-margin theorem: for every arbitrary finite sample, any query
with at most two maximizing coordinates admits an arbitrary nontrivial value
and arbitrary input gradient in the same `(6,3)` architecture, while the
network remains exactly MAX4 on a neighborhood of every sample point. -/
theorem exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  rcases hmax with hunique | hdouble
  · exact exists_same63_uniqueMaximum_arbitrary_jet_preserving_sample_germs
      S z hzS hunique o ho g
  · exact exists_same63_exactlyTwoMaxima_arbitrary_jet_preserving_sample_germs
      S z hzS hdouble o ho g

/-- The coordinate vector for the gradient of the `i`th input coordinate. -/
def standardBasisGradient (i : Fin 4) : Point 4 :=
  fun j => if j = i then 1 else 0

theorem jetInputGradientCLM_standardBasis (i : Fin 4) :
    jetInputGradientCLM (standardBasisGradient i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i := by
  ext x
  simp [jetInputGradientCLM_apply, standardBasisGradient]

/-- At a unique MAX4 input, the target gradient is exactly the standard
basis vector of the winning coordinate. -/
theorem maximum_four_hasFDerivAt_of_unique_winner
    (x : Point 4) (i : Fin 4)
    (hi : ∀ j : Fin 4, j ≠ i → x j < x i) :
    HasFDerivAt (Maximum 4)
      (jetInputGradientCLM (standardBasisGradient i)) x := by
  have hall : ∀ᶠ y in nhds x, ∀ j : Fin 4, j ≠ i → y j < y i := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.eventually_of_forall fun _ hj => (hj hji).elim
    · exact (continuous_apply j).continuousAt.eventually_lt
        (continuous_apply i).continuousAt (hi j hji) |>.mono
          (fun y hy _ => hy)
  have hlocal : (Maximum 4) =ᶠ[nhds x] fun y => y i := by
    filter_upwards [hall] with y hy
    apply le_antisymm
    · exact (Frontier.Maximum_le_iff _ _).2 fun j => by
        by_cases hji : j = i
        · simpa [hji]
        · exact (hy j hji).le
    · exact Frontier.le_Maximum y i
  rw [jetInputGradientCLM_standardBasis]
  exact (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.congr_of_eventuallyEq
    hlocal

/-- Consequently, any network preserving the MAX4 germ at a uniquely
maximized sample has the target standard-basis gradient there. -/
theorem sample_germ_hasFDerivAt_standardBasis
    (net : Network 4 6 3) (x : Point 4)
    (hgerm : net.eval =ᶠ[nhds x] Maximum 4)
    (hmax : HasUniqueMaximum x) :
    ∃ i : Fin 4,
      (∀ j : Fin 4, j ≠ i → x j < x i) ∧
      HasFDerivAt net.eval
        (jetInputGradientCLM (standardBasisGradient i)) x := by
  obtain ⟨i, hi⟩ := hmax
  refine ⟨i, hi, ?_⟩
  exact (maximum_four_hasFDerivAt_of_unique_winner x i hi).congr_of_eventuallyEq hgerm

#check @activeAffineHat_eventually_eq_zero_of_strict
#check @activeFeatureHat_eventually_eq_zero_of_strict
#check @lowerThresholdMax63_eventually_eq_maximum
#check @exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs
#check @sample_germ_hasFDerivAt_standardBasis
#print axioms activeAffineHat_eventually_eq_zero_of_strict
#print axioms activeFeatureHat_eventually_eq_zero_of_strict
#print axioms lowerThresholdMax63_eventually_eq_maximum
#print axioms exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs
#print axioms sample_germ_hasFDerivAt_standardBasis

end MaxCaterpillar.FiniteSampleFiber
