import research.finite_sample_fibers_20261202.FixedJetGaussianSmallRisk
import research.finite_sample_fibers_20261202.ActiveFiniteSeparator
import research.finite_sample_fibers_20261202.PairDominanceJetReplacementCompiler
import Mathlib.Tactic

/-!
# Arbitrarily small Gaussian risk with an exact malicious jet

This is the canonical pair-dominant query case.  The finite dataset is
arbitrary.  We first move the threshold core far into the lower Gaussian
tail, then squeeze the active feature hat around its separating hyperplane.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory Set Fiber

theorem lowerThresholdMax63_eval_eq_lowerThresholdMax42_eval_smallRisk
    (L : ℝ) (x : Point 4) :
    (lowerThresholdMax63 L).eval x = (lowerThresholdMax42 L).eval x := by
  rw [lowerThresholdMax63_eval, lowerThresholdMax42_eval]

theorem lowerThresholdMax63_gaussianRisk_tendsto_zero :
    Tendsto (fun L : ℝ =>
      squaredRisk (standardGaussian 4) (lowerThresholdMax63 L).eval (Maximum 4))
      atBot (nhds 0) := by
  simpa only [squaredRisk,
    lowerThresholdMax63_eval_eq_lowerThresholdMax42_eval_smallRisk] using
      lowerThresholdMax42_gaussianRisk_tendsto_zero

/-- At a pair-dominant query, a fixed wrong value and arbitrary gradient can
be retained while standard-Gaussian MSE is made smaller than any positive
tolerance, still in the `(6,3)` architecture and preserving all sample germs. -/
theorem exists_same63_pairDominance_fixed_jet_gaussianRisk_lt
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) < ε ∧
      ∃ J : CompiledLocalAffineJet S z g o,
        J.c = o - Maximum 4 z ∧ J.cutoff.L < z 1 ∧
        J.cutoff.L < z 3 ∧
        J.cutoff.w 0 ≠ 0 ∧
        (compiledActiveFeatureNet J.cutoff J.c 1).eval = net.eval := by
  classical
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let a : Point 4 := doubleMaxAffineSlope c g
  let ab : ℝ := doubleMaxAffineBias c g z
  let k : Fin 4 → ℝ := doubleMaxCoreCoeffs c
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  have hbaseEv : ∀ᶠ L : ℝ in atBot,
      squaredRisk (standardGaussian 4)
        (lowerThresholdMax63 L).eval (Maximum 4) < ε / 4 :=
    lowerThresholdMax63_gaussianRisk_tendsto_zero.eventually
      (Iio_mem_nhds (by linarith))
  have hlowEv : ∀ᶠ L : ℝ in atBot, L ≤ L₀ - 1 := eventually_le_atBot _
  obtain ⟨L, hbaseSmall, hLlow⟩ := (hbaseEv.and hlowEv).exists
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> linarith [h.1, h.2]
  have hLz0 := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by linarith [hLz0.1]
  have hLz3 : L < z 3 := by linarith [hLz0.2]
  have hAform : maxPairA L z = max (z 0) (z 1) - L :=
    maxPairA_eq_max_sub L z hLz1.le
  have hBform : maxPairB L z = max (z 2) (z 3) - L :=
    maxPairB_eq_max_sub L z hLz3.le
  have hAB : maxPairB L z < maxPairA L z := by
    rw [hAform, hBform]
    linarith
  have hAz : maxPairA L z + L = Maximum 4 z := by
    have hbase : (lowerThresholdMax63 L).eval z = Maximum 4 z :=
      lowerThresholdMax63_eval_of_lower_bounds L z hLz1.le hLz3.le
    rw [lowerThresholdMax63_eval] at hbase
    change max (maxPairA L z) (maxPairB L z) + L = Maximum 4 z at hbase
    rw [max_eq_left hAB.le] at hbase
    exact hbase
  let kb : ℝ := doubleMaxCoreBias L c z
  let z' : Point 4 := coordinateStep z 0
  have hzz' : z ≠ z' := (coordinateStep_ne z 0).symm
  have hzinsert : z ∉ insert z' S := by simp [hzz', hzS]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator (insert z' S) z hzinsert
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x (Finset.mem_insert_of_mem hx)
  have hw0 : w 0 ≠ 0 := by
    have hz'margin : 1 ≤ |jetProbe w b z'| :=
      by simpa [jetProbe, mul_comm] using hmargin z' (Finset.mem_insert_self z' S)
    intro hw
    have hz'zero : jetProbe w b z' = 0 := by
      rw [show z' = coordinateStep z 0 from rfl,
        jetProbe_coordinateStep, hcenter', hw, add_zero]
    rw [hz'zero, abs_zero] at hz'margin
    linarith
  let sampleBound : ℝ := 3 + ∑ x in S,
    (|affineCorrection a ab x| + |coreFeatureCorrection L k kb x|)
  have hhatEv : ∀ᶠ M : ℝ in atTop,
      ∫ x, (activeFeatureHat L w b M a ab k kb x) ^ 2
          ∂standardGaussian 4 < ε / (4 * c ^ 2) :=
    (activeFeatureHat_sq_integral_tendsto_zero L w b hw0 a ab k kb).eventually
      (Iio_mem_nhds
        (div_pos hε (mul_pos (by norm_num) (sq_pos_of_ne_zero c hc))))
  have hlargeEv : ∀ᶠ M : ℝ in atTop, sampleBound + 1 ≤ M :=
    eventually_ge_atTop _
  obtain ⟨M, hhatSmall, hMlarge⟩ := (hhatEv.and hlargeEv).exists
  let net : Network 4 6 3 :=
    canonicalActiveFeatureHat63Net L w b M a ab k kb c
  have hstrict : ∀ x ∈ S, 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| < M := by
    intro x hx
    have hterm : |affineCorrection a ab x| +
        |coreFeatureCorrection L k kb x| ≤
        ∑ y in S, (|affineCorrection a ab y| +
          |coreFeatureCorrection L k kb y|) :=
      Finset.single_le_sum
        (fun y _ => add_nonneg
          (abs_nonneg (affineCorrection a ab y))
          (abs_nonneg (coreFeatureCorrection L k kb y))) hx
    dsimp only [sampleBound] at hMlarge
    linarith
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hhat : activeFeatureHat L w b M a ab k kb x = 0 :=
      activeFeatureHat_eq_zero_of_large L w b M a ab k kb x
        (hstrict x hx).le (hmargin' x hx)
    rw [show net = canonicalActiveFeatureHat63Net L w b M a ab k kb c from rfl,
      canonicalActiveFeatureHat63Net_eval, hhat, mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x
        (hLS x hx).1.le (hLS x hx).2.le]
  have hsample : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hhat := activeFeatureHat_eventually_eq_zero_of_strict_core
      L w b M a ab k kb x (hstrict x hx) (hmargin' x hx)
    have hbase := lowerThresholdMax63_eventually_eq_maximum_core
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhat] with y hby hhy
    change activeFeatureHat L w b M a ab k kb y = 0 at hhy
    rw [show net = canonicalActiveFeatureHat63Net L w b M a ab k kb c from rfl,
      canonicalActiveFeatureHat63Net_eval, hby, hhy, mul_zero, add_zero]
  have hbaseLocal := eventually_lowerThresholdMax63_eq_pairA_of_pair_dominance
    L z hAB
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_doubleMax_self c g z
  have hk0 : coreFeatureCorrection L k kb z = 0 := by
    dsimp only [k, kb]
    rw [coreFeatureCorrection_doubleMax L c hc z z]
    ring
  have hhatLocal := activeFeatureHat_eventually_eq
    L w b M a ab k kb z hcenter' ha0 hk0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbaseLocal, hhatLocal] with x hbx hhx
    rw [show net = canonicalActiveFeatureHat63Net L w b M a ab k kb c from rfl,
      canonicalActiveFeatureHat63Net_eval, hbx, hhx]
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
    have hvalue : maxPairA L z + L + c = o := by
      dsimp only [c]
      rw [hAz]
      ring
    convert doubleMax_local_algebra c (maxPairA L x) (maxPairA L z)
      L o (∑ i, g i * (x i - z i)) hc hvalue using 1 <;> ring
  let D : StrictFiniteSampleCutoff S :=
    ⟨L, w, b, M, a, ab, k, kb, hLS, hstrict, hmargin'⟩
  have hnetFormula : net.eval =ᶠ[nhds z] fun x =>
      (lowerThresholdMax63 D.L).eval x +
        c * (1 + coreFeatureCorrection D.L D.k D.kb x -
          2 * affineCorrection D.a D.ab x) := by
    filter_upwards [hhatLocal] with x hx
    rw [show net = canonicalActiveFeatureHat63Net L w b M a ab k kb c from rfl,
      canonicalActiveFeatureHat63Net_eval, hx]
  have hidentity : (fun x =>
      (lowerThresholdMax63 D.L).eval x +
        c * (1 + coreFeatureCorrection D.L D.k D.kb x -
          2 * affineCorrection D.a D.ab x)) =ᶠ[nhds z]
      prescribedJet z g o := hnetFormula.symm.trans hlocal
  let J : CompiledLocalAffineJet S z g o :=
    ⟨D, c, by simpa [D] using hcenter', by simpa [D] using ha0,
      by simpa [D] using hk0, hidentity⟩
  have hnetInt := Network.integrable_sq_error_maximum_standardGaussian net
  have hbaseInt := Network.integrable_sq_error_maximum_standardGaussian
    (lowerThresholdMax63 L)
  have hhatInt : Integrable (fun x : Point 4 =>
      (activeFeatureHat L w b M a ab k kb x) ^ 2)
      (standardGaussian 4) := by
    let C : ℝ := 3 + |kb| + (|k 0| + |k 1| + |k 2| + |k 3|) *
      (2 + |L|)
    apply ((standardGaussian_integrable_linearGrowth_sq 4).const_mul (C ^ 2)).mono'
    · exact ((continuous_activeFeatureHat L w b M a ab k kb).pow 2).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := activeFeatureHat_abs_le_linearGrowth L w b M a ab k kb x
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have hG : 0 ≤ 1 + ∑ i : Fin 4, |x i| :=
        add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
      have habs : |activeFeatureHat L w b M a ab k kb x| ≤
          |C * (1 + ∑ i : Fin 4, |x i|)| := by
        rw [abs_of_nonneg (mul_nonneg hC hG)]
        simpa only [C] using h
      exact (sq_le_sq.mpr habs).trans_eq (by ring)
  have hsquare (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    nlinarith [sq_nonneg (u - v)]
  have hriskBound : squaredRisk (standardGaussian 4) net.eval (Maximum 4) ≤
      2 * squaredRisk (standardGaussian 4)
        (lowerThresholdMax63 L).eval (Maximum 4) +
      2 * c ^ 2 * ∫ x, (activeFeatureHat L w b M a ab k kb x) ^ 2
        ∂standardGaussian 4 := by
    unfold squaredRisk
    calc
      ∫ x, (net.eval x - Maximum 4 x) ^ 2 ∂standardGaussian 4 ≤
          ∫ x, (2 * ((lowerThresholdMax63 L).eval x - Maximum 4 x) ^ 2 +
            2 * c ^ 2 * (activeFeatureHat L w b M a ab k kb x) ^ 2)
            ∂standardGaussian 4 := by
        apply integral_mono_ae hnetInt
          ((hbaseInt.const_mul 2).add (hhatInt.const_mul (2 * c ^ 2)))
        apply ae_of_all
        intro x
        change ((canonicalActiveFeatureHat63Net L w b M a ab k kb c).eval x -
          Maximum 4 x) ^ 2 ≤
            2 * ((lowerThresholdMax63 L).eval x - Maximum 4 x) ^ 2 +
              2 * c ^ 2 * (activeFeatureHat L w b M a ab k kb x) ^ 2
        rw [canonicalActiveFeatureHat63Net_eval]
        convert hsquare
          ((lowerThresholdMax63 L).eval x - Maximum 4 x)
          (c * activeFeatureHat L w b M a ab k kb x) using 1 <;> ring
      _ = 2 * ∫ x, ((lowerThresholdMax63 L).eval x - Maximum 4 x) ^ 2
            ∂standardGaussian 4 +
          2 * c ^ 2 * ∫ x, (activeFeatureHat L w b M a ab k kb x) ^ 2
            ∂standardGaussian 4 := by
        rw [integral_add (hbaseInt.const_mul 2) (hhatInt.const_mul (2 * c ^ 2)),
          integral_mul_left, integral_mul_left]
  have hriskSmall : squaredRisk (standardGaussian 4) net.eval (Maximum 4) < ε := by
    apply lt_of_le_of_lt hriskBound
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero c hc
    have hscaled := mul_lt_mul_of_pos_left hhatSmall
      (mul_pos (by norm_num : (0 : ℝ) < 4) hc2)
    have hden : 4 * c ^ 2 ≠ 0 := ne_of_gt
      (mul_pos (by norm_num : (0 : ℝ) < 4) hc2)
    rw [mul_div_cancel' ε hden] at hscaled
    nlinarith
  refine ⟨net, hfit, hsample, ?_, ?_, hriskSmall, J, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal
  · simpa [J, D] using hLz1
  · simpa [J, D] using hLz3
  · simpa [J, D] using hw0
  · funext x
    rw [compiledActiveFeatureNet_eval, StrictFiniteSampleCutoff.replacement,
      show net = canonicalActiveFeatureHat63Net L w b M a ab k kb c from rfl,
      canonicalActiveFeatureHat63Net_eval]
    simp [J, D]

#check @lowerThresholdMax63_gaussianRisk_tendsto_zero
#check @exists_same63_pairDominance_fixed_jet_gaussianRisk_lt
#print axioms exists_same63_pairDominance_fixed_jet_gaussianRisk_lt

end MaxCaterpillar.FiniteSampleFiber
