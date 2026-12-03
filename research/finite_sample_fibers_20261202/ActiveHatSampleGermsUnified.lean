import research.finite_sample_fibers_20261202.ActiveHatSampleGermsCore
import Mathlib.Tactic

/-!
# A unified pair-dominance proof of the same `(6,3)` sample-germ theorem

Both the unique-maximum and double-maximum query strata reduce to one local
condition: after permuting coordinates, the maximum of the first coordinate
pair is strictly larger than the maximum of the second pair.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

theorem maxPairA_eq_max_sub (L : ℝ) (x : Point 4) (hL : L ≤ x 1) :
    maxPairA L x = max (x 0) (x 1) - L := by
  rw [maxPairA, relu_of_nonneg (sub_nonneg.mpr hL)]
  have h := relu_sub_add (x 1) (x 0)
  rw [max_comm] at h
  linarith

theorem maxPairB_eq_max_sub (L : ℝ) (x : Point 4) (hL : L ≤ x 3) :
    maxPairB L x = max (x 2) (x 3) - L := by
  rw [maxPairB, relu_of_nonneg (sub_nonneg.mpr hL)]
  have h := relu_sub_add (x 3) (x 2)
  rw [max_comm] at h
  linarith

/-- Pair dominance, rather than a particular tie pattern, is exactly what is
needed to select the first pair locally. -/
theorem eventually_lowerThresholdMax63_eq_pairA_of_pair_dominance
    (L : ℝ) (z : Point 4)
    (hAB : maxPairB L z < maxPairA L z) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds z] fun x => maxPairA L x + L := by
  have hAc : Continuous (maxPairA L) :=
    (continuous_relu.comp ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_relu.comp ((continuous_apply 1).sub continuous_const))
  have hBc : Continuous (maxPairB L) :=
    (continuous_relu.comp ((continuous_apply 2).sub (continuous_apply 3))).add
      (continuous_relu.comp ((continuous_apply 3).sub continuous_const))
  have hev : ∀ᶠ x in nhds z, maxPairB L x < maxPairA L x :=
    hBc.continuousAt.eventually_lt hAc.continuousAt hAB
  filter_upwards [hev] with x hx
  rw [lowerThresholdMax63_eval]
  change max (maxPairA L x) (maxPairB L x) + L = maxPairA L x + L
  rw [max_eq_left hx.le]

/-- The single construction underlying both query strata.  The only query
geometry hypothesis is strict dominance of the first coordinate pair. -/
theorem exists_same63_pairDominance_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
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
    have hhat := activeFeatureHat_eventually_eq_zero_of_strict_core
      L w b M a ab k kb x hstrict (hmargin' x hx)
    have hbase := lowerThresholdMax63_eventually_eq_maximum_core
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhat] with y hby hhy
    change activeFeatureHat L w b M a ab k kb y = 0 at hhy
    rw [show net = activeFeatureHat63Net L w b M a ab k kb c from rfl,
      activeFeatureHat63Net_eval, hby, hhy, mul_zero, add_zero]
  have hbase := eventually_lowerThresholdMax63_eq_pairA_of_pair_dominance
    L z hAB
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
    have hvalue : maxPairA L z + L + c = o := by
      dsimp only [c]
      rw [hAz]
      ring
    convert doubleMax_local_algebra c (maxPairA L x) (maxPairA L z)
      L o (∑ i, g i * (x i - z i)) hc hvalue using 1 <;> ring
  refine ⟨net, hfit, hsample, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-- Queries with at most two maximizing coordinates can always be permuted so
that the first coordinate pair strictly dominates the second. -/
theorem exists_permutation_pairDominance_of_atMostTwoMaximizers
    (z : Point 4) (hmax : HasAtMostTwoMaximizers z) :
    ∃ p : Equiv.Perm (Fin 4),
      max (permutePoint p z 2) (permutePoint p z 3) <
        max (permutePoint p z 0) (permutePoint p z 1) := by
  rcases hmax with hunique | hdouble
  · obtain ⟨p, hp1, hp2, hp3⟩ :=
      exists_permutation_coordZero_uniqueMaximum z hunique
    refine ⟨p, ?_⟩
    exact (max_lt_iff.mpr ⟨hp2, hp3⟩).trans_le (le_max_left _ _)
  · obtain ⟨p, hp01, hp2, hp3⟩ :=
      exists_permutation_coordZeroOne_exactlyTwoMaxima z hdouble
    refine ⟨p, ?_⟩
    rw [← hp01, max_self]
    exact max_lt hp2 hp3

/-- The unified public theorem: a single pair-dominance construction and a
single permutation transport cover both one and two query maximizers. -/
theorem exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs_unified
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp⟩ :=
    exists_permutation_pairDominance_of_atMostTwoMaximizers z hmax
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
    exists_same63_pairDominance_arbitrary_jet_preserving_sample_germs
      S' z' hzS' hp o ho' g'
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hsample' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    exact permuteInputs_preserves_maximum_sample_germs_core S base p hsample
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

#check @exists_same63_pairDominance_arbitrary_jet_preserving_sample_germs
#check @exists_permutation_pairDominance_of_atMostTwoMaximizers
#check @exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs_unified
#print axioms exists_same63_pairDominance_arbitrary_jet_preserving_sample_germs
#print axioms exists_permutation_pairDominance_of_atMostTwoMaximizers
#print axioms exists_same63_atMostTwoMaximizers_arbitrary_jet_preserving_sample_germs_unified

end MaxCaterpillar.FiniteSampleFiber
