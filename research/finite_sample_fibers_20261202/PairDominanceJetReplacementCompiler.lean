import research.finite_sample_fibers_20261202.LocalAffineJetReplacementCompiler
import Mathlib.Tactic

/-! # Compile pair dominance into a same-`(6,3)` local affine-jet replacement -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

theorem maxPairA_eq_max_sub_compiler
    (L : ℝ) (x : Point 4) (hL : L ≤ x 1) :
    maxPairA L x = max (x 0) (x 1) - L := by
  rw [maxPairA, relu_of_nonneg (sub_nonneg.mpr hL)]
  have h := relu_sub_add (x 1) (x 0)
  rw [max_comm] at h
  linarith

theorem maxPairB_eq_max_sub_compiler
    (L : ℝ) (x : Point 4) (hL : L ≤ x 3) :
    maxPairB L x = max (x 2) (x 3) - L := by
  rw [maxPairB, relu_of_nonneg (sub_nonneg.mpr hL)]
  have h := relu_sub_add (x 3) (x 2)
  rw [max_comm] at h
  linarith

theorem eventually_lowerThresholdMax63_eq_pairA_compiler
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

/-- A compiled semantic replacement: strict sample cutoff data together with
the centered query data and the final affine-jet identity. -/
structure CompiledLocalAffineJet
    (S : Finset (Point 4)) (z g : Point 4) (o : ℝ) where
  cutoff : StrictFiniteSampleCutoff S
  c : ℝ
  queryProbe : jetProbe cutoff.w cutoff.b z = 0
  queryAffineCenter : affineCorrection cutoff.a cutoff.ab z = 0
  queryCoreCenter :
    coreFeatureCorrection cutoff.L cutoff.k cutoff.kb z = 0
  queryIdentity : (fun x =>
    (lowerThresholdMax63 cutoff.L).eval x +
      c * (1 + coreFeatureCorrection cutoff.L cutoff.k cutoff.kb x -
        2 * affineCorrection cutoff.a cutoff.ab x)) =ᶠ[nhds z]
          prescribedJet z g o

theorem CompiledLocalAffineJet.compile
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJet S z g o) :
    (∀ x ∈ S,
      J.cutoff.replacement J.c 1 =ᶠ[nhds x] Maximum 4) ∧
      J.cutoff.replacement J.c 1 z = o ∧
      HasFDerivAt (J.cutoff.replacement J.c 1)
        (jetInputGradientCLM g) z :=
  J.cutoff.compile_localAffineJet z g o J.c J.queryProbe
    J.queryAffineCenter J.queryCoreCenter J.queryIdentity

/-- The native `(6,3)` network realization of every scaled replacement. -/
noncomputable def compiledActiveFeatureNet
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (c t : ℝ) : Network 4 6 3 :=
  activeFeatureHat63Net D.L D.w D.b D.M D.a D.ab D.k D.kb (t * c)

theorem compiledActiveFeatureNet_eval
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (c t : ℝ) (x : Point 4) :
    (compiledActiveFeatureNet D c t).eval x = D.replacement c t x := by
  rw [compiledActiveFeatureNet, activeFeatureHat63Net_eval,
    StrictFiniteSampleCutoff.replacement]

theorem continuous_compiledActiveFeatureNet
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S) (c : ℝ) :
    Continuous (compiledActiveFeatureNet D c) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  exact continuous_pi fun q => by
    fin_cases q <;> simp [compiledActiveFeatureNet, activeFeatureHat63Net] <;>
      continuity

/-- The compiler simultaneously gives the endpoint network theorem and a
parameter path from its dormant scale-zero realization. -/
theorem CompiledLocalAffineJet.realize_with_sampleGerm_path
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJet S z g o) :
    ∃ start net : Network 4 6 3,
      JoinedIn (MaximumSampleGermSet S) start net ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  let family : ℝ → Network 4 6 3 := compiledActiveFeatureNet J.cutoff J.c
  let start := family 0
  let net := family 1
  have hpath : JoinedIn (MaximumSampleGermSet S) start net := by
    exact J.cutoff.joinedIn_of_continuous_realization J.c family
      (continuous_compiledActiveFeatureNet J.cutoff J.c)
      (compiledActiveFeatureNet_eval J.cutoff J.c)
  have hend := J.cutoff.compile_network_endpoint net z g o J.c
    (compiledActiveFeatureNet_eval J.cutoff J.c 1) J.compile
  exact ⟨start, net, hpath, hend⟩

/-- Pair dominance supplies all fields of the abstract compiler. -/
theorem exists_compiledLocalAffineJet_of_pairDominance
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    Nonempty (CompiledLocalAffineJet S z g o) := by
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
    constructor
    · dsimp only [L]
      linarith
    · dsimp only [L]
      linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  have hAform : maxPairA L z = max (z 0) (z 1) - L :=
    maxPairA_eq_max_sub_compiler L z hLz1.le
  have hBform : maxPairB L z = max (z 2) (z 3) - L :=
    maxPairB_eq_max_sub_compiler L z hLz3.le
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
  have hstrict : ∀ x ∈ S, 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| < M := by
    intro x hx
    have hterm : |affineCorrection a ab x| +
        |coreFeatureCorrection L k kb x| ≤
        ∑ y in S, (|affineCorrection a ab y| +
          |coreFeatureCorrection L k kb y|) :=
      Finset.single_le_sum (fun y _ => add_nonneg
        (abs_nonneg (affineCorrection a ab y))
        (abs_nonneg (coreFeatureCorrection L k kb y))) hx
    dsimp only [M]
    linarith
  let D : StrictFiniteSampleCutoff S :=
    ⟨L, w, b, M, a, ab, k, kb, hLS, hstrict, hmargin'⟩
  have ha0 : affineCorrection D.a D.ab z = 0 := by
    dsimp only [D, a, ab]
    exact affineCorrection_doubleMax_self c g z
  have hk0 : coreFeatureCorrection D.L D.k D.kb z = 0 := by
    dsimp only [D, k, kb]
    rw [coreFeatureCorrection_doubleMax L c hc z z]
    ring
  have hbase := eventually_lowerThresholdMax63_eq_pairA_compiler L z hAB
  have hidentity : (fun x =>
      (lowerThresholdMax63 D.L).eval x +
        c * (1 + coreFeatureCorrection D.L D.k D.kb x -
          2 * affineCorrection D.a D.ab x)) =ᶠ[nhds z]
      prescribedJet z g o := by
    filter_upwards [hbase] with x hbx
    dsimp only [D] at hbx ⊢
    rw [hbx]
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
  let J : CompiledLocalAffineJet S z g o :=
    ⟨D, c, hcenter', ha0, hk0, hidentity⟩
  exact ⟨J⟩

theorem exists_permutation_pairDominance_compiler
    (z : Point 4) (hmax : HasAtMostTwoMaximizers z) :
    ∃ p : Equiv.Perm (Fin 4),
      max (permutePoint p z 2) (permutePoint p z 3) <
        max (permutePoint p z 0) (permutePoint p z 1) := by
  rcases hmax with hunique | hdouble
  · obtain ⟨p, _hp1, hp2, hp3⟩ :=
      exists_permutation_coordZero_uniqueMaximum z hunique
    refine ⟨p, (max_lt hp2 hp3).trans_le (le_max_left _ _)⟩
  · obtain ⟨p, hp01, hp2, hp3⟩ :=
      exists_permutation_coordZeroOne_exactlyTwoMaxima z hdouble
    refine ⟨p, ?_⟩
    rw [← hp01, max_self]
    exact max_lt hp2 hp3

/-- Same public endpoint theorem, now factored through the reusable semantic
compiler and a separate native-network bridge. -/
theorem exists_same63_atMostTwoMaximizers_arbitrary_jet_compiled
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp⟩ := exists_permutation_pairDominance_compiler z hmax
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
  obtain ⟨J⟩ := exists_compiledLocalAffineJet_of_pairDominance
    S' z' hzS' hp o ho' g'
  let base : Network 4 6 3 := compiledActiveFeatureNet J.cutoff J.c 1
  have hend := J.cutoff.compile_network_endpoint base z' g' o J.c
    (compiledActiveFeatureNet_eval J.cutoff J.c 1) J.compile
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact (permuteInputs_preserves_maximum_sample_germs_core
      S base p hend.1 x hx).self_of_nhds
  have hsample' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 :=
    permuteInputs_preserves_maximum_sample_germs_core S base p hend.1
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hend.2.1
  have hcomp := hend.2.2.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
    apply hcomp.congr_of_eventuallyEq
    exact Filter.eventually_of_forall fun x => by
      dsimp only [net]
      rw [Fiber.permuteInputs_eval]
      rfl
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  exact ⟨net, hfit', hsample', hvalue', hderiv'⟩

#check @CompiledLocalAffineJet.realize_with_sampleGerm_path
#check @exists_compiledLocalAffineJet_of_pairDominance
#check @exists_same63_atMostTwoMaximizers_arbitrary_jet_compiled
#print axioms CompiledLocalAffineJet.realize_with_sampleGerm_path
#print axioms exists_compiledLocalAffineJet_of_pairDominance
#print axioms exists_same63_atMostTwoMaximizers_arbitrary_jet_compiled

end MaxCaterpillar.FiniteSampleFiber
