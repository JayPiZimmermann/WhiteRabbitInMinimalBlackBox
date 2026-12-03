import research.finite_sample_fibers_20261202.Max63SamplePath
import research.finite_sample_fibers_20261202.ActiveHatSampleGermsUnified
import Mathlib.Tactic

/-!
# A sample-germ path from true MAX4 to an arbitrary off-sample first jet

For a query with at most two maximizing coordinates and a prescribed value
different from MAX4, this file strengthens the existing same-`(6,3)` jet
construction: the malicious endpoint is connected to a globally exact MAX4
network by an explicit path in the finite sample-germ fiber.

The pair-dominant theorem starts at the canonical `maxFourNet`.  The fully
permutation-invariant theorem exposes the (permuted) globally exact starting
network.  No assertion is made that the whole sample fiber is path connected.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

/-! ## The active feature hat in the canonical signed-network slot order -/

/-- The active-feature endpoint, with the four threshold-core features kept in
the slot order reached by `eraseNegativeSecond63`. -/
noncomputable def canonicalActiveFeatureHat63Net
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0],
    fun i => M * w i + a i, ![0, 0, 0, 1], fun i => -M * w i + a i]
  b₁ := ![0, 0, -L, 1 + M * b + ab, -L, 1 - M * b + ab]
  W₂ := ![
    ![0, 1, 0, 0, 1, 0],
    ![k 0, k 2, k 1, -1, k 3, -1],
    ![1, -1, 1, 0, -1, 0]]
  b₂ := ![0, 3 + kb, 0]
  w₃ := ![1, c, 1]
  b₃ := L

theorem canonicalActiveFeatureHat63Net_eval
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) (x : Point 4) :
    (canonicalActiveFeatureHat63Net L w b M a ab k kb c).eval x =
      (lowerThresholdMax63 L).eval x +
        c * activeFeatureHat L w b M a ab k kb x := by
  have hplus :
      (M * w 0 + a 0) * x 0 + ((M * w 1 + a 1) * x 1 +
        ((M * w 2 + a 2) * x 2 + (M * w 3 + a 3) * x 3)) +
          (1 + M * b + ab) =
        1 + M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hminus :
      (-M * w 0 + a 0) * x 0 + ((-M * w 1 + a 1) * x 1 +
        ((-M * w 2 + a 2) * x 2 + (-M * w 3 + a 3) * x 3)) +
          (1 - M * b + ab) =
        1 - M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, canonicalActiveFeatureHat63Net,
    lowerThresholdMax63, activeFeatureHat, coreFeatureCorrection,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

/-! ## Two parameter lines: install the dormant active hat, then activate it -/

/-- Rewire the two unused first-hidden-layer neurons and the zero-readout
second-hidden-layer neuron while the latter remains dormant. -/
noncomputable def installDormantActiveFeature63
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb t : ℝ) : Network 4 6 3 where
  W₁ := ![
    ![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0],
    fun i => (1 - t) * (![0, -1, 0, 0] : Point 4) i +
      t * (M * w i + a i),
    ![0, 0, 0, 1],
    fun i => (1 - t) * (![0, 0, 0, -1] : Point 4) i +
      t * (-M * w i + a i)]
  b₁ := ![0, 0, -L,
    (1 - t) * L + t * (1 + M * b + ab),
    -L, (1 - t) * L + t * (1 - M * b + ab)]
  W₂ := ![
    ![0, 1, 0, 0, 1, 0],
    fun j => (1 - t) * (![0, -1, 0, 0, -1, 0] : Fin 6 → ℝ) j +
      t * (![k 0, k 2, k 1, -1, k 3, -1] : Fin 6 → ℝ) j,
    ![1, -1, 1, 0, -1, 0]]
  b₂ := ![0, t * (3 + kb), 0]
  w₃ := ![1, 0, 1]
  b₃ := L

theorem installDormantActiveFeature63_zero
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) :
    installDormantActiveFeature63 L w b M a ab k kb 0 =
      eraseNegativeSecond63 L 1 := by
  simp [installDormantActiveFeature63, eraseNegativeSecond63,
    eraseNegativeFirst63, maxFourNet]

theorem installDormantActiveFeature63_one
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) :
    installDormantActiveFeature63 L w b M a ab k kb 1 =
      canonicalActiveFeatureHat63Net L w b M a ab k kb 0 := by
  simp [installDormantActiveFeature63, canonicalActiveFeatureHat63Net]

theorem continuous_installDormantActiveFeature63
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb : ℝ) :
    Continuous (installDormantActiveFeature63 L w b M a ab k kb) := by
  rw [continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, continuous_const, continuous_const⟩
  · exact continuous_pi fun j => continuous_pi fun i => by
      fin_cases j <;> simp [installDormantActiveFeature63] <;> continuity
  · exact continuous_pi fun j => by
      fin_cases j <;> simp [installDormantActiveFeature63] <;> continuity
  · exact continuous_pi fun q => continuous_pi fun j => by
      fin_cases q <;> simp [installDormantActiveFeature63] <;> continuity
  · exact continuous_pi fun q => by
      fin_cases q <;> simp [installDormantActiveFeature63] <;> continuity

theorem installDormantActiveFeature63_eval
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb t : ℝ) (x : Point 4) :
    (installDormantActiveFeature63 L w b M a ab k kb t).eval x =
      (eraseNegativeSecond63 L 1).eval x := by
  simp only [Network.eval, installDormantActiveFeature63,
    eraseNegativeSecond63, eraseNegativeFirst63, maxFourNet,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, one_mul, zero_mul,
    neg_mul, add_zero, zero_add, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  ring

/-- Activate only the output coefficient of the installed feature hat. -/
noncomputable def activateActiveFeature63
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c t : ℝ) : Network 4 6 3 :=
  canonicalActiveFeatureHat63Net L w b M a ab k kb (t * c)

theorem activateActiveFeature63_zero
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) :
    activateActiveFeature63 L w b M a ab k kb c 0 =
      installDormantActiveFeature63 L w b M a ab k kb 1 := by
  rw [installDormantActiveFeature63_one]
  simp [activateActiveFeature63]

theorem activateActiveFeature63_one
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) :
    activateActiveFeature63 L w b M a ab k kb c 1 =
      canonicalActiveFeatureHat63Net L w b M a ab k kb c := by
  simp [activateActiveFeature63]

theorem continuous_activateActiveFeature63
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c : ℝ) :
    Continuous (activateActiveFeature63 L w b M a ab k kb c) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  exact continuous_pi fun q => by
    fin_cases q <;> simp [activateActiveFeature63,
      canonicalActiveFeatureHat63Net] <;> continuity

theorem activateActiveFeature63_eval
    (L : ℝ) (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ)
    (k : Fin 4 → ℝ) (kb c t : ℝ) (x : Point 4) :
    (activateActiveFeature63 L w b M a ab k kb c t).eval x =
      (lowerThresholdMax63 L).eval x +
        (t * c) * activeFeatureHat L w b M a ab k kb x := by
  exact canonicalActiveFeatureHat63Net_eval L w b M a ab k kb (t * c) x

/-! ## The two new path segments preserve every sample germ -/

theorem eraseSecond_joined_installActiveFeature
    (S : Finset (Point 4)) (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3) :
    JoinedIn (MaximumSampleGermSet S)
      (eraseNegativeSecond63 L 1)
      (installDormantActiveFeature63 L w b M a ab k kb 1) := by
  apply JoinedIn.ofLine
      (continuous_installDormantActiveFeature63 L w b M a ab k kb).continuousOn
      (installDormantActiveFeature63_zero L w b M a ab k kb) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  filter_upwards [eraseNegativeSecond63_eventually_eq L 1 x
    (hL x hx).1 (hL x hx).2] with y hy
  rw [installDormantActiveFeature63_eval]
  exact hy

theorem installActiveFeature_joined_activate
    (S : Finset (Point 4)) (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (k : Fin 4 → ℝ) (kb c : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hstrict : ∀ x ∈ S, 2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| < M)
    (hsep : ∀ x ∈ S, 1 ≤ |jetProbe w b x|) :
    JoinedIn (MaximumSampleGermSet S)
      (installDormantActiveFeature63 L w b M a ab k kb 1)
      (activateActiveFeature63 L w b M a ab k kb c 1) := by
  apply JoinedIn.ofLine
      (continuous_activateActiveFeature63 L w b M a ab k kb c).continuousOn
      (activateActiveFeature63_zero L w b M a ab k kb c) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  have hbase := lowerThresholdMax63_eventually_eq_maximum_core
    L x (hL x hx).1 (hL x hx).2
  have hhat := activeFeatureHat_eventually_eq_zero_of_strict_core
    L w b M a ab k kb x (hstrict x hx) (hsep x hx)
  filter_upwards [hbase, hhat] with y hby hhy
  change activeFeatureHat L w b M a ab k kb y = 0 at hhy
  rw [activateActiveFeature63_eval, hby, hhy, mul_zero, add_zero]

/-! ## Canonical pair-dominance path with arbitrary prescribed first jet -/

theorem maxFour_joined_pairDominance_arbitrary_jet_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      JoinedIn (MaximumSampleGermSet S) maxFourNet net ∧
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
  let net : Network 4 6 3 :=
    canonicalActiveFeatureHat63Net L w b M a ab k kb c
  have hshift : JoinedIn (MaximumSampleGermSet S)
      maxFourNet (shiftedSigned63 L 1) := by
    apply JoinedIn.ofLine (continuous_shiftedSigned63 L).continuousOn
        (shiftedSigned63_zero L) rfl
    rintro _ ⟨t, _, rfl⟩
    exact shiftedSigned63_mem_germs S L t
  have hpath : JoinedIn (MaximumSampleGermSet S) maxFourNet net := by
    have hp := hshift.trans
      ((shiftedSigned63_joined_eraseFirst S L hLS).trans
        ((eraseFirst_joined_eraseSecond S L hLS).trans
          ((eraseSecond_joined_installActiveFeature
              S L w b M a ab k kb hLS).trans
            (installActiveFeature_joined_activate
              S L w b M a ab k kb c hLS hstrict hmargin'))))
    simpa only [net, activateActiveFeature63_one] using hp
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
    rw [show net = canonicalActiveFeatureHat63Net
      L w b M a ab k kb c from rfl,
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
      L o (∑ i, g i * (x i - z i)) hc hvalue using 1
    all_goals ring
  refine ⟨net, hpath, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-! ## Transport the path to every one- or two-maximizer query -/

theorem permuteInputs_joined_maximumSampleGerms
    (S : Finset (Point 4)) (p : Equiv.Perm (Fin 4))
    (base₀ base₁ : Network 4 6 3)
    (h : JoinedIn (MaximumSampleGermSet (permuteSample p S)) base₀ base₁) :
    JoinedIn (MaximumSampleGermSet S)
      (Fiber.permuteInputs base₀ p) (Fiber.permuteInputs base₁ p) := by
  refine ⟨h.somePath.map (Fiber.continuous_permuteInputs p), ?_⟩
  intro t
  exact permuteInputs_preserves_maximum_sample_germs_core
    S (h.somePath t) p (h.somePath_mem t)

/-- For every query with at most two maximizing coordinates, some globally
exact `(6,3)` MAX4 network is joined inside the complete sample-germ fiber to
a same-architecture network with any non-MAX value and any input gradient. -/
theorem exists_globalMax_joined_atMostTwoMaximizers_arbitrary_jet
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ start net : Network 4 6 3,
      (∀ x, start.eval x = Maximum 4 x) ∧
      JoinedIn (MaximumSampleGermSet S) start net ∧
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
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa [hmaxeq] using ho
  obtain ⟨base, hjoin, hvalue, hderiv⟩ :=
    maxFour_joined_pairDominance_arbitrary_jet_preserving_sample_germs
      S' z' hzS' hp o ho' g'
  let start : Network 4 6 3 := Fiber.permuteInputs maxFourNet p
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hstart : ∀ x, start.eval x = Maximum 4 x := by
    intro x
    dsimp only [start]
    rw [Fiber.permuteInputs_eval, maxFourNet_eval]
    exact Fiber.maximum_permute p.symm x
  have hjoin' : JoinedIn (MaximumSampleGermSet S) start net := by
    exact permuteInputs_joined_maximumSampleGerms S p maxFourNet base hjoin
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
  exact ⟨start, net, hstart, hjoin', hvalue', hderiv'⟩

#check @maxFour_joined_pairDominance_arbitrary_jet_preserving_sample_germs
#check @exists_globalMax_joined_atMostTwoMaximizers_arbitrary_jet
#print axioms maxFour_joined_pairDominance_arbitrary_jet_preserving_sample_germs
#print axioms exists_globalMax_joined_atMostTwoMaximizers_arbitrary_jet

end MaxCaterpillar.FiniteSampleFiber
