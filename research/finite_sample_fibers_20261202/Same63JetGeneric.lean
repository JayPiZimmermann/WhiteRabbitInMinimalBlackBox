import research.finite_sample_fibers_20261202.Same63JetBoundary
import research.finite_sample_fibers_20261202.Same63JetHelpers
import Mathlib.Tactic

/-!
# A generic-cone same-`(6,3)` off-sample first jet

This file closes the explicit strict-cone specialization of the mechanism in
`Same63JetBoundary`.  It is deliberately not an all-query theorem: the query
has a unique coordinate-zero maximizer, the two lower-threshold coordinate
pairs have strict orientations there, and the prescribed value differs from
MAX4 at the query.  Subject to those hypotheses, every finite MAX4 sample is
fit by a biased `(6,3)` network with the prescribed off-sample value and input
gradient.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Topology

def coordinateZeroSlope : Point 4 := ![1, 0, 0, 0]

def normalizedJetCorrection (c : ℝ) (g : Point 4) : Point 4 :=
  fun i => (g i - coordinateZeroSlope i) / c

theorem coordinateZeroSlope_add_scaled_normalizedJetCorrection
    (c : ℝ) (hc : c ≠ 0) (g : Point 4) (i : Fin 4) :
    coordinateZeroSlope i + c * normalizedJetCorrection c g i = g i := by
  simp only [normalizedJetCorrection]
  field_simp
  ring

theorem eventually_strictConeCoreProbe_eq
    (L : ℝ) (z h : Point 4)
    (h01 : z 1 < z 0) (h1L : L < z 1)
    (h23 : z 3 < z 2) (h3L : L < z 3) :
    lowerThresholdCoreProbe L (strictConeCoreCoeffs h)
        (strictConeCoreBias L z h) =ᶠ[nhds z]
      fun x => 1 + ∑ i, h i * (x i - z i) := by
  have he01 : ∀ᶠ x in nhds z, x 1 < x 0 :=
    (continuous_apply 1).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h01
  have he1L : ∀ᶠ x in nhds z, L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1L
  have he23 : ∀ᶠ x in nhds z, x 3 < x 2 :=
    (continuous_apply 3).continuousAt.eventually_lt
      (continuous_apply 2).continuousAt h23
  have he3L : ∀ᶠ x in nhds z, L < x 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3L
  filter_upwards [he01, he1L, he23, he3L] with x hx01 hx1L hx23 hx3L
  exact strictConeCoreProbe_eq L z h x hx01.le hx1L.le hx23.le hx3L.le

theorem eventually_lowerThresholdMax63_eq_coord_zero
    (L : ℝ) (z : Point 4)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (h1L : L < z 1) (h3L : L < z 3) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds z] fun x => x 0 := by
  have he01 : ∀ᶠ x in nhds z, x 1 < x 0 :=
    (continuous_apply 1).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h01
  have he02 : ∀ᶠ x in nhds z, x 2 < x 0 :=
    (continuous_apply 2).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h02
  have he03 : ∀ᶠ x in nhds z, x 3 < x 0 :=
    (continuous_apply 3).continuousAt.eventually_lt
      (continuous_apply 0).continuousAt h03
  have he1L : ∀ᶠ x in nhds z, L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1L
  have he3L : ∀ᶠ x in nhds z, L < x 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3L
  filter_upwards [he01, he02, he03, he1L, he3L] with x hx01 hx02 hx03 hx1L hx3L
  rw [lowerThresholdMax63_eval_of_lower_bounds L x hx1L.le hx3L.le,
    Maximum_four, max_eq_left hx01.le,
    max_eq_left (max_le hx02.le hx03.le)]

theorem eventually_twoSidedAffinePenalty_half_eq_zero
    (w : Point 4) (b : ℝ) (z : Point 4)
    (hz : affineProbe w b z = 0) :
    twoSidedAffinePenalty w b (1 / 2 : ℝ) =ᶠ[nhds z] fun _ => 0 := by
  have h := eventually_jetPenalty_eq_zero w b 1 z
    (by simpa [jetProbe, affineProbe] using hz)
  filter_upwards [h] with x hx
  simpa [jetPenalty, jetProbe, affineProbe, twoSidedAffinePenalty] using hx

/-- On the explicit strict cone with coordinate zero uniquely maximizing,
every finite MAX4 sample admits a same-`(6,3)` biased interpolant with an
arbitrary prescribed first jet at an unsampled query, provided the prescribed
query value differs from MAX4 there. -/
theorem exists_same63_strictCone_arbitrary_offsample_jet
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h23 : z 3 < z 2)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have h03 : z 3 < z 0 := h23.trans h02
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hsep⟩ :=
    exists_affine_finite_point_separator S z hzS
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let h : Point 4 := normalizedJetCorrection c g
  let q : Fin 4 → ℝ := strictConeCoreCoeffs h
  let qb : ℝ := strictConeCoreBias L z h
  obtain ⟨M, _hM, hdom⟩ := exists_penaltyScale_dominate_finite S w b
    (by simpa [jetProbe, affineProbe] using hsep)
    (lowerThresholdCoreProbe L q qb)
  let net : Network 4 6 3 := same63JetExtension L w b (1 / 2) q qb M c
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hpre : lowerThresholdCoreProbe L q qb x -
        M * twoSidedAffinePenalty w b (1 / 2) x ≤ 0 := by
      simpa [jetPenalty, jetProbe, affineProbe, twoSidedAffinePenalty] using
        hdom x hx
    exact (same63JetExtension_agrees_of_nonpos L w b (1 / 2) q qb M c x hpre).trans
      (lowerThresholdMax63_eval_of_lower_bounds L x (hLS x hx).1 (hLS x hx).2)
  have hbaseCoord := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hLz1 hLz3
  have hbasez : (lowerThresholdMax63 L).eval z = z 0 :=
    hbaseCoord.self_of_nhds
  have hbase : (lowerThresholdMax63 L).eval =ᶠ[nhds z]
      fun x => (lowerThresholdMax63 L).eval z +
        ∑ i, coordinateZeroSlope i * (x i - z i) := by
    filter_upwards [hbaseCoord] with x hx
    rw [hx, hbasez]
    simp [coordinateZeroSlope, Fin.sum_univ_succ]
  have hpenalty := eventually_twoSidedAffinePenalty_half_eq_zero w b z hcenter
  have hprobe : lowerThresholdCoreProbe L q qb =ᶠ[nhds z]
      fun x => 1 + ∑ i, h i * (x i - z i) := by
    simpa only [q, qb] using
      eventually_strictConeCoreProbe_eq L z h h01 hLz1 h23 hLz3
  have hpositiveAffine : ∀ᶠ x in nhds z,
      0 < 1 + ∑ i, h i * (x i - z i) := by
    have hcont : Continuous (fun x : Point 4 =>
        1 + ∑ i, h i * (x i - z i)) :=
      continuous_const.add (continuous_finset_sum _ fun i _ =>
        continuous_const.mul ((continuous_apply i).sub continuous_const))
    exact continuousAt_const.eventually_lt hcont.continuousAt (by simp)
  have hpositive : ∀ᶠ x in nhds z,
      0 < lowerThresholdCoreProbe L q qb x -
        M * twoSidedAffinePenalty w b (1 / 2) x := by
    filter_upwards [hprobe, hpenalty, hpositiveAffine] with x hqx hpx hx
    rw [hqx, hpx]
    simpa using hx
  have hvalue : o = (lowerThresholdMax63 L).eval z + c := by
    rw [hbasez, ← hmaxz]
    dsimp only [c]
    ring
  have hlocalRaw := same63JetExtension_eventually_eq_affine
    L w b (1 / 2) q qb M c z o coordinateZeroSlope h
    hbase hpenalty hprobe hpositive hvalue
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hlocalRaw] with x hx
    dsimp only [net]
    rw [hx]
    simp only [prescribedJet]
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    rw [coordinateZeroSlope_add_scaled_normalizedJetCorrection c hc g i]
  refine ⟨net, hfit, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @exists_same63_strictCone_arbitrary_offsample_jet
#print axioms exists_same63_strictCone_arbitrary_offsample_jet

end MaxCaterpillar.FiniteSampleFiber
