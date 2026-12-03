import research.finite_sample_fibers_20261202.FixedJetForcedProbeCompiler
import Mathlib.Tactic

/-! # A sample-preserving carrier escape with fixed query jet -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

def carrierEscapeBudget {S : Finset (Point 4)}
    (D : StrictFiniteSampleCutoff S) (z : Point 4) : ℝ :=
  3 * (1 + ∑ x in S, |carrierEscapeGerm z x|)

theorem carrierEscapeBudget_pos {S : Finset (Point 4)}
    (D : StrictFiniteSampleCutoff S) (z : Point 4) :
    0 < carrierEscapeBudget D z := by
  have hs : 0 ≤ ∑ x in S, |carrierEscapeGerm z x| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold carrierEscapeBudget
  positivity

noncomputable def carrierEscapeCutoff
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (t : ℝ) (ht : 0 ≤ t) : StrictFiniteSampleCutoff S where
  L := J.cutoff.L
  w := J.cutoff.w
  b := J.cutoff.b
  M := J.cutoff.M + t * carrierEscapeBudget J.cutoff z
  a := carrierEscapeSlope J.cutoff.a t
  ab := carrierEscapeAffineBias J.cutoff.ab t z
  k := carrierEscapeCoreCoeffs J.cutoff.k t
  kb := carrierEscapeCoreBias J.cutoff.L J.cutoff.kb t z
  sampleLower := J.cutoff.sampleLower
  sampleSeparated := J.cutoff.sampleSeparated
  sampleMargin := by
    intro x hx
    have hbase := J.cutoff.sampleMargin x hx
    have hterm : |carrierEscapeGerm z x| ≤
        ∑ y in S, |carrierEscapeGerm z y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (carrierEscapeGerm z y)) hx
    have hQ : carrierEscapeFeature J.cutoff.L z x = carrierEscapeGerm z x :=
      carrierEscapeFeature_eq_germ J.cutoff.L z x
        J.queryLower.1.le J.queryLower.2.le
        (J.cutoff.sampleLower x hx).1.le (J.cutoff.sampleLower x hx).2.le
    have ha := abs_add (affineCorrection J.cutoff.a J.cutoff.ab x)
      ((t / 2) * carrierEscapeGerm z x)
    have hk := abs_add (coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb x)
      (t * carrierEscapeFeature J.cutoff.L z x)
    rw [hQ] at hk
    rw [affineCorrection_carrierEscape, coreFeatureCorrection_carrierEscape,
      hQ]
    rw [abs_mul, abs_div, abs_of_nonneg ht,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    rw [abs_mul, abs_of_nonneg ht] at hk
    have hmul := mul_le_mul_of_nonneg_left hterm ht
    have hs : 0 ≤ ∑ y in S, |carrierEscapeGerm z y| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hleft :
        2 + |affineCorrection J.cutoff.a J.cutoff.ab x +
              t / 2 * carrierEscapeGerm z x| +
            |coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb x +
              t * carrierEscapeGerm z x| ≤
          (2 + |affineCorrection J.cutoff.a J.cutoff.ab x| +
            |coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb x|) +
          ((t / 2) * |carrierEscapeGerm z x| +
            t * |carrierEscapeGerm z x|) := by
      linarith
    have hgrowth₁ :
        (t / 2) * |carrierEscapeGerm z x| +
            t * |carrierEscapeGerm z x| ≤
          (3 / 2 : ℝ) *
            (t * ∑ y in S, |carrierEscapeGerm z y|) := by
      calc
        (t / 2) * |carrierEscapeGerm z x| +
              t * |carrierEscapeGerm z x| =
            (3 / 2 : ℝ) * (t * |carrierEscapeGerm z x|) := by ring
        _ ≤ (3 / 2 : ℝ) *
              (t * ∑ y in S, |carrierEscapeGerm z y|) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
    have hgrowth₂ :
        (3 / 2 : ℝ) * (t * ∑ y in S, |carrierEscapeGerm z y|) ≤
          t * carrierEscapeBudget J.cutoff z := by
      dsimp only [carrierEscapeBudget]
      nlinarith [mul_nonneg ht hs]
    have hgrowth :
        (t / 2) * |carrierEscapeGerm z x| +
            t * |carrierEscapeGerm z x| ≤
          t * carrierEscapeBudget J.cutoff z :=
      hgrowth₁.trans hgrowth₂
    exact hleft.trans_lt <| (add_lt_add_right hbase _).trans_le
      (add_le_add_left hgrowth J.cutoff.M)

theorem carrierEscapeCutoff_queryIdentity
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (t : ℝ) (ht : 0 ≤ t) :
    (fun x =>
      (lowerThresholdMax63 (carrierEscapeCutoff J t ht).L).eval x +
        J.c * (1 + coreFeatureCorrection
          (carrierEscapeCutoff J t ht).L
          (carrierEscapeCutoff J t ht).k
          (carrierEscapeCutoff J t ht).kb x -
          2 * affineCorrection
            (carrierEscapeCutoff J t ht).a
            (carrierEscapeCutoff J t ht).ab x)) =ᶠ[nhds z]
      prescribedJet z g o := by
  have h1 : ∀ᶠ x in nhds z, J.cutoff.L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt
      J.queryLower.1
  have h3 : ∀ᶠ x in nhds z, J.cutoff.L < x 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt
      J.queryLower.2
  filter_upwards [h1, h3, J.queryIdentity] with x hx1 hx3 hid
  dsimp only [carrierEscapeCutoff]
  rw [coreFeatureCorrection_carrierEscape, affineCorrection_carrierEscape,
    carrierEscapeFeature_eq_germ J.cutoff.L z x
      J.queryLower.1.le J.queryLower.2.le hx1.le hx3.le]
  ring_nf
  ring_nf at hid
  exact hid

theorem carrierEscapeCutoff_compile_fixedJet
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x ∈ S,
      (carrierEscapeCutoff J t ht).replacement J.c 1 =ᶠ[nhds x]
        Maximum 4) ∧
      (carrierEscapeCutoff J t ht).replacement J.c 1 z = o ∧
      HasFDerivAt
        ((carrierEscapeCutoff J t ht).replacement J.c 1)
        (jetInputGradientCLM g) z := by
  let D := carrierEscapeCutoff J t ht
  have hcenters := carrierEscape_corrections_at_query J.cutoff.L
    J.cutoff.a J.cutoff.ab J.cutoff.k J.cutoff.kb t z
    J.queryAffineCenter J.queryCoreCenter
  exact D.compile_localAffineJet z g o J.c J.queryProbe
    hcenters.1 hcenters.2 (carrierEscapeCutoff_queryIdentity J t ht)

#check @carrierEscapeCutoff_compile_fixedJet
#print axioms carrierEscapeCutoff_compile_fixedJet

end MaxCaterpillar.FiniteSampleFiber
