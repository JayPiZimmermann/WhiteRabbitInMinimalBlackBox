import research.finite_sample_fibers_20261202.ActiveHatSampleGermsCore
import research.finite_sample_fibers_20261202.Max63SamplePath
import Mathlib.Tactic

/-!
# A reusable strict-cutoff compiler for local affine-jet replacement

This module separates the semantic active-feature mechanism from any
particular MAX4 query stratum or network slot ordering.  A strict finite-sample
cutoff gives three outputs: every scaled replacement preserves complete sample
germs, the endpoint has an explicit local formula at the query, and any
continuous network realization of the scaled replacement gives a path inside
the sample-germ fiber.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

/-- All data and strict inequalities needed to make an active feature
invisible on a finite sample while retaining its query germ. -/
structure StrictFiniteSampleCutoff (S : Finset (Point 4)) where
  L : ℝ
  w : Point 4
  b : ℝ
  M : ℝ
  a : Point 4
  ab : ℝ
  k : Fin 4 → ℝ
  kb : ℝ
  sampleLower : ∀ x ∈ S, L < x 1 ∧ L < x 3
  sampleMargin : ∀ x ∈ S,
    2 + |affineCorrection a ab x| +
      |coreFeatureCorrection L k kb x| < M
  sampleSeparated : ∀ x ∈ S, 1 ≤ |jetProbe w b x|

/-- The semantic scaled replacement family.  At scale zero this is the lower
threshold base; at scale one it is the active-feature endpoint. -/
def StrictFiniteSampleCutoff.replacement
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (c t : ℝ) (x : Point 4) : ℝ :=
  (lowerThresholdMax63 D.L).eval x +
    (t * c) * activeFeatureHat D.L D.w D.b D.M
      D.a D.ab D.k D.kb x

/-- Every scale, not just the endpoint, has the complete MAX4 germ at every
sampled input. -/
theorem StrictFiniteSampleCutoff.replacement_preserves_sample_germs
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (c t : ℝ) :
    ∀ x ∈ S, D.replacement c t =ᶠ[nhds x] Maximum 4 := by
  intro x hx
  have hbase := lowerThresholdMax63_eventually_eq_maximum_core
    D.L x (D.sampleLower x hx).1 (D.sampleLower x hx).2
  have hhat := activeFeatureHat_eventually_eq_zero_of_strict_core
    D.L D.w D.b D.M D.a D.ab D.k D.kb x
      (D.sampleMargin x hx) (D.sampleSeparated x hx)
  filter_upwards [hbase, hhat] with y hby hhy
  change activeFeatureHat D.L D.w D.b D.M
    D.a D.ab D.k D.kb y = 0 at hhy
  rw [StrictFiniteSampleCutoff.replacement, hby, hhy, mul_zero, add_zero]

/-- At a centered query, the active hat exposes its explicit affine-feature
formula. -/
theorem StrictFiniteSampleCutoff.replacement_eventually_eq_query_formula
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (z : Point 4) (c : ℝ)
    (hprobe : jetProbe D.w D.b z = 0)
    (ha : affineCorrection D.a D.ab z = 0)
    (hk : coreFeatureCorrection D.L D.k D.kb z = 0) :
    D.replacement c 1 =ᶠ[nhds z] fun x =>
      (lowerThresholdMax63 D.L).eval x +
        c * (1 + coreFeatureCorrection D.L D.k D.kb x -
          2 * affineCorrection D.a D.ab x) := by
  have hhat := activeFeatureHat_eventually_eq
    D.L D.w D.b D.M D.a D.ab D.k D.kb z hprobe ha hk
  filter_upwards [hhat] with x hx
  rw [StrictFiniteSampleCutoff.replacement, hx]
  ring

/-- Semantic compiler: once the displayed query formula is identified with a
prescribed affine jet, the endpoint preserves all sample germs and realizes
that value and Fréchet derivative at the query. -/
theorem StrictFiniteSampleCutoff.compile_localAffineJet
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (z g : Point 4) (o c : ℝ)
    (hprobe : jetProbe D.w D.b z = 0)
    (ha : affineCorrection D.a D.ab z = 0)
    (hk : coreFeatureCorrection D.L D.k D.kb z = 0)
    (hidentity : (fun x =>
      (lowerThresholdMax63 D.L).eval x +
        c * (1 + coreFeatureCorrection D.L D.k D.kb x -
          2 * affineCorrection D.a D.ab x)) =ᶠ[nhds z]
            prescribedJet z g o) :
    (∀ x ∈ S, D.replacement c 1 =ᶠ[nhds x] Maximum 4) ∧
      D.replacement c 1 z = o ∧
      HasFDerivAt (D.replacement c 1) (jetInputGradientCLM g) z := by
  have hformula := D.replacement_eventually_eq_query_formula
    z c hprobe ha hk
  have hlocal : D.replacement c 1 =ᶠ[nhds z] prescribedJet z g o :=
    hformula.trans hidentity
  refine ⟨D.replacement_preserves_sample_germs c 1, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-- A continuous network parameter family realizing the scaled replacement
is automatically a path inside the complete sample-germ fiber. -/
theorem StrictFiniteSampleCutoff.joinedIn_of_continuous_realization
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (c : ℝ) (family : ℝ → Network 4 6 3)
    (hcontinuous : Continuous family)
    (heval : ∀ t x, (family t).eval x = D.replacement c t x) :
    JoinedIn (MaximumSampleGermSet S) (family 0) (family 1) := by
  apply JoinedIn.ofLine hcontinuous.continuousOn rfl rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  have hgerm := D.replacement_preserves_sample_germs c t x hx
  filter_upwards [hgerm] with y hy
  rw [heval]
  exact hy

/-- Bridge an endpoint network evaluator to the compiled semantic endpoint. -/
theorem StrictFiniteSampleCutoff.compile_network_endpoint
    {S : Finset (Point 4)} (D : StrictFiniteSampleCutoff S)
    (net : Network 4 6 3) (z g : Point 4) (o c : ℝ)
    (heval : ∀ x, net.eval x = D.replacement c 1 x)
    (hcompiled :
      (∀ x ∈ S, D.replacement c 1 =ᶠ[nhds x] Maximum 4) ∧
      D.replacement c 1 z = o ∧
      HasFDerivAt (D.replacement c 1) (jetInputGradientCLM g) z) :
    (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  have hall : net.eval = D.replacement c 1 := funext heval
  rw [hall]
  exact hcompiled

#check @StrictFiniteSampleCutoff.replacement_preserves_sample_germs
#check @StrictFiniteSampleCutoff.replacement_eventually_eq_query_formula
#check @StrictFiniteSampleCutoff.compile_localAffineJet
#check @StrictFiniteSampleCutoff.joinedIn_of_continuous_realization
#check @StrictFiniteSampleCutoff.compile_network_endpoint
#print axioms StrictFiniteSampleCutoff.compile_localAffineJet
#print axioms StrictFiniteSampleCutoff.joinedIn_of_continuous_realization
#print axioms StrictFiniteSampleCutoff.compile_network_endpoint

end MaxCaterpillar.FiniteSampleFiber
