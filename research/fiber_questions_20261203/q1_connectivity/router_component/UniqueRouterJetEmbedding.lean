import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterContinuousScale
import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterRecovery
import research.finite_sample_fibers_20261202.Max63SamplePath
import Mathlib.Tactic

/-!
# A continuous five-parameter nonlinear-router chart

This file packages the physical `(6,3)` nonlinear router as a continuous
family indexed by the requested query gradient and value.  Its continuous
physical recovery map makes the family a topological embedding.  The
finite-sample and query-germ semantics are supplied by the separate router
semantics module.

Status: Lean statement drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open BigOperators Filter Frontier Set
open NonlinearRouter63

/-- The physical nonlinear-router family with explicit continuous threshold
and separator scale. -/
def family (S : Finset (Point 4)) (L₀ : ℝ)
    (w : Point 4) (b : ℝ) (z : Point 4) (p : Params) : Network 4 6 3 :=
  NonlinearRouter63.net
    (familyLower L₀ z p)
    (familyHeight L₀ z p)
    (familyScale S L₀ w b z p)
    w b (familySlope p) (familyBias z p)

set_option maxHeartbeats 800000 in
theorem continuous_family
    (S : Finset (Point 4)) (L₀ : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Continuous (family S L₀ w b z) := by
  have hL : Continuous (familyLower L₀ z) :=
    continuous_familyLower L₀ z
  have hc : Continuous (familyHeight L₀ z) :=
    continuous_familyHeight L₀ z
  have hM : Continuous (familyScale S L₀ w b z) :=
    continuous_familyScale S L₀ w b z
  have ha : Continuous familySlope := continuous_familySlope
  have hab : Continuous (familyBias z) := continuous_familyBias z
  rw [Fiber.continuous_network_iff]
  refine ⟨?_, ?_, continuous_const, continuous_const, continuous_const, hL⟩
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    fin_cases j
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simpa [family, NonlinearRouter63.net] using
        (hM.mul continuous_const).add ((continuous_apply i).comp ha)
    · simpa [family, NonlinearRouter63.net] using
        (hM.neg.mul continuous_const).add ((continuous_apply i).comp ha)
  · apply continuous_pi
    intro j
    fin_cases j
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simpa [family, NonlinearRouter63.net] using hL.neg
    · simp [family, NonlinearRouter63.net]; exact continuous_const
    · simpa [family, NonlinearRouter63.net] using hL.neg
    · simpa [family, NonlinearRouter63.net] using
        (hc.add (hM.mul continuous_const)).add hab
    · simpa [family, NonlinearRouter63.net] using
        (hc.sub (hM.mul continuous_const)).add hab

theorem recover_family
    (S : Finset (Point 4)) (L₀ : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Function.LeftInverse (recover z) (family S L₀ w b z) := by
  intro p
  simpa [family, familyHeight, height] using
    (recover_net (familyLower L₀ z p)
      (familyScale S L₀ w b z p) w b z p.1 p.2)

theorem embedding_family
    (S : Finset (Point 4)) (L₀ : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Embedding (family S L₀ w b z) :=
  embedding_of_continuous_family z (family S L₀ w b z)
    (continuous_family S L₀ w b z) (recover_family S L₀ w b z)

/-- A paper-facing package for one embedded five-dimensional chart inside a
fixed empirical fiber.  This does not claim that the whole fiber is connected
or that every one of its components contains such a chart. -/
structure EmbeddedFiberJetChart
    (S : Finset (Point 4)) (z : Point 4) where
  family : Params → Network 4 6 3
  recover : Network 4 6 3 → Params
  continuous_family : Continuous family
  continuous_recover : Continuous recover
  leftInverse : Function.LeftInverse recover family
  isEmbedding : Embedding family
  fits : ∀ p, family p ∈ FiniteSampleSet S (Maximum 4)
  sampleGerms : ∀ p x, x ∈ S →
    (family p).eval =ᶠ[nhds x] Maximum 4
  queryGerm : ∀ p,
    (family p).eval =ᶠ[nhds z] prescribedJet z p.1 p.2

namespace EmbeddedFiberJetChart

theorem range_subset_fiber {S : Finset (Point 4)} {z : Point 4}
    (J : EmbeddedFiberJetChart S z) :
    Set.range J.family ⊆ FiniteSampleSet S (Maximum 4) := by
  rintro _ ⟨p, rfl⟩
  exact J.fits p

theorem range_subset_sampleGermSet {S : Finset (Point 4)} {z : Point 4}
    (J : EmbeddedFiberJetChart S z) :
    Set.range J.family ⊆ MaximumSampleGermSet S := by
  rintro _ ⟨p, rfl⟩
  exact J.sampleGerms p

/-- All requested query jets occur in one raw-parameter path component of the
empirical value fiber. -/
theorem joinedIn_fiber {S : Finset (Point 4)} {z : Point 4}
    (J : EmbeddedFiberJetChart S z) (p q : Params) :
    JoinedIn (FiniteSampleSet S (Maximum 4)) (J.family p) (J.family q) := by
  exact (joinedIn_range_of_continuous_family J.family J.continuous_family p q).mono
    J.range_subset_fiber

/-- In the unique-query nonlinear-router chart, the same path even preserves
the complete MAX4 germ near every training point. -/
theorem joinedIn_sampleGermSet {S : Finset (Point 4)} {z : Point 4}
    (J : EmbeddedFiberJetChart S z) (p q : Params) :
    JoinedIn (MaximumSampleGermSet S) (J.family p) (J.family q) := by
  exact (joinedIn_range_of_continuous_family J.family J.continuous_family p q).mono
    J.range_subset_sampleGermSet

theorem queryJet_surjective {S : Finset (Point 4)} {z : Point 4}
    (J : EmbeddedFiberJetChart S z) :
    ∀ g o, ∃ n ∈ Set.range J.family,
      n.eval =ᶠ[nhds z] prescribedJet z g o := by
  intro g o
  exact ⟨J.family (g, o), ⟨(g, o), rfl⟩, J.queryGerm (g, o)⟩

end EmbeddedFiberJetChart

#check @continuous_family
#check @recover_family
#check @embedding_family
#check @EmbeddedFiberJetChart.joinedIn_fiber
#check @EmbeddedFiberJetChart.joinedIn_sampleGermSet
#check @EmbeddedFiberJetChart.queryJet_surjective

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
