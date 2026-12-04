import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterJetComponentPermutation
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJetEmbeddingPermutation
import Mathlib.Tactic

/-!
# An embedded all-jet chart for every omitted query

This module packages the unique-query nonlinear router and the tied-query
symmetric router behind one common interface.  The common interface records
exactly the properties shared by both branches: a topologically embedded
copy of `R⁴ × R` in raw physical `(6,3)` parameter space, finite-sample MAX4
fitting, preservation of the MAX4 germ at every unique-winner sample, and
realization of the indexed affine query germ.

It does not assert that the whole empirical fiber is connected, nor that an
arbitrary fitting network joins the displayed chart.

Status: proved in Lean and checked on VCA-CPU; see
`UNIVERSAL_EMBEDDED_JET_CHART_RECEIPT.md`.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier Set

/-- The properties shared by the continuous unique-query and tied-query
router charts. -/
structure UniversalEmbeddedJetChart
    (S : Finset (Point 4)) (z : Point 4) where
  family : Point 4 × ℝ → Network 4 6 3
  continuous_family : Continuous family
  isEmbedding : Embedding family
  fits : ∀ p, family p ∈ FiniteSampleSet S (Maximum 4)
  uniqueSampleGerms : ∀ p x, x ∈ S → HasUniqueMaximum x →
    (family p).eval =ᶠ[nhds x] Maximum 4
  queryGerm : ∀ p,
    (family p).eval =ᶠ[nhds z] prescribedJet z p.1 p.2

namespace UniversalEmbeddedJetChart

theorem range_subset_fiber {S : Finset (Point 4)} {z : Point 4}
    (J : UniversalEmbeddedJetChart S z) :
    Set.range J.family ⊆ FiniteSampleSet S (Maximum 4) := by
  rintro _ ⟨p, rfl⟩
  exact J.fits p

theorem joinedIn_fiber {S : Finset (Point 4)} {z : Point 4}
    (J : UniversalEmbeddedJetChart S z) (p q : Point 4 × ℝ) :
    JoinedIn (FiniteSampleSet S (Maximum 4)) (J.family p) (J.family q) := by
  have hconnected : IsPathConnected (Set.range J.family) := by
    have h := isPathConnected_univ.image J.continuous_family
    simpa only [Set.image_univ] using h
  exact (hconnected.joinedIn (J.family p) ⟨p, rfl⟩
    (J.family q) ⟨q, rfl⟩).mono J.range_subset_fiber

theorem queryJet_surjective {S : Finset (Point 4)} {z : Point 4}
    (J : UniversalEmbeddedJetChart S z) :
    ∀ g o, ∃ n ∈ Set.range J.family,
      n.eval =ᶠ[nhds z] prescribedJet z g o := by
  intro g o
  exact ⟨J.family (g, o), ⟨(g, o), rfl⟩, J.queryGerm (g, o)⟩

end UniversalEmbeddedJetChart

/-- For every finite sample and every omitted query, the raw `(6,3)`
empirical MAX4 fiber contains a topologically embedded copy of `R⁵` realizing
every affine query jet.  Every chart member also preserves the MAX4 germ at
each unique-winner sample. -/
theorem exists_universalEmbeddedJetChart
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S) :
    Nonempty (UniversalEmbeddedJetChart S z) := by
  rcases symmetric_uniqueMaximum_or_tiedMaximumPair z with hunique | htied
  · obtain ⟨J⟩ :=
      UniqueRouterJetFamily.exists_embeddedFiberJetChart_uniqueMaximum
        S z hzS hunique
    exact ⟨{
      family := J.family
      continuous_family := J.continuous_family
      isEmbedding := J.isEmbedding
      fits := J.fits
      uniqueSampleGerms := fun p x hx _ => J.sampleGerms p x hx
      queryGerm := J.queryGerm }⟩
  · obtain ⟨J⟩ :=
      exists_symmetricJetEmbeddedFamily_tiedMaximum S z hzS htied
    exact ⟨{
      family := J.family
      continuous_family := J.continuous_family
      isEmbedding := J.isEmbedding
      fits := J.fits
      uniqueSampleGerms := J.uniqueSampleGerms
      queryGerm := J.queryGerm }⟩

/-- The common chart lies in a single raw empirical-fiber component and its
query-germ coordinate is onto. -/
theorem exists_embedded_allJets_one_empiricalFiber_component
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S) :
    ∃ J : UniversalEmbeddedJetChart S z,
      (∀ p q, JoinedIn (FiniteSampleSet S (Maximum 4))
        (J.family p) (J.family q)) ∧
      (∀ g o, ∃ n ∈ Set.range J.family,
        n.eval =ᶠ[nhds z] prescribedJet z g o) := by
  obtain ⟨J⟩ := exists_universalEmbeddedJetChart S z hzS
  exact ⟨J, J.joinedIn_fiber, J.queryJet_surjective⟩

#check @exists_universalEmbeddedJetChart
#check @exists_embedded_allJets_one_empiricalFiber_component

#print axioms exists_universalEmbeddedJetChart
#print axioms exists_embedded_allJets_one_empiricalFiber_component

end MaxCaterpillar.FiniteSampleFiber
