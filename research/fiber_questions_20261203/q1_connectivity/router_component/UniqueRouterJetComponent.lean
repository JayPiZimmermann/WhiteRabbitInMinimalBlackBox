import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterJetEmbedding
import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterSemantics
import Mathlib.Tactic

/-!
# One universal-jet component at a unique MAX4 query

For a fixed arbitrary finite sample and an omitted coordinate-zero unique-max
query, the explicit nonlinear router gives a continuously embedded copy of
`R⁴ × R` in one raw-parameter component of the `(6,3)` empirical fiber.
Every network in the chart preserves the complete MAX4 germ near every
sampled point.

Status: Lean statement drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open BigOperators Filter Frontier Set
open SignedTransmitter63 NonlinearRouter63

/-- Canonical unique-winner embedded chart. -/
theorem exists_embeddedFiberJetChart_coordZeroUniqueMax
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    Nonempty (EmbeddedFiberJetChart S z) := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hq : ∀ x ∈ S, jetProbe w b x ≠ 0 := by
    intro x hx
    have hm : 1 ≤ |jetProbe w b x| := by
      simpa [jetProbe, mul_comm] using hmargin x hx
    exact abs_pos.mp (lt_of_lt_of_le (by norm_num) hm)
  let F : Params → Network 4 6 3 := family S L₀ w b z
  let R : Network 4 6 3 → Params := recover z
  have hcontinuous : Continuous F := continuous_family S L₀ w b z
  have hrecover : Continuous R := continuous_recover z
  have hinverse : Function.LeftInverse R F := recover_family S L₀ w b z
  have hembedding : Embedding F := embedding_family S L₀ w b z
  have hsemantics : ∀ p,
      F p ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, (F p).eval =ᶠ[nhds x] Maximum 4) ∧
      (F p).eval =ᶠ[nhds z] prescribedJet z p.1 p.2 := by
    intro p
    let L : ℝ := familyLower L₀ z p
    let c : ℝ := familyHeight L₀ z p
    let M : ℝ := familyScale S L₀ w b z p
    have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
      intro x hx
      have hsample := hL₀ x (Finset.mem_insert_of_mem hx)
      have hbase := lower_le_base L₀ z p.2
      change familyLower L₀ z p < x 1 ∧ familyLower L₀ z p < x 3
      dsimp only [familyLower]
      constructor <;> linarith
    have hLz := hL₀ z (Finset.mem_insert_self z S)
    have hL1 : L < z 1 := by
      have hbase := lower_le_base L₀ z p.2
      dsimp only [L, familyLower]
      linarith [hLz.1]
    have hL3 : L < z 3 := by
      have hbase := lower_le_base L₀ z p.2
      dsimp only [L, familyLower]
      linarith [hLz.2]
    have hdom : ∀ x ∈ S,
        term L c z p.1 x < M * |jetProbe w b x| := by
      exact scale_domination S L c w b z p.1 hq
    have hc : 0 < height L z p.2 := by
      change 0 < height (lower L₀ z p.2) z p.2
      exact height_pos L₀ z p.2
    have hAc : 0 < (z 0 - L) - height L z p.2 := by
      change 0 < (z 0 - lower L₀ z p.2) -
        height (lower L₀ z p.2) z p.2
      exact carrier_minus_height_pos L₀ z p.2
    have hs := net_fits_preserves_sample_germs_and_realizes_queryJet
      S L M w b z p.1 p.2 hLS hq hdom h01 h02 h03 hL1 hL3 hcenter' hc hAc
    simpa [F, family, L, c, M, familyHeight] using hs
  let J : EmbeddedFiberJetChart S z :=
    { family := F
      recover := R
      continuous_family := hcontinuous
      continuous_recover := hrecover
      leftInverse := hinverse
      isEmbedding := hembedding
      fits := fun p => (hsemantics p).1
      sampleGerms := fun p => (hsemantics p).2.1
      queryGerm := fun p => (hsemantics p).2.2 }
  exact ⟨J⟩

/-- Paper-facing component statement for the canonical unique-winner chart.
It says one component realizes all query jets; it does not classify the
remaining components. -/
theorem exists_coordZeroUniqueMax_component_realizing_all_queryJets
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0) :
    ∃ J : EmbeddedFiberJetChart S z,
      ∀ p q : Params,
        JoinedIn (MaximumSampleGermSet S) (J.family p) (J.family q) := by
  obtain ⟨J⟩ := exists_embeddedFiberJetChart_coordZeroUniqueMax
    S z hzS h01 h02 h03
  exact ⟨J, J.joinedIn_sampleGermSet⟩

#check @exists_embeddedFiberJetChart_coordZeroUniqueMax
#check @exists_coordZeroUniqueMax_component_realizing_all_queryJets

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
