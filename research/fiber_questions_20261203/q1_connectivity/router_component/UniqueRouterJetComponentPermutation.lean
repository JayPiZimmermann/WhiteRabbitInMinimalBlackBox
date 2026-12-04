import research.fiber_questions_20261203.q1_connectivity.router_component.UniqueRouterJetComponent
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJetEmbeddingPermutation
import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import Mathlib.Tactic

/-!
# The unique-query jet component in arbitrary coordinates

Coordinate permutation transports the canonical nonlinear-router chart to
every unique-max query while preserving its raw-parameter continuity,
embeddedness, all sample MAX4 germs, and complete affine query germs.

Status: Lean statement drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open Filter Frontier Set

/-- Every omitted unique-max query has an embedded five-dimensional chart in
one component of the arbitrary finite-sample `(6,3)` fiber. -/
theorem exists_embeddedFiberJetChart_uniqueMaximum
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    Nonempty (EmbeddedFiberJetChart S z) := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_coordZero_uniqueMaximum z hmax
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  obtain ⟨base⟩ := exists_embeddedFiberJetChart_coordZeroUniqueMax
    S' z' hzS' hp1 hp2 hp3
  let forward : Params → Params :=
    fun r => (permutePoint p r.1, r.2)
  let backward : Params → Params :=
    fun r => (permutePoint p.symm r.1, r.2)
  let F : Params → Network 4 6 3 :=
    fun r => Fiber.permuteInputs (base.family (forward r)) p
  let R : Network 4 6 3 → Params :=
    fun n => backward (base.recover (Fiber.permuteInputs n p.symm))
  have hforward : Continuous forward := by
    apply Continuous.prod_mk
    · exact continuous_pi fun k =>
        (continuous_apply (p.symm k)).comp continuous_fst
    · exact continuous_snd
  have hbackward : Continuous backward := by
    apply Continuous.prod_mk
    · exact continuous_pi fun k =>
        (continuous_apply (p k)).comp continuous_fst
    · exact continuous_snd
  have hF : Continuous F := by
    exact (Fiber.continuous_permuteInputs p).comp
      (base.continuous_family.comp hforward)
  have hR : Continuous R := by
    exact hbackward.comp (base.continuous_recover.comp
      (Fiber.continuous_permuteInputs p.symm))
  have hleft : Function.LeftInverse R F := by
    intro r
    dsimp only [R, F]
    rw [permuteInputs_symm_left]
    rw [base.leftInverse (forward r)]
    rcases r with ⟨g, o⟩
    simp only [forward, backward, permutePoint_symm_left]
  have hembedding : Embedding F := hleft.embedding hR hF
  have hfit : ∀ r, F r ∈ FiniteSampleSet S (Maximum 4) := by
    intro r
    exact (permuteInputs_mem_finiteSampleMaxSet_iff S
      (base.family (forward r)) p).mpr (base.fits (forward r))
  have hgerms : ∀ r x, x ∈ S →
      (F r).eval =ᶠ[nhds x] Maximum 4 := by
    intro r x hx
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    exact UniqueActiveHatMinimal.permuteInputs_preserves_sample_germ
      (base.family (forward r)) p x
      (base.sampleGerms (forward r) (permutePoint p x) hmem)
  have hquery : ∀ r,
      (F r).eval =ᶠ[nhds z] prescribedJet z r.1 r.2 := by
    intro r
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually (base.queryGerm (forward r))] with x hx
    dsimp only [F]
    rw [Fiber.permuteInputs_eval]
    change (base.family (forward r)).eval (permutePoint p x) =
      prescribedJet z r.1 r.2 x
    rw [hx]
    unfold prescribedJet
    simp only [forward, permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun i => r.1 i * (x i - z i))
  let J : EmbeddedFiberJetChart S z :=
    { family := F
      recover := R
      continuous_family := hF
      continuous_recover := hR
      leftInverse := hleft
      isEmbedding := hembedding
      fits := hfit
      sampleGerms := hgerms
      queryGerm := hquery }
  exact ⟨J⟩

/-- All query jets occur in one raw-parameter component which preserves the
complete sample germs, for any unique-max omitted query. -/
theorem exists_uniqueMaximum_component_realizing_all_queryJets
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) :
    ∃ J : EmbeddedFiberJetChart S z,
      ∀ p q : Params,
        JoinedIn (MaximumSampleGermSet S) (J.family p) (J.family q) := by
  obtain ⟨J⟩ := exists_embeddedFiberJetChart_uniqueMaximum S z hzS hmax
  exact ⟨J, J.joinedIn_sampleGermSet⟩

#check @exists_embeddedFiberJetChart_uniqueMaximum
#check @exists_uniqueMaximum_component_realizing_all_queryJets

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
