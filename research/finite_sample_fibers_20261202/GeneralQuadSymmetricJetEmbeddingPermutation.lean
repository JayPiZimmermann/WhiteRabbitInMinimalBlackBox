import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJetEmbedding
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricSampleGermPermutation
import Mathlib.Tactic

/-!
# Five-dimensional jet embeddings at every tied MAX4 query

Coordinate permutation transports the canonical embedded family to every
query with at least two maximizing coordinates.  The family still lies in
one fixed finite-sample fiber and retains the conditional unique-sample
MAX4 germs.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

theorem permuteInputs_symm_left
    (n : Network 4 6 3) (p : Equiv.Perm (Fin 4)) :
    Fiber.permuteInputs (Fiber.permuteInputs n p) p.symm = n := by
  apply (Fiber.networkEquivParameters 4 6 3).injective
  simp [Fiber.networkEquivParameters, Fiber.permuteInputs]

theorem permutePoint_symm_left
    (x : Point 4) (p : Equiv.Perm (Fin 4)) :
    permutePoint p.symm (permutePoint p x) = x := by
  funext i
  simp [permutePoint]

theorem exists_symmetricJetEmbeddedFamily_tiedMaximum
    (S : Finset (Point 4)) (z : Point 4)
    (hzS : z ∉ S) (htie : SymmetricHasTiedMaximumPair z) :
    Nonempty (SymmetricJetEmbeddedFamily S z) := by
  rcases htie with ⟨i, j, hij, hzi, hzj⟩
  let p : Equiv.Perm (Fin 4) := symmetricPairFrontPerm i j
  have hp := symmetricPairFrontPerm_maps i j hij
  have hpi : p i = 0 := hp.1
  have hpj : p j = 1 := hp.2
  have hsymm0 : p.symm 0 = i := by
    apply p.injective
    rw [p.apply_symm_apply, hpi]
  have hsymm1 : p.symm 1 = j := by
    apply p.injective
    rw [p.apply_symm_apply, hpj]
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hz01 : z' 0 = z' 1 := by
    change z (p.symm 0) = z (p.symm 1)
    rw [hsymm0, hsymm1, hzi, hzj]
  have hz2 : z' 2 ≤ z' 0 := by
    change z (p.symm 2) ≤ z (p.symm 0)
    rw [hsymm0, hzi]
    exact le_Maximum z (p.symm 2)
  have hz3 : z' 3 ≤ z' 0 := by
    change z (p.symm 3) ≤ z (p.symm 0)
    rw [hsymm0, hzi]
    exact le_Maximum z (p.symm 3)
  obtain ⟨base⟩ :=
    exists_symmetricJetEmbeddedFamily_pairMax S' z' hzS' hz01 hz2 hz3
  let forward : Point 4 × ℝ → Point 4 × ℝ :=
    fun r => (permutePoint p r.1, r.2)
  let backward : Point 4 × ℝ → Point 4 × ℝ :=
    fun r => (permutePoint p.symm r.1, r.2)
  let family : Point 4 × ℝ → Network 4 6 3 :=
    fun r => Fiber.permuteInputs (base.family (forward r)) p
  let recover : Network 4 6 3 → Point 4 × ℝ :=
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
  have hfamily : Continuous family := by
    exact (Fiber.continuous_permuteInputs p).comp
      (base.continuous_family.comp hforward)
  have hrecover : Continuous recover := by
    exact hbackward.comp (base.continuous_recover.comp
      (Fiber.continuous_permuteInputs p.symm))
  have hinverse : Function.LeftInverse recover family := by
    intro r
    dsimp only [recover, family]
    rw [permuteInputs_symm_left]
    rw [base.leftInverse (forward r)]
    rcases r with ⟨g, o⟩
    simp only [forward, backward, permutePoint_symm_left]
  have hembedding : Embedding family :=
    hinverse.embedding hrecover hfamily
  have hfit : ∀ r, family r ∈ FiniteSampleSet S (Maximum 4) := by
    intro r
    exact (permuteInputs_mem_finiteSampleMaxSet_iff S
      (base.family (forward r)) p).mpr (base.fits (forward r))
  have hgerms : ∀ r x, x ∈ S → HasUniqueMaximum x →
      (family r).eval =ᶠ[nhds x] Maximum 4 := by
    intro r x hx hmax
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    have hbase := base.uniqueSampleGerms (forward r) (permutePoint p x)
      hmem (symmetric_hasUniqueMaximum_permutePoint p x hmax)
    exact symmetric_permuteInputs_preserves_unique_sample_germ
      (base.family (forward r)) p x hbase
  have hquery : ∀ r,
      (family r).eval =ᶠ[nhds z] prescribedJet z r.1 r.2 := by
    intro r
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually (base.queryGerm (forward r))] with x hx
    dsimp only [family]
    rw [Fiber.permuteInputs_eval]
    change (base.family (forward r)).eval (permutePoint p x) =
      prescribedJet z r.1 r.2 x
    rw [hx]
    unfold prescribedJet
    simp only [forward, permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun k => r.1 k * (x k - z k))
  let J : SymmetricJetEmbeddedFamily S z :=
    { family := family
      recover := recover
      continuous_family := hfamily
      continuous_recover := hrecover
      leftInverse := hinverse
      isEmbedding := hembedding
      fits := hfit
      uniqueSampleGerms := hgerms
      queryGerm := hquery }
  exact ⟨J⟩

/-- Paper-facing form: the same arbitrary finite-sample `(6,3)` fiber contains
a topologically embedded copy of all pairs `(query gradient, query value)`.
This is an existence statement for one explicit embedded copy, not a claim
about the dimension or connected components of the whole fiber. -/
theorem exists_same63_tiedMaximum_continuous_allJets_embedding
    (S : Finset (Point 4)) (z : Point 4)
    (hzS : z ∉ S) (htie : SymmetricHasTiedMaximumPair z) :
    ∃ (family : Point 4 × ℝ → Network 4 6 3)
        (recover : Network 4 6 3 → Point 4 × ℝ),
      Continuous family ∧
      Continuous recover ∧
      Function.LeftInverse recover family ∧
      Embedding family ∧
      (∀ p, family p ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ p x, x ∈ S → HasUniqueMaximum x →
        (family p).eval =ᶠ[nhds x] Maximum 4) ∧
      (∀ p, (family p).eval =ᶠ[nhds z]
        prescribedJet z p.1 p.2) := by
  obtain ⟨J⟩ := exists_symmetricJetEmbeddedFamily_tiedMaximum
    S z hzS htie
  exact ⟨J.family, J.recover, J.continuous_family, J.continuous_recover,
    J.leftInverse, J.isEmbedding, J.fits, J.uniqueSampleGerms, J.queryGerm⟩

#check @exists_symmetricJetEmbeddedFamily_tiedMaximum
#check @exists_same63_tiedMaximum_continuous_allJets_embedding
#print axioms exists_symmetricJetEmbeddedFamily_tiedMaximum
#print axioms exists_same63_tiedMaximum_continuous_allJets_embedding

end MaxCaterpillar.FiniteSampleFiber
