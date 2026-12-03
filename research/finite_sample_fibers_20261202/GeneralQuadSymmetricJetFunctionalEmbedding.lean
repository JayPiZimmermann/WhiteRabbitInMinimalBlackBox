import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJetEmbeddingPermutation
import Mathlib.Tactic

/-!
# The embedded jet directions are functionally distinct

The physical parameter embedding is not merely moving through redundant
network symmetries.  Equality of two realized functions forces equality of
their query values and, by uniqueness of the Fréchet derivative, equality of
their query gradients.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier

theorem jetInputGradientCLM_injective_four :
    Function.Injective (@jetInputGradientCLM 4) := by
  intro g h hmaps
  funext i
  have hi := congrArg
    (fun A : Point 4 →L[ℝ] ℝ => A (fun j => if j = i then 1 else 0))
    hmaps
  simpa [jetInputGradientCLM_apply] using hi

namespace SymmetricJetEmbeddedFamily

/-- Distinct jet coordinates in the constructed parameter embedding realize
distinct functions.  Hence each realization fiber meets this embedded copy
in at most one point. -/
theorem functional_injective
    {S : Finset (Point 4)} {z : Point 4}
    (J : SymmetricJetEmbeddedFamily S z) :
    Function.Injective (fun p => (J.family p).eval) := by
  intro p q hfun
  change (J.family p).eval = (J.family q).eval at hfun
  have hpvalue : (J.family p).eval z = p.2 := by
    rw [(J.queryGerm p).self_of_nhds, prescribedJet_self]
  have hqvalue : (J.family q).eval z = q.2 := by
    rw [(J.queryGerm q).self_of_nhds, prescribedJet_self]
  have hvalue : p.2 = q.2 := by
    calc
      p.2 = (J.family p).eval z := hpvalue.symm
      _ = (J.family q).eval z := congrFun hfun z
      _ = q.2 := hqvalue
  have hpderiv : HasFDerivAt (J.family p).eval
      (jetInputGradientCLM p.1) z :=
    (prescribedJet_hasFDerivAt z p.1 p.2).congr_of_eventuallyEq
      (J.queryGerm p)
  have hqderiv : HasFDerivAt (J.family q).eval
      (jetInputGradientCLM q.1) z :=
    (prescribedJet_hasFDerivAt z q.1 q.2).congr_of_eventuallyEq
      (J.queryGerm q)
  rw [← hfun] at hqderiv
  have hgradientMaps : jetInputGradientCLM p.1 = jetInputGradientCLM q.1 :=
    hpderiv.unique hqderiv
  have hgradient : p.1 = q.1 :=
    jetInputGradientCLM_injective_four hgradientMaps
  exact Prod.ext hgradient hvalue

end SymmetricJetEmbeddedFamily

/-- At every tied query, the arbitrary finite MAX4 fiber contains one
physical `ℝ⁵` embedding whose realization map is also injective. -/
theorem exists_same63_tiedMaximum_functionally_distinct_allJets_embedding
    (S : Finset (Point 4)) (z : Point 4)
    (hzS : z ∉ S) (htie : SymmetricHasTiedMaximumPair z) :
    ∃ J : SymmetricJetEmbeddedFamily S z,
      Function.Injective (fun p => (J.family p).eval) := by
  obtain ⟨J⟩ := exists_symmetricJetEmbeddedFamily_tiedMaximum
    S z hzS htie
  exact ⟨J, J.functional_injective⟩

#check @jetInputGradientCLM_injective_four
#check @SymmetricJetEmbeddedFamily.functional_injective
#check @exists_same63_tiedMaximum_functionally_distinct_allJets_embedding
#print axioms SymmetricJetEmbeddedFamily.functional_injective
#print axioms exists_same63_tiedMaximum_functionally_distinct_allJets_embedding

end MaxCaterpillar.FiniteSampleFiber
