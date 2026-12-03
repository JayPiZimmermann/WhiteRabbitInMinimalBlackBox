import MaxCaterpillar.Frontier.Main
import research.finite_sample_fibers_20261202.ShallowNetwork
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Pointwise limits of affine maps

This is the net-valued version of Lindsey's elementary affine-limit lemma.
It is a local kernel for compactifying fixed-width shallow ReLU families:
once every gate has a fixed sign on an open patch, the whole realization is
affine there, even when its coefficients are unbounded.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Topology
open Frontier

variable {N h : ℕ} {ι : Type*} {l : Filter ι}

/-- A cluster point of a mapped filter can be realized as an actual
convergence after refining the original filter.  This is the filter/net form
of passing to a subnet. -/
theorem exists_convergent_refinement_of_mapClusterPt
    {X : Type*} [TopologicalSpace X] (g : ι → X) (x : X)
    (hx : MapClusterPt x l g) :
    ∃ l' : Filter ι, NeBot l' ∧ l' ≤ l ∧ Tendsto g l' (nhds x) := by
  let l' : Filter ι := Filter.comap g (nhds x) ⊓ l
  have hmap : Filter.map g l' = nhds x ⊓ Filter.map g l := by
    simpa only [l'] using Filter.push_pull' g l (nhds x)
  have hl' : NeBot l' := by
    rw [← Filter.map_neBot_iff, hmap]
    exact hx
  refine ⟨l', hl', inf_le_right, ?_⟩
  change Filter.map g l' ≤ nhds x
  rw [hmap]
  exact inf_le_left

/-- A map which is eventually contained in a compact set has a convergent
refinement of its source filter.  This supplies the subnet extraction needed
for normalized affine gate forms. -/
theorem exists_compact_convergent_refinement
    {X : Type*} [TopologicalSpace X] [NeBot l]
    (K : Set X) (hK : IsCompact K) (g : ι → X)
    (hg : ∀ᶠ a in l, g a ∈ K) :
    ∃ x ∈ K, ∃ l' : Filter ι,
      NeBot l' ∧ l' ≤ l ∧ Tendsto g l' (nhds x) := by
  have hmapNe : NeBot (Filter.map g l) :=
    (Filter.map_neBot_iff g).mpr inferInstance
  have hmapK : Filter.map g l ≤ Filter.principal K := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr hg
  obtain ⟨x, hxK, hx⟩ := @hK (Filter.map g l) hmapNe hmapK
  obtain ⟨l', hl'Ne, hl'l, hl'g⟩ :=
    exists_convergent_refinement_of_mapClusterPt g x hx
  exact ⟨x, hxK, l', hl'Ne, hl'l, hl'g⟩

/-- The scalar width-`h` shallow class after allowing an arbitrary affine
input-to-output skip.  Escaping shallow neurons can leave precisely such an
affine residual in compact-open or pointwise limits. -/
def AffineSkipShallowRealizationClass (N h : ℕ) : Set (Point N → ℝ) :=
  {f | ∃ c : Point N, ∃ γ : ℝ, ∃ a : Fin h → ℝ,
      ∃ B : Fin h → Point N, ∃ β : Fin h → ℝ,
        ∀ x, f x = lin c x + γ +
          ∑ j, a j * relu (lin (B j) x + β j)}

/-- An ordinary biased no-skip shallow network belongs to the affine-skip
class of the same width. -/
theorem shallowNetwork_eval_mem_affineSkipClass (net : ShallowNetwork N h) :
    net.eval ∈ AffineSkipShallowRealizationClass N h := by
  refine ⟨0, net.c, net.w, net.W, net.b, ?_⟩
  intro x
  simp only [ShallowNetwork.eval, lin, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, add_comm]

/-- MAX with at least three coordinates is outside the affine-skip shallow
class at every fixed width.  Thus an affine residual from gates escaping to
infinity cannot remove the global shallow obstruction. -/
theorem maximum_not_mem_affineSkipShallowClass [NeZero N] {h : ℕ}
    (hN : 3 ≤ N) :
    Maximum N ∉ AffineSkipShallowRealizationClass N h := by
  rintro ⟨c, γ, a, B, β, hrepr⟩
  exact Frontier.no_one_hidden_max hN h c γ a B β hrepr

/-- Evaluation of affine coefficients at a fixed input is continuous. -/
theorem continuous_affineCoefficientEval (x : Point N) :
    Continuous (fun p : Point N × ℝ => lin p.1 x + p.2) := by
  apply Continuous.add _ continuous_snd
  show Continuous (fun p : Point N × ℝ => ∑ i, p.1 i * x i)
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul continuous_const

/-- Convergent affine forms eventually have the same strict sign as their
nonzero limit at a fixed input. -/
theorem eventually_same_strict_sign_affineCoefficientEval
    (p : ι → Point N × ℝ) (pLim : Point N × ℝ)
    (hp : Tendsto p l (nhds pLim)) (x : Point N)
    (hx : lin pLim.1 x + pLim.2 ≠ 0) :
    ∀ᶠ a in l,
      0 < (lin (p a).1 x + (p a).2) * (lin pLim.1 x + pLim.2) := by
  have heval : Tendsto (fun a => lin (p a).1 x + (p a).2) l
      (nhds (lin pLim.1 x + pLim.2)) :=
    (continuous_affineCoefficientEval x).continuousAt.tendsto.comp hp
  have hconst : Tendsto (fun _ : ι => lin pLim.1 x + pLim.2) l
      (nhds (lin pLim.1 x + pLim.2)) := tendsto_const_nhds
  have hprod := heval.mul hconst
  exact hprod.eventually (Ioi_mem_nhds (mul_self_pos.mpr hx))

/-- Simultaneous sign freezing on a fixed finite generic frame. -/
theorem eventually_same_strict_sign_on_finset
    (p : ι → Point N × ℝ) (pLim : Point N × ℝ)
    (hp : Tendsto p l (nhds pLim)) (frame : Finset (Point N))
    (hframe : ∀ x ∈ frame, lin pLim.1 x + pLim.2 ≠ 0) :
    ∀ᶠ a in l, ∀ x ∈ frame,
      0 < (lin (p a).1 x + (p a).2) * (lin pLim.1 x + pLim.2) := by
  classical
  induction frame using Finset.induction_on with
  | empty => simp
  | @insert x frame hx hrec =>
      have hxEventually := eventually_same_strict_sign_affineCoefficientEval
        p pLim hp x (hframe x (Finset.mem_insert_self x frame))
      have hframe' : ∀ y ∈ frame, lin pLim.1 y + pLim.2 ≠ 0 := by
        intro y hy
        exact hframe y (Finset.mem_insert_of_mem hy)
      filter_upwards [hxEventually, hrec hframe'] with a ha hrest
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact ha
      · exact hrest y hy

/-- A net of affine maps which converges pointwise has an affine limit.  Its
coefficients converge as well.  No boundedness assumption is needed. -/
theorem tendsto_affineCoefficients_of_tendsto_pointwise [NeBot l]
    (c : ι → Point N) (b : ι → ℝ) (f : Point N → ℝ)
    (h : Tendsto (fun a x => lin (c a) x + b a) l (nhds f)) :
    ∃ cLim : Point N, ∃ bLim : ℝ,
      (∀ x, f x = lin cLim x + bLim) ∧
      Tendsto c l (nhds cLim) ∧ Tendsto b l (nhds bLim) := by
  have hpoint : ∀ x, Tendsto (fun a => lin (c a) x + b a) l (nhds (f x)) := by
    simpa only [tendsto_pi_nhds] using h
  let bLim : ℝ := f 0
  let cLim : Point N := fun i => f (unitVec i) - f 0
  have hb : Tendsto b l (nhds bLim) := by
    simpa only [lin_zero_right, zero_add, bLim] using hpoint 0
  have hc : Tendsto c l (nhds cLim) := by
    rw [tendsto_pi_nhds]
    intro i
    have hi := (hpoint (unitVec i)).sub (hpoint 0)
    simpa [lin_unitVec, lin_zero_right, cLim] using hi
  refine ⟨cLim, bLim, ?_, hc, hb⟩
  intro x
  have hcoeff : Tendsto (fun a => (c a, b a)) l (nhds (cLim, bLim)) :=
    hc.prod_mk_nhds hb
  have heval := (continuous_affineCoefficientEval x).continuousAt.tendsto.comp hcoeff
  exact tendsto_nhds_unique (hpoint x) heval

#check @continuous_affineCoefficientEval
#check @tendsto_affineCoefficients_of_tendsto_pointwise
#check @exists_convergent_refinement_of_mapClusterPt
#check @exists_compact_convergent_refinement
#check @eventually_same_strict_sign_affineCoefficientEval
#check @eventually_same_strict_sign_on_finset
#check @shallowNetwork_eval_mem_affineSkipClass
#check @maximum_not_mem_affineSkipShallowClass

#print axioms continuous_affineCoefficientEval
#print axioms tendsto_affineCoefficients_of_tendsto_pointwise
#print axioms exists_convergent_refinement_of_mapClusterPt
#print axioms exists_compact_convergent_refinement
#print axioms eventually_same_strict_sign_affineCoefficientEval
#print axioms eventually_same_strict_sign_on_finset
#print axioms shallowNetwork_eval_mem_affineSkipClass
#print axioms maximum_not_mem_affineSkipShallowClass

end MaxCaterpillar.FiniteSampleFiber
