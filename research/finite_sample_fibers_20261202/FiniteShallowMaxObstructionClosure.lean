import research.finite_sample_fibers_20261202.ShallowNetwork
import MaxCaterpillar.Frontier.Main
import Mathlib.Topology.Constructions

/-!
# Finite exact fitting as pointwise closure

This file isolates the exact topological bottleneck in turning the global
one-hidden-layer MAX obstruction into one finite witness.  If every finite
restriction of a target is fit by a fixed function class, choosing one fit
for each finite set gives a directed net converging pointwise to the target.
Consequently, exclusion of the target from the pointwise closure gives a
finite obstruction.  Closedness of the whole class would be sufficient, but
is not assumed here and is false for some no-skip shallow architectures.

The theorem is architecture-independent.  Its shallow-network consumer is
stated separately so that any future closedness or compactification theorem
can be connected without changing the finite/global quantifiers.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Set

variable {X Y : Type*} [TopologicalSpace Y]

/-- A fixed function class fits every finite restriction of `target` exactly.
The realizing function may depend on the finite set. -/
def FitsEveryFiniteRestriction (C : Set (X → Y)) (target : X → Y) : Prop :=
  ∀ sample : Finset X, ∃ f ∈ C, ∀ x ∈ sample, f x = target x

/-- Choose one class member fitting each finite restriction. -/
noncomputable def finiteRestrictionFit
    (C : Set (X → Y)) (target : X → Y)
    (hfit : FitsEveryFiniteRestriction C target) (sample : Finset X) : X → Y :=
  Classical.choose (hfit sample)

theorem finiteRestrictionFit_mem
    (C : Set (X → Y)) (target : X → Y)
    (hfit : FitsEveryFiniteRestriction C target) (sample : Finset X) :
    finiteRestrictionFit C target hfit sample ∈ C :=
  (Classical.choose_spec (hfit sample)).1

theorem finiteRestrictionFit_eq
    (C : Set (X → Y)) (target : X → Y)
    (hfit : FitsEveryFiniteRestriction C target) (sample : Finset X)
    (x : X) (hx : x ∈ sample) :
    finiteRestrictionFit C target hfit sample x = target x :=
  (Classical.choose_spec (hfit sample)).2 x hx

/-- The net indexed by finite subsets, ordered by inclusion, converges
pointwise to the target.  At each input it is eventually exactly equal, not
merely approximately equal. -/
theorem finiteRestrictionFit_tendsto_pointwise
    (C : Set (X → Y)) (target : X → Y)
    (hfit : FitsEveryFiniteRestriction C target) :
    Tendsto (finiteRestrictionFit C target hfit) atTop (nhds target) := by
  classical
  rw [tendsto_pi_nhds]
  intro x
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({x} : Finset X)] with sample hsample
  apply finiteRestrictionFit_eq C target hfit sample x
  exact hsample (Finset.mem_singleton_self x)

/-- Exact fitting of every finite restriction places the target in the
pointwise closure of the realization class. -/
theorem mem_pointwiseClosure_of_fitsEveryFiniteRestriction
    (C : Set (X → Y)) (target : X → Y)
    (hfit : FitsEveryFiniteRestriction C target) :
    target ∈ closure C := by
  classical
  apply mem_closure_of_tendsto
    (finiteRestrictionFit_tendsto_pointwise C target hfit)
  exact eventually_of_forall (finiteRestrictionFit_mem C target hfit)

/-- If the realization class is pointwise closed, finite exact fitting and
global representation coincide. -/
theorem fitsEveryFiniteRestriction_iff_mem_of_isClosed
    (C : Set (X → Y)) (hC : IsClosed C) (target : X → Y) :
    FitsEveryFiniteRestriction C target ↔ target ∈ C := by
  constructor
  · intro hfit
    rw [← hC.closure_eq]
    exact mem_pointwiseClosure_of_fitsEveryFiniteRestriction C target hfit
  · intro htarget sample
    exact ⟨target, htarget, fun _ _ => rfl⟩

variable {N h : ℕ}

/-- Pointwise realization class of ordinary biased width-`h` shallow ReLU
networks, with affine scalar output bias and no input-to-output skip. -/
def ShallowRealizationClass (N h : ℕ) : Set (Point N → ℝ) :=
  Set.range (fun net : ShallowNetwork N h => net.eval)

/-- If a realization class happens to be pointwise closed, global
non-representability immediately gives one finite witness.  This generic
consumer is not a claim that the shallow class below is closed. -/
theorem exists_finite_shallow_obstruction_of_isClosed
    (target : Point N → ℝ)
    (hclosed : IsClosed (ShallowRealizationClass N h))
    (hglobal : target ∉ ShallowRealizationClass N h) :
    ∃ sample : Finset (Point N),
      ∀ net : ShallowNetwork N h,
        ¬ ∀ x ∈ sample, net.eval x = target x := by
  by_contra hnone
  push_neg at hnone
  have hfinite : FitsEveryFiniteRestriction
      (ShallowRealizationClass N h) target := by
    intro sample
    obtain ⟨net, hnet⟩ := hnone sample
    exact ⟨net.eval, ⟨net, rfl⟩, hnet⟩
  exact hglobal ((fitsEveryFiniteRestriction_iff_mem_of_isClosed
    (ShallowRealizationClass N h) hclosed target).mp hfinite)

/-- The exact sufficient topological hypothesis is weaker than closedness of
the whole realization class: it is enough that the chosen target lie outside
its pointwise closure.  This formulation matters because unbounded shallow
parameters can have pointwise limits not represented by the same no-skip
architecture. -/
theorem exists_finite_shallow_obstruction_of_not_mem_closure
    (target : Point N → ℝ)
    (houtside : target ∉ closure (ShallowRealizationClass N h)) :
    ∃ sample : Finset (Point N),
      ∀ net : ShallowNetwork N h,
        ¬ ∀ x ∈ sample, net.eval x = target x := by
  by_contra hnone
  push_neg at hnone
  have hfinite : FitsEveryFiniteRestriction
      (ShallowRealizationClass N h) target := by
    intro sample
    obtain ⟨net, hnet⟩ := hnone sample
    exact ⟨net.eval, ⟨net, rfl⟩, hnet⟩
  exact houtside
    (mem_pointwiseClosure_of_fitsEveryFiniteRestriction
      (ShallowRealizationClass N h) target hfinite)

/-- For `N ≥ 3`, MAX is not globally represented by the ordinary biased
width-`h` shallow architecture.  This is the canonical global obstruction,
embedded into the pointwise realization class used above. -/
theorem maximum_not_mem_shallowRealizationClass [NeZero N]
    (hN : 3 ≤ N) :
    Maximum N ∉ ShallowRealizationClass N h := by
  rintro ⟨net, hnet⟩
  apply Frontier.no_one_hidden_max hN h 0 net.c net.w net.W net.b
  intro x
  have hx := congrFun hnet x
  simpa only [ShallowNetwork.eval, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, add_comm] using hx.symm

/-- Concrete MAX reduction.  Pointwise closedness of the fixed-width shallow
realization class would imply one finite MAX sample defeating every network
of that width.  The closedness hypothesis is the unresolved part; this
theorem does not assert it. -/
theorem exists_finite_max_shallow_obstruction_of_isClosed [NeZero N]
    (hN : 3 ≤ N)
    (hclosed : IsClosed (ShallowRealizationClass N h)) :
    ∃ sample : Finset (Point N),
      ∀ net : ShallowNetwork N h,
        ¬ ∀ x ∈ sample, net.eval x = Maximum N x :=
  exists_finite_shallow_obstruction_of_isClosed (Maximum N) hclosed
    (maximum_not_mem_shallowRealizationClass hN)

/-- Exact closure-interface for the desired finite MAX obstruction.  Unlike
the preceding closed-class consumer, this does not ask for a generally false
closedness statement: only exclusion of `Maximum N` from the pointwise
closure of the fixed-width no-skip shallow class remains to be proved. -/
theorem exists_finite_max_shallow_obstruction_of_not_mem_closure [NeZero N]
    (houtside : Maximum N ∉ closure (ShallowRealizationClass N h)) :
    ∃ sample : Finset (Point N),
      ∀ net : ShallowNetwork N h,
        ¬ ∀ x ∈ sample, net.eval x = Maximum N x :=
  exists_finite_shallow_obstruction_of_not_mem_closure (Maximum N) houtside

#check @finiteRestrictionFit_tendsto_pointwise
#check @mem_pointwiseClosure_of_fitsEveryFiniteRestriction
#check @fitsEveryFiniteRestriction_iff_mem_of_isClosed
#check @exists_finite_shallow_obstruction_of_isClosed
#check @exists_finite_shallow_obstruction_of_not_mem_closure
#check @maximum_not_mem_shallowRealizationClass
#check @exists_finite_max_shallow_obstruction_of_isClosed
#check @exists_finite_max_shallow_obstruction_of_not_mem_closure

#print axioms finiteRestrictionFit_tendsto_pointwise
#print axioms mem_pointwiseClosure_of_fitsEveryFiniteRestriction
#print axioms fitsEveryFiniteRestriction_iff_mem_of_isClosed
#print axioms exists_finite_shallow_obstruction_of_isClosed
#print axioms exists_finite_shallow_obstruction_of_not_mem_closure
#print axioms maximum_not_mem_shallowRealizationClass
#print axioms exists_finite_max_shallow_obstruction_of_isClosed
#print axioms exists_finite_max_shallow_obstruction_of_not_mem_closure

end MaxCaterpillar.FiniteSampleFiber
