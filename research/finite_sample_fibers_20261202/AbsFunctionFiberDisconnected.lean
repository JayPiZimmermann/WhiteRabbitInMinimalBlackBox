import research.finite_sample_fibers_20261202.FiniteFiberMerging
import research.finite_sample_fibers_20261202.ShallowNetwork

/-!
# A function fiber can disconnect while a finite empirical fiber joins

This is the affine-output shallow architecture used elsewhere in the finite
sample project.  We coordinatize `ShallowNetwork 1 2` by the seven real
parameters `(a,b,c,d,e,f,g)` and compare two fibers of the same realization
map:

* the function fiber over `x ↦ |x|`, requiring equality at every real input;
* the empirical fiber requiring only value one at `x=-1,+1`.

The two canonical neuron orderings lie in different connected components of
the function fiber, but the explicit merging path joins them in the empirical
fiber.  No assertion is made that either fiber has exactly two components or
that the whole empirical fiber is connected.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.Grigsby

open Set

/-- Interpret the seven marked coordinates as the ordinary biased shallow
width-two network with an affine scalar output. -/
noncomputable def affineShallowMarked (p : MarkedParams) : ShallowNetwork 1 2 where
  W := ![fun _ => p 0, fun _ => p 2]
  b := ![p 1, p 3]
  w := ![p 4, p 5]
  c := p 6

/-- The marked realization map through the canonical `ShallowNetwork`
evaluator. -/
noncomputable def affineShallowMarkedEval (p : MarkedParams) (x : ℝ) : ℝ :=
  (affineShallowMarked p).eval (fun _ => x)

theorem affineShallowMarkedEval_formula (p : MarkedParams) (x : ℝ) :
    affineShallowMarkedEval p x =
      p 4 * relu (p 0 * x + p 1) +
      p 5 * relu (p 2 * x + p 3) + p 6 := by
  simp [affineShallowMarkedEval, affineShallowMarked, ShallowNetwork.eval,
    Fin.sum_univ_succ]

/-- The all-input parameter fiber over absolute value for the ordinary
affine-output shallow width-two network. -/
def affineShallowAbsFiber : Set MarkedParams :=
  {p | ∀ x, affineShallowMarkedEval p x = |x|}

/-- The exact empirical fiber at the two observations `-1,+1`, both with
label one. -/
def affineShallowTwoSampleFiber : Set MarkedParams :=
  {p | affineShallowMarkedEval p (-1) = 1 ∧
       affineShallowMarkedEval p 1 = 1}

theorem positiveOrdering_mem_affineShallowAbsFiber :
    positiveOrdering ∈ affineShallowAbsFiber := by
  intro x
  rw [affineShallowMarkedEval_formula]
  simp only [positiveOrdering_0, positiveOrdering_1, positiveOrdering_2,
    positiveOrdering_3, positiveOrdering_4, positiveOrdering_5,
    positiveOrdering_6]
  norm_num
  exact relu_add_relu_neg x

theorem negativeOrdering_mem_affineShallowAbsFiber :
    negativeOrdering ∈ affineShallowAbsFiber := by
  intro x
  rw [affineShallowMarkedEval_formula]
  simp only [negativeOrdering_0, negativeOrdering_1, negativeOrdering_2,
    negativeOrdering_3, negativeOrdering_4, negativeOrdering_5,
    negativeOrdering_6]
  norm_num
  simpa [add_comm] using relu_add_relu_neg x

/-- Every global width-two realization of absolute value has nonzero first
incoming slope.  Otherwise only one nonconstant hinge remains; on three
points where that hinge is inactive, the output is constant while absolute
value takes incompatible values. -/
theorem affineShallow_firstSlope_ne_zero
    (p : MarkedParams) (hp : p ∈ affineShallowAbsFiber) : p 0 ≠ 0 := by
  intro ha
  by_cases hc : p 2 = 0
  · have h0 := hp 0
    have h1 := hp 1
    rw [affineShallowMarkedEval_formula] at h0 h1
    simp [ha, hc] at h0 h1
    linarith
  · let x1 : ℝ := (-p 3 - 1) / p 2
    let x2 : ℝ := (-p 3 - 2) / p 2
    let x3 : ℝ := (-p 3 - 3) / p 2
    have hpre1 : p 2 * x1 + p 3 = -1 := by
      dsimp [x1]
      field_simp [hc]
      ring
    have hpre2 : p 2 * x2 + p 3 = -2 := by
      dsimp [x2]
      field_simp [hc]
      ring
    have hpre3 : p 2 * x3 + p 3 = -3 := by
      dsimp [x3]
      field_simp [hc]
      ring
    have he12 : |x1| = |x2| := by
      rw [← hp x1, ← hp x2, affineShallowMarkedEval_formula,
        affineShallowMarkedEval_formula]
      norm_num [ha, hpre1, hpre2, relu]
    have he23 : |x2| = |x3| := by
      rw [← hp x2, ← hp x3, affineShallowMarkedEval_formula,
        affineShallowMarkedEval_formula]
      norm_num [ha, hpre2, hpre3, relu]
    rcases (abs_eq_abs.mp he12) with h12 | h12
    · dsimp [x1, x2] at h12
      field_simp [hc] at h12
    · rcases (abs_eq_abs.mp he23) with h23 | h23
      · dsimp [x2, x3] at h23
        field_simp [hc] at h23
      · dsimp [x1, x2] at h12
        dsimp [x2, x3] at h23
        field_simp [hc] at h12 h23
        linarith

/-- Along the explicit merging family, the affine-output network realizes a
shifted absolute value. -/
theorem affineShallow_mergingFamily_eval (t x : ℝ) :
    affineShallowMarkedEval (mergingFamily t) x =
      |t * x| + 1 - |t| := by
  rw [affineShallowMarkedEval_formula]
  simp only [mergingFamily_0, mergingFamily_1, mergingFamily_2,
    mergingFamily_3, mergingFamily_4, mergingFamily_5, mergingFamily_6]
  norm_num
  rw [relu_add_relu_neg]
  ring

theorem mergingFamily_mem_affineShallowTwoSampleFiber (t : ℝ) :
    mergingFamily t ∈ affineShallowTwoSampleFiber := by
  constructor <;> rw [affineShallow_mergingFamily_eval] <;> simp [abs_mul]

/-- The two neuron orderings are path joined after retaining only the two
observations. -/
theorem canonical_orderings_joinedIn_affineShallowTwoSampleFiber :
    JoinedIn affineShallowTwoSampleFiber positiveOrdering negativeOrdering := by
  apply JoinedIn.ofLine continuous_finiteMergingPath.continuousOn
    finiteMergingPath_zero finiteMergingPath_one
  rintro p ⟨s, _hs, rfl⟩
  exact mergingFamily_mem_affineShallowTwoSampleFiber (1 - 2 * s)

/-- At the midpoint the empirical path realizes the constant value one, so
it leaves the all-input absolute-value fiber while retaining both observed
values. -/
theorem finiteMergingPath_midpoint_mem_empirical_not_function :
    finiteMergingPath (1 / 2 : ℝ) ∈ affineShallowTwoSampleFiber ∧
      finiteMergingPath (1 / 2 : ℝ) ∉ affineShallowAbsFiber := by
  constructor
  · unfold finiteMergingPath
    exact mergingFamily_mem_affineShallowTwoSampleFiber (1 - 2 * (1 / 2 : ℝ))
  · intro h
    have h0 := h 0
    change affineShallowMarkedEval
      (mergingFamily (1 - 2 * (1 / 2 : ℝ))) 0 = |(0 : ℝ)| at h0
    rw [affineShallow_mergingFamily_eval] at h0
    norm_num at h0

/-- The same endpoints belong to different connected components when the
network is required to realize absolute value on every real input. -/
theorem canonical_orderings_affineShallow_connectedComponentIn_ne :
    connectedComponentIn affineShallowAbsFiber positiveOrdering ≠
      connectedComponentIn affineShallowAbsFiber negativeOrdering := by
  intro heq
  have hneg : negativeOrdering ∈
      connectedComponentIn affineShallowAbsFiber positiveOrdering := by
    rw [heq]
    exact mem_connectedComponentIn negativeOrdering_mem_affineShallowAbsFiber
  have hpos : positiveOrdering ∈
      connectedComponentIn affineShallowAbsFiber positiveOrdering :=
    mem_connectedComponentIn positiveOrdering_mem_affineShallowAbsFiber
  have hz : (0 : ℝ) ∈ Icc (negativeOrdering 0) (positiveOrdering 0) := by
    norm_num [negativeOrdering, positiveOrdering]
  obtain ⟨p, hp, hp0⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value hneg hpos
      continuous_firstSlope.continuousOn hz
  exact affineShallow_firstSlope_ne_zero p
    (connectedComponentIn_subset affineShallowAbsFiber positiveOrdering hp) hp0

/-- Exact topology change for the same ordinary shallow architecture and the
same two marked parameters. -/
theorem affineShallow_finiteSamples_merge_allInput_components :
    connectedComponentIn affineShallowAbsFiber positiveOrdering ≠
        connectedComponentIn affineShallowAbsFiber negativeOrdering ∧
      JoinedIn affineShallowTwoSampleFiber positiveOrdering negativeOrdering :=
  ⟨canonical_orderings_affineShallow_connectedComponentIn_ne,
    canonical_orderings_joinedIn_affineShallowTwoSampleFiber⟩

/-- The complete explicit comparison: the same endpoints are globally
separated and empirically joined, and the joining path exits the function
fiber at its constant midpoint. -/
theorem affineShallow_functionFiber_vs_empiricalFiber :
    connectedComponentIn affineShallowAbsFiber positiveOrdering ≠
        connectedComponentIn affineShallowAbsFiber negativeOrdering ∧
      JoinedIn affineShallowTwoSampleFiber positiveOrdering negativeOrdering ∧
      finiteMergingPath (1 / 2 : ℝ) ∈ affineShallowTwoSampleFiber ∧
      finiteMergingPath (1 / 2 : ℝ) ∉ affineShallowAbsFiber :=
  ⟨canonical_orderings_affineShallow_connectedComponentIn_ne,
    canonical_orderings_joinedIn_affineShallowTwoSampleFiber,
    finiteMergingPath_midpoint_mem_empirical_not_function⟩

#check @affineShallowMarkedEval_formula
#check @affineShallow_firstSlope_ne_zero
#check canonical_orderings_joinedIn_affineShallowTwoSampleFiber
#check canonical_orderings_affineShallow_connectedComponentIn_ne
#check affineShallow_finiteSamples_merge_allInput_components
#check finiteMergingPath_midpoint_mem_empirical_not_function
#check affineShallow_functionFiber_vs_empiricalFiber

#print axioms affineShallowMarkedEval_formula
#print axioms affineShallow_firstSlope_ne_zero
#print axioms canonical_orderings_joinedIn_affineShallowTwoSampleFiber
#print axioms canonical_orderings_affineShallow_connectedComponentIn_ne
#print axioms affineShallow_finiteSamples_merge_allInput_components
#print axioms finiteMergingPath_midpoint_mem_empirical_not_function
#print axioms affineShallow_functionFiber_vs_empiricalFiber

end MaxCaterpillar.FiniteSampleFiber.Grigsby
