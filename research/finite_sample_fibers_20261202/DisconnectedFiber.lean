import MaxCaterpillar.Fiber.Basic
import Mathlib.Topology.Algebra.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The disconnected `|x|` realization fiber of Grigsby--Lindsey--Meyerhoff--Wu

This is the marked architecture `(1,2,1)` used in Proposition 11.8 and
Example 11.9 of *Functional dimension of feedforward ReLU neural networks*.
The output neuron also has a ReLU, exactly as in the paper.

The paper gives a complete two-piece description of the fiber.  For the
topological conclusion, it is enough (and more robust at degenerate
parameters) to prove that the first hidden slope never vanishes on the fiber.
The two neuron orderings give fiber points with opposite first slope, so the
intermediate value theorem separates their connected components.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber.Grigsby

open Set

/-- The seven marked parameters `(a,b,c,d,e,f,g)` of architecture `(1,2,1)`. -/
abbrev MarkedParams := Fin 7 → ℝ

/-- The paper's marked realization map
`x ↦ σ(e σ(ax+b) + f σ(cx+d) + g)`. -/
noncomputable def markedEval (p : MarkedParams) (x : ℝ) : ℝ :=
  relu (p 4 * relu (p 0 * x + p 1) + p 5 * relu (p 2 * x + p 3) + p 6)

/-- The all-real-input realization fiber over the absolute-value function. -/
def absFiber : Set MarkedParams := {p | ∀ x, markedEval p x = |x|}

/-- The ordering with the first hidden neuron active on the positive ray. -/
noncomputable def positiveOrdering : MarkedParams := fun i =>
  ![1, 0, -1, 0, 1, 1, 0] i

/-- The ordering obtained by exchanging the two hidden neurons. -/
noncomputable def negativeOrdering : MarkedParams := fun i =>
  ![-1, 0, 1, 0, 1, 1, 0] i

@[simp] theorem positiveOrdering_0 : positiveOrdering 0 = 1 := rfl
@[simp] theorem positiveOrdering_1 : positiveOrdering 1 = 0 := rfl
@[simp] theorem positiveOrdering_2 : positiveOrdering 2 = -1 := rfl
@[simp] theorem positiveOrdering_3 : positiveOrdering 3 = 0 := rfl
@[simp] theorem positiveOrdering_4 : positiveOrdering 4 = 1 := rfl
@[simp] theorem positiveOrdering_5 : positiveOrdering 5 = 1 := rfl
@[simp] theorem positiveOrdering_6 : positiveOrdering 6 = 0 := rfl

@[simp] theorem negativeOrdering_0 : negativeOrdering 0 = -1 := rfl
@[simp] theorem negativeOrdering_1 : negativeOrdering 1 = 0 := rfl
@[simp] theorem negativeOrdering_2 : negativeOrdering 2 = 1 := rfl
@[simp] theorem negativeOrdering_3 : negativeOrdering 3 = 0 := rfl
@[simp] theorem negativeOrdering_4 : negativeOrdering 4 = 1 := rfl
@[simp] theorem negativeOrdering_5 : negativeOrdering 5 = 1 := rfl
@[simp] theorem negativeOrdering_6 : negativeOrdering 6 = 0 := rfl

theorem positiveOrdering_mem : positiveOrdering ∈ absFiber := by
  intro x
  simp only [markedEval, positiveOrdering_0, positiveOrdering_1, positiveOrdering_2,
    positiveOrdering_3, positiveOrdering_4, positiveOrdering_5, positiveOrdering_6]
  norm_num
  by_cases hx : 0 ≤ x
  · simp [relu, abs_of_nonneg hx, max_eq_right hx,
      max_eq_left (neg_nonpos.mpr hx)]
  · have hx' : x < 0 := lt_of_not_ge hx
    simp [relu, abs_of_neg hx', max_eq_left hx'.le,
      max_eq_right (neg_nonneg.mpr hx'.le)]

theorem negativeOrdering_mem : negativeOrdering ∈ absFiber := by
  intro x
  simp only [markedEval, negativeOrdering_0, negativeOrdering_1, negativeOrdering_2,
    negativeOrdering_3, negativeOrdering_4, negativeOrdering_5, negativeOrdering_6]
  norm_num
  by_cases hx : 0 ≤ x
  · simp [relu, abs_of_nonneg hx, max_eq_right hx,
      max_eq_left (neg_nonpos.mpr hx)]
  · have hx' : x < 0 := lt_of_not_ge hx
    simp [relu, abs_of_neg hx', max_eq_left hx'.le,
      max_eq_right (neg_nonneg.mpr hx'.le)]

/-- A network in the `|x|` fiber cannot have zero first hidden slope.  If it
did, only one nonconstant hidden hinge would remain.  Evaluating at three
points where that hinge is inactive forces three distinct real numbers to
have the same absolute value. -/
theorem firstSlope_ne_zero (p : MarkedParams) (hp : p ∈ absFiber) : p 0 ≠ 0 := by
  intro ha
  by_cases hc : p 2 = 0
  · have h0 := hp 0
    have h1 := hp 1
    simp [markedEval, ha, hc] at h0 h1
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
      rw [← hp x1, ← hp x2]
      norm_num [markedEval, ha, hpre1, hpre2, relu]
    have he23 : |x2| = |x3| := by
      rw [← hp x2, ← hp x3]
      norm_num [markedEval, ha, hpre2, hpre3, relu]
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

theorem continuous_firstSlope : Continuous (fun p : MarkedParams => p 0) :=
  continuous_apply 0

/-- Proposition 11.8 / Example 11.9: the complete marked all-input fiber over
`x ↦ |x|` is disconnected.  The conclusion concerns ordinary connectedness,
not only path connectedness and not a restricted normal-form slice. -/
theorem absFiber_not_isPreconnected : ¬ IsPreconnected absFiber := by
  intro hpre
  have hz : (0 : ℝ) ∈ Icc (negativeOrdering 0) (positiveOrdering 0) := by
    norm_num [negativeOrdering, positiveOrdering]
  obtain ⟨p, hp, hp0⟩ := hpre.intermediate_value negativeOrdering_mem
    positiveOrdering_mem continuous_firstSlope.continuousOn hz
  exact firstSlope_ne_zero p hp hp0

/-- In Mathlib's nonempty convention, the fiber is not connected. -/
theorem absFiber_not_isConnected : ¬ IsConnected absFiber := by
  intro h
  exact absFiber_not_isPreconnected h.isPreconnected

#check @markedEval
#check @firstSlope_ne_zero
#check absFiber_not_isPreconnected
#check absFiber_not_isConnected
#print axioms firstSlope_ne_zero
#print axioms absFiber_not_isPreconnected
#print axioms absFiber_not_isConnected

end MaxCaterpillar.FiniteSampleFiber.Grigsby
