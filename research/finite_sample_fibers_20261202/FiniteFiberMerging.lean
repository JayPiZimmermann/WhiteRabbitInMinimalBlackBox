import research.finite_sample_fibers_20261202.DisconnectedFiber

/-!
# Two finite observations merge the separated `|x|` realizations

This derived result complements the all-input example of Grigsby et al.  The
two canonical neuron orderings lie in different connected components of the
all-input `|x|` fiber, but an explicit path connects them while preserving the
outputs at `x = -1` and `x = 1`.

No claim is made that the entire two-sample fiber is connected.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber.Grigsby

open Set

/-- The marked parameter family with hidden slopes `t,-t`, unit outgoing
weights, zero hidden biases, and output bias `1-|t|`. -/
noncomputable def mergingFamily (t : ℝ) : MarkedParams :=
  ![t, 0, -t, 0, 1, 1, 1 - |t|]

@[simp] theorem mergingFamily_0 (t : ℝ) : mergingFamily t 0 = t := rfl
@[simp] theorem mergingFamily_1 (t : ℝ) : mergingFamily t 1 = 0 := rfl
@[simp] theorem mergingFamily_2 (t : ℝ) : mergingFamily t 2 = -t := rfl
@[simp] theorem mergingFamily_3 (t : ℝ) : mergingFamily t 3 = 0 := rfl
@[simp] theorem mergingFamily_4 (t : ℝ) : mergingFamily t 4 = 1 := rfl
@[simp] theorem mergingFamily_5 (t : ℝ) : mergingFamily t 5 = 1 := rfl
@[simp] theorem mergingFamily_6 (t : ℝ) : mergingFamily t 6 = 1 - |t| := rfl

theorem relu_add_relu_neg (z : ℝ) : relu z + relu (-z) = |z| := by
  by_cases hz : 0 ≤ z
  · simp [relu, abs_of_nonneg hz, max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
  · have hz' : z < 0 := lt_of_not_ge hz
    simp [relu, abs_of_neg hz', max_eq_left hz'.le,
      max_eq_right (neg_nonneg.mpr hz'.le)]

/-- Exact realization along the merging family. -/
theorem mergingFamily_eval (t x : ℝ) :
    markedEval (mergingFamily t) x = relu (|t * x| + 1 - |t|) := by
  simp only [markedEval, mergingFamily_0, mergingFamily_1, mergingFamily_2,
    mergingFamily_3, mergingFamily_4, mergingFamily_5, mergingFamily_6]
  norm_num
  rw [relu_add_relu_neg]
  congr 1
  ring

/-- The exact two-observation fiber at `x=-1,+1`, with target values one. -/
def twoSampleFiber : Set MarkedParams :=
  {p | markedEval p (-1) = 1 ∧ markedEval p 1 = 1}

theorem mergingFamily_mem_twoSampleFiber (t : ℝ) : mergingFamily t ∈ twoSampleFiber := by
  constructor <;> rw [mergingFamily_eval] <;> simp [relu, abs_mul]

theorem continuous_mergingFamily : Continuous mergingFamily := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa only [mergingFamily_0] using (continuous_id : Continuous fun t : ℝ => t)
  · simpa only [mergingFamily_1] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simpa only [mergingFamily_2] using
      (continuous_id.neg : Continuous fun t : ℝ => -t)
  · simpa only [mergingFamily_3] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simpa only [mergingFamily_4] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  · simpa only [mergingFamily_5] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  · simpa only [mergingFamily_6] using
      (continuous_const.sub continuous_abs : Continuous fun t : ℝ => 1 - |t|)

/-- Unit-interval parameterization, from `t=1` to `t=-1`. -/
noncomputable def finiteMergingPath (s : ℝ) : MarkedParams :=
  mergingFamily (1 - 2 * s)

theorem continuous_finiteMergingPath : Continuous finiteMergingPath := by
  apply continuous_mergingFamily.comp
  exact continuous_const.sub (continuous_const.mul continuous_id)

theorem finiteMergingPath_zero : finiteMergingPath 0 = positiveOrdering := by
  unfold finiteMergingPath mergingFamily positiveOrdering
  norm_num

theorem finiteMergingPath_one : finiteMergingPath 1 = negativeOrdering := by
  unfold finiteMergingPath mergingFamily negativeOrdering
  norm_num

/-- The two canonical points, separated in the all-input fiber, are joined
inside the exact fiber on the two observations `-1,+1`. -/
theorem canonical_orderings_joinedIn_twoSampleFiber :
    JoinedIn twoSampleFiber positiveOrdering negativeOrdering := by
  apply JoinedIn.ofLine continuous_finiteMergingPath.continuousOn
    finiteMergingPath_zero finiteMergingPath_one
  rintro p ⟨s, _hs, rfl⟩
  exact mergingFamily_mem_twoSampleFiber (1 - 2 * s)

/-- The explicit finite-sample path genuinely leaves the all-input fiber: at
its midpoint it realizes the constant value one at input zero. -/
theorem finiteMergingPath_midpoint_not_mem_absFiber :
    finiteMergingPath (1 / 2 : ℝ) ∉ absFiber := by
  intro h
  have h0 := h 0
  change markedEval (mergingFamily (1 - 2 * (1 / 2 : ℝ))) 0 = |(0 : ℝ)| at h0
  rw [mergingFamily_eval] at h0
  norm_num [relu] at h0

/-- The canonical orderings are not even path joined in the all-input fiber. -/
theorem canonical_orderings_not_joinedIn_absFiber :
    ¬ JoinedIn absFiber positiveOrdering negativeOrdering := by
  intro hj
  let γ := hj.somePath
  have hcont : Continuous (fun t : ℝ => (γ.extend t) 0) :=
    continuous_firstSlope.comp γ.continuous_extend
  have hzero : (0 : ℝ) ∈ Icc ((γ.extend 1) 0) ((γ.extend 0) 0) := by
    rw [γ.extend_zero, γ.extend_one]
    norm_num [positiveOrdering, negativeOrdering]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc'
    (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn hzero
  let u : Set.Icc (0 : ℝ) 1 := ⟨t, ht⟩
  have hext : γ.extend t = γ u := γ.extend_extends' u
  have humem : γ u ∈ absFiber := hj.somePath_mem u
  exact firstSlope_ne_zero (γ u) humem (by simpa only [hext] using ht0)

/-- The two endpoints belong to different connected components of the full
all-input fiber. -/
theorem canonical_orderings_connectedComponentIn_ne :
    connectedComponentIn absFiber positiveOrdering ≠
      connectedComponentIn absFiber negativeOrdering := by
  intro heq
  have hneg : negativeOrdering ∈ connectedComponentIn absFiber positiveOrdering := by
    rw [heq]
    exact mem_connectedComponentIn negativeOrdering_mem
  have hpos : positiveOrdering ∈ connectedComponentIn absFiber positiveOrdering :=
    mem_connectedComponentIn positiveOrdering_mem
  have hz : (0 : ℝ) ∈ Icc (negativeOrdering 0) (positiveOrdering 0) := by
    norm_num [negativeOrdering, positiveOrdering]
  obtain ⟨p, hp, hp0⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hneg hpos continuous_firstSlope.continuousOn hz
  exact firstSlope_ne_zero p (connectedComponentIn_subset absFiber positiveOrdering hp) hp0

/-- Exact topology change witnessed by the same two marked parameters: they
are in distinct all-input connected components, yet a path inside the
two-observation fiber joins them. -/
theorem finite_samples_merge_canonical_allInput_components :
    connectedComponentIn absFiber positiveOrdering ≠
        connectedComponentIn absFiber negativeOrdering ∧
      JoinedIn twoSampleFiber positiveOrdering negativeOrdering :=
  ⟨canonical_orderings_connectedComponentIn_ne,
    canonical_orderings_joinedIn_twoSampleFiber⟩

#check @mergingFamily_eval
#check canonical_orderings_joinedIn_twoSampleFiber
#check canonical_orderings_not_joinedIn_absFiber
#check canonical_orderings_connectedComponentIn_ne
#check finite_samples_merge_canonical_allInput_components
#print axioms mergingFamily_eval
#print axioms canonical_orderings_joinedIn_twoSampleFiber
#print axioms canonical_orderings_not_joinedIn_absFiber
#print axioms canonical_orderings_connectedComponentIn_ne
#print axioms finite_samples_merge_canonical_allInput_components

end MaxCaterpillar.FiniteSampleFiber.Grigsby
