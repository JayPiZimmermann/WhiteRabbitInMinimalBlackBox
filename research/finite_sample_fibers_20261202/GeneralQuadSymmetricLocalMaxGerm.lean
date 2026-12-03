import research.finite_sample_fibers_20261202.GeneralQuadSymmetricCappedRampCore
import research.finite_sample_fibers_20261202.Same63JetUniqueMax
import Mathlib.Tactic

/-!
# Dropping a strictly losing MAX branch locally

This file isolates the local argument needed by the symmetric capped-ramp
construction. If one coordinate is dominated by a distinct retained
coordinate and `MAX4` has a unique winner, then that coordinate is strictly
below the retained maximum. Continuity removes the losing branch on a whole
neighborhood, without a case split over four possible winners.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier
open SymmetricCompiler

theorem eventually_max_eq_right_of_continuous_lt
    {X : Type*} [TopologicalSpace X] (f r : X → ℝ) (x : X)
    (hf : ContinuousAt f x) (hr : ContinuousAt r x)
    (h : f x < r x) :
    (fun y => max (f y) (r y)) =ᶠ[nhds x] r := by
  have he : ∀ᶠ y in nhds x, f y < r y := hf.eventually_lt hr h
  filter_upwards [he] with y hy
  exact max_eq_right hy.le

/-- The retained function `r` contains coordinate `j`, which dominates the
omitted coordinate `i`. Uniqueness turns this weak domination into a strict
loss after taking the retained maximum. -/
theorem maximum_eventually_drop_dominated_coordinate
    (x : Point 4) (i j : Fin 4) (hij : i ≠ j)
    (r : Point 4 → ℝ) (hr : ContinuousAt r x)
    (hdecomp : ∀ y, Maximum 4 y = max (y i) (r y))
    (horder : x i ≤ x j)
    (hmax : HasUniqueMaximum x) :
    Maximum 4 =ᶠ[nhds x] r := by
  have hstrict : x i < r x := by
    by_contra hn
    have hrle : r x ≤ x i := le_of_not_gt hn
    obtain ⟨k, hk⟩ := hmax
    by_cases hki : k = i
    · subst k
      have hlt := hk j hij.symm
      linarith
    · have hlt := hk i (Ne.symm hki)
      have hMaximum : Maximum 4 x = x i := by
        rw [hdecomp x, max_eq_left hrle]
      have hkle : x k ≤ x i := by
        rw [← hMaximum]
        exact le_Maximum x k
      linarith
  have hdrop := eventually_max_eq_right_of_continuous_lt
    (fun y : Point 4 => y i) r x (continuous_apply i).continuousAt hr hstrict
  filter_upwards [hdrop] with y hy
  rw [hdecomp y, hy]

def retainedFirstPairMaximum (j : Fin 4) (x : Point 4) : ℝ :=
  max (x j) (max (x 2) (x 3))

theorem continuous_retainedFirstPairMaximum (j : Fin 4) :
    Continuous (retainedFirstPairMaximum j) := by
  exact (continuous_apply j).max
    ((continuous_apply 2).max (continuous_apply 3))

/-- A routed first-pair coordinate plus a locally inactive correction head is
enough for the full unique-winner MAX4 germ. The decomposition identifies the
other first-pair coordinate as the single omitted branch. -/
theorem symmetricNet_eventually_eq_maximum_of_routed_pair
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (i j : Fin 4) (hij : i ≠ j)
    (hdecomp : ∀ y,
      Maximum 4 y = max (y i) (retainedFirstPairMaximum j y))
    (horder : x i ≤ x j)
    (hP : pairA L M C w b z g =ᶠ[nhds x] (fun y => y j - L))
    (hcut : (fun y => relu (1 - gate L M C w b z g y))
      =ᶠ[nhds x] (fun _ => 0))
    (hL3 : L < x 3) (hmax : HasUniqueMaximum x) :
    (net L M C w b z g o).eval =ᶠ[nhds x] Maximum 4 := by
  have hdrop : Maximum 4 =ᶠ[nhds x] retainedFirstPairMaximum j := by
    apply maximum_eventually_drop_dominated_coordinate
      x i j hij (retainedFirstPairMaximum j)
      (continuous_retainedFirstPairMaximum j).continuousAt hdecomp
      horder
    exact hmax
  have heL3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt hL3
  have hnet : (net L M C w b z g o).eval =ᶠ[nhds x]
      retainedFirstPairMaximum j := by
    filter_upwards [hP, hcut, heL3] with y hyP hyCut hyL3
    have hB := rawJointPairB_eq_max_sub hyL3.le
    have hBn : 0 ≤ max (y 2) (y 3) - L := by
      linarith [le_max_right (y 2) (y 3)]
    rw [net_eval, hyP, hB, hyCut, mul_zero, add_zero,
      relu_of_nonneg hBn]
    have hm := relu_sub_add
      (max (y 2) (y 3) - L) (y j - L)
    rw [max_sub_sub_right] at hm
    rw [max_comm (max (y 2) (y 3)) (y j)] at hm
    unfold retainedFirstPairMaximum
    linarith
  exact hnet.trans hdrop.symm

#check @eventually_max_eq_right_of_continuous_lt
#check @maximum_eventually_drop_dominated_coordinate
#check @symmetricNet_eventually_eq_maximum_of_routed_pair
#print axioms symmetricNet_eventually_eq_maximum_of_routed_pair

end MaxCaterpillar.FiniteSampleFiber
