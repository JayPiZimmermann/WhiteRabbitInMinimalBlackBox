import research.finite_sample_fibers_20261202.ShallowNetwork
import MaxCaterpillar.Frontier.Constructions
import Mathlib.Tactic

/-!
# Lifting a finite shallow MAX3 obstruction to MAX4

Put a finite MAX3 sample in the affine slice whose fourth coordinate is a
constant below every sample label.  MAX4 then equals MAX3 on that slice, and
restricting any four-input shallow network to it only changes hidden biases.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators
open Frontier

variable {h : ℕ}

def appendFourth (L : ℝ) (x : Point 3) : Point 4 :=
  ![x 0, x 1, x 2, L]

def ShallowNetwork.restrictFourth (net : ShallowNetwork 4 h) (L : ℝ) :
    ShallowNetwork 3 h where
  W j := ![net.W j 0, net.W j 1, net.W j 2]
  b j := net.b j + net.W j 3 * L
  w := net.w
  c := net.c

theorem ShallowNetwork.restrictFourth_eval
    (net : ShallowNetwork 4 h) (L : ℝ) (x : Point 3) :
    (net.restrictFourth L).eval x = net.eval (appendFourth L x) := by
  unfold ShallowNetwork.eval ShallowNetwork.restrictFourth appendFourth
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  simp only [Fin.sum_univ_succ]
  simp
  have hthree : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hthree]
  ring

def maxThreeSampleLower (sample : Finset (Point 3)) : ℝ :=
  -1 - ∑ x in sample, |Maximum 3 x|

theorem maxThreeSampleLower_lt (sample : Finset (Point 3))
    (x : Point 3) (hx : x ∈ sample) :
    maxThreeSampleLower sample < Maximum 3 x := by
  have hterm : |Maximum 3 x| ≤ ∑ y in sample, |Maximum 3 y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (Maximum 3 y)) hx
  have habs : -|Maximum 3 x| ≤ Maximum 3 x := neg_abs_le_self _
  unfold maxThreeSampleLower
  linarith

theorem Maximum_appendFourth_of_mem (sample : Finset (Point 3))
    (x : Point 3) (hx : x ∈ sample) :
    Maximum 4 (appendFourth (maxThreeSampleLower sample) x) = Maximum 3 x := by
  rw [Maximum_four, Maximum_three]
  change max (max (x 0) (x 1)) (max (x 2) (maxThreeSampleLower sample)) =
    max (max (x 0) (x 1)) (x 2)
  rw [← max_assoc, max_eq_left]
  simpa only [Maximum_three] using (maxThreeSampleLower_lt sample x hx).le

/-- Every finite obstruction to shallow width-`h` fitting of MAX3 gives a
finite obstruction at the same hidden width for MAX4. -/
theorem finiteShallowMaxThree_obstruction_lifts_to_four
    (sample : Finset (Point 3))
    (hobs : ∀ net : ShallowNetwork 3 h,
      ¬ ∀ x ∈ sample, net.eval x = Maximum 3 x) :
    ∃ lifted : Finset (Point 4),
      ∀ net : ShallowNetwork 4 h,
        ¬ ∀ y ∈ lifted, net.eval y = Maximum 4 y := by
  let L := maxThreeSampleLower sample
  let lifted := sample.image (appendFourth L)
  refine ⟨lifted, ?_⟩
  intro net hfit
  apply hobs (net.restrictFourth L)
  intro x hx
  rw [ShallowNetwork.restrictFourth_eval]
  have hmem : appendFourth L x ∈ lifted :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [hfit _ hmem]
  exact Maximum_appendFourth_of_mem sample x hx

#check @ShallowNetwork.restrictFourth_eval
#check @Maximum_appendFourth_of_mem
#check @finiteShallowMaxThree_obstruction_lifts_to_four

#print axioms ShallowNetwork.restrictFourth_eval
#print axioms Maximum_appendFourth_of_mem
#print axioms finiteShallowMaxThree_obstruction_lifts_to_four

end MaxCaterpillar.FiniteSampleFiber
