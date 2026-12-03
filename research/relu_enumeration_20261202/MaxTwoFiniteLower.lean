import research.finite_sample_fibers_20261202.ShallowNetwork

/-!
# Two hidden neurons are necessary for universal finite MAX2 interpolation

The three collinear inputs `(-1,1)`, `(0,0)`, and `(1,-1)` have MAX2 labels
`1,0,1`.  Along this line, a scalar affine readout of one ReLU is monotone, so
one hidden neuron cannot interpolate these three values.  Padding also rules
out width zero.  This is a finite-sample obstruction in the ordinary biased
scalar one-hidden-layer architecture, with no affine input-to-output skip.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

private lemma maximum_two_local (x : Point 2) :
    Maximum 2 x = max (x 0) (x 1) := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun i => ?_)
    (max_le (le_Maximum x 0) (le_Maximum x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A scalar affine readout of one ReLU cannot have equal endpoint values one
and a strictly smaller midpoint value zero at three equally spaced inputs. -/
private theorem single_relu_no_three_point_valley (a b s c : ℝ) :
    ¬ (a * relu (b - s) + c = 1 ∧
       a * relu b + c = 0 ∧
       a * relu (b + s) + c = 1) := by
  rintro ⟨hleft, hmid, hright⟩
  by_cases hs : 0 ≤ s
  · have hbm : b - s ≤ b := by linarith
    have hmp : b ≤ b + s := by linarith
    have hrleft : relu (b - s) ≤ relu b := max_le_max_left 0 hbm
    have hrright : relu b ≤ relu (b + s) := max_le_max_left 0 hmp
    by_cases ha : 0 ≤ a
    · have := mul_le_mul_of_nonneg_left hrleft ha
      linarith
    · have ha' : a ≤ 0 := le_of_not_ge ha
      have := mul_le_mul_of_nonpos_left hrright ha'
      linarith
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have hmb : b ≤ b - s := by linarith only [hs']
    have hpm : b + s ≤ b := by linarith only [hs']
    have hrleft : relu b ≤ relu (b - s) := max_le_max_left 0 hmb
    have hrright : relu (b + s) ≤ relu b := max_le_max_left 0 hpm
    by_cases ha : 0 ≤ a
    · have := mul_le_mul_of_nonneg_left hrright ha
      linarith
    · have ha' : a ≤ 0 := le_of_not_ge ha
      have := mul_le_mul_of_nonpos_left hrleft ha'
      linarith

def maxTwoLeftPoint : Point 2 := ![-1, 1]

def maxTwoMiddlePoint : Point 2 := ![0, 0]

def maxTwoRightPoint : Point 2 := ![1, -1]

def maxTwoThreePointSample : Finset (Point 2) :=
  {maxTwoLeftPoint, maxTwoMiddlePoint, maxTwoRightPoint}

@[simp] theorem maximum_maxTwoLeftPoint : Maximum 2 maxTwoLeftPoint = 1 := by
  rw [maximum_two_local]
  norm_num [maxTwoLeftPoint]

@[simp] theorem maximum_maxTwoMiddlePoint : Maximum 2 maxTwoMiddlePoint = 0 := by
  rw [maximum_two_local]
  norm_num [maxTwoMiddlePoint]

@[simp] theorem maximum_maxTwoRightPoint : Maximum 2 maxTwoRightPoint = 1 := by
  rw [maximum_two_local]
  norm_num [maxTwoRightPoint]

/-- No ordinary width-one shallow ReLU network interpolates MAX2 on the three
explicit collinear sample points. -/
theorem no_width_one_fits_maxTwo_three_points (net : ShallowNetwork 2 1) :
    ¬ (net.eval maxTwoLeftPoint = Maximum 2 maxTwoLeftPoint ∧
       net.eval maxTwoMiddlePoint = Maximum 2 maxTwoMiddlePoint ∧
       net.eval maxTwoRightPoint = Maximum 2 maxTwoRightPoint) := by
  intro hfit
  have hleft := hfit.1
  have hmid := hfit.2.1
  have hright := hfit.2.2
  rw [maximum_maxTwoLeftPoint] at hleft
  rw [maximum_maxTwoMiddlePoint] at hmid
  rw [maximum_maxTwoRightPoint] at hright
  simp only [ShallowNetwork.eval, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, maxTwoLeftPoint, maxTwoMiddlePoint, maxTwoRightPoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Fin.succ_zero_eq_one] at hleft hmid hright
  let a := net.w 0
  let b := net.b 0
  let s := net.W 0 0 - net.W 0 1
  let c := net.c
  apply single_relu_no_three_point_valley a b s c
  dsimp only [a, b, s, c]
  refine ⟨?_, ?_, ?_⟩
  · convert hleft using 1 <;> ring_nf
  · convert hmid using 1 <;> ring_nf
  · convert hright using 1 <;> ring_nf

/-- The same obstruction stated as failure to fit the named finite sample. -/
theorem no_width_one_fits_maxTwo_sample (net : ShallowNetwork 2 1) :
    ¬ ∀ x ∈ maxTwoThreePointSample, net.eval x = Maximum 2 x := by
  intro hfit
  apply no_width_one_fits_maxTwo_three_points net
  refine ⟨hfit maxTwoLeftPoint ?_, hfit maxTwoMiddlePoint ?_,
    hfit maxTwoRightPoint ?_⟩ <;>
    simp [maxTwoThreePointSample]

/-- Any fixed shallow width which interpolates MAX2 on every finite sample is
at least two.  The width is fixed before the sample is chosen. -/
theorem maxTwo_universal_finite_interpolation_width_lower_bound {h : ℕ}
    (huniv : ∀ sample : Finset (Point 2),
      ∃ net : ShallowNetwork 2 h,
        ∀ x ∈ sample, net.eval x = Maximum 2 x) :
    2 ≤ h := by
  cases h with
  | zero =>
      obtain ⟨net, hfit⟩ := huniv maxTwoThreePointSample
      let padded : ShallowNetwork 2 1 := net.pad 1
      exfalso
      apply no_width_one_fits_maxTwo_sample padded
      intro x hx
      rw [show padded.eval x = net.eval x from ShallowNetwork.pad_eval net 1 x]
      exact hfit x hx
  | succ h =>
      cases h with
      | zero =>
          obtain ⟨net, hfit⟩ := huniv maxTwoThreePointSample
          exact (no_width_one_fits_maxTwo_sample net hfit).elim
      | succ k =>
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))

#check @no_width_one_fits_maxTwo_three_points
#check @no_width_one_fits_maxTwo_sample
#check @maxTwo_universal_finite_interpolation_width_lower_bound
#print axioms no_width_one_fits_maxTwo_three_points
#print axioms no_width_one_fits_maxTwo_sample
#print axioms maxTwo_universal_finite_interpolation_width_lower_bound

end MaxCaterpillar.FiniteSampleFiber
