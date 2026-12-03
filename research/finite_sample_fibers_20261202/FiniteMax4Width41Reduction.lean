import research.finite_sample_fibers_20261202.FiniteCompressionClass
import research.finite_sample_fibers_20261202.ShallowNetwork
import Mathlib.Tactic

/-!
# Reducing finite `(h,1)` compression to shallow finite compression

The single neuron in the second hidden layer can only output its bias at an
inactive sample.  At every sample whose target differs from that bias, it is
active and the two-hidden network is exactly a shallow width-`h` network.

Two diagonal translates of a finite MAX sample can be chosen with disjoint
sets of labels.  The output bias can coincide with labels in at most one
copy, so the other complete copy is fitted by a shallow width-`h` network.
Thus finite compression of `MAX_N` at `(h,1)` would imply finite compression
by a one-hidden-layer width-`h` network.  This isolates the exact remaining
obstruction needed to rule out `(4,1)` for finite MAX4 data.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

variable {N h : ℕ} [NeZero N]

/-- The shallow network obtained by opening the unique second-hidden ReLU. -/
noncomputable def openedUniqueSecond (net : Network N h 1) :
    ShallowNetwork N h where
  W := net.W₁
  b := net.b₁
  w := fun j => net.w₃ 0 * net.W₂ 0 j
  c := net.w₃ 0 * net.b₂ 0 + net.b₃

/-- Away from the output bias, a width-one second hidden layer must be active,
so evaluation equals that of the opened shallow network. -/
theorem Network.openUniqueSecond_eval_of_ne_outputBias
    (net : Network N h 1) (x : Point N)
    (hne : net.eval x ≠ net.b₃) :
    (openedUniqueSecond net).eval x = net.eval x := by
  let r : ℝ := (∑ j, net.W₂ 0 j *
    relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ 0
  have heval : net.eval x = net.w₃ 0 * relu r + net.b₃ := by
    simp only [Network.eval, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      r]
  have hrrelu : relu r ≠ 0 := by
    intro hr
    apply hne
    rw [heval, hr, mul_zero, zero_add]
  have hr : 0 < r := by
    by_contra h
    have hr0 : r ≤ 0 := le_of_not_gt h
    exact hrrelu (relu_of_nonpos hr0)
  rw [heval]
  simp only [ShallowNetwork.eval, openedUniqueSecond]
  rw [relu_of_nonneg hr.le]
  dsimp only [r]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Pull a shallow network back by the diagonal translation `x ↦ x+diag t`
and subtract `t` from its output. -/
noncomputable def ShallowNetwork.pullbackDiag (net : ShallowNetwork N h)
    (t : ℝ) : ShallowNetwork N h where
  W := net.W
  b := fun j => net.b j + t * ∑ i, net.W j i
  w := net.w
  c := net.c - t

theorem ShallowNetwork.pullbackDiag_eval (net : ShallowNetwork N h)
    (t : ℝ) (x : Point N) :
    (net.pullbackDiag t).eval x = net.eval (x + diag t) - t := by
  simp only [ShallowNetwork.eval, ShallowNetwork.pullbackDiag,
    Pi.add_apply, diag]
  have hraw (j : Fin h) :
      (∑ i, net.W j i * x i) + (net.b j + t * ∑ i, net.W j i) =
        (∑ i, net.W j i * (x i + t)) + net.b j := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    rw [← Finset.sum_mul]
    ring
  simp_rw [hraw]
  ring

/-- Finite compressibility in the ordinary one-hidden-layer, no-skip model. -/
def ShallowFinitelyCompressibleAt (target : Point N → ℝ) (h : ℕ) : Prop :=
  ∀ sample : Finset (Point N),
    ∃ net : ShallowNetwork N h,
      ∀ x ∈ sample, net.eval x = target x

/-- A sample-dependent lower bound, chosen without a nonempty-sample case. -/
private noncomputable def sampleTargetLower
    (sample : Finset (Point N)) (target : Point N → ℝ) : ℝ :=
  -1 - ∑ x in sample, |target x|

private theorem sampleTargetLower_lt
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (x : Point N) (hx : x ∈ sample) :
    sampleTargetLower sample target < target x := by
  have hterm : |target x| ≤ ∑ y in sample, |target y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (target y)) hx
  have habs : -|target x| ≤ target x := neg_abs_le_self (target x)
  unfold sampleTargetLower
  linarith

/-- Lift a shallow network through one additional ReLU, using a lower output
threshold which is inactive on the requested finite target values. -/
private noncomputable def liftShallowOnSample
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : ShallowNetwork N h) : Network N h 1 where
  W₁ := net.W
  b₁ := net.b
  W₂ := fun _ j => net.w j
  b₂ := fun _ => net.c - sampleTargetLower sample target
  w₃ := fun _ => 1
  b₃ := sampleTargetLower sample target

private theorem liftShallowOnSample_eval
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : ShallowNetwork N h) (x : Point N) :
    (liftShallowOnSample sample target net).eval x =
      relu (net.eval x - sampleTargetLower sample target) +
        sampleTargetLower sample target := by
  simp only [Network.eval, liftShallowOnSample, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, one_mul, ShallowNetwork.eval]
  congr 2
  ring

/-- Conversely, shallow finite compression always lifts to widths `(h,1)`.
Thus the reduction below is an equivalence, not merely a necessary test. -/
theorem twoHidden_secondWidth_one_finitelyCompressibleAt_of_shallow
    {target : Point N → ℝ}
    (hcompress : ShallowFinitelyCompressibleAt target h) :
    FinitelyCompressibleAt target h 1 := by
  intro sample
  obtain ⟨shallow, hshallow⟩ := hcompress sample
  refine ⟨liftShallowOnSample sample target shallow, ?_⟩
  intro x hx
  have hnonneg : 0 ≤ target x - sampleTargetLower sample target :=
    sub_nonneg.mpr (le_of_lt (sampleTargetLower_lt sample target x hx))
  rw [liftShallowOnSample_eval, hshallow x hx, relu_of_nonneg hnonneg]
  ring

private noncomputable def labelDifferenceSet (sample : Finset (Point N)) :
    Finset ℝ :=
  (sample.product sample).image fun p => Maximum N p.1 - Maximum N p.2

/-- If two diagonal copies use a shift outside the finite difference set,
their MAX label sets are disjoint. -/
private theorem max_labels_disjoint_of_shift_not_mem
    (sample : Finset (Point N)) (t : ℝ)
    (ht : t ∉ labelDifferenceSet sample)
    {x y : Point N} (hx : x ∈ sample) (hy : y ∈ sample) :
    Maximum N x ≠ Maximum N (y + diag t) := by
  rw [Maximum_add_diag]
  intro heq
  apply ht
  unfold labelDifferenceSet
  apply Finset.mem_image.mpr
  refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
  linarith

/-- Main reduction: if every finite MAX sample is realizable at two-hidden
widths `(h,1)`, then every finite MAX sample is already realizable by an
ordinary shallow width-`h` network. -/
theorem shallowFinitelyCompressibleAt_maximum_of_twoHidden_secondWidth_one
    (hcompress : FinitelyCompressibleAt (Maximum N) h 1) :
    ShallowFinitelyCompressibleAt (Maximum N) h := by
  classical
  intro sample
  obtain ⟨t, ht⟩ := (labelDifferenceSet sample).exists_not_mem
  let shift : Point N → Point N := fun x => x + diag t
  let shifted : Finset (Point N) := sample.image shift
  let augmented : Finset (Point N) := sample ∪ shifted
  obtain ⟨net, hnet⟩ := hcompress augmented
  let opened : ShallowNetwork N h := openedUniqueSecond net
  by_cases hb : ∃ x ∈ sample, Maximum N x = net.b₃
  · obtain ⟨x₀, hx₀, hlabel₀⟩ := hb
    refine ⟨opened.pullbackDiag t, ?_⟩
    intro y hy
    rw [ShallowNetwork.pullbackDiag_eval]
    have hshiftmem : shift y ∈ augmented := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hfit : net.eval (shift y) = Maximum N (shift y) :=
      hnet (shift y) hshiftmem
    have hne : net.eval (shift y) ≠ net.b₃ := by
      rw [hfit]
      intro heq
      exact max_labels_disjoint_of_shift_not_mem sample t ht hx₀ hy
        (hlabel₀.trans heq.symm)
    rw [Network.openUniqueSecond_eval_of_ne_outputBias net (shift y) hne,
      hfit, Maximum_add_diag]
    ring
  · refine ⟨opened, ?_⟩
    intro x hx
    have hxaug : x ∈ augmented := Finset.mem_union_left shifted hx
    have hfit : net.eval x = Maximum N x := hnet x hxaug
    have hne : net.eval x ≠ net.b₃ := by
      rw [hfit]
      intro heq
      exact hb ⟨x, hx, heq⟩
    rw [Network.openUniqueSecond_eval_of_ne_outputBias net x hne, hfit]

/-- In particular, proving that shallow width four cannot fit every finite
MAX4 restriction is sufficient to prove that `(4,2)` is componentwise
minimal among finite MAX4 compressors. -/
theorem not_finitelyCompressibleAt_max4_4_1_of_not_shallow
    (hshallow : ¬ ShallowFinitelyCompressibleAt (Maximum 4) 4) :
    ¬ FinitelyCompressibleAt (Maximum 4) 4 1 := by
  intro hcompress
  exact hshallow
    (shallowFinitelyCompressibleAt_maximum_of_twoHidden_secondWidth_one hcompress)

/-- Exact characterization of width-one second-hidden finite compression for
coordinatewise maximum. -/
theorem twoHidden_secondWidth_one_finitelyCompressibleAt_maximum_iff :
    FinitelyCompressibleAt (Maximum N) h 1 ↔
      ShallowFinitelyCompressibleAt (Maximum N) h := by
  exact ⟨shallowFinitelyCompressibleAt_maximum_of_twoHidden_secondWidth_one,
    twoHidden_secondWidth_one_finitelyCompressibleAt_of_shallow⟩

#check @Network.openUniqueSecond_eval_of_ne_outputBias
#check @ShallowNetwork.pullbackDiag_eval
#check @twoHidden_secondWidth_one_finitelyCompressibleAt_of_shallow
#check @shallowFinitelyCompressibleAt_maximum_of_twoHidden_secondWidth_one
#check @twoHidden_secondWidth_one_finitelyCompressibleAt_maximum_iff
#check @not_finitelyCompressibleAt_max4_4_1_of_not_shallow

#print axioms Network.openUniqueSecond_eval_of_ne_outputBias
#print axioms ShallowNetwork.pullbackDiag_eval
#print axioms twoHidden_secondWidth_one_finitelyCompressibleAt_of_shallow
#print axioms shallowFinitelyCompressibleAt_maximum_of_twoHidden_secondWidth_one
#print axioms twoHidden_secondWidth_one_finitelyCompressibleAt_maximum_iff
#print axioms not_finitelyCompressibleAt_max4_4_1_of_not_shallow

end MaxCaterpillar.FiniteSampleFiber
