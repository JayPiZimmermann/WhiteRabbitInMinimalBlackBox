import research.finite_sample_fibers_20261202.FiniteCompressionClass
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# A finite-compression lower bound for the first hidden layer

For fixed finite widths, there are only finitely many joint activation
patterns.  On each pattern a two-hidden-layer network is affine, and the
gradient of that affine branch belongs to the span of the rows of the first
hidden-layer weight matrix.

We put more than `N` moment-curve points from each strict winner cone of
`max_N` into one finite sample, for every activation pattern.  Any network
fitting this single sample has, in each winner cone, more than `N` points on
one affine branch.  A degree-at-most-`N` polynomial identity then forces that
branch gradient to be the corresponding coordinate vector.  Thus the one
network fitting the whole sample has all `N` coordinate vectors in its first
row span, so its first hidden layer has width at least `N`.

The theorem concerns arbitrary biases in both hidden layers.  It is a
necessary architecture bound for finite compressibility, not an all-input
exactness assumption and not a finite-jet statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Polynomial
open MaxCaterpillar.Frontier

variable {N h₁ h₂ : ℕ}

/-! ## Frozen affine branches and their first-row-span gradients -/

/-- A joint activation pattern at one input. -/
structure InputGatePattern (h₁ h₂ : ℕ) where
  first : Fin h₁ → Bool
  second : Fin h₂ → Bool
deriving DecidableEq, Fintype

private noncomputable def firstRaw (net : Network N h₁ h₂)
    (x : Point N) (j : Fin h₁) : ℝ :=
  (∑ i, net.W₁ j i * x i) + net.b₁ j

private noncomputable def secondRaw (net : Network N h₁ h₂)
    (x : Point N) (k : Fin h₂) : ℝ :=
  (∑ j, net.W₂ k j * relu (firstRaw net x j)) + net.b₂ k

/-- The joint hidden-layer gate pattern of `net` at `x`. -/
noncomputable def inputGatePattern (net : Network N h₁ h₂) (x : Point N) :
    InputGatePattern h₁ h₂ where
  first j := decide (0 ≤ firstRaw net x j)
  second k := decide (0 ≤ secondRaw net x k)

private noncomputable def frozenFirst (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) (x : Point N) (j : Fin h₁) : ℝ :=
  cond (p.first j) (firstRaw net x j) 0

private noncomputable def frozenSecond (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) (x : Point N) (k : Fin h₂) : ℝ :=
  cond (p.second k)
    ((∑ j, net.W₂ k j * frozenFirst net p x j) + net.b₂ k) 0

/-- Evaluation of the affine branch selected by a fixed joint gate pattern. -/
noncomputable def frozenInputEval (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) (x : Point N) : ℝ :=
  (∑ k, net.w₃ k * frozenSecond net p x k) + net.b₃

private lemma relu_eq_cond_decide_nonneg (u : ℝ) :
    relu u = cond (decide (0 ≤ u)) u 0 := by
  by_cases hu : 0 ≤ u
  · simp [relu, hu]
  · have hu' : u ≤ 0 := le_of_not_ge hu
    simp [relu, hu, max_eq_left hu']

/-- Canonical evaluation agrees with the branch selected by its actual joint
gate pattern. -/
theorem network_eval_eq_frozen_input_gate_pattern (net : Network N h₁ h₂)
    (x : Point N) :
    net.eval x = frozenInputEval net (inputGatePattern net x) x := by
  unfold Network.eval frozenInputEval frozenSecond inputGatePattern secondRaw
    frozenFirst firstRaw
  simp_rw [relu_eq_cond_decide_nonneg]

private theorem frozenFirst_affine_in_firstSpan (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) (j : Fin h₁) :
    ∃ c : Point N, ∃ b : ℝ,
      c ∈ Submodule.span ℝ (Set.range net.W₁) ∧
      ∀ x, frozenFirst net p x j = lin c x + b := by
  cases h : p.first j
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    intro x
    simp [frozenFirst, h, lin_zero_left]
  · refine ⟨net.W₁ j, net.b₁ j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    intro x
    simp [frozenFirst, firstRaw, h, lin]

private theorem frozenSecond_affine_in_firstSpan (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) (k : Fin h₂) :
    ∃ c : Point N, ∃ b : ℝ,
      c ∈ Submodule.span ℝ (Set.range net.W₁) ∧
      ∀ x, frozenSecond net p x k = lin c x + b := by
  choose c b hc hab using fun j ↦ frozenFirst_affine_in_firstSpan net p j
  cases h : p.second k
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    intro x
    simp [frozenSecond, h, lin_zero_left]
  · refine ⟨∑ j, net.W₂ k j • c j,
      (∑ j, net.W₂ k j * b j) + net.b₂ k, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hc j)
    · intro x
      simp only [frozenSecond, h, Bool.cond_true]
      simp_rw [hab]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, lin_sum_left]
      simp_rw [lin_smul_left]
      ring

/-- Every fixed joint gate pattern is an affine branch whose gradient lies in
the span of the first-hidden-layer weight rows. -/
theorem frozenInputEval_affine_in_firstSpan (net : Network N h₁ h₂)
    (p : InputGatePattern h₁ h₂) :
    ∃ c : Point N, ∃ b : ℝ,
      c ∈ Submodule.span ℝ (Set.range net.W₁) ∧
      ∀ x, frozenInputEval net p x = lin c x + b := by
  choose c b hc hab using fun k ↦ frozenSecond_affine_in_firstSpan net p k
  refine ⟨∑ k, net.w₃ k • c k,
    (∑ k, net.w₃ k * b k) + net.b₃, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hc k)
  · intro x
    simp only [frozenInputEval]
    simp_rw [hab]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, lin_sum_left]
    simp_rw [lin_smul_left]
    ring

/-! ## Moment-curve points in the strict winner cones -/

/-- The positive-power moment curve. -/
noncomputable def positiveMomentPoint (t : ℝ) : Point N :=
  fun k ↦ t ^ (k.val + 1)

/-- A moment-curve perturbation of the `i`-th coordinate vector. -/
noncomputable def winnerMomentPoint (i : Fin N) (t : ℝ) : Point N :=
  unitVec i + (1 / 2 : ℝ) • positiveMomentPoint t

/-- Uniform grid parameters in `[0,1)`. -/
noncomputable def finiteGridParameter (K : ℕ) (s : Fin K) : ℝ :=
  (s.val : ℝ) / (K : ℝ)

theorem finiteGridParameter_injective {K : ℕ} (hK : 0 < K) :
    Function.Injective (finiteGridParameter K) := by
  intro s t hst
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hvalR : (s.val : ℝ) = (t.val : ℝ) :=
    (div_left_inj' hKR).mp hst
  exact Fin.ext (by exact_mod_cast hvalR)

theorem finiteGridParameter_nonneg {K : ℕ} (hK : 0 < K) (s : Fin K) :
    0 ≤ finiteGridParameter K s := by
  unfold finiteGridParameter
  positivity

theorem finiteGridParameter_le_one {K : ℕ} (hK : 0 < K) (s : Fin K) :
    finiteGridParameter K s ≤ 1 := by
  unfold finiteGridParameter
  apply (div_le_one (by exact_mod_cast hK)).2
  exact_mod_cast (Nat.le_of_lt s.isLt)

/-- On every displayed perturbation, coordinate `i` is a winner. -/
theorem Maximum_winnerMomentPoint [NeZero N] (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Maximum N (winnerMomentPoint i t) = winnerMomentPoint i t i := by
  apply Maximum_eq_of _ _ i rfl
  intro k
  by_cases hki : k = i
  · subst k
    exact le_rfl
  · have hpow0 : 0 ≤ t ^ (k.val + 1) := pow_nonneg ht0 _
    have hpow1 : t ^ (k.val + 1) ≤ 1 := pow_le_one _ ht0 ht1
    have hipow0 : 0 ≤ t ^ (i.val + 1) := pow_nonneg ht0 _
    simp only [winnerMomentPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      positiveMomentPoint, unitVec, if_neg hki, if_pos rfl]
    norm_num
    linarith

/-! ## Polynomial rigidity of one affine winner branch -/

private noncomputable def affineDifferenceCoefficients
    (i : Fin N) (c : Point N) (b : ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases (c i + b - 1)
    (fun k ↦ (1 / 2 : ℝ) * (c k - if k = i then 1 else 0))

private noncomputable def affineDifferencePolynomial
    (i : Fin N) (c : Point N) (b : ℝ) : ℝ[X] :=
  ∑ q : Fin (N + 1), Polynomial.monomial q.val
    (affineDifferenceCoefficients i c b q)

private theorem affineDifferencePolynomial_eval
    (i : Fin N) (c : Point N) (b t : ℝ) :
    (affineDifferencePolynomial i c b).eval t =
      lin c (winnerMomentPoint i t) + b - winnerMomentPoint i t i := by
  classical
  simp only [affineDifferencePolynomial, Polynomial.eval_add,
    Polynomial.eval_finset_sum, Polynomial.eval_monomial, Fin.sum_univ_succ,
    affineDifferenceCoefficients, Fin.cases_zero, Fin.cases_succ,
    Nat.cast_zero, pow_zero, mul_one, winnerMomentPoint, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, positiveMomentPoint, unitVec, if_pos,
    lin, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_sub, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero,
    Fin.val_succ, pow_zero]
  ring_nf
  have hsum :
      (∑ x : Fin N, (1 / 2 : ℝ) * c x * t ^ (x.val + 1)) =
        ∑ x : Fin N, c x * ((1 / 2 : ℝ) * t ^ (x.val + 1)) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum]
  ring

private theorem affineDifferencePolynomial_natDegree_le
    (i : Fin N) (c : Point N) (b : ℝ) :
    (affineDifferencePolynomial i c b).natDegree ≤ N := by
  unfold affineDifferencePolynomial
  have hbound : ∀ s : Finset (Fin (N + 1)),
      (∑ q in s, Polynomial.monomial q.val
        (affineDifferenceCoefficients i c b q)).natDegree ≤ N := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hqs ih =>
        rw [Finset.sum_insert hqs]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le
            ((Polynomial.natDegree_monomial_le _).trans
              (Nat.le_of_lt_succ q.isLt))
            ih)
  simpa using hbound Finset.univ

private theorem affineDifferencePolynomial_coeff_succ
    (i k : Fin N) (c : Point N) (b : ℝ) :
    (affineDifferencePolynomial i c b).coeff (k.val + 1) =
      (1 / 2 : ℝ) * (c k - if k = i then 1 else 0) := by
  rw [affineDifferencePolynomial, Polynomial.finset_sum_coeff]
  refine (Finset.sum_eq_single (Fin.succ k) (fun q _ hq ↦ ?_)
    (fun hq ↦ (hq (Finset.mem_univ _)).elim)).trans ?_
  · rw [Polynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    apply hq
    apply Fin.ext
    simpa only [Fin.val_succ] using heq
  · rw [Polynomial.coeff_monomial, if_pos]
    rfl
    simp only [Fin.val_succ]

private theorem affine_gradient_eq_unitVec_of_many_winner_points
    (i : Fin N) (c : Point N) (b : ℝ) {I : Type*} [Fintype I]
    (t : I → ℝ) (ht : Function.Injective t)
    (hcard : N < Fintype.card I)
    (hzero : ∀ q, lin c (winnerMomentPoint i (t q)) + b =
      winnerMomentPoint i (t q) i) :
    c = unitVec i := by
  let p := affineDifferencePolynomial i c b
  have hpdeg : p.natDegree < Fintype.card I :=
    (affineDifferencePolynomial_natDegree_le i c b).trans_lt hcard
  have hpeval : ∀ q, p.eval (t q) = 0 := by
    intro q
    rw [affineDifferencePolynomial_eval]
    linarith [hzero q]
  have hpzero : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p ht hpeval hpdeg
  funext k
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (k.val + 1)) hpzero
  dsimp only [p] at hcoeff
  rw [affineDifferencePolynomial_coeff_succ, Polynomial.coeff_zero] at hcoeff
  simp only [unitVec]
  linarith

/-! ## One finite MAX sample forces full first-row rank -/

/-- For every positive arity and fixed widths, one finite sample of `max_N`
already forces every fitting network to have first hidden-layer width at least
`N`.  The sample depends only on `N` and the two widths. -/
theorem exists_finiteSample_forces_first_width_ge [NeZero N] (h₁ h₂ : ℕ) :
    ∃ sample : Finset (Point N),
      ∀ net : Network N h₁ h₂,
        net ∈ FiniteSampleSet sample (Maximum N) → N ≤ h₁ := by
  classical
  let P := InputGatePattern h₁ h₂
  let K := Fintype.card P * N + 1
  have hK : 0 < K := by simp [K]
  let point : Fin N × Fin K → Point N := fun z ↦
    winnerMomentPoint z.1 (finiteGridParameter K z.2)
  let sample : Finset (Point N) := Finset.univ.image point
  refine ⟨sample, ?_⟩
  intro net hfit
  let S : Submodule ℝ (Point N) := Submodule.span ℝ (Set.range net.W₁)
  have hunit : ∀ i : Fin N, unitVec i ∈ S := by
    intro i
    let pat : Fin K → P := fun s ↦
      inputGatePattern net (winnerMomentPoint i (finiteGridParameter K s))
    have hcard : Fintype.card P * N < Fintype.card (Fin K) := by
      simp only [Fintype.card_fin, K]
      omega
    obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := pat) hcard
    let fiber : Finset (Fin K) := Finset.univ.filter fun s ↦ pat s = p
    have hp' : N < fiber.card := hp
    obtain ⟨c, b, hcS, hab⟩ := frozenInputEval_affine_in_firstSpan net p
    have hgradient : c = unitVec i := by
      apply affine_gradient_eq_unitVec_of_many_winner_points i c b
        (fun s : ↑fiber ↦ finiteGridParameter K s.1)
      · exact (finiteGridParameter_injective hK).comp Subtype.val_injective
      · simpa only [Fintype.card_coe] using hp'
      · intro s
        have hpattern : pat s.1 = p := (Finset.mem_filter.mp s.2).2
        change inputGatePattern net
          (winnerMomentPoint i (finiteGridParameter K s.1)) = p at hpattern
        have hmem : point (i, s.1) ∈ sample := by
          exact Finset.mem_image.mpr ⟨(i, s.1), Finset.mem_univ _, rfl⟩
        have heval := hfit _ hmem
        change net.eval (winnerMomentPoint i (finiteGridParameter K s.1)) =
          Maximum N (winnerMomentPoint i (finiteGridParameter K s.1)) at heval
        rw [network_eval_eq_frozen_input_gate_pattern, hpattern, hab] at heval
        rw [Maximum_winnerMomentPoint i
          (finiteGridParameter_nonneg hK s.1)
          (finiteGridParameter_le_one hK s.1)] at heval
        exact heval
    rwa [← hgradient]
  have hStop : S = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = ∑ i, x i • unitVec i := by
      funext k
      simp [unitVec]
    rw [hx]
    exact Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S _ (hunit i)
  calc
    N = FiniteDimensional.finrank ℝ (Point N) := by simp
    _ = FiniteDimensional.finrank ℝ S := by rw [hStop]; simp
    _ ≤ h₁ := by
      simpa only [S, Fintype.card_fin] using
        (finrank_range_le_card (K := ℝ) (b := net.W₁))

/-- Finite compressibility of `max_N` by a fixed biased two-hidden-layer
architecture requires first hidden-layer width at least `N`. -/
theorem FinitelyCompressibleAt.maximum_first_width_ge [NeZero N]
    (hcompress : FinitelyCompressibleAt (Maximum N) h₁ h₂) :
    N ≤ h₁ := by
  obtain ⟨sample, hsample⟩ := exists_finiteSample_forces_first_width_ge (N := N) h₁ h₂
  obtain ⟨net, hnet⟩ := hcompress sample
  exact hsample net hnet

/-- In particular, no architecture with first hidden-layer width below `N`
can fit every finite restriction of `max_N`, regardless of its second hidden
width or any biases. -/
theorem not_finitelyCompressibleAt_maximum_of_first_width_lt [NeZero N]
    (hfirst : h₁ < N) :
    ¬ FinitelyCompressibleAt (Maximum N) h₁ h₂ := by
  intro hcompress
  exact (Nat.not_le_of_lt hfirst) hcompress.maximum_first_width_ge

#check @network_eval_eq_frozen_input_gate_pattern
#check @frozenInputEval_affine_in_firstSpan
#check @Maximum_winnerMomentPoint
#check @exists_finiteSample_forces_first_width_ge
#check @FinitelyCompressibleAt.maximum_first_width_ge
#check @not_finitelyCompressibleAt_maximum_of_first_width_lt

#print axioms network_eval_eq_frozen_input_gate_pattern
#print axioms frozenInputEval_affine_in_firstSpan
#print axioms Maximum_winnerMomentPoint
#print axioms exists_finiteSample_forces_first_width_ge
#print axioms FinitelyCompressibleAt.maximum_first_width_ge
#print axioms not_finitelyCompressibleAt_maximum_of_first_width_lt

end MaxCaterpillar.FiniteSampleFiber
