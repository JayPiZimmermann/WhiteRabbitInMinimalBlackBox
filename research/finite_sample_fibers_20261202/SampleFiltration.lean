import research.finite_sample_fibers_20261202.Core

/-!
# Exact prefix-sample fiber filtration

For a sequence of inputs and indexed labels, this file records the exact
set-theoretic filtration obtained by imposing the first `k` observations.
No rank, smoothness, or dimension claim is made: every statement is an exact
identity or inclusion for the canonical evaluator `Network.eval`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open Set

variable {N h₁ h₂ : ℕ}

/-- The parameter set satisfying observation `i` of an infinite data stream. -/
def SingleObservationSet (sample : ℕ → Point N) (label : ℕ → ℝ) (i : ℕ) :
    Set (Network N h₁ h₂) :=
  {net | net.eval (sample i) = label i}

/-- The exact fiber cut out by the first `k` indexed observations. -/
def PrefixFiber (sample : ℕ → Point N) (label : ℕ → ℝ) (k : ℕ) :
    Set (Network N h₁ h₂) :=
  {net | ∀ i : Fin k, net.eval (sample i.val) = label i.val}

/-- The exact fiber cut out by every observation in the infinite stream. -/
def FullSequenceFiber (sample : ℕ → Point N) (label : ℕ → ℝ) :
    Set (Network N h₁ h₂) :=
  {net | ∀ i, net.eval (sample i) = label i}

/-- The canonical evaluation map on the first `k` observations. -/
noncomputable def prefixEvaluation (sample : ℕ → Point N) (k : ℕ) :
    Network N h₁ h₂ → (Fin k → ℝ) :=
  fun net i ↦ net.eval (sample i.val)

/-- The first `k` indexed labels. -/
def prefixLabel (label : ℕ → ℝ) (k : ℕ) : Fin k → ℝ :=
  fun i ↦ label i.val

@[simp] theorem mem_singleObservationSet (sample : ℕ → Point N)
    (label : ℕ → ℝ) (i : ℕ) (net : Network N h₁ h₂) :
    net ∈ SingleObservationSet sample label i ↔
      net.eval (sample i) = label i := Iff.rfl

@[simp] theorem mem_prefixFiber (sample : ℕ → Point N) (label : ℕ → ℝ)
    (k : ℕ) (net : Network N h₁ h₂) :
    net ∈ PrefixFiber sample label k ↔
      ∀ i : Fin k, net.eval (sample i.val) = label i.val := Iff.rfl

@[simp] theorem mem_fullSequenceFiber (sample : ℕ → Point N)
    (label : ℕ → ℝ) (net : Network N h₁ h₂) :
    net ∈ FullSequenceFiber sample label ↔
      ∀ i, net.eval (sample i) = label i := Iff.rfl

/-- A prefix fiber is the pullback of its label vector under canonical sample
evaluation. -/
theorem prefixFiber_eq_preimage_singleton (sample : ℕ → Point N)
    (label : ℕ → ℝ) (k : ℕ) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label k =
      prefixEvaluation sample k ⁻¹' {prefixLabel label k} := by
  ext net
  change (∀ i : Fin k, net.eval (sample i.val) = label i.val) ↔
    (fun i : Fin k ↦ net.eval (sample i.val)) = (fun i : Fin k ↦ label i.val)
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

/-- With no observations imposed, every parameter belongs to the fiber. -/
@[simp] theorem prefixFiber_zero (sample : ℕ → Point N) (label : ℕ → ℝ) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label 0 = Set.univ := by
  ext net
  simp [PrefixFiber]

/-- Adding observation `k` intersects the old prefix fiber with its single
evaluation constraint. -/
theorem prefixFiber_succ (sample : ℕ → Point N) (label : ℕ → ℝ) (k : ℕ) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label (k + 1) =
      PrefixFiber sample label k ∩ SingleObservationSet sample label k := by
  ext net
  constructor
  · intro h
    exact ⟨(fun i ↦ h i.castSucc), h (Fin.last k)⟩
  · rintro ⟨hprefix, hlast⟩
    exact fun i ↦ Fin.lastCases hlast hprefix i

/-- Longer prefixes can only shrink the exact fiber. -/
theorem prefixFiber_antitone (sample : ℕ → Point N) (label : ℕ → ℝ)
    {k l : ℕ} (hkl : k ≤ l) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label l ⊆
      PrefixFiber sample label k := by
  intro net hnet i
  exact hnet ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩

/-- A new observation leaves the prefix fiber unchanged exactly when it is
already forced throughout the previous fiber. -/
theorem prefixFiber_succ_eq_iff_redundant (sample : ℕ → Point N)
    (label : ℕ → ℝ) (k : ℕ) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label (k + 1) =
        PrefixFiber sample label k ↔
      PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label k ⊆
        SingleObservationSet sample label k := by
  rw [prefixFiber_succ]
  exact inter_eq_left

/-- Repeating an earlier input with the same label adds no constraint. -/
theorem prefixFiber_succ_eq_of_duplicate_consistent
    (sample : ℕ → Point N) (label : ℕ → ℝ) (k : ℕ) (j : Fin k)
    (hsample : sample k = sample j.val) (hlabel : label k = label j.val) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label (k + 1) =
      PrefixFiber sample label k := by
  rw [prefixFiber_succ_eq_iff_redundant]
  intro net hnet
  change net.eval (sample k) = label k
  rw [hsample, hlabel]
  exact hnet j

/-- Repeating an earlier input with a different label makes the enlarged
prefix fiber empty. -/
theorem prefixFiber_succ_eq_empty_of_duplicate_inconsistent
    (sample : ℕ → Point N) (label : ℕ → ℝ) (k : ℕ) (j : Fin k)
    (hsample : sample k = sample j.val) (hlabel : label k ≠ label j.val) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label (k + 1) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro net hnet
  have hold := (prefixFiber_antitone sample label (Nat.le_succ k)) hnet
  have hj : net.eval (sample j.val) = label j.val := hold j
  have hk : net.eval (sample k) = label k := hnet ⟨k, Nat.lt_succ_self k⟩
  apply hlabel
  rw [← hk, hsample]
  exact hj

/-- The first-`k` fiber is the intersection of its `k` singleton observation
fibers. -/
theorem prefixFiber_eq_iInter_singleObservationSet (sample : ℕ → Point N)
    (label : ℕ → ℝ) (k : ℕ) :
    PrefixFiber (h₁ := h₁) (h₂ := h₂) sample label k =
      ⋂ i : Fin k, SingleObservationSet sample label i.val := by
  ext net
  simp [PrefixFiber, SingleObservationSet]

/-- Every natural-numbered observation occurs in some finite prefix. -/
theorem iUnion_finRange_eq_univ :
    (⋃ k : ℕ, {i : ℕ | i < k}) = Set.univ := by
  ext i
  constructor
  · intro _
    trivial
  · intro _
    exact Set.mem_iUnion.mpr ⟨i + 1, Nat.lt_succ_self i⟩

/-- The full indexed fiber is the intersection of all finite prefix fibers. -/
theorem fullSequenceFiber_eq_iInter_prefixFiber (sample : ℕ → Point N)
    (label : ℕ → ℝ) :
    FullSequenceFiber (h₁ := h₁) (h₂ := h₂) sample label =
      ⋂ k : ℕ, PrefixFiber sample label k := by
  ext net
  constructor
  · intro hfull
    exact Set.mem_iInter.mpr fun _ i ↦ hfull i.val
  · intro hpref i
    have hsucc := Set.mem_iInter.mp hpref (i + 1)
    exact hsucc ⟨i, Nat.lt_succ_self i⟩

/-- Equivalently, the full indexed fiber is the intersection of all individual
observation fibers. -/
theorem fullSequenceFiber_eq_iInter_singleObservationSet
    (sample : ℕ → Point N) (label : ℕ → ℝ) :
    FullSequenceFiber (h₁ := h₁) (h₂ := h₂) sample label =
      ⋂ i : ℕ, SingleObservationSet sample label i := by
  ext net
  simp [FullSequenceFiber, SingleObservationSet]

/-- The exact prefix fiber is the zero set of the unnormalized empirical
squared loss on precisely those `k` indexed observations. -/
theorem mem_prefixFiber_iff_empiricalSumSquaredLoss_eq_zero
    (sample : ℕ → Point N) (label : ℕ → ℝ) (k : ℕ)
    (net : Network N h₁ h₂) :
    net ∈ PrefixFiber sample label k ↔
      empiricalSumSquaredLoss (fun i : Fin k ↦ sample i.val)
          (fun i : Fin k ↦ label i.val) net = 0 := by
  rw [empiricalSumSquaredLoss_eq_zero_iff]
  rfl

#check @prefixFiber_eq_preimage_singleton
#check @prefixFiber_zero
#check @prefixFiber_succ
#check @prefixFiber_antitone
#check @prefixFiber_succ_eq_iff_redundant
#check @prefixFiber_succ_eq_of_duplicate_consistent
#check @prefixFiber_succ_eq_empty_of_duplicate_inconsistent
#check @prefixFiber_eq_iInter_singleObservationSet
#check @iUnion_finRange_eq_univ
#check @fullSequenceFiber_eq_iInter_prefixFiber
#check @fullSequenceFiber_eq_iInter_singleObservationSet
#check @mem_prefixFiber_iff_empiricalSumSquaredLoss_eq_zero

#print axioms prefixFiber_eq_preimage_singleton
#print axioms prefixFiber_zero
#print axioms prefixFiber_succ
#print axioms prefixFiber_antitone
#print axioms prefixFiber_succ_eq_iff_redundant
#print axioms prefixFiber_succ_eq_of_duplicate_consistent
#print axioms prefixFiber_succ_eq_empty_of_duplicate_inconsistent
#print axioms prefixFiber_eq_iInter_singleObservationSet
#print axioms iUnion_finRange_eq_univ
#print axioms fullSequenceFiber_eq_iInter_prefixFiber
#print axioms fullSequenceFiber_eq_iInter_singleObservationSet
#print axioms mem_prefixFiber_iff_empiricalSumSquaredLoss_eq_zero

end MaxCaterpillar.FiniteSampleFiber
