import MaxCaterpillar.Fiber.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# Finite-sample, population, and all-input fibers

This file compares three exact-fit notions for the canonical two-hidden-layer
network evaluator `Network.eval`:

* equality on a finite set of inputs;
* zero population squared loss, with integrability included in the definition;
* equality on every input.

The integrability clause in `PopulationZeroSet` is essential: Mathlib's
Bochner integral is zero for a nonintegrable function, so the bare equation
`∫ x, r x ^ 2 ∂μ = 0` does not by itself express zero population loss.
-/

set_option autoImplicit false

namespace MaxCaterpillar
namespace FiniteSampleFiber

open BigOperators MeasureTheory Set

variable {N h₁ h₂ : ℕ}

/-- Networks agreeing with `target` on the finite input set `sample`. -/
def FiniteSampleSet (sample : Finset (Point N)) (target : Point N → ℝ) :
    Set (Network N h₁ h₂) :=
  {net | ∀ x ∈ sample, net.eval x = target x}

/-- Networks agreeing with `target` on every input. -/
def AllInputSet (target : Point N → ℝ) : Set (Network N h₁ h₂) :=
  {net | ∀ x, net.eval x = target x}

@[simp] theorem mem_finiteSampleSet (sample : Finset (Point N))
    (target : Point N → ℝ) (net : Network N h₁ h₂) :
    net ∈ FiniteSampleSet sample target ↔
      ∀ x ∈ sample, net.eval x = target x := Iff.rfl

@[simp] theorem mem_allInputSet (target : Point N → ℝ) (net : Network N h₁ h₂) :
    net ∈ AllInputSet target ↔ ∀ x, net.eval x = target x := Iff.rfl

/-- Adding observations can only shrink the exact finite-sample fiber. -/
theorem finiteSampleSet_antitone {smaller larger : Finset (Point N)}
    (hsub : smaller ⊆ larger) (target : Point N → ℝ) :
    FiniteSampleSet (h₁ := h₁) (h₂ := h₂) larger target ⊆
      FiniteSampleSet smaller target := by
  intro net hnet x hx
  exact hnet x (hsub hx)

/-- All-input equality implies equality on every finite sample. -/
theorem allInputSet_subset_finiteSampleSet (sample : Finset (Point N))
    (target : Point N → ℝ) :
    AllInputSet (h₁ := h₁) (h₂ := h₂) target ⊆ FiniteSampleSet sample target := by
  intro net hnet x _
  exact hnet x

/-- A witnessed off-sample discrepancy makes the finite-sample inclusion strict. -/
theorem allInputSet_ssubset_finiteSampleSet_of_witness
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : Network N h₁ h₂)
    (hfit : ∀ x ∈ sample, net.eval x = target x)
    (x₀ : Point N) (hoff : net.eval x₀ ≠ target x₀) :
    AllInputSet (h₁ := h₁) (h₂ := h₂) target ⊂ FiniteSampleSet sample target := by
  refine ssubset_iff_subset_ne.mpr
    ⟨allInputSet_subset_finiteSampleSet sample target, ?_⟩
  intro heq
  have hall : net ∈ AllInputSet target := by
    rw [heq]
    exact hfit
  exact hoff (hall x₀)

/-- The unnormalized empirical squared loss of a finite indexed dataset. -/
noncomputable def empiricalSumSquaredLoss {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ) (net : Network N h₁ h₂) : ℝ :=
  ∑ i, (net.eval (sample i) - label i) ^ 2

/-- A finite sum of squared residuals vanishes exactly when every datum is fit. -/
theorem empiricalSumSquaredLoss_eq_zero_iff {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ) (net : Network N h₁ h₂) :
    empiricalSumSquaredLoss sample label net = 0 ↔
      ∀ i, net.eval (sample i) = label i := by
  unfold empiricalSumSquaredLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg (net.eval (sample i) - label i))]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]

/-- The empirical mean squared loss for a nonempty finite indexed dataset. -/
noncomputable def empiricalMeanSquaredLoss {ι : Type*} [Fintype ι] [Nonempty ι]
    (sample : ι → Point N) (label : ι → ℝ) (net : Network N h₁ h₂) : ℝ :=
  empiricalSumSquaredLoss sample label net / Fintype.card ι

/-- For a nonempty dataset, averaging does not change the zero fiber. -/
theorem empiricalMeanSquaredLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (sample : ι → Point N) (label : ι → ℝ) (net : Network N h₁ h₂) :
    empiricalMeanSquaredLoss sample label net = 0 ↔
      ∀ i, net.eval (sample i) = label i := by
  rw [empiricalMeanSquaredLoss, div_eq_zero_iff]
  simp only [Nat.cast_eq_zero, Fintype.card_ne_zero, or_false,
    empiricalSumSquaredLoss_eq_zero_iff]

/-- Population squared loss with respect to the input measure `μ`. -/
noncomputable def populationSquaredLoss (μ : Measure (Point N))
    (target : Point N → ℝ) (net : Network N h₁ h₂) : ℝ :=
  ∫ x, (net.eval x - target x) ^ 2 ∂μ

/-- The population zero fiber, explicitly restricted to integrable squared residuals. -/
def PopulationZeroSet (μ : Measure (Point N)) (target : Point N → ℝ) :
    Set (Network N h₁ h₂) :=
  {net | Integrable (fun x ↦ (net.eval x - target x) ^ 2) μ ∧
    populationSquaredLoss μ target net = 0}

/-- On its integrability domain, population squared loss is zero exactly when
the network and target agree almost everywhere. -/
theorem populationSquaredLoss_eq_zero_iff_ae (μ : Measure (Point N))
    (target : Point N → ℝ) (net : Network N h₁ h₂)
    (hint : Integrable (fun x ↦ (net.eval x - target x) ^ 2) μ) :
    populationSquaredLoss μ target net = 0 ↔ net.eval =ᵐ[μ] target := by
  unfold populationSquaredLoss
  rw [integral_eq_zero_iff_of_nonneg
    (fun x ↦ sq_nonneg (net.eval x - target x)) hint]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]

/-- Membership in the population zero fiber is integrability together with
almost-everywhere agreement. -/
theorem mem_populationZeroSet_iff (μ : Measure (Point N))
    (target : Point N → ℝ) (net : Network N h₁ h₂) :
    net ∈ PopulationZeroSet μ target ↔
      Integrable (fun x ↦ (net.eval x - target x) ^ 2) μ ∧
        net.eval =ᵐ[μ] target := by
  constructor
  · rintro ⟨hint, hzero⟩
    exact ⟨hint, (populationSquaredLoss_eq_zero_iff_ae μ target net hint).mp hzero⟩
  · rintro ⟨hint, hae⟩
    exact ⟨hint, (populationSquaredLoss_eq_zero_iff_ae μ target net hint).mpr hae⟩

/-- Every all-input exact network belongs to the population zero fiber for
every measure; its residual is identically zero and hence integrable. -/
theorem allInputSet_subset_populationZeroSet (μ : Measure (Point N))
    (target : Point N → ℝ) :
    AllInputSet (h₁ := h₁) (h₂ := h₂) target ⊆ PopulationZeroSet μ target := by
  intro net hnet
  rw [mem_populationZeroSet_iff]
  refine ⟨?_, ae_of_all μ hnet⟩
  convert integrable_zero (Point N) ℝ μ using 1
  funext x
  simp [hnet x]

/-- A fixed network's realization is continuous in the input. -/
theorem continuous_network_realization (net : Network N h₁ h₂) :
    Continuous net.eval := by
  exact Fiber.continuous_network_eval continuous_const continuous_id

/-- The coordinatewise maximum is continuous. -/
theorem continuous_maximum [NeZero N] : Continuous (Maximum N) := by
  unfold Maximum
  exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i

/-- Under a measure positive on every nonempty open set, population zero loss
and all-input equality define the same fiber for a continuous target. -/
theorem populationZeroSet_eq_allInputSet (μ : Measure (Point N))
    [μ.IsOpenPosMeasure] (target : Point N → ℝ) (htarget : Continuous target) :
    PopulationZeroSet (N := N) (h₁ := h₁) (h₂ := h₂) μ target =
      AllInputSet (h₁ := h₁) (h₂ := h₂) target := by
  ext net
  rw [mem_populationZeroSet_iff, mem_allInputSet]
  constructor
  · rintro ⟨_, hae⟩
    have heq : net.eval = target :=
      ((continuous_network_realization net).ae_eq_iff_eq μ htarget).mp hae
    exact Function.funext_iff.mp heq
  · intro hall
    refine ⟨?_, ae_of_all μ hall⟩
    convert integrable_zero (Point N) ℝ μ using 1
    funext x
    simp [hall x]

/-- For the MAX target, full-support population zero loss gives exactly the
repository's canonical all-input exact fiber. -/
theorem populationMaxZeroSet_eq_exactSet [NeZero N]
    (μ : Measure (Point N)) [μ.IsOpenPosMeasure] :
    PopulationZeroSet (N := N) (h₁ := h₁) (h₂ := h₂) μ (Maximum N) =
      Fiber.ExactSet N h₁ h₂ := by
  rw [populationZeroSet_eq_allInputSet μ (Maximum N) continuous_maximum]
  rfl

/-- The canonical all-input MAX fiber is contained in every finite-sample MAX fiber. -/
theorem exactSet_subset_finiteSampleMaxSet [NeZero N]
    (sample : Finset (Point N)) :
    Fiber.ExactSet N h₁ h₂ ⊆ FiniteSampleSet sample (Maximum N) := by
  exact allInputSet_subset_finiteSampleSet sample (Maximum N)

#check @finiteSampleSet_antitone
#check @allInputSet_subset_finiteSampleSet
#check @allInputSet_ssubset_finiteSampleSet_of_witness
#check @empiricalSumSquaredLoss_eq_zero_iff
#check @empiricalMeanSquaredLoss_eq_zero_iff
#check @populationSquaredLoss_eq_zero_iff_ae
#check @mem_populationZeroSet_iff
#check @populationZeroSet_eq_allInputSet
#check @populationMaxZeroSet_eq_exactSet

#print axioms finiteSampleSet_antitone
#print axioms allInputSet_subset_finiteSampleSet
#print axioms allInputSet_ssubset_finiteSampleSet_of_witness
#print axioms empiricalSumSquaredLoss_eq_zero_iff
#print axioms empiricalMeanSquaredLoss_eq_zero_iff
#print axioms populationSquaredLoss_eq_zero_iff_ae
#print axioms mem_populationZeroSet_iff
#print axioms populationZeroSet_eq_allInputSet
#print axioms populationMaxZeroSet_eq_exactSet

end FiniteSampleFiber
end MaxCaterpillar
