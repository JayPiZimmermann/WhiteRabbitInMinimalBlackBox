import research.finite_sample_fibers_20261202.Core

/-!
# Independent functional directions inside a finite-sample fiber

This file isolates the topological consequence used to compare a minimal
architecture with an overparameterized one.  If a family of networks has
`m` probe inputs at which its outputs recover the `m` real coefficients,
then the coefficient space embeds in parameter space.  If every family member
also fits a finite dataset, the same embedding lands directly in that finite
sample fiber.

The probe condition concerns realized functions.  Consequently these
directions remain distinct after identifying parameters that realize the same
function; they are not neuron-rescaling or permutation directions.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open Set

variable {N h₁ h₂ m : ℕ}

/-- Recover coefficient `q` by evaluating at its probe input and subtracting
the fixed offset. -/
noncomputable def probeRecovery (probe : Fin m → Point N) (offset : Fin m → ℝ) :
    Network N h₁ h₂ → (Fin m → ℝ) :=
  fun net q => net.eval (probe q) - offset q

theorem continuous_probeRecovery (probe : Fin m → Point N)
    (offset : Fin m → ℝ) :
    Continuous (probeRecovery (h₁ := h₁) (h₂ := h₂) probe offset) := by
  apply continuous_pi
  intro q
  exact (Fiber.continuous_eval (probe q)).sub continuous_const

/-- Pointwise coordinate recovery makes the parameter family topologically
embedded.  No differentiability or gate hypothesis is used. -/
theorem embedding_of_probe_coordinates
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (probe : Fin m → Point N) (offset : Fin m → ℝ)
    (hcontinuous : Continuous family)
    (hprobe : ∀ c q, (family c).eval (probe q) = offset q + c q) :
    Embedding family := by
  have hleft : Function.LeftInverse
      (probeRecovery (h₁ := h₁) (h₂ := h₂) probe offset) family := by
    intro c
    funext q
    simp only [probeRecovery, hprobe]
    ring
  exact hleft.embedding (continuous_probeRecovery probe offset) hcontinuous

theorem realization_injective_of_probe_coordinates
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (probe : Fin m → Point N) (offset : Fin m → ℝ)
    (hprobe : ∀ c q, (family c).eval (probe q) = offset q + c q) :
    Function.Injective (fun c => (family c).eval) := by
  intro c d h
  funext q
  have he := congrFun h (probe q)
  dsimp only at he
  rw [hprobe c q, hprobe d q] at he
  exact add_left_cancel he

/-- A family whose outputs agree with `target` on `sample`, regarded as a map
directly into the exact finite-sample fiber. -/
def familyIntoFiniteSampleFiber
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (hfit : ∀ c x, x ∈ sample → (family c).eval x = target x) :
    (Fin m → ℝ) → ↥(FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target) :=
  fun c => ⟨family c, hfit c⟩

@[simp] theorem familyIntoFiniteSampleFiber_val
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (hfit : ∀ c x, x ∈ sample → (family c).eval x = target x)
    (c : Fin m → ℝ) :
    (familyIntoFiniteSampleFiber sample target family hfit c).val = family c := rfl

/-- Under coordinate recovery, the Euclidean coefficient space embeds directly
in the exact finite-sample parameter fiber. -/
theorem embedding_familyIntoFiniteSampleFiber_of_probe_coordinates
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (hfit : ∀ c x, x ∈ sample → (family c).eval x = target x)
    (probe : Fin m → Point N) (offset : Fin m → ℝ)
    (hcontinuous : Continuous family)
    (hprobe : ∀ c q, (family c).eval (probe q) = offset q + c q) :
    Embedding (familyIntoFiniteSampleFiber sample target family hfit) := by
  have hleft : Function.LeftInverse
      (fun net : ↥(FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target) =>
        probeRecovery probe offset net.val)
      (familyIntoFiniteSampleFiber sample target family hfit) := by
    intro c
    funext q
    simp only [familyIntoFiniteSampleFiber_val, probeRecovery, hprobe]
    ring
  exact hleft.embedding
    ((continuous_probeRecovery probe offset).comp continuous_subtype_val)
    (continuous_induced_rng.mpr hcontinuous)

/-- The probe-evaluation map from the finite-sample fiber is onto whenever it
has a coordinate-recovering section. -/
theorem finiteSampleFiber_probeRecovery_surjective
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (family : (Fin m → ℝ) → Network N h₁ h₂)
    (hfit : ∀ c x, x ∈ sample → (family c).eval x = target x)
    (probe : Fin m → Point N) (offset : Fin m → ℝ)
    (hprobe : ∀ c q, (family c).eval (probe q) = offset q + c q) :
    Function.Surjective (fun net : ↥(FiniteSampleSet
      (h₁ := h₁) (h₂ := h₂) sample target) =>
        probeRecovery probe offset net.val) := by
  intro c
  refine ⟨familyIntoFiniteSampleFiber sample target family hfit c, ?_⟩
  funext q
  simp only [familyIntoFiniteSampleFiber_val, probeRecovery, hprobe]
  ring

#check @embedding_of_probe_coordinates
#check @realization_injective_of_probe_coordinates
#check @embedding_familyIntoFiniteSampleFiber_of_probe_coordinates
#check @finiteSampleFiber_probeRecovery_surjective

#print axioms embedding_of_probe_coordinates
#print axioms realization_injective_of_probe_coordinates
#print axioms embedding_familyIntoFiniteSampleFiber_of_probe_coordinates
#print axioms finiteSampleFiber_probeRecovery_surjective

end MaxCaterpillar.FiniteSampleFiber
