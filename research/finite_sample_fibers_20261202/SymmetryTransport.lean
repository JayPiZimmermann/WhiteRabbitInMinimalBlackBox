import research.finite_sample_fibers_20261202.Core
import MaxCaterpillar.Fiber.Symmetry

/-!
# Symmetry transport for fixed finite samples

The all-input MAX fiber is invariant under hidden-neuron permutations,
positive hidden-neuron rescalings, and input-coordinate permutations.  For a
fixed finite design, the first two operations still preserve the same sample
fiber, but an input-coordinate permutation generally transports the design.

Thus component counts modulo the all-input symmetry relation cannot silently
be assigned to a fixed-sample fiber using the same quotient convention: its
input-permutation generator changes the sample unless that sample is itself
invariant under the corresponding coordinate permutation.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open Set

variable {N h₁ h₂ : ℕ}

/-- The point transformation appearing in `Fiber.permuteInputs_eval`. -/
def permutePoint (p : Equiv.Perm (Fin N)) (x : Point N) : Point N :=
  fun i ↦ x (p.symm i)

/-- Transport a finite design by the point transformation induced by an input
coordinate permutation. -/
noncomputable def permuteSample (p : Equiv.Perm (Fin N))
    (sample : Finset (Point N)) : Finset (Point N) :=
  sample.image (permutePoint p)

@[simp] theorem mem_permuteSample (p : Equiv.Perm (Fin N))
    (sample : Finset (Point N)) (y : Point N) :
    y ∈ permuteSample p sample ↔ ∃ x ∈ sample, permutePoint p x = y := by
  classical
  simp [permuteSample]

/-- Relabeling hidden neurons preserves every fixed finite-sample fiber. -/
theorem permuteHidden_mem_finiteSampleSet_iff
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : Network N h₁ h₂) (p : Equiv.Perm (Fin h₁))
    (q : Equiv.Perm (Fin h₂)) :
    Fiber.permuteHidden net p q ∈ FiniteSampleSet sample target ↔
      net ∈ FiniteSampleSet sample target := by
  constructor
  · intro hnet x hx
    rw [← Fiber.permuteHidden_eval net p q x]
    exact hnet x hx
  · intro hnet x hx
    rw [Fiber.permuteHidden_eval]
    exact hnet x hx

/-- Positive rescaling of the first hidden layer preserves every fixed
finite-sample fiber. -/
theorem scaleFirst_mem_finiteSampleSet_iff
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : Network N h₁ h₂) (s : Fin h₁ → ℝ) (hs : ∀ j, 0 < s j) :
    Fiber.scaleFirst net s ∈ FiniteSampleSet sample target ↔
      net ∈ FiniteSampleSet sample target := by
  constructor
  · intro hnet x hx
    rw [← Fiber.scaleFirst_eval net s hs x]
    exact hnet x hx
  · intro hnet x hx
    rw [Fiber.scaleFirst_eval net s hs x]
    exact hnet x hx

/-- Positive rescaling of the second hidden layer preserves every fixed
finite-sample fiber. -/
theorem scaleSecond_mem_finiteSampleSet_iff
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (net : Network N h₁ h₂) (s : Fin h₂ → ℝ) (hs : ∀ k, 0 < s k) :
    Fiber.scaleSecond net s ∈ FiniteSampleSet sample target ↔
      net ∈ FiniteSampleSet sample target := by
  constructor
  · intro hnet x hx
    rw [← Fiber.scaleSecond_eval net s hs x]
    exact hnet x hx
  · intro hnet x hx
    rw [Fiber.scaleSecond_eval net s hs x]
    exact hnet x hx

/-- Input-coordinate relabeling transports the finite MAX fiber to the
correspondingly transported sample.  It need not preserve the original fixed
sample fiber. -/
theorem permuteInputs_mem_finiteSampleMaxSet_iff [NeZero N]
    (sample : Finset (Point N)) (net : Network N h₁ h₂)
    (p : Equiv.Perm (Fin N)) :
    Fiber.permuteInputs net p ∈ FiniteSampleSet sample (Maximum N) ↔
      net ∈ FiniteSampleSet (permuteSample p sample) (Maximum N) := by
  classical
  constructor
  · intro hnet y hy
    rcases (mem_permuteSample p sample y).mp hy with ⟨x, hx, rfl⟩
    calc
      net.eval (permutePoint p x) = (Fiber.permuteInputs net p).eval x :=
        (Fiber.permuteInputs_eval net p x).symm
      _ = Maximum N x := hnet x hx
      _ = Maximum N (permutePoint p x) := (Fiber.maximum_permute p.symm x).symm
  · intro hnet x hx
    rw [Fiber.permuteInputs_eval]
    calc
      net.eval (permutePoint p x) = Maximum N (permutePoint p x) :=
        hnet (permutePoint p x) ((mem_permuteSample p sample _).2 ⟨x, hx, rfl⟩)
      _ = Maximum N x := Fiber.maximum_permute p.symm x

/-- If the finite design is invariant under the transported point set, input
coordinate permutation does preserve that fixed finite MAX fiber. -/
theorem permuteInputs_mem_finiteSampleMaxSet_iff_of_sample_invariant [NeZero N]
    (sample : Finset (Point N)) (net : Network N h₁ h₂)
    (p : Equiv.Perm (Fin N)) (hsample : permuteSample p sample = sample) :
    Fiber.permuteInputs net p ∈ FiniteSampleSet sample (Maximum N) ↔
      net ∈ FiniteSampleSet sample (Maximum N) := by
  rw [permuteInputs_mem_finiteSampleMaxSet_iff, hsample]

#check @permuteHidden_mem_finiteSampleSet_iff
#check @scaleFirst_mem_finiteSampleSet_iff
#check @scaleSecond_mem_finiteSampleSet_iff
#check @permuteInputs_mem_finiteSampleMaxSet_iff
#check @permuteInputs_mem_finiteSampleMaxSet_iff_of_sample_invariant

#print axioms permuteHidden_mem_finiteSampleSet_iff
#print axioms scaleFirst_mem_finiteSampleSet_iff
#print axioms scaleSecond_mem_finiteSampleSet_iff
#print axioms permuteInputs_mem_finiteSampleMaxSet_iff
#print axioms permuteInputs_mem_finiteSampleMaxSet_iff_of_sample_invariant

end MaxCaterpillar.FiniteSampleFiber
