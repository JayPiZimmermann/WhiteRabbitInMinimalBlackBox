import research.finite_sample_fibers_20261202.MultiHatExtension
import research.finite_sample_fibers_20261202.OverparameterizedFiberEmbedding

/-!
# Overparameterized fibers from independent localized hats

This file turns the width-accounted `multiHatExtension` construction into a
topological statement about the exact finite-sample fiber. The hypotheses say
that the appended hats vanish on the training sample and have an identity
response matrix on chosen probe inputs. Under those explicit hypotheses, `m`
coefficient directions give an embedded copy of `ℝ^m` consisting of pairwise
distinct realized functions.

The construction uses widths `(h₁ + 2m, h₂ + m)`. This is a sufficient
overparameterization cost, not a lower bound or a minimality assertion.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators

variable {N h₁ h₂ m : ℕ}

/-- A set of affine probes whose localized ReLU hats are invisible on the
training sample and have Kronecker responses on the selected probe inputs. -/
abbrev IndependentHatSystem (sample : Finset (Point N))
    (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (probe : Fin m → Point N) : Prop :=
  KroneckerHatSystem sample w b probe

theorem continuous_multiHatExtension_coefficients
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ) :
    Continuous (multiHatExtension net w b) :=
  continuous_multiHatExtension net w b

theorem multiHatExtension_probe_coordinates
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hhat : IndependentHatSystem sample w b probe)
    (c : Fin m → ℝ) (p : Fin m) :
    (multiHatExtension net w b c).eval (probe p) = net.eval (probe p) + c p :=
  multiHatExtension_probe_eval net w b c sample probe hhat p

theorem multiHatExtension_fits_sample
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (hnet : net ∈ FiniteSampleSet sample target)
    (probe : Fin m → Point N) (hhat : IndependentHatSystem sample w b probe)
    (c : Fin m → ℝ) :
    multiHatExtension net w b c ∈ FiniteSampleSet sample target := by
  intro x hx
  rw [multiHatExtension_agrees net w b c x (fun q => hhat.1 q x hx)]
  exact hnet x hx

/-- Appending `m` independent hats embeds `ℝ^m` directly in the finite-sample
parameter fiber of the enlarged architecture. -/
theorem embedding_multiHat_into_finiteSampleFiber
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (hnet : net ∈ FiniteSampleSet sample target)
    (probe : Fin m → Point N) (hhat : IndependentHatSystem sample w b probe) :
    Embedding (familyIntoFiniteSampleFiber sample target
      (multiHatExtension net w b)
      (fun c => multiHatExtension_fits_sample net w b sample target hnet probe hhat c)) := by
  apply embedding_familyIntoFiniteSampleFiber_of_probe_coordinates
    sample target (multiHatExtension net w b)
    (fun c => multiHatExtension_fits_sample net w b sample target hnet probe hhat c)
    probe (fun p => net.eval (probe p))
    (continuous_multiHatExtension_coefficients net w b)
  exact multiHatExtension_probe_coordinates net w b sample probe hhat

/-- These coefficient directions change the realized function independently;
none can be removed by quotienting only function-preserving symmetries. -/
theorem multiHatExtension_realization_injective
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hhat : IndependentHatSystem sample w b probe) :
    Function.Injective (fun c => (multiHatExtension net w b c).eval) := by
  apply realization_injective_of_probe_coordinates
    (multiHatExtension net w b) probe (fun p => net.eval (probe p))
  exact multiHatExtension_probe_coordinates net w b sample probe hhat

/-- Probe evaluation from the enlarged finite-sample fiber is onto `ℝ^m`. -/
theorem multiHat_finiteSampleFiber_probe_surjective
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (hnet : net ∈ FiniteSampleSet sample target)
    (probe : Fin m → Point N) (hhat : IndependentHatSystem sample w b probe) :
    Function.Surjective (fun enlarged : ↥(FiniteSampleSet
      (h₁ := h₁ + (m + m)) (h₂ := h₂ + m) sample target) =>
        probeRecovery probe (fun p => net.eval (probe p)) enlarged.val) := by
  apply finiteSampleFiber_probeRecovery_surjective sample target
    (multiHatExtension net w b)
    (fun c => multiHatExtension_fits_sample net w b sample target hnet probe hhat c)
    probe (fun p => net.eval (probe p))
  exact multiHatExtension_probe_coordinates net w b sample probe hhat

#check @continuous_multiHatExtension_coefficients
#check @embedding_multiHat_into_finiteSampleFiber
#check @multiHatExtension_realization_injective
#check @multiHat_finiteSampleFiber_probe_surjective

#print axioms continuous_multiHatExtension_coefficients
#print axioms embedding_multiHat_into_finiteSampleFiber
#print axioms multiHatExtension_realization_injective
#print axioms multiHat_finiteSampleFiber_probe_surjective

end MaxCaterpillar.FiniteSampleFiber
