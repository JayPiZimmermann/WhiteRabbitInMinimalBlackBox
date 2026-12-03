import research.finite_sample_fibers_20261202.FixedJetCarrierEscapeAlgebra
import research.finite_sample_fibers_20261202.PairDominanceJetReplacementCompiler
import research.finite_sample_fibers_20261202.ActiveFiniteSeparator
import Mathlib.Tactic

/-! # Force a spare probe coordinate in the compiled local-jet replacement -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

def StrictFiniteSampleCutoff.restrict
    {S T : Finset (Point 4)} (D : StrictFiniteSampleCutoff T)
    (hST : S ⊆ T) : StrictFiniteSampleCutoff S where
  L := D.L
  w := D.w
  b := D.b
  M := D.M
  a := D.a
  ab := D.ab
  k := D.k
  kb := D.kb
  sampleLower := fun x hx => D.sampleLower x (hST hx)
  sampleMargin := fun x hx => D.sampleMargin x (hST hx)
  sampleSeparated := fun x hx => D.sampleSeparated x (hST hx)

structure CompiledLocalAffineJetWithProbeZero
    (S : Finset (Point 4)) (z g : Point 4) (o : ℝ)
    extends CompiledLocalAffineJet S z g o where
  probeZeroNonzero : cutoff.w 0 ≠ 0
  queryLower : cutoff.L < z 1 ∧ cutoff.L < z 3

theorem exists_compiledLocalAffineJetWithProbeZero_of_pairDominance
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    Nonempty (CompiledLocalAffineJetWithProbeZero S z g o) := by
  classical
  let z' : Point 4 := coordinateStep z 0
  have hzne : z ≠ z' := (coordinateStep_ne z 0).symm
  have hzlarge : z ∉ insert z' S := by simp [hzne, hzS]
  obtain ⟨J'⟩ := exists_compiledLocalAffineJet_of_pairDominance
    (insert z' S) z hzlarge hpair o ho g
  have hsub : S ⊆ insert z' S := fun _ hx => Finset.mem_insert_of_mem hx
  let D : StrictFiniteSampleCutoff S := J'.cutoff.restrict hsub
  have hw0 : D.w 0 ≠ 0 := by
    have hsep : 1 ≤ |jetProbe J'.cutoff.w J'.cutoff.b z'| :=
      J'.cutoff.sampleSeparated z' (Finset.mem_insert_self z' S)
    intro hw
    have hw' : J'.cutoff.w 0 = 0 := by
      simpa [D, StrictFiniteSampleCutoff.restrict] using hw
    have hzprobe : jetProbe J'.cutoff.w J'.cutoff.b z = 0 := J'.queryProbe
    have hz'probe : jetProbe J'.cutoff.w J'.cutoff.b z' = 0 := by
      calc
        jetProbe J'.cutoff.w J'.cutoff.b z' =
            jetProbe J'.cutoff.w J'.cutoff.b z + J'.cutoff.w 0 := by
              exact jetProbe_coordinateStep J'.cutoff.w J'.cutoff.b z 0
        _ = 0 := by rw [hzprobe, hw', add_zero]
    rw [hz'probe, abs_zero] at hsep
    linarith
  have hqueryLower : D.L < z 1 ∧ D.L < z 3 := by
    have h := J'.cutoff.sampleLower z' (Finset.mem_insert_self z' S)
    constructor
    · simpa [D, StrictFiniteSampleCutoff.restrict, z', coordinateStep,
        Pi.single_apply] using h.1
    · simpa [D, StrictFiniteSampleCutoff.restrict, z', coordinateStep,
        Pi.single_apply, show (3 : Fin 4) ≠ 0 by decide] using h.2
  let J : CompiledLocalAffineJet S z g o := {
    cutoff := D
    c := J'.c
    queryProbe := J'.queryProbe
    queryAffineCenter := J'.queryAffineCenter
    queryCoreCenter := J'.queryCoreCenter
    queryIdentity := J'.queryIdentity
  }
  exact ⟨⟨J, hw0, hqueryLower⟩⟩

#check @exists_compiledLocalAffineJetWithProbeZero_of_pairDominance
#print axioms exists_compiledLocalAffineJetWithProbeZero_of_pairDominance

end MaxCaterpillar.FiniteSampleFiber
