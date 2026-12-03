import research.finite_sample_fibers_20261202.ReLUTieDifferentiability
import MaxCaterpillar.Fiber.Basic
import MaxCaterpillar.Frontier.Constructions
import Mathlib.Tactic

/-!
# A true input-jet fiber need not be closed

This is a one-dimensional, one-neuron-per-hidden-layer example.  For every
`t > 0`, the realized function `x ↦ σ(x - t)` is identically zero near the
sample input zero, so it has value and genuine Fréchet derivative zero there.
As `t → 0`, the parameters converge to a network realizing `σ(x)`, which is
not differentiable at zero.  Thus failure of closedness is intrinsic to true
derivative constraints; it does not use an automatic-differentiation
convention at the ReLU kink.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Set
open Fiber Frontier

/-- The origin in the one-dimensional input space. -/
def zeroPointOne : Point 1 := fun _ ↦ 0

/-- A two-hidden-layer scalar network realizing `x ↦ σ(x - t)`. -/
noncomputable def shiftedReluNet11 (t : ℝ) : Network 1 1 1 where
  W₁ := fun _ _ ↦ 1
  b₁ := fun _ ↦ -t
  W₂ := fun _ _ ↦ 1
  b₂ := fun _ ↦ 0
  w₃ := fun _ ↦ 1
  b₃ := 0

theorem shiftedReluNet11_eval (t : ℝ) (x : Point 1) :
    (shiftedReluNet11 t).eval x = relu (x 0 - t) := by
  simp [Network.eval, shiftedReluNet11, Fin.sum_univ_succ, relu_relu]
  ring_nf

/-- The genuine zero-value, zero-input-derivative fiber at the origin. -/
def ZeroTrueInputJetFiber11 : Set (Network 1 1 1) :=
  {net | net.eval zeroPointOne = 0 ∧
    HasFDerivAt net.eval (0 : Point 1 →L[ℝ] ℝ) zeroPointOne}

/-- Every strictly positive shift belongs to the zero-jet fiber. -/
theorem shiftedReluNet11_mem_zeroTrueInputJetFiber {t : ℝ} (ht : 0 < t) :
    shiftedReluNet11 t ∈ ZeroTrueInputJetFiber11 := by
  have hevent : ∀ᶠ x in nhds zeroPointOne, x 0 < t :=
    (continuous_apply 0).continuousAt.eventually_lt continuousAt_const
      (by simpa [zeroPointOne] using ht)
  have hlocal : (shiftedReluNet11 t).eval =ᶠ[nhds zeroPointOne]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hevent] with x hx
    rw [shiftedReluNet11_eval, relu_of_nonpos]
    linarith
  constructor
  · rw [hlocal.self_of_nhds]
  · exact (hasFDerivAt_const (x := zeroPointOne) (c := (0 : ℝ))).congr_of_eventuallyEq
      hlocal

/-- The scalar diagonal line through the one-dimensional input space. -/
def scalarLineOne (s : ℝ) : Point 1 := fun _ ↦ s

noncomputable def scalarLineOneD : ℝ →L[ℝ] Point 1 :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ

theorem scalarLineOne_hasFDerivAt :
    HasFDerivAt scalarLineOne scalarLineOneD 0 := by
  apply hasFDerivAt_pi.mpr
  intro i
  simpa [scalarLineOne, scalarLineOneD] using
    (hasFDerivAt_id (x := (0 : ℝ)))

/-- At zero shift the limit network is the ReLU kink, hence is not in the
true input-jet fiber. -/
theorem shiftedReluNet11_zero_not_mem_zeroTrueInputJetFiber :
    shiftedReluNet11 0 ∉ ZeroTrueInputJetFiber11 := by
  intro hmem
  have hdiff : DifferentiableAt ℝ (shiftedReluNet11 0).eval zeroPointOne :=
    hmem.2.differentiableAt
  have hcomp : DifferentiableAt ℝ
      (fun s : ℝ ↦ (shiftedReluNet11 0).eval (scalarLineOne s)) 0 := by
    exact hdiff.comp 0 scalarLineOne_hasFDerivAt.differentiableAt
  apply not_differentiableAt_relu_zero
  simpa only [shiftedReluNet11_eval, scalarLineOne, sub_zero] using hcomp

/-- The parameter family of shifted hinges is continuous. -/
theorem continuous_shiftedReluNet11 : Continuous shiftedReluNet11 := by
  apply (continuous_network_iff _).2
  refine ⟨continuous_const, ?_, continuous_const, continuous_const,
    continuous_const, continuous_const⟩
  apply continuous_pi
  intro _
  exact continuous_id.neg

/-- Genuine value-and-input-derivative fibers of fixed-width ReLU networks
are not closed in general. -/
theorem zeroTrueInputJetFiber11_not_isClosed :
    ¬ IsClosed ZeroTrueInputJetFiber11 := by
  intro hclosed
  have hpre : IsClosed (shiftedReluNet11 ⁻¹' ZeroTrueInputJetFiber11) :=
    hclosed.preimage continuous_shiftedReluNet11
  have hsub : Ioi (0 : ℝ) ⊆ shiftedReluNet11 ⁻¹' ZeroTrueInputJetFiber11 := by
    intro t ht
    exact shiftedReluNet11_mem_zeroTrueInputJetFiber ht
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact left_mem_Ici
  have hz : (0 : ℝ) ∈ shiftedReluNet11 ⁻¹' ZeroTrueInputJetFiber11 :=
    closure_minimal hsub hpre hzero
  exact shiftedReluNet11_zero_not_mem_zeroTrueInputJetFiber hz

#check @shiftedReluNet11_mem_zeroTrueInputJetFiber
#check @shiftedReluNet11_zero_not_mem_zeroTrueInputJetFiber
#check @zeroTrueInputJetFiber11_not_isClosed

#print axioms shiftedReluNet11_mem_zeroTrueInputJetFiber
#print axioms shiftedReluNet11_zero_not_mem_zeroTrueInputJetFiber
#print axioms zeroTrueInputJetFiber11_not_isClosed

end MaxCaterpillar.FiniteSampleFiber
