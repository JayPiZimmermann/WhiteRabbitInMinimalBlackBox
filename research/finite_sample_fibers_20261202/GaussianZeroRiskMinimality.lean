import research.finite_sample_fibers_20261202.Core
import research.finite_sample_fibers_20261202.FullSupportRisk
import research.finite_sample_fibers_20261202.GaussianNetworkIntegrability
import MaxCaterpillar.Frontier.Main

/-!
# Exact standard-Gaussian zero-risk frontier for MAX4

Every canonical two-hidden-layer network has integrable squared residual
against `MAX` under standard Gaussian input.  Since both realizations are
continuous and the standard Gaussian is positive on every nonempty open set,
zero Gaussian mean squared error is therefore equivalent to equality on all
of `ℝ^N`, not merely almost-everywhere equality.

For `MAX4`, the global width frontier then transfers exactly: population zero
loss is possible precisely at first-hidden-layer width at least six and
second-hidden-layer width at least three.  This statement concerns the whole
unbounded Gaussian domain and has no finite-sample hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier MeasureTheory Set

variable {N h₁ h₂ : ℕ} [NeZero N]

/-- For a canonical biased two-hidden-layer network, genuine real-valued
standard-Gaussian MSE against `MAX` vanishes exactly when the network computes
`MAX` on every real input.  Integrability is supplied by
`Network.integrable_sq_error_maximum_standardGaussian`. -/
theorem squaredRisk_standardGaussian_maximum_eq_zero_iff
    (net : Network N h₁ h₂) :
    squaredRisk (standardGaussian N) net.eval (Maximum N) = 0 ↔
      ∀ x, net.eval x = Maximum N x := by
  have hint := Network.integrable_sq_error_maximum_standardGaussian net
  change populationSquaredLoss (standardGaussian N) (Maximum N) net = 0 ↔ _
  exact (populationSquaredLoss_eq_zero_iff_ae
      (standardGaussian N) (Maximum N) net hint).trans
    (((continuous_network_realization net).ae_eq_iff_eq
      (standardGaussian N) continuous_maximum).trans Function.funext_iff)

/-- Explicit population-zero-loss form.  The integrability conjunct prevents
the Bochner integral's nonintegrable-zero convention from entering the
statement, even though it is automatic for these networks. -/
theorem standardGaussian_maximum_zeroLoss_iff_global
    (net : Network N h₁ h₂) :
    (Integrable (fun x => (net.eval x - Maximum N x) ^ 2)
        (standardGaussian N) ∧
      squaredRisk (standardGaussian N) net.eval (Maximum N) = 0) ↔
      ∀ x, net.eval x = Maximum N x := by
  constructor
  · exact fun h => (squaredRisk_standardGaussian_maximum_eq_zero_iff net).mp h.2
  · intro h
    exact ⟨Network.integrable_sq_error_maximum_standardGaussian net,
      (squaredRisk_standardGaussian_maximum_eq_zero_iff net).mpr h⟩

/-- The standard-Gaussian population-zero fiber for `MAX4` is nonempty
exactly at the global `(6,3)` width frontier. -/
theorem max4_standardGaussian_populationZeroSet_nonempty_iff
    {h₁ h₂ : ℕ} :
    (PopulationZeroSet (N := 4) (h₁ := h₁) (h₂ := h₂)
      (standardGaussian 4) (Maximum 4)).Nonempty ↔
      6 ≤ h₁ ∧ 3 ≤ h₂ := by
  rw [populationMaxZeroSet_eq_exactSet]
  exact Frontier.max4_widths_iff

/-- Expanded real-MSE form of the exact `MAX4` Gaussian population frontier.
It exposes both integrability and zero squared risk rather than hiding them
inside `PopulationZeroSet`. -/
theorem max4_standardGaussian_zeroLoss_widths_iff
    {h₁ h₂ : ℕ} :
    (∃ net : Network 4 h₁ h₂,
      Integrable (fun x => (net.eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4) ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = 0) ↔
      6 ≤ h₁ ∧ 3 ≤ h₂ := by
  constructor
  · rintro ⟨net, hzero⟩
    exact Frontier.max4_widths_iff.mp
      ⟨net, (standardGaussian_maximum_zeroLoss_iff_global net).mp hzero⟩
  · intro hwidth
    obtain ⟨net, hglobal⟩ := Frontier.max4_widths_iff.mpr hwidth
    exact ⟨net, (standardGaussian_maximum_zeroLoss_iff_global net).mpr hglobal⟩

#check @squaredRisk_standardGaussian_maximum_eq_zero_iff
#check @standardGaussian_maximum_zeroLoss_iff_global
#check @max4_standardGaussian_populationZeroSet_nonempty_iff
#check @max4_standardGaussian_zeroLoss_widths_iff

#print axioms squaredRisk_standardGaussian_maximum_eq_zero_iff
#print axioms standardGaussian_maximum_zeroLoss_iff_global
#print axioms max4_standardGaussian_populationZeroSet_nonempty_iff
#print axioms max4_standardGaussian_zeroLoss_widths_iff

end MaxCaterpillar.FiniteSampleFiber
