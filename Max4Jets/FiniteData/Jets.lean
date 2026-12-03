import Max4Jets.Network
import research.finite_sample_fibers_20261202.OffSampleClampJet

/-! # First-order off-sample data -/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

/-- The affine function with value `output` and gradient `gradient` at
`query`. -/
abbrev affineJet (query gradient : Point4) (output : Real) : Point4 → Real :=
  MaxCaterpillar.FiniteSampleFiber.prescribedJet query gradient output

/-- The continuous linear map represented by an input gradient. -/
abbrev inputGradientCLM (gradient : Point4) :=
  MaxCaterpillar.FiniteSampleFiber.jetInputGradientCLM gradient

end Max4Jets
