import research.finite_sample_fibers_20261202.GeneralQuadRawJoint63
import research.finite_sample_fibers_20261202.GeneralQuadRawJointSmallRisk
import Mathlib.Tactic

/-!
# Truncated-ramp normal form for the signed MAX4 query compressor

**Status:** Lean-checked on the VCA-CPU compute node.

The four signed first-hidden-layer features in `GeneralQuadRawJoint63` are
best read as two truncated ramps.  This file isolates that scalar normal form
and its three modes: the first ramp is saturated, the second is saturated, or
both are in their affine interiors.  It does not change the physical `(6,3)`
network or its theorem interface.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

/-- A ReLU ramp of signed length `a`.  When `a ≥ 0`, it is the ordinary
projection of `u` to the interval `[0,a]`. -/
def truncatedRamp (a u : ℝ) : ℝ := relu u - relu (u - a)

theorem truncatedRamp_eq_zero {a u : ℝ} (ha : 0 ≤ a) (hu : u ≤ 0) :
    truncatedRamp a u = 0 := by
  rw [truncatedRamp, relu_of_nonpos hu,
    relu_of_nonpos (by linarith : u - a ≤ 0)]
  ring

theorem truncatedRamp_eq_self {a u : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a) :
    truncatedRamp a u = u := by
  rw [truncatedRamp, relu_of_nonneg hu0,
    relu_of_nonpos (by linarith : u - a ≤ 0)]
  ring

theorem truncatedRamp_eq_length {a u : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) :
    truncatedRamp a u = a := by
  rw [truncatedRamp, relu_of_nonneg (ha.trans hau),
    relu_of_nonneg (sub_nonneg.mpr hau)]
  ring

/-- The raw signed compressor is the sum of two truncated ramps.  Their
lengths are `T` and `T+d`; their arguments add to `T+h`. -/
theorem rawSignedPairScalar_eq_truncatedRamps (T d h u : ℝ) :
    rawSignedPairScalar T d h u =
      truncatedRamp T u + truncatedRamp (T + d) (T + h - u) := by
  unfold rawSignedPairScalar truncatedRamp
  ring_nf

/-- Left sample mode: the first ramp is saturated and the second is zero. -/
theorem rawSignedPairScalar_eq_T_of_first_saturated
    {T d h u : ℝ} (hT : 0 ≤ T) (hTd : 0 ≤ T + d)
    (hTu : T ≤ u) (hsecond : T + h - u ≤ 0) :
    rawSignedPairScalar T d h u = T := by
  rw [rawSignedPairScalar_eq_truncatedRamps,
    truncatedRamp_eq_length hT hTu,
    truncatedRamp_eq_zero hTd hsecond]
  ring

/-- Right sample mode: the first ramp is zero and the second is saturated. -/
theorem rawSignedPairScalar_eq_T_add_d_of_second_saturated
    {T d h u : ℝ} (hT : 0 ≤ T) (hTd : 0 ≤ T + d)
    (hu : u ≤ 0) (hsecond : T + d ≤ T + h - u) :
    rawSignedPairScalar T d h u = T + d := by
  rw [rawSignedPairScalar_eq_truncatedRamps,
    truncatedRamp_eq_zero hT hu,
    truncatedRamp_eq_length hTd hsecond]
  ring

/-- Query mode: both ramps are in their affine interiors, so the routing
coordinate cancels and the output is the prescribed affine perturbation. -/
theorem rawSignedPairScalar_eq_T_add_h_of_both_interior
    {T d h u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T)
    (hv0 : 0 ≤ T + h - u) (hvTd : T + h - u ≤ T + d) :
    rawSignedPairScalar T d h u = T + h := by
  rw [rawSignedPairScalar_eq_truncatedRamps,
    truncatedRamp_eq_self hu0 huT,
    truncatedRamp_eq_self hv0 hvTd]
  ring

/-- The two negative-tail features used by the third second-hidden-layer
gate.  They measure overflow beyond the two ramp intervals. -/
def rawSignedOverflow (T d h u : ℝ) : ℝ :=
  relu (u - T) + relu (h - d - u)

theorem rawSignedOverflow_eq_zero_of_both_interior
    {T d h u : ℝ} (huT : u ≤ T) (hvTd : T + h - u ≤ T + d) :
    rawSignedOverflow T d h u = 0 := by
  rw [rawSignedOverflow,
    relu_of_nonpos (sub_nonpos.mpr huT),
    relu_of_nonpos (by linarith : h - d - u ≤ 0)]
  ring

theorem one_le_rawSignedOverflow_of_first_overflow
    {T d h u : ℝ} (hov : T + 1 ≤ u) :
    1 ≤ rawSignedOverflow T d h u := by
  rw [rawSignedOverflow, relu_of_nonneg (by linarith : 0 ≤ u - T)]
  linarith [relu_nonneg (h - d - u)]

theorem one_le_rawSignedOverflow_of_second_overflow
    {T d h u : ℝ} (hov : T + d + 1 ≤ T + h - u) :
    1 ≤ rawSignedOverflow T d h u := by
  rw [rawSignedOverflow,
    relu_of_nonneg (by linarith : 0 ≤ h - d - u)]
  linarith [relu_nonneg (u - T)]

/-- Combined left sample mode: exact first carrier and a disabled correction
head. -/
theorem rawSignedPairOverflow_first_mode
    {T d h u : ℝ} (hT : 0 ≤ T) (hTd : 0 ≤ T + d)
    (hover : T + 1 ≤ u) (hsecond : T + h - u ≤ 0) :
    rawSignedPairScalar T d h u = T ∧
      1 ≤ rawSignedOverflow T d h u := by
  exact ⟨rawSignedPairScalar_eq_T_of_first_saturated hT hTd
      (by linarith) hsecond,
    one_le_rawSignedOverflow_of_first_overflow hover⟩

/-- Combined right sample mode: exact second carrier and a disabled
correction head. -/
theorem rawSignedPairOverflow_second_mode
    {T d h u : ℝ} (hT : 0 ≤ T) (hTd : 0 ≤ T + d)
    (hu : u ≤ 0) (hover : T + d + 1 ≤ T + h - u) :
    rawSignedPairScalar T d h u = T + d ∧
      1 ≤ rawSignedOverflow T d h u := by
  exact ⟨rawSignedPairScalar_eq_T_add_d_of_second_saturated hT hTd hu
      (by linarith),
    one_le_rawSignedOverflow_of_second_overflow hover⟩

/-- Combined query mode: the routing coordinate cancels from the prescribed
affine carrier and the correction head is identically active. -/
theorem rawSignedPairOverflow_central_mode
    {T d h u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T)
    (hv0 : 0 ≤ T + h - u) (hvTd : T + h - u ≤ T + d) :
    rawSignedPairScalar T d h u = T + h ∧
      rawSignedOverflow T d h u = 0 := by
  exact ⟨rawSignedPairScalar_eq_T_add_h_of_both_interior hu0 huT hv0 hvTd,
    rawSignedOverflow_eq_zero_of_both_interior huT hvTd⟩

/-- Exact scalar bridge from the physical signed compressor to the normal
form.  Here `u = T/2 - M*q` is the routed coordinate. -/
theorem rawJointPairA_eq_rawSignedPairScalar
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) :
    rawJointPairA L M C w b z g x =
      rawSignedPairScalar (x 1 - L) (x 0 - x 1)
        (rawJointAffine z g x)
        ((x 1 - L) / 2 - M * signedPairProbe C w b x) := by
  unfold rawJointPairA rawSignedPairScalar rawJointA1 rawJointA2
    rawJointA3 rawJointA4
  congr 1 <;> ring

/-- The physical third-head cutoff uses exactly the scalar overflow. -/
theorem rawJointGate_eq_rawSignedOverflow
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) :
    rawJointGate L M C w b z g x =
      rawSignedOverflow (x 1 - L) (x 0 - x 1)
        (rawJointAffine z g x)
        ((x 1 - L) / 2 - M * signedPairProbe C w b x) := by
  unfold rawJointGate rawSignedOverflow rawJointA1 rawJointA4
  congr 1 <;> ring

#check @rawSignedPairScalar_eq_truncatedRamps
#check @rawSignedPairScalar_eq_T_of_first_saturated
#check @rawSignedPairScalar_eq_T_add_d_of_second_saturated
#check @rawSignedPairScalar_eq_T_add_h_of_both_interior
#check @rawSignedPairOverflow_first_mode
#check @rawSignedPairOverflow_second_mode
#check @rawSignedPairOverflow_central_mode
#check @rawJointPairA_eq_rawSignedPairScalar
#check @rawJointGate_eq_rawSignedOverflow

#print axioms rawSignedPairScalar_eq_truncatedRamps
#print axioms rawSignedPairScalar_eq_T_of_first_saturated
#print axioms rawSignedPairScalar_eq_T_add_d_of_second_saturated
#print axioms rawSignedPairScalar_eq_T_add_h_of_both_interior
#print axioms rawSignedPairOverflow_first_mode
#print axioms rawSignedPairOverflow_second_mode
#print axioms rawSignedPairOverflow_central_mode
#print axioms rawJointPairA_eq_rawSignedPairScalar
#print axioms rawJointGate_eq_rawSignedOverflow

end MaxCaterpillar.FiniteSampleFiber
