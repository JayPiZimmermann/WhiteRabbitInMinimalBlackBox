import MaxCaterpillar.Frontier.Constructions
import Mathlib.Tactic

/-!
# Uniform bound for the raw signed pair compressor

**Status:** Lean-checked on the VCA-CPU compute node.

This is the scalar domination lemma needed for a small-Gaussian-risk family
based on the tied-query raw signed `(6,3)` core.  The family-level convergence
and network consumer are not yet in this file.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

def rawSignedPairScalar (T d h y : ℝ) : ℝ :=
  (relu y - relu (y - T)) +
    (relu (T + h - y) - relu (h - d - y))

theorem rawSigned_relu_sub_abs_le (a b : ℝ) :
    |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

/-- Globally, before either carrier is known positive, the two-ramp output is
bounded only by the two carrier lengths.  Crucially this is independent of
the potentially divergent routing coordinate and affine perturbation. -/
theorem rawSignedPairScalar_abs_le_lengths (T d h y : ℝ) :
    |rawSignedPairScalar T d h y| ≤ |T| + |T + d| := by
  unfold rawSignedPairScalar
  calc
    |(relu y - relu (y - T)) +
        (relu (T + h - y) - relu (h - d - y))| ≤
        |relu y - relu (y - T)| +
          |relu (T + h - y) - relu (h - d - y)| := abs_add _ _
    _ ≤ |y - (y - T)| +
          |(T + h - y) - (h - d - y)| :=
      add_le_add (rawSigned_relu_sub_abs_le _ _)
        (rawSigned_relu_sub_abs_le _ _)
    _ = |T| + |T + d| := by ring_nf

/-- The two signed feature pairs are truncated ramps.  If the second carrier
length `T + d` is nonnegative, their sum differs from the baseline carrier
`T` by at most the perturbations of the second ramp's length and argument.
The bound is independent of the internal routing coordinate `y`. -/
theorem rawSignedPair_sub_carrier_abs_le
    (T d h y : ℝ) (hTd : 0 ≤ T + d) :
    |rawSignedPairScalar T d h y - T| ≤
      |d| + |h| := by
  have hd0 := abs_nonneg d
  have hh0 := abs_nonneg h
  have hdl := neg_le_abs_self d
  have hdu := le_abs_self d
  have hhl := neg_le_abs_self h
  have hhu := le_abs_self h
  unfold rawSignedPairScalar
  simp only [relu, max_def]
  split_ifs <;>
    apply (abs_le).2 <;>
    constructor <;>
    linarith

#check @rawSignedPair_sub_carrier_abs_le
#check @rawSignedPairScalar_abs_le_lengths
#print axioms rawSigned_relu_sub_abs_le
#print axioms rawSignedPairScalar_abs_le_lengths
#print axioms rawSignedPair_sub_carrier_abs_le

end MaxCaterpillar.FiniteSampleFiber
