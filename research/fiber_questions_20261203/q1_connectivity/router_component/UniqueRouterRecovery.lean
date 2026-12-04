import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouterAllOutput63
import Mathlib.Tactic

/-!
# Recovering the five query-jet coordinates from the nonlinear router

This file isolates the topological inverse needed for a five-dimensional
chart in a fixed finite-data fiber.  It does not choose the sample-dependent
threshold or scale and makes no semantic claim about fitting a sample.

Status: Lean source drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open BigOperators Frontier
open NonlinearRouter63

/-- The affine correction slope is the average of the two router rows: their
opposite separator terms cancel. -/
def recoveredCorrectionSlope (n : Network 4 6 3) : Point 4 :=
  fun i => (n.W₁ 4 i + n.W₁ 5 i) / 2

/-- Recover the requested query gradient from the shared correction slope. -/
def recoveredGradient (n : Network 4 6 3) : Point 4 :=
  fun i => 2 * ((if i = 0 then 1 else 0) - recoveredCorrectionSlope n i)

/-- The average router bias is `c + ab`. Adding the recovered slope paired
with the fixed query removes `ab = -a dot z` and recovers the router height
`c`. -/
def recoveredHeight (z : Point 4) (n : Network 4 6 3) : ℝ :=
  (n.b₁ 4 + n.b₁ 5) / 2 + ∑ i, recoveredCorrectionSlope n i * z i

/-- The output relation is `2*c = 2*z₀ - L - o`, while the physical output
bias stores `L`. -/
def recoveredOutput (z : Point 4) (n : Network 4 6 3) : ℝ :=
  2 * z 0 - n.b₃ - 2 * recoveredHeight z n

/-- Continuous physical-parameter recovery of all four gradient coordinates
and the query output. -/
def recover (z : Point 4) (n : Network 4 6 3) : Point 4 × ℝ :=
  (recoveredGradient n, recoveredOutput z n)

theorem recoveredCorrectionSlope_net
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) :
    recoveredCorrectionSlope (NonlinearRouter63.net L c M w b a ab) = a := by
  let n := NonlinearRouter63.net L c M w b a ab
  have h4 (i : Fin 4) : n.W₁ (4 : Fin 6) i = M * w i + a i := rfl
  have h5 (i : Fin 4) : n.W₁ (5 : Fin 6) i = -M * w i + a i := rfl
  funext i
  change (n.W₁ (4 : Fin 6) i + n.W₁ (5 : Fin 6) i) / 2 = a i
  rw [h4, h5]
  ring

theorem recoveredGradient_net
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4) :
    recoveredGradient
        (NonlinearRouter63.net L c M w b
          (queryCorrectionSlope g) (queryCorrectionBias z g)) = g := by
  funext i
  rw [recoveredGradient, recoveredCorrectionSlope_net]
  simp only [queryCorrectionSlope]
  ring

theorem recoveredHeight_net
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4) :
    recoveredHeight z
        (NonlinearRouter63.net L c M w b
          (queryCorrectionSlope g) (queryCorrectionBias z g)) = c := by
  rw [recoveredHeight, recoveredCorrectionSlope_net]
  let n := NonlinearRouter63.net L c M w b
    (queryCorrectionSlope g) (queryCorrectionBias z g)
  have h4 : n.b₁ (4 : Fin 6) = c + M * b + queryCorrectionBias z g := rfl
  have h5 : n.b₁ (5 : Fin 6) = c - M * b + queryCorrectionBias z g := rfl
  change (n.b₁ (4 : Fin 6) + n.b₁ (5 : Fin 6)) / 2 +
      ∑ i, queryCorrectionSlope g i * z i = c
  rw [h4, h5]
  unfold queryCorrectionBias
  ring

theorem recover_net
    (L M : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4) (o : ℝ) :
    recover z
        (NonlinearRouter63.net L ((2 * z 0 - L - o) / 2) M w b
          (queryCorrectionSlope g) (queryCorrectionBias z g)) = (g, o) := by
  apply Prod.ext
  · change recoveredGradient
        (NonlinearRouter63.net L ((2 * z 0 - L - o) / 2) M w b
          (queryCorrectionSlope g) (queryCorrectionBias z g)) = g
    exact recoveredGradient_net L ((2 * z 0 - L - o) / 2) M w b z g
  · change recoveredOutput z
        (NonlinearRouter63.net L ((2 * z 0 - L - o) / 2) M w b
          (queryCorrectionSlope g) (queryCorrectionBias z g)) = o
    rw [recoveredOutput, recoveredHeight_net]
    simp [NonlinearRouter63.net]
    ring

theorem continuous_recoveredCorrectionSlope :
    Continuous (recoveredCorrectionSlope : Network 4 6 3 → Point 4) := by
  apply continuous_pi
  intro i
  exact ((((continuous_apply i).comp
      ((continuous_apply (4 : Fin 6)).comp Fiber.continuous_W₁)).add
    ((continuous_apply i).comp
      ((continuous_apply (5 : Fin 6)).comp Fiber.continuous_W₁))).div_const 2)

theorem continuous_recoveredGradient :
    Continuous (recoveredGradient : Network 4 6 3 → Point 4) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul (continuous_const.sub
    ((continuous_apply i).comp continuous_recoveredCorrectionSlope))

theorem continuous_recoveredHeight (z : Point 4) :
    Continuous (recoveredHeight z) := by
  apply Continuous.add
  · exact (((continuous_apply (4 : Fin 6)).comp Fiber.continuous_b₁).add
      ((continuous_apply (5 : Fin 6)).comp Fiber.continuous_b₁)).div_const 2
  · exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_recoveredCorrectionSlope).mul
        continuous_const

theorem continuous_recoveredOutput (z : Point 4) :
    Continuous (recoveredOutput z) := by
  exact (continuous_const.sub Fiber.continuous_b₃).sub
    (continuous_const.mul (continuous_recoveredHeight z))

theorem continuous_recover (z : Point 4) :
    Continuous (recover z) := by
  exact continuous_recoveredGradient.prod_mk (continuous_recoveredOutput z)

/-- A continuous nonlinear-router family is a topological embedding once the
displayed physical recovery is a left inverse. -/
theorem embedding_of_continuous_family
    (z : Point 4) (family : Point 4 × ℝ → Network 4 6 3)
    (hcontinuous : Continuous family)
    (hrecover : Function.LeftInverse (recover z) family) :
    Embedding family :=
  hrecover.embedding (continuous_recover z) hcontinuous

/-- The image of any continuous all-jet family is path connected.  The
semantic compiler will additionally place this image inside one empirical
fiber. -/
theorem isPathConnected_range_of_continuous_family
    (family : Point 4 × ℝ → Network 4 6 3)
    (hcontinuous : Continuous family) :
    IsPathConnected (Set.range family) := by
  have h := isPathConnected_univ.image hcontinuous
  simpa only [Set.image_univ] using h

/-- Hence any two networks selected from the same continuous jet family are
joined through networks from that family. -/
theorem joinedIn_range_of_continuous_family
    (family : Point 4 × ℝ → Network 4 6 3)
    (hcontinuous : Continuous family) (p q : Point 4 × ℝ) :
    JoinedIn (Set.range family) (family p) (family q) := by
  exact (isPathConnected_range_of_continuous_family family hcontinuous).joinedIn
    (family p) ⟨p, rfl⟩ (family q) ⟨q, rfl⟩

#check @recover_net
#check @continuous_recover
#check @embedding_of_continuous_family
#check @isPathConnected_range_of_continuous_family
#check @joinedIn_range_of_continuous_family

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
