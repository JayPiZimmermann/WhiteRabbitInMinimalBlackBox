import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouterAllOutput63
import Mathlib.Tactic

/-!
# A continuous finite-sample scale for the nonlinear router

The direct nonlinear-router compiler chooses a sufficiently large separator
scale pointwise.  For fiber geometry we instead choose one explicit scale,
continuously in the requested query gradient and output.  This file contains
only the scalar domination and continuity facts; physical-network semantics
are assembled separately.

Status: Lean statement drafted, not yet checked on VCA-CPU.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily

open BigOperators Frontier
open SignedTransmitter63
open NonlinearRouter63

abbrev Params := Point 4 × ℝ

/-- A continuously varying lower carrier threshold.  Besides lying below the
fixed sample threshold, it leaves one strict unit of room on both sides of the
requested query height. -/
def lower (L₀ : ℝ) (z : Point 4) (o : ℝ) : ℝ :=
  min (L₀ - 1) (min (o - 1) (2 * z 0 - o - 1))

/-- The common positive height of the two router features at the query. -/
def height (L : ℝ) (z : Point 4) (o : ℝ) : ℝ :=
  (2 * z 0 - L - o) / 2

/-- The affine correction slope exposing the requested gradient. -/
def slope (g : Point 4) : Point 4 := queryCorrectionSlope g

/-- The affine correction bias, centered at the fixed query. -/
def bias (z g : Point 4) : ℝ := queryCorrectionBias z g

/-- A strictly positive routing margin at one sample. -/
def term (L c : ℝ) (z g x : Point 4) : ℝ :=
  2 + |c| + |affineCorrection (slope g) (bias z g) x| + |pairA L x|

/-- An explicit finite-sample scale.  The fixed probe denominators never
vanish on the sample, and the leading `1` turns weak domination of one
summand into the strict routing inequality. -/
def scale (S : Finset (Point 4)) (L c : ℝ)
    (w : Point 4) (b : ℝ) (z g : Point 4) : ℝ :=
  1 + ∑ x in S, term L c z g x / |jetProbe w b x|

/-- The four scalar/vector parameters composed with the query-jet index. -/
def familyLower (L₀ : ℝ) (z : Point 4) (p : Params) : ℝ := lower L₀ z p.2
def familyHeight (L₀ : ℝ) (z : Point 4) (p : Params) : ℝ :=
  height (familyLower L₀ z p) z p.2
def familySlope (p : Params) : Point 4 := slope p.1
def familyBias (z : Point 4) (p : Params) : ℝ := bias z p.1
def familyScale (S : Finset (Point 4)) (L₀ : ℝ)
    (w : Point 4) (b : ℝ) (z : Point 4) (p : Params) : ℝ :=
  scale S (familyLower L₀ z p) (familyHeight L₀ z p) w b z p.1

theorem lower_le_base (L₀ : ℝ) (z : Point 4) (o : ℝ) :
    lower L₀ z o ≤ L₀ - 1 := by
  exact min_le_left _ _

theorem lower_le_output (L₀ : ℝ) (z : Point 4) (o : ℝ) :
    lower L₀ z o ≤ o - 1 := by
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem lower_le_reflected (L₀ : ℝ) (z : Point 4) (o : ℝ) :
    lower L₀ z o ≤ 2 * z 0 - o - 1 := by
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem height_pos (L₀ : ℝ) (z : Point 4) (o : ℝ) :
    0 < height (lower L₀ z o) z o := by
  unfold height
  linarith [lower_le_reflected L₀ z o]

theorem carrier_minus_height_pos (L₀ : ℝ) (z : Point 4) (o : ℝ) :
    0 < (z 0 - lower L₀ z o) - height (lower L₀ z o) z o := by
  unfold height
  linarith [lower_le_output L₀ z o]

theorem term_pos (L c : ℝ) (z g x : Point 4) : 0 < term L c z g x := by
  unfold term
  positivity

theorem scale_domination
    (S : Finset (Point 4)) (L c : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4)
    (hq : ∀ x ∈ S, jetProbe w b x ≠ 0) :
    ∀ x ∈ S, term L c z g x < scale S L c w b z g * |jetProbe w b x| := by
  intro x hx
  have habs : 0 < |jetProbe w b x| := abs_pos.mpr (hq x hx)
  have hnonneg : ∀ y ∈ S, 0 ≤ term L c z g y / |jetProbe w b y| := by
    intro y hy
    exact div_nonneg (term_pos L c z g y).le (abs_nonneg _)
  have hle : term L c z g x / |jetProbe w b x| ≤
      ∑ y in S, term L c z g y / |jetProbe w b y| := by
    exact Finset.single_le_sum (fun y hy => hnonneg y hy) hx
  have hlt : term L c z g x / |jetProbe w b x| < scale S L c w b z g := by
    unfold scale
    linarith
  exact (div_lt_iff habs).mp hlt

theorem continuous_lower (L₀ : ℝ) (z : Point 4) : Continuous (lower L₀ z) := by
  unfold lower
  exact continuous_const.min
    ((continuous_id.sub continuous_const).min
      ((continuous_const.sub continuous_id).sub continuous_const))

theorem continuous_familyLower (L₀ : ℝ) (z : Point 4) :
    Continuous (familyLower L₀ z) := by
  unfold familyLower
  exact (continuous_lower L₀ z).comp continuous_snd

theorem continuous_familyHeight (L₀ : ℝ) (z : Point 4) :
    Continuous (familyHeight L₀ z) := by
  unfold familyHeight height
  exact ((continuous_const.sub (continuous_familyLower L₀ z)).sub
    continuous_snd).div_const 2

theorem continuous_familySlope : Continuous familySlope := by
  unfold familySlope slope queryCorrectionSlope
  apply continuous_pi
  intro i
  exact continuous_const.sub
    (((continuous_apply i).comp continuous_fst).div_const 2)

theorem continuous_familyBias (z : Point 4) : Continuous (familyBias z) := by
  unfold familyBias bias queryCorrectionBias queryCorrectionSlope
  exact (continuous_finset_sum _ fun i _ =>
    (continuous_const.sub
      (((continuous_apply i).comp continuous_fst).div_const 2)).mul
        continuous_const).neg

theorem continuous_term_family (L₀ : ℝ) (z x : Point 4) :
    Continuous (fun p : Params =>
      term (familyLower L₀ z p) (familyHeight L₀ z p) z p.1 x) := by
  have hL : Continuous (familyLower L₀ z) := continuous_familyLower L₀ z
  have hc : Continuous (familyHeight L₀ z) := continuous_familyHeight L₀ z
  have ha : Continuous (fun p : Params =>
      affineCorrection (slope p.1) (bias z p.1) x) := by
    unfold affineCorrection slope bias queryCorrectionSlope queryCorrectionBias
    exact (continuous_finset_sum _ fun i _ =>
      (continuous_const.sub
        (((continuous_apply i).comp continuous_fst).div_const 2)).mul
          continuous_const).add
      (continuous_finset_sum _ fun i _ =>
        (continuous_const.sub
          (((continuous_apply i).comp continuous_fst).div_const 2)).mul
            continuous_const).neg
  have hpair : Continuous (fun p : Params => pairA (familyLower L₀ z p) x) := by
    unfold pairA
    exact continuous_const.add
      (continuous_relu.comp (continuous_const.sub hL))
  exact (((continuous_const.add hc.abs).add ha.abs).add hpair.abs)

theorem continuous_familyScale
    (S : Finset (Point 4)) (L₀ : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Continuous (familyScale S L₀ w b z) := by
  unfold familyScale scale
  exact continuous_const.add (continuous_finset_sum _ fun x _ =>
    (continuous_term_family L₀ z x).div_const _)

#check @scale_domination
#check @continuous_lower
#check @continuous_familyLower
#check @continuous_familyHeight
#check @continuous_term_family
#check @continuous_familyScale

end MaxCaterpillar.FiniteSampleFiber.UniqueRouterJetFamily
