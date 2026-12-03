import research.finite_sample_fibers_20261202.FinitePointSeparator
import research.finite_sample_fibers_20261202.Max63FiniteSeparation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-!
# A locally affine off-sample jet which preserves finite MAX4 data

The value-only localized ReLU hat has a cusp at its center.  Here a two-sided
penalty vanishes on an open slab around the query.  A scalar clamp then replaces
an arbitrary finite-sample interpolant by the prescribed affine jet throughout
that slab, while leaving every sampled value unchanged.

This file first proves the semantic construction and its Fréchet derivative.
It does not identify a network width until a faithful deep compilation is
proved separately below.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

/-- The continuous linear functional represented by the coordinate vector
`g`.  This is kept local to the clamp module so that its semantic result has
no dependency on the separate homogeneous-gradient lane. -/
noncomputable def jetInputGradientCLM {N : ℕ} (g : Point N) : Point N →L[ℝ] ℝ :=
  ∑ i : Fin N, (g i) • (ContinuousLinearMap.proj i)

@[simp] theorem jetInputGradientCLM_apply {N : ℕ} (g x : Point N) :
    jetInputGradientCLM g x = ∑ i, g i * x i := by
  simp [jetInputGradientCLM, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- The affine function with value `o` and gradient `g` at `z`. -/
def prescribedJet {N : ℕ} (z g : Point N) (o : ℝ) (x : Point N) : ℝ :=
  o + ∑ i, g i * (x i - z i)

/-- An affine probe, in the coordinate form used by network preactivations. -/
def jetProbe {N : ℕ} (w : Point N) (b : ℝ) (x : Point N) : ℝ :=
  (∑ i, w i * x i) + b

/-- A nonnegative two-sided ReLU penalty. -/
def jetPenalty {N : ℕ} (w : Point N) (b M : ℝ) (x : Point N) : ℝ :=
  M * (relu (jetProbe w b x - (1 / 2 : ℝ)) +
    relu (-jetProbe w b x - (1 / 2 : ℝ)))

/-- The scalar clamp expression. -/
def jetClamp (base q H : ℝ) : ℝ :=
  relu (base - q + H) - relu (base - q - H) +
    relu (q - H) - relu (H - q)

theorem jetClamp_of_abs_sub_le {base q H : ℝ}
    (hH : 0 ≤ H) (hmargin : |base - q| ≤ H) :
    jetClamp base q H = base := by
  have hplus : 0 ≤ base - q + H := by
    have := (abs_le.mp hmargin).1
    linarith
  have hminus : base - q - H ≤ 0 := by
    have := (abs_le.mp hmargin).2
    linarith
  have hrelu : relu (q - H) - relu (H - q) = q - H := by
    convert relu_sub_relu_neg (q - H) using 1 <;> ring
  rw [jetClamp, relu_of_nonneg hplus, relu_of_nonpos hminus]
  linarith

theorem jetClamp_zero (base q : ℝ) : jetClamp base q 0 = q := by
  have hrelu : relu q - relu (-q) = q := relu_sub_relu_neg q
  unfold jetClamp
  simp only [sub_zero, add_zero, zero_sub]
  linarith

theorem half_le_two_sided_relu_of_one_le_abs (t : ℝ) (ht : 1 ≤ |t|) :
    (1 / 2 : ℝ) ≤ relu (t - (1 / 2 : ℝ)) + relu (-t - (1 / 2 : ℝ)) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1 : 1 ≤ t := by simpa [abs_of_nonneg ht0] using ht
    rw [relu_of_nonneg (by linarith : 0 ≤ t - (1 / 2 : ℝ))]
    linarith [relu_nonneg (-t - (1 / 2 : ℝ))]
  · have ht1 : 1 ≤ -t := by simpa [abs_of_nonpos ht0] using ht
    rw [relu_of_nonneg (by linarith : 0 ≤ -t - (1 / 2 : ℝ))]
    linarith [relu_nonneg (t - (1 / 2 : ℝ))]

theorem jetPenalty_eq_zero_of_abs_lt_half {N : ℕ} (w : Point N) (b M : ℝ)
    (x : Point N) (hx : |jetProbe w b x| < (1 / 2 : ℝ)) :
    jetPenalty w b M x = 0 := by
  have hlo := (abs_lt.mp hx).1
  have hhi := (abs_lt.mp hx).2
  rw [jetPenalty, relu_of_nonpos (by linarith : jetProbe w b x - (1 / 2 : ℝ) ≤ 0),
    relu_of_nonpos (by linarith : -jetProbe w b x - (1 / 2 : ℝ) ≤ 0)]
  ring

theorem jetPenalty_nonneg {N : ℕ} (w : Point N) (b M : ℝ) (hM : 0 ≤ M)
    (x : Point N) : 0 ≤ jetPenalty w b M x := by
  exact mul_nonneg hM (add_nonneg (relu_nonneg _) (relu_nonneg _))

theorem jetPenalty_margin {N : ℕ} (w : Point N) (b M D : ℝ)
    (hM : 0 ≤ M) (hscale : 2 * D ≤ M)
    (x : Point N) (hx : 1 ≤ |jetProbe w b x|) :
    D ≤ jetPenalty w b M x := by
  have hh := half_le_two_sided_relu_of_one_le_abs (jetProbe w b x) hx
  rw [jetPenalty]
  nlinarith [mul_le_mul_of_nonneg_left hh hM]

theorem prescribedJet_self {N : ℕ} (z g : Point N) (o : ℝ) :
    prescribedJet z g o z = o := by
  simp [prescribedJet]

theorem prescribedJet_hasFDerivAt {N : ℕ} (z g : Point N) (o : ℝ) :
    HasFDerivAt (prescribedJet z g o) (jetInputGradientCLM g) z := by
  convert (jetInputGradientCLM g).hasFDerivAt.const_add
    (o - ∑ i, g i * z i) using 1
  funext x
  simp only [prescribedJet, jetInputGradientCLM_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem continuous_jetProbe {N : ℕ} (w : Point N) (b : ℝ) :
    Continuous (jetProbe w b) := by
  exact (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)).add
    continuous_const

theorem eventually_jetPenalty_eq_zero {N : ℕ} (w : Point N) (b M : ℝ)
    (z : Point N) (hz : jetProbe w b z = 0) :
    ∀ᶠ x in nhds z, jetPenalty w b M x = 0 := by
  have hopen : IsOpen {x : Point N | |jetProbe w b x| < (1 / 2 : ℝ)} :=
    isOpen_lt (continuous_jetProbe w b).abs continuous_const
  have hzmem : z ∈ {x : Point N | |jetProbe w b x| < (1 / 2 : ℝ)} := by
    simp [hz]
  filter_upwards [hopen.mem_nhds hzmem] with x hx
  exact jetPenalty_eq_zero_of_abs_lt_half w b M x hx

/-- Semantic clamp theorem: the output fits all finite MAX4 labels, equals the
arbitrary prescribed affine jet on a neighborhood of `z`, and therefore has
the prescribed value and input derivative.  No differentiability of `base` or
of MAX4 is assumed. -/
theorem semantic_offsample_jet_clamp
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (base : Point 4 → ℝ) (hbase : ∀ x ∈ S, base x = Maximum 4 x)
    (o : ℝ) (g : Point 4) :
    ∃ (w : Point 4) (b M : ℝ) (G : Point 4 → ℝ),
      jetProbe w b z = 0 ∧
      (∀ x ∈ S, G x = Maximum 4 x) ∧
      (∀ᶠ x in nhds z, G x = prescribedJet z g o x) ∧
      G z = o ∧
      HasFDerivAt G (jetInputGradientCLM g) z := by
  classical
  obtain ⟨w, b, hprobe0, hsep⟩ := exists_affine_finite_point_separator S z hzS
  let D : ℝ := ∑ x in S, |base x - prescribedJet z g o x|
  let M : ℝ := 2 * (1 + D)
  let G : Point 4 → ℝ := fun x =>
    jetClamp (base x) (prescribedJet z g o x) (jetPenalty w b M x)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hfit : ∀ x ∈ S, G x = Maximum 4 x := by
    intro x hx
    have hterm : |base x - prescribedJet z g o x| ≤ D := by
      change |base x - prescribedJet z g o x| ≤
        ∑ y in S, |base y - prescribedJet z g o y|
      exact Finset.single_le_sum
        (fun y _ => abs_nonneg (base y - prescribedJet z g o y)) hx
    have hpen : |base x - prescribedJet z g o x| ≤ jetPenalty w b M x := by
      apply jetPenalty_margin (D := |base x - prescribedJet z g o x|) w b M hM0
      · dsimp only [M]
        nlinarith
      · exact hsep x hx
    change jetClamp (base x) (prescribedJet z g o x) (jetPenalty w b M x) = _
    rw [jetClamp_of_abs_sub_le (jetPenalty_nonneg w b M hM0 x) hpen,
      hbase x hx]
  have hlocalPenalty := eventually_jetPenalty_eq_zero w b M z hprobe0
  have hlocal : ∀ᶠ x in nhds z, G x = prescribedJet z g o x := by
    filter_upwards [hlocalPenalty] with x hx
    change jetClamp (base x) (prescribedJet z g o x) (jetPenalty w b M x) = _
    rw [hx, jetClamp_zero]
  have hGderiv : HasFDerivAt G (jetInputGradientCLM g) z :=
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal
  refine ⟨w, b, M, G, hprobe0, hfit, hlocal, ?_, hGderiv⟩
  rw [hlocal.self_of_nhds, prescribedJet_self]

/-- Specialization to the explicit lower-threshold MAX4 interpolant.  This is
still a semantic CPWL expression; network compilation is a separate theorem. -/
theorem exists_semantic_offsample_max4_jet
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (o : ℝ) (g : Point 4) :
    ∃ (G : Point 4 → ℝ),
      (∀ x ∈ S, G x = Maximum 4 x) ∧
      (∀ᶠ x in nhds z, G x = prescribedJet z g o x) ∧
      G z = o ∧
      HasFDerivAt G (jetInputGradientCLM g) z := by
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold S
  obtain ⟨w, b, M, G, _, hfit, hlocal, hvalue, hderiv⟩ :=
    semantic_offsample_jet_clamp S z hzS
      (fun x => (lowerThresholdMax63 L).eval x)
      (fun x hx => lowerThresholdMax63_eval_of_lower_bounds L x
        (hL x hx).1 (hL x hx).2) o g
  exact ⟨G, hfit, hlocal, hvalue, hderiv⟩
#check @semantic_offsample_jet_clamp
#check @exists_semantic_offsample_max4_jet
#print axioms semantic_offsample_jet_clamp
#print axioms exists_semantic_offsample_max4_jet

end MaxCaterpillar.FiniteSampleFiber
