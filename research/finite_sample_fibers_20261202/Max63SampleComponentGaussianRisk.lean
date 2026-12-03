import research.finite_sample_fibers_20261202.Max63SamplePath
import research.finite_sample_fibers_20261202.GaussianRiskGeometry
import Mathlib.Tactic

/-!
# Unbounded Gaussian risk in the true-MAX4 sample-germ path component

For every finite MAX4 sample, the path component of the canonical globally
exact `(6,3)` network inside the complete sample-germ fiber has unbounded
standard-Gaussian squared risk.  The witnesses form one explicit localized-hat
line, and every point of that line is joined to `maxFourNet` by the parameter
paths constructed in `Max63SamplePath`.

This is a statement about one path component.  It does not assert that the
whole finite-data fiber is connected.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter MeasureTheory Set Frontier Fiber

/-- The endpoint family installed by the sample-germ path has the same
realization as the previously analyzed localized-hat family. -/
theorem activateHat63_eval_eq_localizedHatMax63
    (L : ℝ) (w : Point 4) (b c : ℝ) (x : Point 4) :
    (activateHat63 L w b c 1).eval x =
      (localizedHatMax63 L w b c).eval x := by
  rw [activateHat63_eval_one, localizedHatMax63_eval]

/-- Hence its standard-Gaussian risk is the same positive-leading quadratic. -/
theorem activateHat63_gaussianRisk_quadratic
    (L : ℝ) (w : Point 4) (b c : ℝ) :
    squaredRisk (standardGaussian 4) (activateHat63 L w b c 1).eval
        (Maximum 4) =
      c ^ 2 * (∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4) +
      (c / 2) *
        (squaredRisk (standardGaussian 4)
            (activateHat63 L w b 1 1).eval (Maximum 4) -
          squaredRisk (standardGaussian 4)
            (activateHat63 L w b (-1) 1).eval (Maximum 4)) +
      squaredRisk (standardGaussian 4)
        (activateHat63 L w b 0 1).eval (Maximum 4) := by
  have h := localizedHatMax63_gaussianRisk_quadratic L w b c
  unfold squaredRisk at h ⊢
  simpa only [activateHat63_eval_eq_localizedHatMax63] using h

/-- With a strict threshold and separator margin fixed once and for all, every
amplitude on the localized-hat line lies in the same sample-germ path component
as the canonical globally exact MAX4 network. -/
theorem maxFour_joined_activateHat63_line
    (S : Finset (Point 4)) (L : ℝ) (w : Point 4) (b : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hsep : ∀ x ∈ S, 1 < |affineProbe w b x|) (c : ℝ) :
    JoinedIn (MaximumSampleGermSet S) maxFourNet
      (activateHat63 L w b c 1) := by
  have hshift : JoinedIn (MaximumSampleGermSet S)
      maxFourNet (shiftedSigned63 L 1) := by
    apply JoinedIn.ofLine (continuous_shiftedSigned63 L).continuousOn
        (shiftedSigned63_zero L) rfl
    rintro _ ⟨t, _, rfl⟩
    exact shiftedSigned63_mem_germs S L t
  exact hshift.trans
    ((shiftedSigned63_joined_eraseFirst S L hL).trans
      ((eraseFirst_joined_eraseSecond S L hL).trans
        ((eraseSecond_joined_installHat S L w b hL).trans
          (installHat_joined_activateHat S L w b c hL hsep))))

/-- Given one unsampled point, the Gaussian risks are unbounded already among
networks joined to true MAX4 inside the complete finite sample-germ fiber. -/
theorem max63_sampleGerm_globalComponent_gaussianRisk_unbounded_of_point
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ c, JoinedIn (MaximumSampleGermSet S) maxFourNet (family c)) ∧
      ¬ BddAbove (Set.range fun c =>
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4)) := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold S
  let L : ℝ := L₀ - 1
  have hL : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL₀ x hx
    constructor <;> dsimp only [L] <;> linarith
  obtain ⟨w₀, b₀, hz, hsep₀⟩ :=
    exists_affine_finite_point_separator S z hzS
  let w : Point 4 := fun i => 2 * w₀ i
  let b : ℝ := 2 * b₀
  have hscale (y : Point 4) :
      affineProbe w b y = 2 * affineProbe w₀ b₀ y := by
    dsimp only [w, b, affineProbe]
    have hsum :
        2 * (∑ i, w₀ i * y i) = ∑ i, 2 * (w₀ i * y i) := by
      simpa only using (Finset.mul_sum (s := Finset.univ)
        (f := fun i : Fin 4 => w₀ i * y i) (b := (2 : ℝ)))
    calc
      (∑ i, 2 * w₀ i * y i) + 2 * b₀ =
          (∑ i, 2 * (w₀ i * y i)) + 2 * b₀ := by
            apply congrArg (fun q : ℝ => q + 2 * b₀)
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * ((∑ i, w₀ i * y i) + b₀) := by
        rw [← hsum]
        ring
  have hz' : affineProbe w b z = 0 := by
    rw [hscale]
    change 2 * ((∑ i, w₀ i * z i) + b₀) = 0
    rw [hz]
    ring
  have hsep : ∀ x ∈ S, 1 < |affineProbe w b x| := by
    intro x hx
    have hs := hsep₀ x hx
    rw [hscale, abs_mul]
    norm_num
    change 1 < 2 * |(∑ i, w₀ i * x i) + b₀|
    linarith
  let family : ℝ → Network 4 6 3 := fun c => activateHat63 L w b c 1
  let A : ℝ := ∫ x, (localizedHat w b x) ^ 2 ∂standardGaussian 4
  let B : ℝ :=
    (squaredRisk (standardGaussian 4) (family 1).eval (Maximum 4) -
      squaredRisk (standardGaussian 4) (family (-1)).eval (Maximum 4)) / 2
  let C : ℝ := squaredRisk (standardGaussian 4) (family 0).eval (Maximum 4)
  have hA : 0 < A := by
    exact integral_localizedHat_sq_pos w b z hz'
  have hrisk : ∀ c,
      squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) =
        A * c ^ 2 + B * c + C := by
    intro c
    have h := activateHat63_gaussianRisk_quadratic L w b c
    dsimp only [family, A, B, C]
    rw [h]
    ring
  refine ⟨family, ?_, ?_⟩
  · intro c
    exact maxFour_joined_activateHat63_line S L w b hL hsep c
  · intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨R, hR, hsub⟩ :=
      positiveQuadratic_sublevel_boundedInterval A B C M hA
    let c : ℝ := R + 1
    have hupper :
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) ≤ M :=
      hM ⟨c, rfl⟩
    have hcsub : A * c ^ 2 + B * c + C ≤ M := by
      rw [← hrisk c]
      exact hupper
    have hcR := hsub c hcsub
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    rw [abs_of_nonneg hc0] at hcR
    dsimp only [c] at hcR
    linarith

/-- Point-free headline: every finite MAX4 sample-germ fiber has unbounded
Gaussian risk in the path component containing the canonical exact network. -/
theorem max63_sampleGerm_globalComponent_gaussianRisk_unbounded
    (S : Finset (Point 4)) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ c, JoinedIn (MaximumSampleGermSet S) maxFourNet (family c)) ∧
      ¬ BddAbove (Set.range fun c =>
        squaredRisk (standardGaussian 4) (family c).eval (Maximum 4)) := by
  obtain ⟨z, hz⟩ := Infinite.exists_not_mem_finset S
  exact max63_sampleGerm_globalComponent_gaussianRisk_unbounded_of_point S z hz

#check @activateHat63_gaussianRisk_quadratic
#check @max63_sampleGerm_globalComponent_gaussianRisk_unbounded_of_point
#check @max63_sampleGerm_globalComponent_gaussianRisk_unbounded
#print axioms activateHat63_gaussianRisk_quadratic
#print axioms max63_sampleGerm_globalComponent_gaussianRisk_unbounded_of_point
#print axioms max63_sampleGerm_globalComponent_gaussianRisk_unbounded

end MaxCaterpillar.FiniteSampleFiber
