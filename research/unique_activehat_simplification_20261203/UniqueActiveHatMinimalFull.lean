import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalAlgebra
import research.finite_sample_fibers_20261202.ActiveAffineHatJetUniqueMax
import Mathlib.Tactic

/-!
# Minimal complete unique-query active-hat theorem

This file proves the full unique-maximum branch without importing the
double-maximum feature hat or the at-most-two-maximizer consumer. The core
correction has no extra feature term: it is the `K = 0` affine-hat formula.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueActiveHatMinimal

open BigOperators Filter Frontier

/-- A strict cutoff margin makes the affine hat vanish on a whole
neighborhood of a separated sample. -/
theorem activeAffineHat_eventually_zero
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (x : Point 4)
    (hM : 2 + |affineCorrection a ab x| < M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeAffineHat w b M a ab =ᶠ[nhds x] 0 := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x)]
  have houter :
      3 - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) < 0 := by
    rcases le_total 0 (jetProbe w b x) with hq | hq
    · have hq1 : 1 ≤ jetProbe w b x := by
        simpa [abs_of_nonneg hq] using hsep
      have hmul := mul_le_mul_of_nonneg_left hq1 hM0
      have hraw : 3 < 1 + M * jetProbe w b x +
          affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 - M * jetProbe w b x + affineCorrection a ab x)]
    · have hq1 : 1 ≤ -jetProbe w b x := by
        simpa [abs_of_nonpos hq] using hsep
      have hmul := mul_le_mul_of_nonneg_left hq1 hM0
      have hraw : 3 < 1 - M * jetProbe w b x +
          affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 + M * jetProbe w b x + affineCorrection a ab x)]
  have hcont : Continuous (fun y : Point 4 =>
      3 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y)) := by
    have ha : Continuous (affineCorrection a ab) :=
      (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const
    have hp : Continuous (fun y : Point 4 =>
        1 + M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.add
        (continuous_const.mul (continuous_jetProbe w b))).add ha
    have hm : Continuous (fun y : Point 4 =>
        1 - M * jetProbe w b y + affineCorrection a ab y) :=
      (continuous_const.sub
        (continuous_const.mul (continuous_jetProbe w b))).add ha
    exact (continuous_const.sub (continuous_relu.comp hp)).sub
      (continuous_relu.comp hm)
  have hev : ∀ᶠ y in nhds x,
      3 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y) < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const houter
  filter_upwards [hev] with y hy
  rw [activeAffineHat, relu_of_nonpos hy.le]
  rfl

/-- Strict lower thresholds make the four-neuron pair tree equal MAX4 on a
whole neighborhood, including at tied sample points. -/
theorem lowerThresholdMax63_eventually_maximum
    (L : ℝ) (x : Point 4) (h1 : L < x 1) (h3 : L < x 3) :
    (lowerThresholdMax63 L).eval =ᶠ[nhds x] Maximum 4 := by
  have he1 : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1
  have he3 : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3
  filter_upwards [he1, he3] with y hy1 hy3
  exact lowerThresholdMax63_eval_of_lower_bounds L y hy1.le hy3.le

/-- Complete canonical-coordinate constructor. -/
theorem exists_coordZeroUniqueMax_full_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  let c : ℝ := o - z 0
  have hc : c ≠ 0 := by
    dsimp only [c]
    rw [← hmaxz]
    exact sub_ne_zero.mpr ho
  let a : Point 4 := activeAffineHatSlope c g
  let ab : ℝ := activeAffineHatBias c g z
  obtain ⟨L0, hL0⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L0 - 1
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL0 x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL0 z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 3 + ∑ x in S, |affineCorrection a ab x|
  let net : Network 4 6 3 := activeAffineHat63Net L w b M a ab c
  have hsample : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hterm : |affineCorrection a ab x| ≤
        ∑ y in S, |affineCorrection a ab y| :=
      Finset.single_le_sum
        (fun y _ => abs_nonneg (affineCorrection a ab y)) hx
    have hstrict : 2 + |affineCorrection a ab x| < M := by
      dsimp only [M]
      linarith
    have hhat := activeAffineHat_eventually_zero
      w b M a ab x hstrict (hmargin' x hx)
    have hbase := lowerThresholdMax63_eventually_maximum
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhat] with y hby hhy
    change activeAffineHat w b M a ab y = 0 at hhy
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hby, hhy, mul_zero, add_zero]
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact (hsample x hx).self_of_nhds
  have hbase := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hLz1 hLz3
  have hhat := eventually_coordZero_add_activeAffineHat_eq_prescribedJet
    c hc z g w b M hcenter'
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhat] with x hbx hhx
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hbx]
    change x 0 + c * activeAffineHat w b M a ab x = prescribedJet z g o x
    have hvalue : z 0 + c = o := by dsimp only [c]; ring
    simpa only [a, ab, hvalue] using hhx
  refine ⟨net, hfit, hsample, hlocal, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

/-- Permuting a sample germ back preserves its complete local MAX4 equality. -/
theorem permuteInputs_preserves_sample_germ
    (base : Network 4 6 3) (p : Equiv.Perm (Fin 4)) (x : Point 4)
    (hbase : base.eval =ᶠ[nhds (permutePoint p x)] Maximum 4) :
    (Fiber.permuteInputs base p).eval =ᶠ[nhds x] Maximum 4 := by
  have hperm : Tendsto (permutePoint p) (nhds x)
      (nhds (permutePoint p x)) :=
    (permutePoint_hasFDerivAt p x).continuousAt
  filter_upwards [hperm.eventually hbase] with y hy
  rw [Fiber.permuteInputs_eval]
  change base.eval (permutePoint p y) = Maximum 4 y
  rw [hy]
  exact Fiber.maximum_permute p.symm y

/-- Minimal complete unique-query theorem. -/
theorem exists_uniqueMaximum_full_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_coordZero_uniqueMaximum z hmax
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  let g' : Point 4 := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa only [hmaxeq] using ho
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_full_sample_germs
      S' z' hzS' hp1 hp2 hp3 o ho' g'
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hgerms' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    exact permuteInputs_preserves_sample_germ base p x
      (hgerms (permutePoint p x) hmem)
  have hlocal' : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually hlocal] with x hx
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    change base.eval (permutePoint p x) = prescribedJet z g o x
    rw [hx]
    unfold prescribedJet
    simp only [permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun i => g i * (x i - z i))
  have hvalue' : net.eval z = o := by
    rw [hlocal'.self_of_nhds, prescribedJet_self]
  have hderiv' : HasFDerivAt net.eval (jetInputGradientCLM g) z :=
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal'
  exact ⟨net, hfit', hgerms', hlocal', hvalue', hderiv'⟩

#check @exists_coordZeroUniqueMax_full_sample_germs
#check @exists_uniqueMaximum_full_sample_germs

#print axioms exists_coordZeroUniqueMax_full_sample_germs
#print axioms exists_uniqueMaximum_full_sample_germs

end MaxCaterpillar.FiniteSampleFiber.UniqueActiveHatMinimal
