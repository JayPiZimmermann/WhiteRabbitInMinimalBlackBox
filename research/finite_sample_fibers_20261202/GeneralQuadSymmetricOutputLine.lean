import research.finite_sample_fibers_20261202.GeneralQuadSymmetricSampleGermPermutation
import MaxCaterpillar.Fiber.Basic
import Mathlib.Tactic

/-!
# An affine output line inside the finite MAX4 fiber

For a tied maximizing query, the symmetric constructor chooses every hidden
parameter independently of the requested query value.  Only the third output
weight changes, with coefficient one.  Thus one physical affine parameter
line remains in the same finite-sample fiber, retains all unique-sample MAX4
germs and a fixed query gradient, while its query value ranges over `ℝ`.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier
open SymmetricCompiler MaxCaterpillar.AffineFeatureCompiler

/-- Physical description of the output-head line.  Five parameter arrays are
constant; in the sixth, only the third output coefficient varies. -/
structure SymmetricOutputLine (S : Finset (Point 4)) (z g : Point 4) where
  anchor : ℝ
  family : ℝ → Network 4 6 3
  fixed_W₁ : ∀ o, (family o).W₁ = (family 0).W₁
  fixed_b₁ : ∀ o, (family o).b₁ = (family 0).b₁
  fixed_W₂ : ∀ o, (family o).W₂ = (family 0).W₂
  fixed_b₂ : ∀ o, (family o).b₂ = (family 0).b₂
  output_weights : ∀ o, (family o).w₃ = ![1, 1, o - anchor - 1]
  fixed_output_bias : ∀ o, (family o).b₃ = (family 0).b₃
  fits : ∀ o, family o ∈ FiniteSampleSet S (Maximum 4)
  uniqueSampleGerms : ∀ o x, x ∈ S → HasUniqueMaximum x →
    (family o).eval =ᶠ[nhds x] Maximum 4
  queryGerm : ∀ o, (family o).eval =ᶠ[nhds z] prescribedJet z g o

namespace SymmetricOutputLine

theorem queryValue {S : Finset (Point 4)} {z g : Point 4}
    (J : SymmetricOutputLine S z g) (o : ℝ) :
    (J.family o).eval z = o := by
  rw [(J.queryGerm o).self_of_nhds, prescribedJet_self]

theorem queryDerivative {S : Finset (Point 4)} {z g : Point 4}
    (J : SymmetricOutputLine S z g) (o : ℝ) :
    HasFDerivAt (J.family o).eval (jetInputGradientCLM g) z :=
  (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq (J.queryGerm o)

/-- The componentwise physical description really is an affine line in the
canonical parameter space. -/
theorem parameters_affine {S : Finset (Point 4)} {z g : Point 4}
    (J : SymmetricOutputLine S z g) (o₀ o₁ t : ℝ) :
    Fiber.networkEquivParameters 4 6 3
        (J.family ((1 - t) * o₀ + t * o₁)) =
      (1 - t) • Fiber.networkEquivParameters 4 6 3 (J.family o₀) +
        t • Fiber.networkEquivParameters 4 6 3 (J.family o₁) := by
  change ((J.family ((1 - t) * o₀ + t * o₁)).W₁,
      (J.family ((1 - t) * o₀ + t * o₁)).b₁,
      (J.family ((1 - t) * o₀ + t * o₁)).W₂,
      (J.family ((1 - t) * o₀ + t * o₁)).b₂,
      (J.family ((1 - t) * o₀ + t * o₁)).w₃,
      (J.family ((1 - t) * o₀ + t * o₁)).b₃) =
    (1 - t) • ((J.family o₀).W₁, (J.family o₀).b₁,
      (J.family o₀).W₂, (J.family o₀).b₂,
      (J.family o₀).w₃, (J.family o₀).b₃) +
    t • ((J.family o₁).W₁, (J.family o₁).b₁,
      (J.family o₁).W₂, (J.family o₁).b₂,
      (J.family o₁).w₃, (J.family o₁).b₃)
  rw [show (J.family ((1 - t) * o₀ + t * o₁)).W₁ =
      (J.family 0).W₁ from J.fixed_W₁ _,
    show (J.family ((1 - t) * o₀ + t * o₁)).b₁ =
      (J.family 0).b₁ from J.fixed_b₁ _,
    show (J.family ((1 - t) * o₀ + t * o₁)).W₂ =
      (J.family 0).W₂ from J.fixed_W₂ _,
    show (J.family ((1 - t) * o₀ + t * o₁)).b₂ =
      (J.family 0).b₂ from J.fixed_b₂ _,
    show (J.family ((1 - t) * o₀ + t * o₁)).w₃ =
      ![1, 1, ((1 - t) * o₀ + t * o₁) - J.anchor - 1] from
        J.output_weights _,
    show (J.family ((1 - t) * o₀ + t * o₁)).b₃ =
      (J.family 0).b₃ from J.fixed_output_bias _,
    J.fixed_W₁ o₀, J.fixed_b₁ o₀, J.fixed_W₂ o₀,
    J.fixed_b₂ o₀, J.output_weights o₀, J.fixed_output_bias o₀,
    J.fixed_W₁ o₁, J.fixed_b₁ o₁, J.fixed_W₂ o₁,
    J.fixed_b₂ o₁, J.output_weights o₁, J.fixed_output_bias o₁]
  apply Prod.ext
  · ext j i
    simp [Fiber.networkEquivParameters]
    ring
  · apply Prod.ext
    · ext j
      simp [Fiber.networkEquivParameters]
      ring
    · apply Prod.ext
      · ext k j
        simp [Fiber.networkEquivParameters]
        ring
      · apply Prod.ext
        · ext k
          simp [Fiber.networkEquivParameters]
          ring
        · apply Prod.ext
          · funext k
            fin_cases k <;> simp [Fiber.networkEquivParameters] <;> ring
          · simp [Fiber.networkEquivParameters]
            ring

end SymmetricOutputLine

/-- Canonical tied-pair output line. -/
theorem exists_symmetricOutputLine_pairMax
    (S : Finset (Point 4)) (z g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ J : SymmetricOutputLine S z g, J.anchor = Maximum 4 z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 2
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have hh := hL₀ x (Finset.mem_insert_of_mem hx)
    dsimp only [L]
    constructor <;> linarith [hh.1, hh.2]
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hT : 1 < z 1 - L := by dsimp only [L]; linarith [hLz.1]
  have hL3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨C, w, b, _hC, hprobeZ, hprobeS⟩ :=
    exists_signedPairProbe S z hzS hz01
  let q : Point 4 → ℝ := signedPairProbe C w b
  let a : Point 4 → ℝ := fun x => x 0 - L
  let k : Point 4 → ℝ := fun x => x 1 - L
  let h : Point 4 → ℝ := height z g
  let F : Point 4 → ℝ := fun x => 2 + |a x| + |k x| + |h x|
  have hq : ∀ x ∈ S, q x ≠ 0 := fun x hx => (hprobeS x hx).1
  obtain ⟨M, _hM, hdom⟩ := exists_scale_abs_lt_mul_abs_finite S q F hq
  let family : ℝ → Network 4 6 3 := fun o => net L M C w b z g o
  have hroute : ∀ x ∈ S,
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 1 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 0 ≤ x 1) ∨
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 0 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 1 ≤ x 0) := by
    intro x hx
    have hFpos : 0 < F x := by dsimp only [F]; positivity
    have hbig : 2 + |a x| + |k x| + |h x| < M * |q x| := by
      have hd := hdom x hx
      rw [abs_of_pos hFpos] at hd
      exact hd
    have hbnds := symmetric_abs_domination_modes
      (a := a x) (b := k x) (h := h x) (B := M * |q x|) hbig
    have hqne := hq x hx
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hQ : M * q x = -(M * |q x|) := by
        rw [abs_of_neg hqneg]
        ring
      have hcarrier : 0 < k x := by
        dsimp only [k]
        exact sub_pos.mpr (hLS x hx).1
      have hu : k x + 1 < symmetricRampU (k x) (h x) (M * q x) := by
        rw [symmetricRampU, hQ]
        linarith [hbnds.1]
      have hv0 : symmetricRampV (a x) (h x) (M * q x) < 0 := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.1
      have hva : symmetricRampV (a x) (h x) (M * q x) < a x := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.2.1
      have hgerm := symmetric_leftStrict_eventually_route
        L M C w b z g x hcarrier hu hv0 hva
      have hdle : x 0 ≤ x 1 := by
        by_contra hn
        have hp : 0 < pairGap01 x := by rw [pairGap01]; linarith
        have hs := (hprobeS x hx).2.1 hp
        dsimp only [q] at hqneg
        linarith
      exact Or.inl ⟨hgerm, hdle⟩
    · have hQ : M * q x = M * |q x| := by rw [abs_of_pos hqpos]
      have hdle : x 1 ≤ x 0 := by
        by_contra hn
        have hp : pairGap01 x < 0 := by rw [pairGap01]; linarith
        have hs := (hprobeS x hx).2.2 hp
        dsimp only [q] at hqpos
        linarith
      have hcarrier : 0 < a x := by
        change 0 < x 0 - L
        exact sub_pos.mpr ((hLS x hx).1.trans_le hdle)
      have hv : a x + 1 < symmetricRampV (a x) (h x) (M * q x) := by
        rw [symmetricRampV, hQ]
        exact hbnds.2.2.2.1
      have hu0 : symmetricRampU (k x) (h x) (M * q x) < 0 := by
        rw [symmetricRampU, hQ]
        exact hbnds.2.2.2.2.1
      have hub : symmetricRampU (k x) (h x) (M * q x) < k x := by
        rw [symmetricRampU, hQ]
        exact hbnds.2.2.2.2.2
      have hgerm := symmetric_rightStrict_eventually_route
        L M C w b z g x hcarrier hv hu0 hub
      exact Or.inr ⟨hgerm, hdle⟩
  have hfit : ∀ o, family o ∈ FiniteSampleSet S (Maximum 4) := by
    intro o x hx
    change (net L M C w b z g o).eval x = Maximum 4 x
    rcases hroute x hx with hleft | hright
    · have hP := hleft.1.1.self_of_nhds
      have hcut := hleft.1.2.self_of_nhds
      change relu (1 - gate L M C w b z g x) = 0 at hcut
      have hA : pairA L M C w b z g x = max (x 0) (x 1) - L := by
        rw [hP, max_eq_right hleft.2]
      have hB := rawJointPairB_eq_max_sub (hLS x hx).2.le
      have hBn : 0 ≤ max (x 2) (x 3) - L := by
        linarith [le_max_right (x 2) (x 3), (hLS x hx).2]
      rw [net_eval, hA, hB, hcut, mul_zero, add_zero,
        relu_of_nonneg hBn, Maximum_four]
      have hm := relu_sub_add
        (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
      rw [max_sub_sub_right] at hm
      rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at hm
      linarith
    · have hP := hright.1.1.self_of_nhds
      have hcut := hright.1.2.self_of_nhds
      change relu (1 - gate L M C w b z g x) = 0 at hcut
      have hA : pairA L M C w b z g x = max (x 0) (x 1) - L := by
        rw [hP, max_eq_left hright.2]
      have hB := rawJointPairB_eq_max_sub (hLS x hx).2.le
      have hBn : 0 ≤ max (x 2) (x 3) - L := by
        linarith [le_max_right (x 2) (x 3), (hLS x hx).2]
      rw [net_eval, hA, hB, hcut, mul_zero, add_zero,
        relu_of_nonneg hBn, Maximum_four]
      have hm := relu_sub_add
        (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
      rw [max_sub_sub_right] at hm
      rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at hm
      linarith
  have hgerms : ∀ o x, x ∈ S → HasUniqueMaximum x →
      (family o).eval =ᶠ[nhds x] Maximum 4 := by
    intro o x hx hmax
    rcases hroute x hx with hleft | hright
    · apply symmetricNet_eventually_eq_maximum_of_routed_pair
        L M C w b z g o x 0 1 (by decide) ?_ hleft.2
        hleft.1.1 hleft.1.2 (hLS x hx).2 hmax
      intro y
      rw [Maximum_four]
      unfold retainedFirstPairMaximum
      ac_rfl
    · apply symmetricNet_eventually_eq_maximum_of_routed_pair
        L M C w b z g o x 1 0 (by decide) ?_ hright.2
        hright.1.1 hright.1.2 (hLS x hx).2 hmax
      intro y
      rw [Maximum_four]
      unfold retainedFirstPairMaximum
      ac_rfl
  have hquery : ∀ o, (family o).eval =ᶠ[nhds z] prescribedJet z g o := by
    intro o
    exact net_eventually_eq_prescribedJet L M C w b z g o
      hprobeZ hz01 hz2 hz3 hT hL3
  let J : SymmetricOutputLine S z g :=
    { anchor := z 0
      family := family
      fixed_W₁ := by intro o; rfl
      fixed_b₁ := by intro o; rfl
      fixed_W₂ := by intro o; rfl
      fixed_b₂ := by intro o; rfl
      output_weights := by intro o; rfl
      fixed_output_bias := by intro o; rfl
      fits := hfit
      uniqueSampleGerms := hgerms
      queryGerm := hquery }
  refine ⟨J, ?_⟩
  dsimp only [J]
  rw [Maximum_four, hz01, max_self]
  exact (max_eq_left (by
    rw [← hz01]
    exact max_le hz2 hz3)).symm

#check @SymmetricOutputLine.queryValue
#check @SymmetricOutputLine.queryDerivative
#check @SymmetricOutputLine.parameters_affine
#check @exists_symmetricOutputLine_pairMax
#print axioms SymmetricOutputLine.parameters_affine
#print axioms exists_symmetricOutputLine_pairMax

end MaxCaterpillar.FiniteSampleFiber
