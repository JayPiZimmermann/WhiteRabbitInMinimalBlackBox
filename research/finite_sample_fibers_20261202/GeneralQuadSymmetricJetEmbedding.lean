import research.finite_sample_fibers_20261202.GeneralQuadSymmetricOutputLine
import Mathlib.Tactic

/-!
# A five-dimensional embedded jet family in one finite MAX4 fiber

At a tied maximizing query, the symmetric physical constructor simultaneously
varies all four query-gradient coordinates and the query value.  A continuous
sample-dependent scale keeps the correction head inactive at the finite
sample.  Two first-hidden-layer rows recover the gradient, and one output
weight recovers the value, giving a continuous left inverse.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier
open SymmetricCompiler MaxCaterpillar.AffineFeatureCompiler

def symmetricJetTerm (L C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  2 + |x 0 - L| + |x 1 - L| + |height z g x|

def symmetricJetScale (S : Finset (Point 4))
    (L C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) : ℝ :=
  1 + ∑ x in S,
    symmetricJetTerm L C w b z g x / |signedPairProbe C w b x|

theorem symmetricJetTerm_pos
    (L C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) :
    0 < symmetricJetTerm L C w b z g x := by
  unfold symmetricJetTerm
  positivity

theorem symmetricJetScale_domination
    (S : Finset (Point 4)) (L C : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4)
    (hq : ∀ x ∈ S, signedPairProbe C w b x ≠ 0) :
    ∀ x ∈ S,
      symmetricJetTerm L C w b z g x <
        symmetricJetScale S L C w b z g * |signedPairProbe C w b x| := by
  intro x hx
  have habs : 0 < |signedPairProbe C w b x| := abs_pos.mpr (hq x hx)
  have hnonneg : ∀ y ∈ S,
      0 ≤ symmetricJetTerm L C w b z g y /
        |signedPairProbe C w b y| := by
    intro y hy
    exact div_nonneg (symmetricJetTerm_pos L C w b z g y).le (abs_nonneg _)
  have hle : symmetricJetTerm L C w b z g x /
        |signedPairProbe C w b x| ≤
      ∑ y in S, symmetricJetTerm L C w b z g y /
        |signedPairProbe C w b y| := by
    exact Finset.single_le_sum (fun y hy => hnonneg y hy) hx
  have hlt : symmetricJetTerm L C w b z g x /
        |signedPairProbe C w b x| < symmetricJetScale S L C w b z g := by
    unfold symmetricJetScale
    linarith
  exact (div_lt_iff habs).mp hlt

theorem continuous_symmetricJetTerm
    (L C : ℝ) (w : Point 4) (b : ℝ) (z x : Point 4) :
    Continuous (fun g : Point 4 => symmetricJetTerm L C w b z g x) := by
  have hslope : ∀ i : Fin 4,
      Continuous (fun g : Point 4 => SymmetricCompiler.slope g i) := by
    intro i
    fin_cases i <;> simp [SymmetricCompiler.slope] <;> continuity
  have hh : Continuous (fun g : Point 4 => height z g x) := by
    unfold height
    exact continuous_const.add (continuous_finset_sum _ fun i _ =>
      (hslope i).mul continuous_const)
  unfold symmetricJetTerm
  exact continuous_const.add continuous_const |>.add continuous_const |>.add hh.abs

theorem continuous_symmetricJetScale
    (S : Finset (Point 4)) (L C : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Continuous (symmetricJetScale S L C w b z) := by
  unfold symmetricJetScale
  exact continuous_const.add (continuous_finset_sum _ fun x _ =>
    (continuous_symmetricJetTerm L C w b z x).div_const _)

def symmetricJetFamily (S : Finset (Point 4))
    (L C : ℝ) (w : Point 4) (b : ℝ) (z : Point 4)
    (p : Point 4 × ℝ) : Network 4 6 3 :=
  net L (symmetricJetScale S L C w b z p.1) C w b z p.1 p.2

def recoverSymmetricJet (z : Point 4) (n : Network 4 6 3) :
    Point 4 × ℝ :=
  (fun i => n.W₁ 0 i + n.W₁ 2 i, n.w₃ 2 + z 0 + 1)

theorem recoverSymmetricJet_net
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ) :
    recoverSymmetricJet z (net L M C w b z g o) = (g, o) := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      norm_num [Fin.ext_iff, recoverSymmetricJet, net, compile, firstFeatures, uFeature,
        vFeature, add, sub, smul, bFeature, aFeature, coord, const,
        heightFeature, SymmetricCompiler.slope, probeFeature] <;> ring
    all_goals
      apply congrArg g
      apply Fin.ext
      rfl
  · simp [recoverSymmetricJet, net, compile]
    ring

theorem recoverSymmetricJet_family
    (S : Finset (Point 4)) (L C : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Function.LeftInverse (recoverSymmetricJet z)
      (symmetricJetFamily S L C w b z) := by
  intro p
  exact recoverSymmetricJet_net L
    (symmetricJetScale S L C w b z p.1) C w b z p.1 p.2

theorem continuous_recoverSymmetricJet (z : Point 4) :
    Continuous (recoverSymmetricJet z) := by
  apply Continuous.prod_mk
  · exact continuous_pi fun i =>
      (((continuous_apply i).comp
        ((continuous_apply (0 : Fin 6)).comp Fiber.continuous_W₁)).add
      ((continuous_apply i).comp
        ((continuous_apply (2 : Fin 6)).comp Fiber.continuous_W₁)))
  · exact ((((continuous_apply (2 : Fin 3)).comp Fiber.continuous_w₃).add
      continuous_const).add continuous_const)

set_option maxHeartbeats 800000 in
theorem continuous_symmetricJetFamily
    (S : Finset (Point 4)) (L C : ℝ) (w : Point 4) (b : ℝ)
    (z : Point 4) :
    Continuous (symmetricJetFamily S L C w b z) := by
  have hM : Continuous (fun p : Point 4 × ℝ =>
      symmetricJetScale S L C w b z p.1) :=
    (continuous_symmetricJetScale S L C w b z).comp continuous_fst
  have hslope : ∀ i : Fin 4,
      Continuous (fun p : Point 4 × ℝ =>
        SymmetricCompiler.slope p.1 i) := by
    intro i
    fin_cases i
    · simpa [SymmetricCompiler.slope] using
        (((continuous_apply (0 : Fin 4)).comp continuous_fst).sub
          continuous_const)
    · simpa [SymmetricCompiler.slope] using
        (((continuous_apply (1 : Fin 4)).comp continuous_fst).sub
          continuous_const)
    · simpa [SymmetricCompiler.slope] using
        ((continuous_apply (2 : Fin 4)).comp continuous_fst)
    · simpa [SymmetricCompiler.slope] using
        ((continuous_apply (3 : Fin 4)).comp continuous_fst)
  have hheightBias : Continuous (fun p : Point 4 × ℝ =>
      (heightFeature z p.1).bias) := by
    simp only [heightFeature]
    exact continuous_const.sub (continuous_finset_sum _ fun i _ =>
      (hslope i).mul continuous_const)
  have huWeight : ∀ i : Fin 4, Continuous (fun p : Point 4 × ℝ =>
      (uFeature L (symmetricJetScale S L C w b z p.1)
        C w b z p.1).weight i) := by
    intro i
    simp only [uFeature, sub, smul, add]
    exact (continuous_const.mul (continuous_const.add (hslope i))).sub
      (hM.mul continuous_const)
  have hvWeight : ∀ i : Fin 4, Continuous (fun p : Point 4 × ℝ =>
      (vFeature L (symmetricJetScale S L C w b z p.1)
        C w b z p.1).weight i) := by
    intro i
    simp only [vFeature, add, smul]
    exact (continuous_const.mul (continuous_const.add (hslope i))).add
      (hM.mul continuous_const)
  have huBias : Continuous (fun p : Point 4 × ℝ =>
      (uFeature L (symmetricJetScale S L C w b z p.1)
        C w b z p.1).bias) := by
    simp only [uFeature, sub, smul, add]
    exact (continuous_const.mul (continuous_const.add hheightBias)).sub
      (hM.mul continuous_const)
  have hvBias : Continuous (fun p : Point 4 × ℝ =>
      (vFeature L (symmetricJetScale S L C w b z p.1)
        C w b z p.1).bias) := by
    simp only [vFeature, add, smul]
    exact (continuous_const.mul (continuous_const.add hheightBias)).add
      (hM.mul continuous_const)
  rw [Fiber.continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    fin_cases j
    · simpa [symmetricJetFamily, net, compile, firstFeatures] using huWeight i
    · simpa [symmetricJetFamily, net, compile, firstFeatures, sub] using
        (huWeight i).sub continuous_const
    · simpa [symmetricJetFamily, net, compile, firstFeatures] using hvWeight i
    · simpa [symmetricJetFamily, net, compile, firstFeatures, sub] using
        (hvWeight i).sub continuous_const
    · continuity
    · continuity
  · apply continuous_pi
    intro j
    fin_cases j
    · simpa [symmetricJetFamily, net, compile, firstFeatures] using huBias
    · simpa [symmetricJetFamily, net, compile, firstFeatures, sub] using
        huBias.sub continuous_const
    · simpa [symmetricJetFamily, net, compile, firstFeatures] using hvBias
    · simpa [symmetricJetFamily, net, compile, firstFeatures, sub] using
        hvBias.sub continuous_const
    · continuity
    · continuity
  · continuity
  · continuity
  · apply continuous_pi
    intro k
    fin_cases k <;> simp [symmetricJetFamily, net, compile] <;> continuity
  · continuity

/-- A concrete embedded copy of all query jets inside one fixed finite-sample
fiber.  The family carries an explicit continuous left inverse, so
`isEmbedding` is a genuine topological embedding statement in physical
network parameter space. -/
structure SymmetricJetEmbeddedFamily
    (S : Finset (Point 4)) (z : Point 4) where
  family : Point 4 × ℝ → Network 4 6 3
  recover : Network 4 6 3 → Point 4 × ℝ
  continuous_family : Continuous family
  continuous_recover : Continuous recover
  leftInverse : Function.LeftInverse recover family
  isEmbedding : Embedding family
  fits : ∀ p, family p ∈ FiniteSampleSet S (Maximum 4)
  uniqueSampleGerms : ∀ p x, x ∈ S → HasUniqueMaximum x →
    (family p).eval =ᶠ[nhds x] Maximum 4
  queryGerm : ∀ p,
    (family p).eval =ᶠ[nhds z] prescribedJet z p.1 p.2

/-- The exact sample and unique-sample-germ compiler for one scale and
gradient.  This is the semantic ingredient used pointwise by the embedded
family. -/
theorem symmetric_net_fits_and_preserves_unique_sample_germs_of_domination
    (S : Finset (Point 4)) (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g : Point 4)
    (hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hprobeS : ∀ x ∈ S,
      signedPairProbe C w b x ≠ 0 ∧
      (0 < pairGap01 x → 0 < signedPairProbe C w b x) ∧
      (pairGap01 x < 0 → signedPairProbe C w b x < 0))
    (hdom : ∀ x ∈ S,
      symmetricJetTerm L C w b z g x < M * |signedPairProbe C w b x|) :
    ∀ o,
      net L M C w b z g o ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        (net L M C w b z g o).eval =ᶠ[nhds x] Maximum 4) := by
  let q : Point 4 → ℝ := signedPairProbe C w b
  let a : Point 4 → ℝ := fun x => x 0 - L
  let k : Point 4 → ℝ := fun x => x 1 - L
  let h : Point 4 → ℝ := height z g
  have hroute : ∀ x ∈ S,
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 1 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 0 ≤ x 1) ∨
      (((pairA L M C w b z g =ᶠ[nhds x] (fun y => y 0 - L)) ∧
          ((fun y => relu (1 - gate L M C w b z g y))
            =ᶠ[nhds x] (fun _ => 0))) ∧ x 1 ≤ x 0) := by
    intro x hx
    have hbig : 2 + |a x| + |k x| + |h x| < M * |q x| := by
      simpa [symmetricJetTerm, a, k, h, q] using hdom x hx
    have hbnds := symmetric_abs_domination_modes
      (a := a x) (b := k x) (h := h x) (B := M * |q x|) hbig
    have hqne : q x ≠ 0 := (hprobeS x hx).1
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
  intro o
  constructor
  · intro x hx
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
  · intro x hx hmax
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

/-- Canonical tied-pair five-dimensional embedding.  The finite sample is
arbitrary and may contain ties; germ preservation is asserted at its unique
MAX4 points. -/
theorem exists_symmetricJetEmbeddedFamily_pairMax
    (S : Finset (Point 4)) (z : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    Nonempty (SymmetricJetEmbeddedFamily S z) := by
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
  let family : Point 4 × ℝ → Network 4 6 3 :=
    symmetricJetFamily S L C w b z
  let recover : Network 4 6 3 → Point 4 × ℝ := recoverSymmetricJet z
  have hcontinuous : Continuous family :=
    continuous_symmetricJetFamily S L C w b z
  have hrecover : Continuous recover := continuous_recoverSymmetricJet z
  have hinverse : Function.LeftInverse recover family :=
    recoverSymmetricJet_family S L C w b z
  have hembedding : Embedding family :=
    hinverse.embedding hrecover hcontinuous
  have hsemantics : ∀ p,
      family p ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, HasUniqueMaximum x →
        (family p).eval =ᶠ[nhds x] Maximum 4) := by
    intro p
    apply symmetric_net_fits_and_preserves_unique_sample_germs_of_domination
      S L (symmetricJetScale S L C w b z p.1) C w b z p.1 hLS hprobeS
    exact symmetricJetScale_domination S L C w b z p.1
      (fun x hx => (hprobeS x hx).1)
  have hquery : ∀ p,
      (family p).eval =ᶠ[nhds z] prescribedJet z p.1 p.2 := by
    intro p
    exact net_eventually_eq_prescribedJet L
      (symmetricJetScale S L C w b z p.1) C w b z p.1 p.2
      hprobeZ hz01 hz2 hz3 hT hL3
  let J : SymmetricJetEmbeddedFamily S z :=
    { family := family
      recover := recover
      continuous_family := hcontinuous
      continuous_recover := hrecover
      leftInverse := hinverse
      isEmbedding := hembedding
      fits := fun p => (hsemantics p).1
      uniqueSampleGerms := fun p => (hsemantics p).2
      queryGerm := hquery }
  exact ⟨J⟩

#check @symmetricJetScale_domination
#check @recoverSymmetricJet_net
#check @symmetric_net_fits_and_preserves_unique_sample_germs_of_domination
#check @exists_symmetricJetEmbeddedFamily_pairMax
#print axioms symmetricJetScale_domination
#print axioms recoverSymmetricJet_net
#print axioms continuous_symmetricJetFamily
#print axioms exists_symmetricJetEmbeddedFamily_pairMax

end MaxCaterpillar.FiniteSampleFiber
