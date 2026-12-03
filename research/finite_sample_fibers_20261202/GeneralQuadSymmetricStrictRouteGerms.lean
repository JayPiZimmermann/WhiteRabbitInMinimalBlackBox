import research.finite_sample_fibers_20261202.GeneralQuadSymmetricCappedRampCore
import Mathlib.Tactic

/-!
# Strict sample routes give exact local germs

The symmetric capped-ramp construction reaches a sampled point through one
of two strict routed cells.  This file turns the strict inequalities for
either cell into exact carrier and correction-cutoff germs.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier
open SymmetricCompiler

private theorem continuous_symmetric_height (z g : Point 4) :
    Continuous (height z g) := by
  unfold height
  exact continuous_const.add
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).sub continuous_const))

private theorem continuous_signed_pair_probe
    (C : ℝ) (w : Point 4) (b : ℝ) :
    Continuous (signedPairProbe C w b) := by
  exact (continuous_const.mul
    ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_jetProbe w b)

/-- In the strict left route, coordinate one is retained.  The carrier and
the disabled correction head remain exact on a whole neighborhood. -/
theorem symmetric_leftStrict_eventually_route
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4)
    (hb : 0 < x 1 - L)
    (hover : x 1 - L + 1 <
      symmetricRampU (x 1 - L) (height z g x)
        (M * signedPairProbe C w b x))
    (hv0 : symmetricRampV (x 0 - L) (height z g x)
      (M * signedPairProbe C w b x) < 0)
    (hva : symmetricRampV (x 0 - L) (height z g x)
      (M * signedPairProbe C w b x) < x 0 - L) :
    pairA L M C w b z g =ᶠ[nhds x] (fun y => y 1 - L) ∧
      (fun y => relu (1 - gate L M C w b z g y)) =ᶠ[nhds x]
        (fun _ => 0) := by
  let a : Point 4 → ℝ := fun y => y 0 - L
  let k : Point 4 → ℝ := fun y => y 1 - L
  let h : Point 4 → ℝ := height z g
  let Q : Point 4 → ℝ := fun y => M * signedPairProbe C w b y
  let u : Point 4 → ℝ := fun y => symmetricRampU (k y) (h y) (Q y)
  let v : Point 4 → ℝ := fun y => symmetricRampV (a y) (h y) (Q y)
  have hacont : Continuous a := (continuous_apply 0).sub continuous_const
  have hkcont : Continuous k := (continuous_apply 1).sub continuous_const
  have hhcont : Continuous h := continuous_symmetric_height z g
  have hQcont : Continuous Q :=
    continuous_const.mul (continuous_signed_pair_probe C w b)
  have hucont : Continuous u := by
    change Continuous (fun y => symmetricRampU (k y) (h y) (Q y))
    unfold symmetricRampU
    exact ((hkcont.add hhcont).div_const 2).sub hQcont
  have hvcont : Continuous v := by
    change Continuous (fun y => symmetricRampV (a y) (h y) (Q y))
    unfold symmetricRampV
    exact ((hacont.add hhcont).div_const 2).add hQcont
  have heb : ∀ᶠ y in nhds x, 0 < k y :=
    continuousAt_const.eventually_lt hkcont.continuousAt hb
  have heover : ∀ᶠ y in nhds x, k y + 1 < u y :=
    (hkcont.add continuous_const).continuousAt.eventually_lt
      hucont.continuousAt hover
  have hev0 : ∀ᶠ y in nhds x, v y < 0 :=
    hvcont.continuousAt.eventually_lt continuousAt_const hv0
  have heva : ∀ᶠ y in nhds x, v y < a y :=
    hvcont.continuousAt.eventually_lt hacont.continuousAt hva
  have hboth : ∀ᶠ y in nhds x,
      pairA L M C w b z g y = y 1 - L ∧
      relu (1 - gate L M C w b z g y) = 0 := by
    filter_upwards [heb, heover, hev0, heva] with y hyb hyover hyv0 hyva
    have hm := symmetricRamp_first_mode
      (a := a y) (b := k y) (h := h y) (Q := Q y)
      hyb.le (by linarith) hyv0.le hyva.le
    constructor
    · change symmetricRampPair (a y) (k y) (h y) (Q y) = y 1 - L
      simpa only [k] using hm.1
    · change relu (1 - symmetricRampGate (a y) (k y) (h y) (Q y)) = 0
      rw [hm.2, relu_of_nonpos (by linarith)]
  exact ⟨hboth.mono fun _ hy => hy.1, hboth.mono fun _ hy => hy.2⟩

/-- In the strict right route, coordinate zero is retained. -/
theorem symmetric_rightStrict_eventually_route
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4)
    (ha : 0 < x 0 - L)
    (hover : x 0 - L + 1 <
      symmetricRampV (x 0 - L) (height z g x)
        (M * signedPairProbe C w b x))
    (hu0 : symmetricRampU (x 1 - L) (height z g x)
      (M * signedPairProbe C w b x) < 0)
    (hub : symmetricRampU (x 1 - L) (height z g x)
      (M * signedPairProbe C w b x) < x 1 - L) :
    pairA L M C w b z g =ᶠ[nhds x] (fun y => y 0 - L) ∧
      (fun y => relu (1 - gate L M C w b z g y)) =ᶠ[nhds x]
        (fun _ => 0) := by
  let a : Point 4 → ℝ := fun y => y 0 - L
  let k : Point 4 → ℝ := fun y => y 1 - L
  let h : Point 4 → ℝ := height z g
  let Q : Point 4 → ℝ := fun y => M * signedPairProbe C w b y
  let u : Point 4 → ℝ := fun y => symmetricRampU (k y) (h y) (Q y)
  let v : Point 4 → ℝ := fun y => symmetricRampV (a y) (h y) (Q y)
  have hacont : Continuous a := (continuous_apply 0).sub continuous_const
  have hkcont : Continuous k := (continuous_apply 1).sub continuous_const
  have hhcont : Continuous h := continuous_symmetric_height z g
  have hQcont : Continuous Q :=
    continuous_const.mul (continuous_signed_pair_probe C w b)
  have hucont : Continuous u := by
    change Continuous (fun y => symmetricRampU (k y) (h y) (Q y))
    unfold symmetricRampU
    exact ((hkcont.add hhcont).div_const 2).sub hQcont
  have hvcont : Continuous v := by
    change Continuous (fun y => symmetricRampV (a y) (h y) (Q y))
    unfold symmetricRampV
    exact ((hacont.add hhcont).div_const 2).add hQcont
  have hea : ∀ᶠ y in nhds x, 0 < a y :=
    continuousAt_const.eventually_lt hacont.continuousAt ha
  have heover : ∀ᶠ y in nhds x, a y + 1 < v y :=
    (hacont.add continuous_const).continuousAt.eventually_lt
      hvcont.continuousAt hover
  have heu0 : ∀ᶠ y in nhds x, u y < 0 :=
    hucont.continuousAt.eventually_lt continuousAt_const hu0
  have heub : ∀ᶠ y in nhds x, u y < k y :=
    hucont.continuousAt.eventually_lt hkcont.continuousAt hub
  have hboth : ∀ᶠ y in nhds x,
      pairA L M C w b z g y = y 0 - L ∧
      relu (1 - gate L M C w b z g y) = 0 := by
    filter_upwards [hea, heover, heu0, heub] with y hya hyover hyu0 hyub
    have hm := symmetricRamp_second_mode
      (a := a y) (b := k y) (h := h y) (Q := Q y)
      hya.le (by linarith) hyu0.le hyub.le
    constructor
    · change symmetricRampPair (a y) (k y) (h y) (Q y) = y 0 - L
      simpa only [a] using hm.1
    · change relu (1 - symmetricRampGate (a y) (k y) (h y) (Q y)) = 0
      rw [hm.2, relu_of_nonpos (by linarith)]
  exact ⟨hboth.mono fun _ hy => hy.1, hboth.mono fun _ hy => hy.2⟩

#check @symmetric_leftStrict_eventually_route
#check @symmetric_rightStrict_eventually_route
#print axioms symmetric_leftStrict_eventually_route
#print axioms symmetric_rightStrict_eventually_route

end MaxCaterpillar.FiniteSampleFiber
