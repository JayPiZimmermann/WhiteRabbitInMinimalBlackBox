import research.finite_sample_fibers_20261202.Max63LocalizedHat
import research.finite_sample_fibers_20261202.FinitePointSeparator
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# A path from the global MAX4 network to an arbitrary bad finite-data prediction

For every finite MAX4 sample and every unsampled query, this file constructs
an explicit finite concatenation of continuous parameter lines inside the
same biased `(6,3)` sample fiber.  The path starts at the canonical global
MAX4 network and ends at a localized-hat interpolant with any prescribed
query value.  Every stage actually preserves the full MAX4 germ near every
sample point.

This is one explicit path.  It does not assert that the complete finite-data
fiber is path connected.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier Set Fiber

/-- Networks agreeing with MAX4 on a neighborhood of every point of `S`. -/
def MaximumSampleGermSet (S : Finset (Point 4)) : Set (Network 4 6 3) :=
  {net | ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4}

/-- Shift both signed carriers by `tL`.  This remains a global MAX4 network:
`relu(x-tL)-relu(-x+tL)+tL=x`. -/
noncomputable def shiftedSigned63 (L t : ℝ) : Network 4 6 3 where
  W₁ := maxFourNet.W₁
  b₁ := ![0, 0, -t * L, t * L, -t * L, t * L]
  W₂ := maxFourNet.W₂
  b₂ := 0
  w₃ := maxFourNet.w₃
  b₃ := t * L

theorem shiftedSigned63_zero (L : ℝ) : shiftedSigned63 L 0 = maxFourNet := by
  simp [shiftedSigned63, maxFourNet]

theorem shiftedSigned63_eval (L t : ℝ) (x : Point 4) :
    (shiftedSigned63 L t).eval x = Maximum 4 x := by
  simp only [Network.eval, shiftedSigned63, maxFourNet, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply, one_mul, neg_mul, zero_mul, add_zero,
    zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [Maximum_four, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  let A : ℝ := relu (x 0 - x 1) +
    (relu (x 1 - t * L) - relu (-x 1 + t * L))
  let B : ℝ := relu (x 2 - x 3) +
    (relu (x 3 - t * L) - relu (-x 3 + t * L))
  have h1 : relu (x 1 - t * L) - relu (-x 1 + t * L) = x 1 - t * L := by
    convert relu_sub_relu_neg (x 1 - t * L) using 1
    all_goals ring
  have h3 : relu (x 3 - t * L) - relu (-x 3 + t * L) = x 3 - t * L := by
    convert relu_sub_relu_neg (x 3 - t * L) using 1
    all_goals ring
  have hA : A = max (x 0) (x 1) - t * L := by
    have h := relu_sub_add (x 1) (x 0)
    rw [max_comm] at h
    dsimp only [A]
    linarith
  have hB : B = max (x 2) (x 3) - t * L := by
    have h := relu_sub_add (x 3) (x 2)
    rw [max_comm] at h
    dsimp only [B]
    linarith
  have epos :
      relu (relu (x 2 + -x 3) +
        (relu (x 3 + -(t * L)) + -relu (-x 3 + t * L))) = relu B := by
    congr 1
  have eneg :
      relu (-relu (x 2 + -x 3) +
        (-relu (x 3 + -(t * L)) + relu (-x 3 + t * L))) = relu (-B) := by
    congr 1
    dsimp only [B]
    ring
  have ecompare :
      relu (relu (x 0 + -x 1) +
        (-relu (x 2 + -x 3) +
          (relu (x 1 + -(t * L)) +
            (-relu (-x 1 + t * L) +
              (-relu (x 3 + -(t * L)) + relu (-x 3 + t * L)))))) =
        relu (A - B) := by
    congr 1
    dsimp only [A, B]
    ring
  rw [epos, eneg, ecompare]
  have hsigned := relu_sub_relu_neg B
  have hmax :
      relu ((max (x 0) (x 1) - t * L) -
          (max (x 2) (x 3) - t * L)) +
        (max (x 2) (x 3) - t * L) =
          max (max (x 0) (x 1)) (max (x 2) (x 3)) - t * L := by
    rw [relu_sub_add, max_comm, max_sub_sub_right]
  rw [hB] at hsigned
  rw [hA, hB]
  linarith [hmax, hsigned]

theorem continuous_shiftedSigned63 (L : ℝ) : Continuous (shiftedSigned63 L) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, ?_, continuous_const, continuous_const,
    continuous_const, continuous_id.mul continuous_const⟩
  exact continuous_pi fun j => by fin_cases j <;> simp [shiftedSigned63] <;> continuity

/-- Switch off the two negative carrier features in every second-hidden-layer
row.  They are already inactive near the finite sample. -/
noncomputable def eraseNegativeFirst63 (L t : ℝ) : Network 4 6 3 where
  W₁ := maxFourNet.W₁
  b₁ := ![0, 0, -L, L, -L, L]
  W₂ := ![
    ![0, 1, 0, 0, 1, -(1 - t)],
    ![0, -1, 0, 0, -1, 1 - t],
    ![1, -1, 1, -(1 - t), -1, 1 - t]]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := L

theorem eraseNegativeFirst63_zero (L : ℝ) :
    eraseNegativeFirst63 L 0 = shiftedSigned63 L 1 := by
  simp [eraseNegativeFirst63, shiftedSigned63, maxFourNet]

theorem continuous_eraseNegativeFirst63 (L : ℝ) :
    Continuous (eraseNegativeFirst63 L) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, ?_, continuous_const,
    continuous_const, continuous_const⟩
  exact continuous_pi fun k => continuous_pi fun j => by
    fin_cases k <;> fin_cases j <;> simp [eraseNegativeFirst63] <;> continuity

/-- Once the negative first-hidden-layer carriers are erased, switch off the
output weight of the negative second-hidden-layer carrier. -/
noncomputable def eraseNegativeSecond63 (L t : ℝ) : Network 4 6 3 where
  W₁ := (eraseNegativeFirst63 L 1).W₁
  b₁ := (eraseNegativeFirst63 L 1).b₁
  W₂ := (eraseNegativeFirst63 L 1).W₂
  b₂ := 0
  w₃ := ![1, -(1 - t), 1]
  b₃ := L

theorem eraseNegativeSecond63_zero (L : ℝ) :
    eraseNegativeSecond63 L 0 = eraseNegativeFirst63 L 1 := by
  simp [eraseNegativeSecond63, eraseNegativeFirst63]

theorem continuous_eraseNegativeSecond63 (L : ℝ) :
    Continuous (eraseNegativeSecond63 L) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  exact continuous_pi fun k => by fin_cases k <;> simp [eraseNegativeSecond63] <;> continuity

/-- Reprogram the now-unused first-hidden-layer neurons and the zero-readout
second-hidden-layer neuron into a two-sided localized hat. -/
noncomputable def installDormantHat63
    (L : ℝ) (w : Point 4) (b t : ℝ) : Network 4 6 3 where
  W₁ := ![
    ![1, -1, 0, 0], ![0, 0, 1, -1], ![0, 1, 0, 0],
    fun i => (1 - t) * (![0, -1, 0, 0] : Point 4) i + t * w i,
    ![0, 0, 0, 1],
    fun i => (1 - t) * (![0, 0, 0, -1] : Point 4) i - t * w i]
  b₁ := ![0, 0, -L, (1 - t) * L + t * b, -L,
    (1 - t) * L - t * b]
  W₂ := ![
    ![0, 1, 0, 0, 1, 0],
    fun j => (1 - t) * (![0, -1, 0, 0, -1, 0] : Fin 6 → ℝ) j +
      t * (![0, 0, 0, -1, 0, -1] : Fin 6 → ℝ) j,
    ![1, -1, 1, 0, -1, 0]]
  b₂ := ![0, t, 0]
  w₃ := ![1, 0, 1]
  b₃ := L

theorem installDormantHat63_zero (L : ℝ) (w : Point 4) (b : ℝ) :
    installDormantHat63 L w b 0 = eraseNegativeSecond63 L 1 := by
  simp [installDormantHat63, eraseNegativeSecond63,
    eraseNegativeFirst63, maxFourNet]

theorem continuous_installDormantHat63 (L : ℝ) (w : Point 4) (b : ℝ) :
    Continuous (installDormantHat63 L w b) := by
  rw [continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, continuous_const, continuous_const⟩
  · exact continuous_pi fun j => continuous_pi fun i => by
      fin_cases j <;> simp [installDormantHat63] <;> continuity
  · exact continuous_pi fun j => by fin_cases j <;> simp [installDormantHat63] <;> continuity
  · exact continuous_pi fun k => continuous_pi fun j => by
      fin_cases k <;> simp [installDormantHat63] <;> continuity
  · exact continuous_pi fun k => by fin_cases k <;> simp [installDormantHat63] <;> continuity

/-- The final output-weight line activates the installed hat. -/
noncomputable def activateHat63
    (L : ℝ) (w : Point 4) (b c t : ℝ) : Network 4 6 3 where
  W₁ := (installDormantHat63 L w b 1).W₁
  b₁ := (installDormantHat63 L w b 1).b₁
  W₂ := (installDormantHat63 L w b 1).W₂
  b₂ := (installDormantHat63 L w b 1).b₂
  w₃ := ![1, t * c, 1]
  b₃ := L

theorem activateHat63_zero (L : ℝ) (w : Point 4) (b c : ℝ) :
    activateHat63 L w b c 0 = installDormantHat63 L w b 1 := by
  simp [activateHat63, installDormantHat63]

theorem continuous_activateHat63 (L : ℝ) (w : Point 4) (b c : ℝ) :
    Continuous (activateHat63 L w b c) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  exact continuous_pi fun k => by fin_cases k <;> simp [activateHat63] <;> continuity

/-- The fully installed network is the lower-threshold MAX4 core plus a
localized hat. -/
theorem activateHat63_eval
    (L : ℝ) (w : Point 4) (b c t : ℝ) (x : Point 4) :
    (activateHat63 L w b c t).eval x =
      (lowerThresholdMax63 L).eval x +
        (t * c) * relu (1 - |affineProbe w b x|) := by
  have hsum : (∑ i, -w i * x i) + -b = -affineProbe w b x := by
    simp only [affineProbe, neg_mul, Finset.sum_neg_distrib]
    ring
  have hhat : relu (-relu (affineProbe w b x) +
      -relu (-affineProbe w b x) + 1) = relu (1 - |affineProbe w b x|) := by
    rw [← relu_add_relu_neg_abs]
    congr 1
    ring
  simp only [Network.eval, activateHat63, installDormantHat63,
    lowerThresholdMax63, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply, one_mul, zero_mul, neg_one_mul,
    add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (3 : Fin 4) = Fin.succ 2 from rfl]
  norm_num
  simp only [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have hneg : -(w 0 * x 0) + (-(w 1 * x 1) +
      (-(w 2 * x 2) + -(w 3 * x 3))) + -b =
      -affineProbe w b x := by
    simpa only [neg_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using hsum
  have hpos : w 0 * x 0 + (w 1 * x 1 + (w 2 * x 2 + w 3 * x 3)) + b =
      affineProbe w b x := by
    simp only [affineProbe, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hneg, hpos, hhat]
  ring

theorem activateHat63_eval_one
    (L : ℝ) (w : Point 4) (b c : ℝ) (x : Point 4) :
    (activateHat63 L w b c 1).eval x =
      (lowerThresholdMax63 L).eval x +
        c * relu (1 - |affineProbe w b x|) := by
  simpa using activateHat63_eval L w b c 1 x

/-! The stage-wise germ arguments are intentionally stated through one
strict lower threshold and one strict separator margin. -/

theorem shiftedSigned63_mem_germs (S : Finset (Point 4)) (L t : ℝ) :
    shiftedSigned63 L t ∈ MaximumSampleGermSet S := by
  intro x _
  exact Filter.eventually_of_forall fun y => shiftedSigned63_eval L t y

theorem eraseNegativeFirst63_eventually_eq
    (L t : ℝ) (x : Point 4) (h1 : L < x 1) (h3 : L < x 3) :
    (eraseNegativeFirst63 L t).eval =ᶠ[nhds x] Maximum 4 := by
  have h1ev : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1
  have h3ev : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3
  filter_upwards [h1ev, h3ev] with y hy1 hy3
  simp only [Network.eval, eraseNegativeFirst63, maxFourNet,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, one_mul, neg_mul,
    zero_mul, add_zero, zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (3 : Fin 4) = Fin.succ 2 from rfl]
  norm_num
  simp only [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [relu_of_nonpos (by linarith : -y 1 + L ≤ 0),
    relu_of_nonpos (by linarith : -y 3 + L ≤ 0)]
  simp only [mul_zero, neg_zero, add_zero, sub_zero, zero_add]
  rw [Maximum_four]
  let A : ℝ := relu (y 0 + -y 1) + relu (y 1 + -L)
  let B : ℝ := relu (y 2 + -y 3) + relu (y 3 + -L)
  have hA : A = max (y 0) (y 1) - L := by
    have h := relu_sub_add (y 1) (y 0)
    rw [max_comm] at h
    simp only [sub_eq_add_neg] at h
    dsimp only [A]
    rw [relu_of_nonneg (by linarith : 0 ≤ y 1 + -L)]
    linarith
  have hB : B = max (y 2) (y 3) - L := by
    have h := relu_sub_add (y 3) (y 2)
    rw [max_comm] at h
    simp only [sub_eq_add_neg] at h
    dsimp only [B]
    rw [relu_of_nonneg (by linarith : 0 ≤ y 3 + -L)]
    linarith
  have epos :
      relu (relu (y 2 + -y 3) + relu (y 3 + -L)) = relu B := by
    rfl
  have eneg :
      relu (-relu (y 2 + -y 3) + -relu (y 3 + -L)) = relu (-B) := by
    congr 1
    dsimp only [B]
    ring
  have ecompare :
      relu (relu (y 0 + -y 1) +
        (-relu (y 2 + -y 3) +
          (relu (y 1 + -L) + -relu (y 3 + -L)))) = relu (A - B) := by
    congr 1
    dsimp only [A, B]
    ring
  rw [epos, eneg, ecompare]
  have hsigned := relu_sub_relu_neg B
  have hmax :
      relu ((max (y 0) (y 1) - L) - (max (y 2) (y 3) - L)) +
        (max (y 2) (y 3) - L) =
          max (max (y 0) (y 1)) (max (y 2) (y 3)) - L := by
    rw [relu_sub_add, max_comm, max_sub_sub_right]
  rw [hB] at hsigned
  rw [hA, hB]
  linarith [hmax, hsigned]

theorem eraseNegativeSecond63_eventually_eq
    (L t : ℝ) (x : Point 4) (h1 : L < x 1) (h3 : L < x 3) :
    (eraseNegativeSecond63 L t).eval =ᶠ[nhds x] Maximum 4 := by
  have hcore := eraseNegativeFirst63_eventually_eq L 1 x h1 h3
  filter_upwards [hcore] with y hcorey
  rw [← hcorey]
  simp only [Network.eval, eraseNegativeSecond63, eraseNegativeFirst63,
    maxFourNet, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
    one_mul, neg_mul, zero_mul, add_zero, zero_add,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (3 : Fin 4) = Fin.succ 2 from rfl]
  norm_num
  simp only [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [relu_of_nonpos (by
    linarith [relu_nonneg (y 2 + -y 3), relu_nonneg (y 3 + -L)] :
      -relu (y 2 + -y 3) + -relu (y 3 + -L) ≤ 0)]
  ring

theorem installDormantHat63_eval (L : ℝ) (w : Point 4) (b t : ℝ)
    (x : Point 4) :
    (installDormantHat63 L w b t).eval x =
      (eraseNegativeSecond63 L 1).eval x := by
  simp only [Network.eval, installDormantHat63, eraseNegativeSecond63,
    eraseNegativeFirst63, maxFourNet, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply, one_mul, zero_mul, neg_mul, add_zero,
    zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem activateHat63_eventually_eq
    (L : ℝ) (w : Point 4) (b c t : ℝ) (x : Point 4)
    (h1 : L < x 1) (h3 : L < x 3)
    (hsep : 1 < |affineProbe w b x|) :
    (activateHat63 L w b c t).eval =ᶠ[nhds x] Maximum 4 := by
  have h1ev : ∀ᶠ y in nhds x, L < y 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt h1
  have h3ev : ∀ᶠ y in nhds x, L < y 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt h3
  have hc : Continuous (affineProbe w b) := by
    exact (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  have hsepEv : ∀ᶠ y in nhds x, 1 < |affineProbe w b y| :=
    continuousAt_const.eventually_lt hc.abs.continuousAt hsep
  filter_upwards [h1ev, h3ev, hsepEv] with y hy1 hy3 hsy
  rw [activateHat63_eval,
    relu_of_nonpos (by linarith : 1 - |affineProbe w b y| ≤ 0),
    mul_zero, add_zero]
  exact lowerThresholdMax63_eval_of_lower_bounds L y hy1.le hy3.le

theorem shiftedSigned63_joined_eraseFirst
    (S : Finset (Point 4)) (L : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3) :
    JoinedIn (MaximumSampleGermSet S)
      (shiftedSigned63 L 1) (eraseNegativeFirst63 L 1) := by
  apply JoinedIn.ofLine (continuous_eraseNegativeFirst63 L).continuousOn
      (eraseNegativeFirst63_zero L) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  exact eraseNegativeFirst63_eventually_eq L t x (hL x hx).1 (hL x hx).2

theorem eraseFirst_joined_eraseSecond
    (S : Finset (Point 4)) (L : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3) :
    JoinedIn (MaximumSampleGermSet S)
      (eraseNegativeFirst63 L 1) (eraseNegativeSecond63 L 1) := by
  apply JoinedIn.ofLine (continuous_eraseNegativeSecond63 L).continuousOn
      (eraseNegativeSecond63_zero L) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  exact eraseNegativeSecond63_eventually_eq L t x (hL x hx).1 (hL x hx).2

theorem eraseSecond_joined_installHat
    (S : Finset (Point 4)) (L : ℝ) (w : Point 4) (b : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3) :
    JoinedIn (MaximumSampleGermSet S)
      (eraseNegativeSecond63 L 1) (installDormantHat63 L w b 1) := by
  apply JoinedIn.ofLine (continuous_installDormantHat63 L w b).continuousOn
      (installDormantHat63_zero L w b) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  filter_upwards [eraseNegativeSecond63_eventually_eq L 1 x
    (hL x hx).1 (hL x hx).2] with y hy
  rw [installDormantHat63_eval]
  exact hy

theorem installHat_joined_activateHat
    (S : Finset (Point 4)) (L : ℝ) (w : Point 4) (b c : ℝ)
    (hL : ∀ x ∈ S, L < x 1 ∧ L < x 3)
    (hsep : ∀ x ∈ S, 1 < |affineProbe w b x|) :
    JoinedIn (MaximumSampleGermSet S)
      (installDormantHat63 L w b 1) (activateHat63 L w b c 1) := by
  apply JoinedIn.ofLine (continuous_activateHat63 L w b c).continuousOn
      (activateHat63_zero L w b c) rfl
  rintro _ ⟨t, _, rfl⟩ x hx
  exact activateHat63_eventually_eq L w b c t x
    (hL x hx).1 (hL x hx).2 (hsep x hx)

/-- The canonical global MAX4 network and an arbitrary-output bad interpolant
are joined by a continuous path in the same `(6,3)` sample-germ fiber. -/
theorem maxFour_joined_arbitraryOutput_preserving_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S) (o : ℝ) :
    ∃ net : Network 4 6 3,
      JoinedIn (MaximumSampleGermSet S) maxFourNet net ∧ net.eval z = o := by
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
  have hzProbe : affineProbe w₀ b₀ z = 0 := by
    exact hz
  have hz' : affineProbe w b z = 0 := by
    rw [hscale, hzProbe]
    ring
  have hsep : ∀ x ∈ S, 1 < |affineProbe w b x| := by
    intro x hx
    have hs := hsep₀ x hx
    have hsProbe : 1 ≤ |affineProbe w₀ b₀ x| := by
      exact hs
    rw [hscale, abs_mul]
    norm_num
    linarith
  let c : ℝ := o - (lowerThresholdMax63 L).eval z
  let net : Network 4 6 3 := activateHat63 L w b c 1
  have hshift : JoinedIn (MaximumSampleGermSet S)
      maxFourNet (shiftedSigned63 L 1) := by
    apply JoinedIn.ofLine (continuous_shiftedSigned63 L).continuousOn
        (shiftedSigned63_zero L) rfl
    rintro _ ⟨t, _, rfl⟩
    exact shiftedSigned63_mem_germs S L t
  have hpath := hshift.trans
    ((shiftedSigned63_joined_eraseFirst S L hL).trans
      ((eraseFirst_joined_eraseSecond S L hL).trans
        ((eraseSecond_joined_installHat S L w b hL).trans
          (installHat_joined_activateHat S L w b c hL hsep))))
  refine ⟨net, hpath, ?_⟩
  dsimp only [net]
  rw [activateHat63_eval_one, hz']
  norm_num [c, relu]

#check @maxFour_joined_arbitraryOutput_preserving_sample_germs
#print axioms maxFour_joined_arbitraryOutput_preserving_sample_germs

end MaxCaterpillar.FiniteSampleFiber
