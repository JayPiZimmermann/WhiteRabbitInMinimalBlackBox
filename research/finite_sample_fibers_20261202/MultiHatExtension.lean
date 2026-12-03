import research.finite_sample_fibers_20261202.Max63LocalizedHat

/-!
# Independent localized hats with explicit width accounting

Starting from a canonical two-hidden-layer network, append two first-hidden
neurons and one second-hidden neuron per requested localized hat.  Hat `q`
realizes

`σ(1 - |w_q · x + b_q|)`.

Thus `m` independent coefficients cost exactly `2m` neurons in the first
hidden layer and `m` neurons in the second hidden layer.  This is a
construction, not a lower bound on the widths needed for interpolation.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators

variable {N h₁ h₂ m : ℕ}

noncomputable def affineProbeN (w : Fin N → ℝ) (b : ℝ) (x : Point N) : ℝ :=
  (∑ i, w i * x i) + b

/-- Append `m` localized hats to an arbitrary two-hidden-layer network. -/
noncomputable def multiHatExtension (net : Network N h₁ h₂)
    (w : Fin m → Fin N → ℝ) (b c : Fin m → ℝ) :
    Network N (h₁ + (m + m)) (h₂ + m) where
  W₁ := Fin.append net.W₁ (Fin.append w (fun q i => -w q i))
  b₁ := Fin.append net.b₁ (Fin.append b (fun q => -b q))
  W₂ := Fin.append
    (fun k => Fin.append (net.W₂ k) (fun _ => 0))
    (fun q => Fin.append (fun _ => 0)
      (Fin.append (fun r => if r = q then -1 else 0)
        (fun r => if r = q then -1 else 0)))
  b₂ := Fin.append net.b₂ (fun _ => 1)
  w₃ := Fin.append net.w₃ c
  b₃ := net.b₃

theorem multiHatExtension_eval (net : Network N h₁ h₂)
    (w : Fin m → Fin N → ℝ) (b c : Fin m → ℝ) (x : Point N) :
    (multiHatExtension net w b c).eval x = net.eval x +
      ∑ q, c q * relu (1 - |affineProbeN (w q) (b q) x|) := by
  classical
  unfold Network.eval multiHatExtension
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hOld (k : Fin h₂) :
      relu
        ((∑ j : Fin (h₁ + (m + m)),
          Fin.append (net.W₂ k) (fun _ => 0) j *
            relu ((∑ i, Fin.append net.W₁
              (Fin.append w (fun q i => -w q i)) j i * x i) +
                Fin.append net.b₁ (Fin.append b (fun q => -b q)) j)) + net.b₂ k) =
      relu ((∑ j : Fin h₁, net.W₂ k j *
        relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) := by
    apply congrArg relu
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hNew (q : Fin m) :
      relu
        ((∑ j : Fin (h₁ + (m + m)),
          Fin.append (fun _ => 0)
            (Fin.append (fun r => if r = q then -1 else 0)
              (fun r => if r = q then -1 else 0)) j *
            relu ((∑ i, Fin.append net.W₁
              (Fin.append w (fun q i => -w q i)) j i * x i) +
                Fin.append net.b₁ (Fin.append b (fun q => -b q)) j)) + 1) =
      relu (1 - |affineProbeN (w q) (b q) x|) := by
    apply congrArg relu
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hpos :
        (∑ i, w q i * x i) + b q = affineProbeN (w q) (b q) x := rfl
    have hneg :
        (∑ i, -w q i * x i) + -b q = -affineProbeN (w q) (b q) x := by
      simp only [affineProbeN, neg_mul, Finset.sum_neg_distrib]
      ring
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ q,
      Finset.sum_ite_eq' Finset.univ q]
    simp only [Finset.mem_univ, if_true, hpos, hneg]
    rw [← relu_add_relu_neg_abs]
    ring
  simp_rw [hOld, hNew]
  ring

/-- Every appended hat is invisible wherever its affine probe has absolute
value at least one. -/
theorem multiHatExtension_agrees (net : Network N h₁ h₂)
    (w : Fin m → Fin N → ℝ) (b c : Fin m → ℝ) (x : Point N)
    (hx : ∀ q, 1 ≤ |affineProbeN (w q) (b q) x|) :
    (multiHatExtension net w b c).eval x = net.eval x := by
  rw [multiHatExtension_eval]
  have hz : ∀ q, relu (1 - |affineProbeN (w q) (b q) x|) = 0 :=
    fun q => max_eq_left (sub_nonpos.mpr (hx q))
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

/-- Coefficients vary continuously in the ordinary product topology. -/
theorem continuous_multiHatExtension (net : Network N h₁ h₂)
    (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ) :
    Continuous (multiHatExtension net w b) := by
  apply (Fiber.continuous_network_iff _).mpr
  refine ⟨continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, continuous_const⟩
  apply continuous_pi
  intro k
  refine Fin.addCases (fun r => ?_) (fun q => ?_) k
  · simpa only [multiHatExtension, Fin.append_left] using
      (continuous_const : Continuous (fun _ : Fin m → ℝ => net.w₃ r))
  · simpa only [multiHatExtension, Fin.append_right] using
      (continuous_apply q : Continuous (fun c : Fin m → ℝ => c q))

/-- The localized hats vanish on `sample` and have the identity response
matrix on `probe`. -/
def KroneckerHatSystem (sample : Finset (Point N))
    (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (probe : Fin m → Point N) : Prop :=
  (∀ q x, x ∈ sample → 1 ≤ |affineProbeN (w q) (b q) x|) ∧
  ∀ p q, relu (1 - |affineProbeN (w q) (b q) (probe p)|) =
    if q = p then 1 else 0

theorem multiHatExtension_probe_eval (net : Network N h₁ h₂)
    (w : Fin m → Fin N → ℝ) (b c : Fin m → ℝ)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hhat : KroneckerHatSystem sample w b probe) (p : Fin m) :
    (multiHatExtension net w b c).eval (probe p) = net.eval (probe p) + c p := by
  rw [multiHatExtension_eval]
  simp [hhat.2]

theorem multiHatExtension_realization_injective_of_kronecker
    (net : Network N h₁ h₂) (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hhat : KroneckerHatSystem sample w b probe) :
    Function.Injective (fun c => (multiHatExtension net w b c).eval) := by
  intro c d h
  funext p
  have hp := congrFun h (probe p)
  dsimp only at hp
  rw [multiHatExtension_probe_eval net w b c sample probe hhat p,
    multiHatExtension_probe_eval net w b d sample probe hhat p] at hp
  exact add_left_cancel hp

#check @multiHatExtension_eval
#check @multiHatExtension_agrees
#check @continuous_multiHatExtension
#check @multiHatExtension_probe_eval
#check @multiHatExtension_realization_injective_of_kronecker
#print axioms multiHatExtension_eval
#print axioms multiHatExtension_agrees
#print axioms continuous_multiHatExtension
#print axioms multiHatExtension_probe_eval
#print axioms multiHatExtension_realization_injective_of_kronecker

end MaxCaterpillar.FiniteSampleFiber
