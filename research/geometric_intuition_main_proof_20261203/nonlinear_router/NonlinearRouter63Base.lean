import research.on_target_signed_transmitter_20261203.SignedTransmitter63
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Filter Frontier
open SignedTransmitter63

def routerPlus (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  relu (c + M * jetProbe w b x + affineCorrection a ab x)

def routerMinus (c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  relu (c - M * jetProbe w b x + affineCorrection a ab x)

noncomputable def net
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], fun i => M * w i + a i, fun i => -M * w i + a i]
  b₁ := ![0, -L, 0, -L, c + M * b + ab, c - M * b + ab]
  W₂ := ![![-1, -1, 1, 1, 0, 0], ![1, 1, 0, 0, 0, -1],
    ![1, 1, 0, 0, -1, 0]]
  b₂ := ![0, 0, 0]
  w₃ := ![1, 1, 1]
  b₃ := L

theorem net_eval
    (L c M : ℝ) (w : Point 4) (b : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) :
    (net L c M w b a ab).eval x =
      relu (pairB L x - pairA L x) +
      relu (pairA L x - routerMinus c M w b a ab x) +
      relu (pairA L x - routerPlus c M w b a ab x) + L := by
  have hplus :
      (M * w 0 + a 0) * x 0 + ((M * w 1 + a 1) * x 1 +
        ((M * w 2 + a 2) * x 2 + (M * w 3 + a 3) * x 3)) +
          (c + M * b + ab) =
        c + M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hminus :
      (-M * w 0 + a 0) * x 0 + ((-M * w 1 + a 1) * x 1 +
        ((-M * w 2 + a 2) * x 2 + (-M * w 3 + a 3) * x 3)) +
          (c - M * b + ab) =
        c - M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, net, pairA, pairB, routerPlus, routerMinus,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

def queryCorrectionSlope (g : Point 4) : Point 4 :=
  fun i => (if i = 0 then 1 else 0) - g i / 2

def queryCorrectionBias (z g : Point 4) : ℝ :=
  -∑ i, queryCorrectionSlope g i * z i

theorem affineCorrection_queryCorrection (z g x : Point 4) :
    affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) x =
      ∑ i, ((if i = 0 then 1 else 0) - g i / 2) * (x i - z i) := by
  unfold affineCorrection queryCorrectionSlope queryCorrectionBias
  simp only [queryCorrectionSlope]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

theorem affineCorrection_queryCorrection_self (z g : Point 4) :
    affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) z = 0 := by
  rw [affineCorrection_queryCorrection]
  simp

theorem queryCorrection_output_identity
    (L t : ℝ) (z g x : Point 4) :
    (x 0 - L - ((z 0 - L) / 2 - t +
        affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) x)) +
      (x 0 - L - ((z 0 - L) / 2 + t +
        affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) x)) + L =
      prescribedJet z g (z 0) x := by
  rw [affineCorrection_queryCorrection]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp [prescribedJet, queryCorrectionSlope,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_ne_zero,
    h10, h20, h30]
  ring

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
