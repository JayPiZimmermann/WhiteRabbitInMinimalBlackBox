import MaxCaterpillar.Frontier.Basic
import MaxCaterpillar.Fiber.Basic

/-!
# Ordinary scalar one-hidden-layer ReLU networks

This is the no-skip architecture used for the MAX2 minimum-width question.
It has an affine first layer, ReLU on every hidden neuron, and an affine scalar
output.  In particular there is no direct affine input-to-output skip.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators

variable {N h : ℕ}

structure ShallowNetwork (N h : ℕ) where
  W : Fin h → Point N
  b : Fin h → ℝ
  w : Fin h → ℝ
  c : ℝ

noncomputable def ShallowNetwork.eval {N h : ℕ}
    (net : ShallowNetwork N h) (x : Point N) : ℝ :=
  (∑ j, net.w j * relu ((∑ i, net.W j i * x i) + net.b j)) + net.c

def ShallowNetwork.pad (net : ShallowNetwork N h) (m : ℕ) :
    ShallowNetwork N (h + m) where
  W := Fin.append net.W (fun _ => 0)
  b := Fin.append net.b (fun _ => 0)
  w := Fin.append net.w (fun _ => 0)
  c := net.c

theorem ShallowNetwork.pad_eval (net : ShallowNetwork N h) (m : ℕ)
    (x : Point N) : (net.pad m).eval x = net.eval x := by
  simp [ShallowNetwork.eval, ShallowNetwork.pad, Fin.sum_univ_add]

#check @ShallowNetwork.eval
#check @ShallowNetwork.pad_eval
#print axioms ShallowNetwork.pad_eval

end MaxCaterpillar.FiniteSampleFiber
