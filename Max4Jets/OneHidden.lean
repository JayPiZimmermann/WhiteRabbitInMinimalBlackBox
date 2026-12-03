import Max4Jets.Network
import MaxCaterpillar.Frontier.Main

/-!
# One-hidden-layer obstruction for `MAX4`

The model below is deliberately stronger than a standard biased
one-hidden-layer scalar ReLU MLP: it also permits an arbitrary affine skip
from input to output. The impossibility theorem therefore applies a fortiori
to the standard model.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open BigOperators

/-- A finite sum of biased ReLU ridge functions plus an affine skip. -/
structure OneHiddenWithAffineSkip (width : Nat) where
  skipWeight : Point4
  outputBias : Real
  outputWeight : Fin width -> Real
  hiddenWeight : Fin width -> Point4
  hiddenBias : Fin width -> Real

def OneHiddenWithAffineSkip.eval {width : Nat}
    (net : OneHiddenWithAffineSkip width) (x : Point4) : Real :=
  (∑ i, net.skipWeight i * x i) + net.outputBias +
    ∑ j, net.outputWeight j * MaxCaterpillar.relu
      ((∑ i, net.hiddenWeight j i * x i) + net.hiddenBias j)

/-- No biased one-hidden-layer ReLU network, even with an affine skip, exactly
represents `MAX4` on all of `Real^4`. -/
theorem oneHiddenWithAffineSkip_cannotRepresentMax4
    {width : Nat} (net : OneHiddenWithAffineSkip width) :
    ¬ ∀ x : Point4, net.eval x = max4 x := by
  intro h
  apply MaxCaterpillar.Frontier.no_one_hidden_max (N := 4) (by norm_num)
    width net.skipWeight net.outputBias net.outputWeight net.hiddenWeight
    net.hiddenBias
  intro x
  exact (h x).symm

end Max4Jets
