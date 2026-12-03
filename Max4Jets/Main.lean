import Max4Jets.OneHidden
import Max4Jets.GlobalMinimality
import Max4Jets.FiniteWidth
import Max4Jets.Max2Warmup
import Max4Jets.FiniteData.ThresholdCore42
import Max4Jets.FiniteData.OutputFreedom63
import Max4Jets.FiniteData.Jets63
import Max4Jets.FiniteData.Jets75
import Max4Jets.FiniteData.Paths63
import Max4Jets.Gaussian
import Max4Jets.FiberGeometry

/-!
# `MAX4`: minimal exact representation and finite-data freedom

This is the small public import root. The universal same-`(6,3)` arbitrary
value-and-gradient statement is intentionally not claimed: the checked
same-architecture theorem currently assumes at most two maximizing
coordinates and an output distinct from `MAX4` at the query. The universal
arbitrary first-jet theorem has widths `(7,5)`.
-/
