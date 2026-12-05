import Max4

/-! Check that every handwritten library declaration contributes to an article claim.
Compiler-generated auxiliaries and structure eliminators are excluded. This checks
proof-term dependencies; the source checker separately checks the import graph. -/

open Lean

private def libraryName (n : Name) : Bool :=
  ((privateToUserName? n).getD n).toString.startsWith "Max4."

private def generatedName (n : Name) : Bool := Id.run do
  let parts := ((privateToUserName? n).getD n).toString.splitOn "."
  return parts.any (·.startsWith "_") ||
    ["mk", "recOn", "casesOn", "noConfusion", "noConfusionType"].any parts.contains

private def checkDependencies : CoreM Unit := do
  let env ← getEnv
  let mut todo : List Name := [
    ``Max4.threshold_eval_eq_max, ``Max4.threshold_eq_max4, ``Max4.threshold_diagonal,
    ``Max4.fits_every_finite_sample, ``Max4.fitsEveryFiniteSample_iff,
    ``Max4.exists_hidden_patch, ``Max4.max4_widths_iff, ``Max4.no_one_hidden_max4,
    ``Max4.mse_eq_zero_iff, ``Max4.mse_threshold_pos, ``Max4.tendsto_mse_threshold,
    ``Max4.exists_mse_lower_bound]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.getUsedConstantsAsSet.toList do
        if libraryName d then todo := d :: todo
  let mut unused : List Name := []
  for (n, ci) in env.constants.toList do
    if libraryName n && !generatedName n && !seen.contains n then
      match ci with
      | .thmInfo _ | .defnInfo _ => unused := n :: unused
      | _ => pure ()
  unless unused.isEmpty do
    throwError "Unused library declarations: {unused}"
  IO.println s!"PASS: {seen.size} library declarations in the claim dependency closure; no unused handwritten definitions or theorems."

#eval checkDependencies
