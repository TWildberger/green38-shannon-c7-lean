/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All public theorems in `Solution.lean` depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share identical public definition blocks from
   `abbrev 𝔽₇` through `noncomputable def C₁`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Green38.green_38.test_zero_mem_validCardinalities,
    ``Green38.green_38.test_bound_above,
    ``Green38.card_367_mem_validCardinalities_five,
    ``Green38.validCardinalities_mul,
    ``Green38.validCardinalities_succ,
    ``Green38.pow_367_div_five_mem_validCardinalities,
    ``Green38.pow_367_div_five_le_largestAdmissible,
    ``Green38.green_38.variants.best_lower,
    ``Green38.green_38_variants_best_lower
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let defMarker := "noncomputable def C₁ : ℝ := (367 : ℝ) ^ (5⁻¹ : ℝ)"
  let chalTail := (chalSrc.splitOn "abbrev 𝔽₇").drop 1
  let solTail := (solSrc.splitOn "abbrev 𝔽₇").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `abbrev 𝔽₇` block"

#check Green38.green_38.test_zero_mem_validCardinalities
#check Green38.green_38.test_bound_above
#check Green38.card_367_mem_validCardinalities_five
#check Green38.validCardinalities_mul
#check Green38.validCardinalities_succ
#check Green38.pow_367_div_five_mem_validCardinalities
#check Green38.pow_367_div_five_le_largestAdmissible
#check Green38.green_38.variants.best_lower
#check Green38.green_38_variants_best_lower
