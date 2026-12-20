/-
Copyright 2026 The Formal Conjectures Authors (original `Green38` specification and
`𝔽₇` abbreviation);
2026 Tyler Wildberger (Modal CUDA witness discovery and 6-kernel WHNF-safe Lean 4.36.0 proof
of Polak–Schrijver C₇⁵ Shannon capacity lower bound for Ben Green's Open Problem 38).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
import Green38Proofs.AnalyticLowerBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Ben Green's Open Problem 38: Shannon Capacity of $C_7$ (`Solution.lean`)

Complete stock-Mathlib `v4.36.0` solution matching the local `Challenge.lean` definition block
(definitionally inlining `𝔽₇` from `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` and matching
`FormalConjectures/GreensOpenProblems/38.lean` at `google-deepmind/formal-conjectures` commit
`6a5b92145f554e549ed442c6643794b8ecf62431` verbatim on `Green38.IntersectsOnlyAtZero`,
`Green38.ValidCardinalities`, `Green38.LargestAdmissibleCardinality`, and `Green38.C₁`), and
discharging all nine declarations selected in `comparator.json` in `Solution.lean` and
`Green38Proofs/*` with zero `sorry`s, zero custom axioms, and zero `native_decide`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise

/-- `𝔽₇ n` is the vector space $\mathbb{F}_7^n$. -/
abbrev 𝔽₇ (n : ℕ) := Fin n → ZMod 7

namespace Green38

/-- $A - A$ intersects $\{-1, 0, 1\}^n$ only at $0$. -/
def IntersectsOnlyAtZero {n : ℕ} (A : Finset (𝔽₇ n)) : Prop :=
  ∀ a ∈ A - A, (∀ i, a i ∈ ({-1, 0, 1} : Finset (ZMod 7))) → a = 0

/-- The set of cardinalities of all subsets A where A - A intersects {-1, 0, 1}^n only at 0. -/
def ValidCardinalities (n : ℕ) : Set ℕ :=
  { (A.card) | (A : Finset (𝔽₇ n)) (_ : IntersectsOnlyAtZero A) }

/--
The largest subset $A \subset \mathbb{F}_7^n$ for which $A - A$ intersects $\{-1, 0, 1\}^n$ only
at $0$.
-/
noncomputable def LargestAdmissibleCardinality : ℕ → ℝ := fun n ↦
  (sSup (ValidCardinalities n) : ℕ)

/-- The lower bound constant $C_1 \approx 3.2578$ from [Po20]. -/
noncomputable def C₁ : ℝ := (367 : ℝ) ^ (5⁻¹ : ℝ)

/-- $0$ is a valid cardinality, since the empty set vacuously satisfies the condition. -/
theorem green_38.test_zero_mem_validCardinalities {n : ℕ} :
    0 ∈ ValidCardinalities n :=
  Green38Proofs.test_zero_mem_validCardinalities

/-- The set of valid cardinalities we take the supremum over is bounded above by $7^n$. -/
theorem green_38.test_bound_above {n : ℕ} :
    BddAbove (ValidCardinalities n) :=
  Green38Proofs.test_bound_above

/-- There exists an independent set of cardinality $367$ in $C_7^{\boxtimes 5} \subset \mathbb{F}_7^5$. -/
theorem card_367_mem_validCardinalities_five :
    367 ∈ ValidCardinalities 5 :=
  Green38Proofs.card_367_mem_validCardinalities_five

/-- Strong-product supermultiplicativity of valid cardinalities across $\mathbb{F}_7^{m+k}$. -/
theorem validCardinalities_mul {m k a b : ℕ} :
    a ∈ ValidCardinalities m → b ∈ ValidCardinalities k → a * b ∈ ValidCardinalities (m + k) :=
  Green38Proofs.validCardinalities_mul

/-- Zero-coordinate embedding monotonicity of valid cardinalities from $\mathbb{F}_7^m$ to $\mathbb{F}_7^{m+1}$. -/
theorem validCardinalities_succ {m a : ℕ} :
    a ∈ ValidCardinalities m → a ∈ ValidCardinalities (m + 1) :=
  Green38Proofs.validCardinalities_succ

/-- Iterated fifth-power tensor products padded with zeros achieve cardinality $367^{\lfloor n / 5 \rfloor}$. -/
theorem pow_367_div_five_mem_validCardinalities (n : ℕ) :
    367 ^ (n / 5) ∈ ValidCardinalities n :=
  Green38Proofs.pow_367_div_five_mem_validCardinalities n

/-- Explicit non-asymptotic lower bound $367^{\lfloor n / 5 \rfloor} \le \alpha(C_7^{\boxtimes n})$ for every $n \in \mathbb{N}$. -/
theorem pow_367_div_five_le_largestAdmissible (n : ℕ) :
    (367 : ℝ) ^ (n / 5) ≤ LargestAdmissibleCardinality n :=
  Green38Proofs.pow_367_div_five_le_largestAdmissible n

/--
The lower bound $(C_1 - o(1))^n \leqslant |A|$ where $C_1 = 367^{1/5} \approx 3.2578$, from a
valid set of size $367$ in $\mathbb{F}_7^5$ [Po20, Section 9.1] (verbatim upstream name).
-/
theorem green_38.variants.best_lower :
    ∀ ε ∈ Set.Ioo (0 : ℝ) C₁, ∀ᶠ n in atTop, (C₁ - ε) ^ n ≤ LargestAdmissibleCardinality n :=
  Green38Proofs.green_38_variants_best_lower

/-- Alias for `Green38.green_38.variants.best_lower` with flat underscore identifier. -/
theorem green_38_variants_best_lower :
    ∀ ε ∈ Set.Ioo (0 : ℝ) C₁, ∀ᶠ n in Filter.atTop, (C₁ - ε) ^ n ≤ LargestAdmissibleCardinality n :=
  Green38Proofs.green_38_variants_best_lower

end Green38
