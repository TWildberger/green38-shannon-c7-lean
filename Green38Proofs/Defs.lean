/-
Copyright 2026 The Formal Conjectures Authors (original `Green38` definitions);
2026 Tyler Wildberger (foundational characterizations for Green's Open Problem 38).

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

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Foundational Definitions & Characterizations for Green's Open Problem 38 (`Defs.lean`)

Mirrors `𝔽₇`, `IntersectsOnlyAtZero`, `ValidCardinalities`, `LargestAdmissibleCardinality`, and
`C₁` from `FormalConjectures/GreensOpenProblems/38.lean` definitionally and provides pairwise
coordinate-separation characterizations avoiding kernel evaluation of `A - A`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Green38Proofs

/-- `F7 n` is the vector space `(ZMod 7)^n` (`Fin n → ZMod 7`). -/
abbrev F7 (n : ℕ) := Fin n → ZMod 7

/-- $A - A$ intersects $\{-1, 0, 1\}^n$ only at $0$. -/
def IntersectsOnlyAtZero {n : ℕ} (A : Finset (F7 n)) : Prop :=
  ∀ a ∈ A - A, (∀ i, a i ∈ ({-1, 0, 1} : Finset (ZMod 7))) → a = 0

/-- The set of cardinalities of all subsets $A \subseteq \mathbb{F}_7^n$ with `IntersectsOnlyAtZero A`. -/
def ValidCardinalities (n : ℕ) : Set ℕ :=
  { (A.card) | (A : Finset (F7 n)) (_ : IntersectsOnlyAtZero A) }

/-- Maximum admissible cardinality $\alpha(C_7^{\boxtimes n})$ cast to $\mathbb{R}$. -/
noncomputable def LargestAdmissibleCardinality : ℕ → ℝ := fun n ↦
  (sSup (ValidCardinalities n) : ℕ)

/-- Polak–Schrijver lower bound constant $C_1 = 367^{1/5}$. -/
noncomputable def C₁ : ℝ := (367 : ℝ) ^ (5⁻¹ : ℝ)

/-- Pairwise element reformulation of `IntersectsOnlyAtZero`. -/
lemma intersectsOnlyAtZero_iff {n : ℕ} (A : Finset (F7 n)) :
    IntersectsOnlyAtZero A ↔
      ∀ x ∈ A, ∀ y ∈ A,
        (∀ i : Fin n, (x i - y i) ∈ ({-1, 0, 1} : Finset (ZMod 7))) → x = y := by
  constructor
  · intro h x hx y hy hxy
    have hmem : x - y ∈ A - A := Finset.mem_sub.mpr ⟨x, hx, y, hy, rfl⟩
    have hzero : x - y = 0 := h (x - y) hmem (fun i => by simpa using hxy i)
    exact sub_eq_zero.mp hzero
  · intro h a ha hsmall
    rcases Finset.mem_sub.mp ha with ⟨x, hx, y, hy, rfl⟩
    have hxy : x = y := h x hx y hy (fun i => by simpa using hsmall i)
    exact sub_eq_zero.mpr hxy

/-- Coordinate-separation criterion discharging `IntersectsOnlyAtZero` without constructing `A - A`. -/
lemma intersectsOnlyAtZero_of_separated {n : ℕ} (A : Finset (F7 n))
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ∃ i : Fin n, (x i - y i) ∉ ({-1, 0, 1} : Finset (ZMod 7))) :
    IntersectsOnlyAtZero A := by
  rw [intersectsOnlyAtZero_iff]
  intro x hx y hy hxy
  by_contra hne
  rcases hsep x hx y hy hne with ⟨i, hi⟩
  exact hi (hxy i)

/-- $0$ is a valid cardinality in every dimension $n$. -/
theorem test_zero_mem_validCardinalities {n : ℕ} :
    0 ∈ ValidCardinalities n := by
  refine ⟨∅, ?_, Finset.card_empty⟩
  simp [IntersectsOnlyAtZero]

/-- $1$ is a valid cardinality in every dimension $n$ via the singleton `{0}`. -/
theorem one_mem_validCardinalities {n : ℕ} :
    1 ∈ ValidCardinalities n := by
  refine ⟨({0} : Finset (F7 n)), ?_, Finset.card_singleton 0⟩
  rw [intersectsOnlyAtZero_iff]
  intro x hx y hy _
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

/-- `ValidCardinalities n` is bounded above by $7^n$. -/
theorem test_bound_above {n : ℕ} :
    BddAbove (ValidCardinalities n) := by
  refine ⟨7 ^ n, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  calc A.card
    _ ≤ Fintype.card (F7 n) := A.card_le_univ
    _ = 7 ^ n := by simp

end Green38Proofs
