/-
Copyright 2026 Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Green38Proofs.Witness367

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Strong-Product Supermultiplicativity of Valid Cardinalities (`Supermultiplicativity.lean`)

Proves `validCardinalities_mul`, `validCardinalities_succ`, and
`pow_367_div_five_mem_validCardinalities` for independent sets in $C_7^{\boxtimes n} \subset \mathbb{F}_7^n$.
-/

@[expose] public section

namespace Green38Proofs

/-- Coordinate concatenation `(F7 m × F7 k) → F7 (m + k)`. -/
def concatVec {m k : ℕ} (p : F7 m × F7 k) : F7 (m + k) :=
  fun i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m, by omega⟩

lemma concatVec_left {m k : ℕ} (p : F7 m × F7 k) (i : Fin m) :
    concatVec p ⟨i.1, by omega⟩ = p.1 i := by
  dsimp only [concatVec]
  split
  · rfl
  · rename_i h
    exact False.elim (h i.2)

lemma concatVec_right {m k : ℕ} (p : F7 m × F7 k) (j : Fin k) :
    concatVec p ⟨m + j.1, by omega⟩ = p.2 j := by
  dsimp only [concatVec]
  split
  · rename_i h
    omega
  · exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left m j.1))

lemma concatVec_injective {m k : ℕ} : Function.Injective (@concatVec m k) := by
  intro p q hpq
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hi := congr_fun hpq ⟨i.1, by omega⟩
    simpa only [concatVec_left] using hi
  · have hj := congr_fun hpq ⟨m + j.1, by omega⟩
    simpa only [concatVec_right] using hj

/-- Strong-product supermultiplicativity: `a ∈ ValidCardinalities m` and `b ∈ ValidCardinalities k`
imply `a * b ∈ ValidCardinalities (m + k)`. -/
theorem validCardinalities_mul {m k a b : ℕ}
    (ha : a ∈ ValidCardinalities m) (hb : b ∈ ValidCardinalities k) :
    a * b ∈ ValidCardinalities (m + k) := by
  rcases ha with ⟨A, hA, rfl⟩
  rcases hb with ⟨B, hB, rfl⟩
  let emb : F7 m × F7 k ↪ F7 (m + k) := ⟨concatVec, concatVec_injective⟩
  refine ⟨(A ×ˢ B).map emb, ?_, ?_⟩
  · rw [intersectsOnlyAtZero_iff]
    intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨q, hq, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have h1 : p.1 = q.1 := by
      refine (intersectsOnlyAtZero_iff A).mp hA p.1 hp1 q.1 hq1 (fun i => ?_)
      have hidx := huv ⟨i.1, by omega⟩
      simpa only [emb, Function.Embedding.coeFn_mk, concatVec_left] using hidx
    have h2 : p.2 = q.2 := by
      refine (intersectsOnlyAtZero_iff B).mp hB p.2 hp2 q.2 hq2 (fun j => ?_)
      have hidx := huv ⟨m + j.1, by omega⟩
      simpa only [emb, Function.Embedding.coeFn_mk, concatVec_right] using hidx
    exact congrArg emb (Prod.ext h1 h2)
  · simp [Finset.card_map, Finset.card_product]

/-- Zero-padding monotonicity: `a ∈ ValidCardinalities m` implies `a ∈ ValidCardinalities (m + 1)`. -/
theorem validCardinalities_succ {m a : ℕ} (ha : a ∈ ValidCardinalities m) :
    a ∈ ValidCardinalities (m + 1) := by
  simpa only [mul_one] using
    validCardinalities_mul (m := m) (k := 1) ha one_mem_validCardinalities

lemma validCardinalities_add {m a : ℕ} (ha : a ∈ ValidCardinalities m) :
    ∀ r : ℕ, a ∈ ValidCardinalities (m + r)
  | 0 => by simpa using ha
  | r + 1 => by
    simpa only [Nat.add_assoc] using validCardinalities_succ (validCardinalities_add ha r)

lemma pow_367_mem_validCardinalities_five_mul :
    ∀ q : ℕ, 367 ^ q ∈ ValidCardinalities (5 * q)
  | 0 => by simpa using (one_mem_validCardinalities (n := 0))
  | q + 1 => by
    have hmul :=
      validCardinalities_mul
        (pow_367_mem_validCardinalities_five_mul q)
        card_367_mem_validCardinalities_five
    have hdim : 5 * q + 5 = 5 * (q + 1) := by omega
    have hval : 367 ^ q * 367 = 367 ^ (q + 1) := (pow_succ 367 q).symm
    rwa [hdim, hval] at hmul

/-- For every `n : ℕ`, `367 ^ (n / 5) ∈ ValidCardinalities n`. -/
theorem pow_367_div_five_mem_validCardinalities (n : ℕ) :
    367 ^ (n / 5) ∈ ValidCardinalities n := by
  have hbase := pow_367_mem_validCardinalities_five_mul (n / 5)
  have hpadded := validCardinalities_add hbase (n % 5)
  have hn : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
  rwa [hn] at hpadded

end Green38Proofs
