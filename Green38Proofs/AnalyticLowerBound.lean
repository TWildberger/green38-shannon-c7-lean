/-
Copyright 2026 Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Green38Proofs.Supermultiplicativity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polak–Schrijver Asymptotic Shannon Capacity Lower Bound $(C_1 - \varepsilon)^n \le \alpha(C_7^{\boxtimes n})$

Discharges `pow_367_div_five_le_largestAdmissible` for all `n : ℕ` and
`green_38_variants_best_lower` (`FormalConjectures/GreensOpenProblems/38.lean` L116–118).
-/

@[expose] public section

open Filter Set

namespace Green38Proofs

/-- Explicit non-asymptotic lower bound `(367 : ℝ) ^ (n / 5) ≤ LargestAdmissibleCardinality n`. -/
theorem pow_367_div_five_le_largestAdmissible (n : ℕ) :
    (367 : ℝ) ^ (n / 5) ≤ LargestAdmissibleCardinality n := by
  unfold LargestAdmissibleCardinality
  have hnat : 367 ^ (n / 5) ≤ sSup (ValidCardinalities n) :=
    le_csSup test_bound_above (pow_367_div_five_mem_validCardinalities n)
  have hcast : ((367 ^ (n / 5) : ℕ) : ℝ) ≤ ((sSup (ValidCardinalities n) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast

lemma pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [pow_succ]
    calc x ^ a
      _ ≤ x ^ m := ih
      _ = x ^ m * 1 := (mul_one _).symm
      _ ≤ x ^ m * x := mul_le_mul_of_nonneg_left hx (pow_nonneg (le_trans zero_le_one hx) m)

lemma C₁_pos : 0 < C₁ := by
  unfold C₁
  exact Real.rpow_pos_of_pos (by norm_num) _

lemma C₁_pow_five : C₁ ^ 5 = (367 : ℝ) := by
  unfold C₁
  rw [← Real.rpow_natCast ((367 : ℝ) ^ (5⁻¹ : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 367)]
  norm_num

lemma C₁_ge_one : 1 ≤ C₁ := by
  by_contra hlt
  have hle : C₁ ≤ 1 := le_of_not_ge hlt
  have h0 : 0 ≤ C₁ := le_of_lt C₁_pos
  have h2 : C₁ ^ 2 ≤ 1 := by
    calc C₁ ^ 2
      _ = C₁ * C₁ := sq C₁
      _ ≤ 1 * 1 := mul_le_mul hle hle h0 zero_le_one
      _ = 1 := one_mul 1
  have h4 : C₁ ^ 4 ≤ 1 := by
    calc C₁ ^ 4
      _ = C₁ ^ 2 * C₁ ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h2 (pow_nonneg h0 2) zero_le_one
      _ = 1 := one_mul 1
  have h5 : C₁ ^ 5 ≤ 1 := by
    calc C₁ ^ 5
      _ = C₁ ^ 4 * C₁ := by ring
      _ ≤ 1 * 1 := mul_le_mul h4 hle h0 zero_le_one
      _ = 1 := one_mul 1
  rw [C₁_pow_five] at h5
  norm_num at h5

lemma C₁_pow_le (n : ℕ) : C₁ ^ n ≤ (367 : ℝ) * (367 : ℝ) ^ (n / 5) := by
  have hle : n ≤ 5 * (n / 5) + 5 := by omega
  calc C₁ ^ n
    _ ≤ C₁ ^ (5 * (n / 5) + 5) := pow_le_pow_of_one_le C₁_ge_one hle
    _ = (C₁ ^ 5) ^ (n / 5) * C₁ ^ 5 := by rw [pow_add, pow_mul]
    _ = (367 : ℝ) * (367 : ℝ) ^ (n / 5) := by rw [C₁_pow_five, mul_comm]

/-- Polak–Schrijver asymptotic Shannon capacity lower bound for $C_7$:
for every $\varepsilon \in (0, C_1)$ where $C_1 = 367^{1/5}$, eventually
$(C_1 - \varepsilon)^n \le \mathrm{LargestAdmissibleCardinality}(n)$. -/
theorem green_38_variants_best_lower :
    ∀ ε ∈ Set.Ioo (0 : ℝ) C₁, ∀ᶠ n in Filter.atTop,
      (C₁ - ε) ^ n ≤ LargestAdmissibleCardinality n := by
  intro ε hε
  rcases hε with ⟨hε_pos, hε_lt⟩
  have hC1_pos : 0 < C₁ := C₁_pos
  let r : ℝ := (C₁ - ε) / C₁
  have hr_nonneg : 0 ≤ r :=
    div_nonneg (le_of_lt (sub_pos.mpr hε_lt)) (le_of_lt hC1_pos)
  have hr_lt_one : r < 1 :=
    (div_lt_one hC1_pos).mpr (sub_lt_self C₁ hε_pos)
  have htend : Tendsto (fun n : ℕ => r ^ n) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hev : ∀ᶠ n : ℕ in atTop, r ^ n ≤ (1 / 367 : ℝ) :=
    htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 367))
  refine hev.mono (fun n hrn => ?_)
  have hC1n_nonneg : 0 ≤ C₁ ^ n := pow_nonneg (le_of_lt hC1_pos) n
  calc (C₁ - ε) ^ n
    _ = (r * C₁) ^ n := by
        rw [div_mul_cancel₀ (C₁ - ε) (ne_of_gt hC1_pos)]
    _ = r ^ n * C₁ ^ n := mul_pow r C₁ n
    _ ≤ (1 / 367 : ℝ) * ((367 : ℝ) * (367 : ℝ) ^ (n / 5)) :=
        mul_le_mul hrn (C₁_pow_le n) hC1n_nonneg (by norm_num)
    _ = (367 : ℝ) ^ (n / 5) := by ring
    _ ≤ LargestAdmissibleCardinality n := pow_367_div_five_le_largestAdmissible n

end Green38Proofs
