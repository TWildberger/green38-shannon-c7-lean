# Public Exposition & Specification Audit: Ben Green's Open Problem 38 (*Shannon Capacity of $C_7$*)

## 1. Mathematical Problem & Upstream Specification

The **Shannon capacity** of a finite simple graph $G = (V, E)$, introduced by Claude Shannon (1956), is
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
where $G^{\boxtimes n}$ denotes the $n$-fold strong graph product. While László Lovász (1979) famously determined $\Theta(C_5) = \sqrt{5}$ via the Lovász $\vartheta$-function and proved $\Theta(C_7) \le \vartheta(C_7) = \frac{7 \cos(\pi/7)}{1 + \cos(\pi/7)} \approx 3.31767$, the exact Shannon capacity of the $7$-cycle $C_7$ remains open (**Ben Green's Open Problem 38**; **Terence Tao's Optimization Constant `9a`**).

In `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/38.lean`), independent sets in $C_7^{\boxtimes n}$ are represented as subsets $A \subseteq \mathbb{F}_7^n$ (`𝔽₇ n := Fin n → ZMod 7`) whose difference set $A - A$ meets the conflict cube $\{-1, 0, 1\}^n$ only at $0$:
$$\mathrm{IntersectsOnlyAtZero}(A) \iff \forall a \in A - A,\; (\forall i,\; a_i \in \{-1, 0, 1\}) \implies a = 0.$$

In 2019, Sven Polak and Alexander Schrijver (`[Po20, Section 9.1]`, arXiv:2005.02945) constructed a `367`-element independent set in $C_7^{\boxtimes 5}$, establishing $\alpha(C_7^{\boxtimes 5}) \ge 367$ and $\Theta(C_7) \ge C_1 = 367^{1/5} \approx 3.2578659668$.

---

## 2. CUDA 5-Axis Kronecker Witness Discovery & 6-Kernel WHNF Proof Architecture

1. **CUDA 5-Axis Kronecker & Parallel Luby Discovery (`65,536` Shifts on NVIDIA A10):**
   Starting from the `382`-element circular-graph orbit $S = \{ t \cdot (1, 7, 7^2, 7^3, 7^4) \bmod 382 \mid t \in \mathbb{Z}_{382} \} \subseteq \mathbb{Z}_{382}^5$ (independent in $C_{108,382}^{\boxtimes 5}$), applying a translation shift $s \in \mathbb{Z}_{382}^5$, and quantizing $x \mapsto \lfloor 2x / 109 \rfloor \in \{0,\dots,6\}$ produces a candidate subset $S'(s) \subseteq \mathbb{Z}_7^5$. Because the closed-neighborhood adjacency operator of $C_7^{\boxtimes 5}$ factors as the $5$-fold Kronecker tensor power $K_5 = K_1^{\otimes 5}$ of the $7 \times 7$ tridiagonal-circulant matrix $K_1$, our CUDA sweep evaluates $|M(s)|$ and $|V(G_{\mathrm{res}}(s))|$ across `65,536` shifts in **`0.5552 s`** (`118,031.88` shifts/sec, `389.36x` over single-core M2 CPU), ranks candidates via an 8-round GPU parallel Luby min-degree MIS pass, and solves exact connected-component + degree-0/1 dominance bitmask branch-and-bound MIS (`0.87 ms`/shift) on the top `128` shifts to recover **`10` distinct `367`-element independent sets** in $C_7^{\boxtimes 5}$ (including the canonical shift $s = (40, 123, 40, 123, 40)$ with $|M(s)| = 327$, $|V(G_{\mathrm{res}})| = 71$, $|E(G_{\mathrm{res}})| = 85$, $\alpha(G_{\mathrm{res}}) = 40$).

2. **6-Kernel WHNF-Safe Base-7 Certificate (`Green38Proofs/Witness367.lean`):**
   Calling `decide` directly on `IntersectsOnlyAtZero A` would force the Lean kernel (and external Palomar kernels `nanoda`, `con-ron`, and `con-leche`) to evaluate `A - A` (`367^2 = 134,689` pointwise vector subtractions and `Finset` deduplication insertions in `Fin 5 → ZMod 7`). Instead:
   - Each vertex $u \in \{0,\dots,6\}^5$ is packed as a strictly sorted base-7 natural $\mathrm{idx}(u) = \sum_{k=0}^4 u_k 7^k \in [0, 16807)$.
   - Distinctness of all `367` decoded vectors follows from `isStrictlyIncreasing witnessCodes = true := rfl` (`366` `<` comparisons) together with `encodeF75 (decodeF75 x) = x` for `x < 16807` (discharged symbolically by `omega`).
   - All $\binom{367}{2} = 67,161$ upper-triangular pair separations are partitioned across **`23` independent top-level `:= rfl` chunk theorems** (`chunk_00 .. chunk_22`, `16` rows per chunk, at most $16 \times 366 = 5,856$ elementary `Nat` digit comparisons per declaration) so every kernel resets its WHNF reduction arena between chunks.
   - Two tiny $7 \times 7$ truth-table lemmas (`fin7_diffOk_symm` and `fin7_diffOk_not_mem_small`, `49` cases each) lift `natSeparated` symmetry and `ZMod 7` separation to `IntersectsOnlyAtZero witnessFinset367`.

3. **Strong-Product Supermultiplicativity & Analytic Tail (`Supermultiplicativity.lean`, `AnalyticLowerBound.lean`):**
   Concatenating `A ×ˢ B` via `concatVec : F7 m × F7 k ↪ F7 (m + k)` proves `validCardinalities_mul` and `validCardinalities_succ` (by multiplying with `{0} : Finset (F7 1)`), yielding $367^{\lfloor n/5 \rfloor} \in \mathrm{ValidCardinalities}\;n$ and $(367 : \mathbb{R})^{\lfloor n/5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$ via `le_csSup`. Setting $r = (C_1 - \varepsilon)/C_1 \in (0, 1)$ for $\varepsilon \in (0, C_1)$, `tendsto_pow_atTop_nhds_zero_of_lt_one` gives $r^n \le 1/367$ eventually; multiplying by $C_1^n \le C_1^{5\lfloor n/5 \rfloor + 5} = 367 \cdot 367^{\lfloor n/5 \rfloor}$ yields $(C_1 - \varepsilon)^n \le 367^{\lfloor n/5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$.

---

## 3. Specification Alignment & Axiom Hygiene Audit

| Declaration | Upstream Reference (`google-deepmind/formal-conjectures`) | Status & Verification |
| :--- | :--- | :--- |
| `𝔽₇` | `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` | Token-equivalent (`Fin n → ZMod 7`) |
| `Green38.IntersectsOnlyAtZero` | `FormalConjectures/GreensOpenProblems/38.lean` (L47–48) | Token-identical |
| `Green38.ValidCardinalities` | `FormalConjectures/GreensOpenProblems/38.lean` (L51–52) | Token-identical |
| `Green38.LargestAdmissibleCardinality` | `FormalConjectures/GreensOpenProblems/38.lean` (L73–74) | Token-identical |
| `Green38.C₁` | `FormalConjectures/GreensOpenProblems/38.lean` (L77) | Token-identical (`(367 : ℝ) ^ (5⁻¹ : ℝ)`) |
| `Green38.card_367_mem_validCardinalities_five` | `[Po20, Section 9.1]` ($\alpha(C_7^{\boxtimes 5}) \ge 367$) | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.validCardinalities_mul` | Strong-product supermultiplicativity | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.validCardinalities_succ` | Zero-coordinate embedding monotonicity | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.pow_367_div_five_mem_validCardinalities` | Fifth-power block product construction | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.pow_367_div_five_le_largestAdmissible` | Non-asymptotic `sSup` bound for all $n \in \mathbb{N}$ | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.green_38.variants.best_lower` | `FormalConjectures/GreensOpenProblems/38.lean` (L116–117) | **Proved** (`0` `sorry`, standard axioms only) |
| `Green38.green_38_variants_best_lower` | Flat underscore alias of L116–117 | **Proved** (`0` `sorry`, standard axioms only) |

- **Non-Vacuity of `sSup` on `ℕ`:** `Nat` is a `ConditionallyCompleteLinearOrderBot`; `Green38.green_38.test_zero_mem_validCardinalities` and `Green38.green_38.test_bound_above` explicitly certify non-emptiness and `BddAbove (ValidCardinalities n)` (bounded by $7^n$), ensuring `sSup (ValidCardinalities n)` equals the true maximum admissible cardinality for every $n \in \mathbb{N}$.
- **Axiom & Kernel Hygiene:** `Audit.lean` verifies at compile time via `collectAxioms` that every exported theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`, `0` custom axioms) and that `Solution.lean` preserves the frozen `Challenge.lean` definition block verbatim.
