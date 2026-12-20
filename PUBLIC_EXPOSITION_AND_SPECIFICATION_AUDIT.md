# Public Exposition & Specification Audit: Ben Green's Open Problem 38 (*Polak–Schrijver $367^{1/5}$ Shannon Capacity Lower Bound for $C_7$*)

## 1. Mathematical Problem, Upstream Specification & Prior-Art Scope

The **Shannon capacity** of a finite simple graph $G = (V, E)$, introduced by Claude Shannon (1956), is
$$\Theta(G) = \sup_{n \ge 1} \alpha(G^{\boxtimes n})^{1/n} = \lim_{n \to \infty} \alpha(G^{\boxtimes n})^{1/n},$$
where $G^{\boxtimes n}$ denotes the $n$-fold strong graph product. While László Lovász (1979) determined $\Theta(C_5) = \sqrt{5}$ via the Lovász $\vartheta$-function and proved $\Theta(C_7) \le \vartheta(C_7) = \frac{7 \cos(\pi/7)}{1 + \cos(\pi/7)} \approx 3.31767$, the exact Shannon capacity of the $7$-cycle $C_7$ remains open (**Ben Green's Open Problem 38**; **Terence Tao's Optimization Constant `9a`**).

In `google-deepmind/formal-conjectures` ([`FormalConjectures/GreensOpenProblems/38.lean`](https://github.com/google-deepmind/formal-conjectures/blob/6a5b92145f554e549ed442c6643794b8ecf62431/FormalConjectures/GreensOpenProblems/38.lean) at commit `6a5b92145f554e549ed442c6643794b8ecf62431`), independent sets in $C_7^{\boxtimes n}$ are represented as subsets $A \subseteq \mathbb{F}_7^n$ (`𝔽₇ n := Fin n → ZMod 7`, inlined here from `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` at the same commit to depend only on stock Mathlib) whose difference set $A - A$ meets the conflict cube $\{-1, 0, 1\}^n$ only at $0$:
$$\mathrm{IntersectsOnlyAtZero}(A) \iff \forall a \in A - A,\; (\forall i,\; a_i \in \{-1, 0, 1\}) \implies a = 0.$$

In 2019, Sven Polak and Alexander Schrijver (`[Po20, Section 9.1]`, arXiv:2005.02945) constructed a `367`-element independent set in $C_7^{\boxtimes 5}$, establishing $\alpha(C_7^{\boxtimes 5}) \ge 367$ and the asymptotic bound $(C_1 - \varepsilon)^n \le \alpha(C_7^{\boxtimes n})$ for every $\varepsilon \in (0, C_1)$ where $C_1 = 367^{1/5} \approx 3.2578659668$ (`Green38.green_38.variants.best_lower`). Subsequent 2026 constructions have pushed the lower bound higher (including Buys, Polak, and Zuiddam's independent Lean formalization [`spectra-research/shannon-capacity-lean`](https://github.com/spectra-research/shannon-capacity-lean), arXiv:2607.29681, and Itty–Rosin–Carstensen–Reichman, arXiv:2607.21517; see also `PALOMAR-2026-12-04-000055` for Lovász's upper bound `green_38.variants.best_upper`). This repository targets the Polak–Schrijver fifth-power variant `Green38.green_38.variants.best_lower` and its finite-$n$ companion bounds; formalization priority for `Green38.green_38.variants.best_lower` beyond a December 2026 search of Mathlib, `google-deepmind/formal-conjectures`, the Palomar Registry, and GitHub is unknown.

---

## 2. CUDA 5-Axis Kronecker Witness Discovery & WHNF-Sliced Proof Architecture

1. **CUDA 5-Axis Kronecker & Parallel Luby Discovery (`65,536` Shifts on NVIDIA A10):**
   Starting from the `382`-element circular-graph orbit $S = \{ t \cdot (1, 7, 7^2, 7^3, 7^4) \bmod 382 \mid t \in \mathbb{Z}_{382} \} \subseteq \mathbb{Z}_{382}^5$ (independent in $C_{108,382}^{\boxtimes 5}$), applying a translation shift $s \in \mathbb{Z}_{382}^5$, and quantizing $x \mapsto \lfloor 2x / 109 \rfloor \in \{0,\dots,6\}$ produces a candidate subset $S'(s) \subseteq \mathbb{Z}_7^5$. Because the closed-neighborhood adjacency operator of $C_7^{\boxtimes 5}$ factors as the $5$-fold Kronecker tensor power $K_5 = K_1^{\otimes 5}$ of the $7 \times 7$ tridiagonal-circulant matrix $K_1$, our CUDA sweep evaluates $|M(s)|$ and $|V(G_{\mathrm{res}}(s))|$ across `65,536` shifts in `0.5552 s`, ranks candidates via an 8-round GPU parallel Luby min-degree MIS pass, and solves exact connected-component + degree-0/1 dominance bitmask branch-and-bound MIS on the top `128` shifts to recover `10` distinct `367`-element independent sets in $C_7^{\boxtimes 5}$ (including the canonical shift $s = (40, 123, 40, 123, 40)$ with $|M(s)| = 327$, $|V(G_{\mathrm{res}})| = 71$, $|E(G_{\mathrm{res}})| = 85$, $\alpha(G_{\mathrm{res}}) = 40$).

2. **WHNF-Safe Base-7 Certificate (`Green38Proofs/Witness367.lean`):**
   Calling `decide` directly on `IntersectsOnlyAtZero A` would force the Lean kernel (and external Palomar replay kernels) to evaluate `A - A` (`367^2 = 134,689` pointwise vector subtractions and `Finset` deduplication insertions in `Fin 5 → ZMod 7`). Instead:
   - Each vertex $u \in \{0,\dots,6\}^5$ is packed as a strictly sorted base-7 natural $\mathrm{idx}(u) = \sum_{k=0}^4 u_k 7^k \in [0, 16807)$, partitioned into `23` blocks (`block_00 .. block_22`) of at most `16` codes each (`witnessBlocks_sumLengths : sumLengths witnessBlocks = 367 := rfl` and `witnessBlocks_allLt16807 : allBlocksLt16807 witnessBlocks = true := rfl`).
   - All $\binom{367}{2} = 67,161$ upper-triangular ordering-and-separation checks (`natLtAndSep`) are partitioned across **`23` independent top-level `:= rfl` chunk theorems** (`chunk_00 .. chunk_22`, `checkHeadBlock block_i blocks_{i+1} = true := rfl`, at most $16 \times 366 = 5,856$ elementary `Nat` comparisons per declaration) so every kernel resets its WHNF reduction arena between chunks.
   - Projecting `witnessCodes_pairwise_ltAndSep` onto its strict-order component yields `witnessCodes_pairwise_lt`, which together with `encodeF75_decodeF75` (`omega`) proves `witnessFinset367.card = 367` (`nodup_map_decodeF75`).
   - Two $7 \times 7$ `Fin 7` truth-table lemmas (`fin7_diffOk_symm` and `fin7_diffOk_ne_small`, `49` cases each) lift `witnessCodes_pairwise_separated` (`natSeparated`) to `IntersectsOnlyAtZero witnessFinset367`.

3. **Strong-Product Supermultiplicativity & Analytic Tail (`Supermultiplicativity.lean`, `AnalyticLowerBound.lean`):**
   Concatenating `A ×ˢ B` via `concatVec : F7 m × F7 k ↪ F7 (m + k)` proves `validCardinalities_mul` and `validCardinalities_succ` (by multiplying with `{0} : Finset (F7 1)`), yielding $367^{\lfloor n/5 \rfloor} \in \mathrm{ValidCardinalities}\;n$ and $(367 : \mathbb{R})^{\lfloor n/5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$ via `le_csSup`. Setting $r = (C_1 - \varepsilon)/C_1 \in (0, 1)$ for $\varepsilon \in (0, C_1)$, `tendsto_pow_atTop_nhds_zero_of_lt_one` gives $r^n \le 1/367$ eventually; multiplying by $C_1^n \le C_1^{5\lfloor n/5 \rfloor + 5} = 367 \cdot 367^{\lfloor n/5 \rfloor}$ yields $(C_1 - \varepsilon)^n \le 367^{\lfloor n/5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$.

---

## 3. Specification Alignment & Intra-Repository Hygiene Audit

Upstream alignment below is verified by direct source comparison against `google-deepmind/formal-conjectures` commit `6a5b92145f554e549ed442c6643794b8ecf62431`:

| Declaration | Upstream Reference (`google-deepmind/formal-conjectures` @ `6a5b9214`) | Status in `Solution.lean` |
| :--- | :--- | :--- |
| `𝔽₇` | `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` (`𝔽 7 n`) | Definitionally inlined (`Fin n → ZMod 7`) |
| `Green38.IntersectsOnlyAtZero` | `FormalConjectures/GreensOpenProblems/38.lean` (L47–48) | Verbatim definition |
| `Green38.ValidCardinalities` | `FormalConjectures/GreensOpenProblems/38.lean` (L51–52) | Verbatim definition |
| `Green38.LargestAdmissibleCardinality` | `FormalConjectures/GreensOpenProblems/38.lean` (L73–74) | Verbatim definition |
| `Green38.C₁` | `FormalConjectures/GreensOpenProblems/38.lean` (L77) | Verbatim definition (`(367 : ℝ) ^ (5⁻¹ : ℝ)`) |
| `Green38.green_38.test_zero_mem_validCardinalities` | `FormalConjectures/GreensOpenProblems/38.lean` (L140–141) | **Proved** (verbatim signature) |
| `Green38.green_38.test_bound_above` | `FormalConjectures/GreensOpenProblems/38.lean` (L147–148) | **Proved** (verbatim signature) |
| `Green38.card_367_mem_validCardinalities_five` | Repository theorem for `[Po20, Section 9.1]` ($367 \in \mathrm{ValidCardinalities}\;5$) | **Proved** (selected in `comparator.json`) |
| `Green38.validCardinalities_mul` | Repository strong-product supermultiplicativity theorem | **Proved** (selected in `comparator.json`) |
| `Green38.validCardinalities_succ` | Repository zero-coordinate monotonicity theorem | **Proved** (selected in `comparator.json`) |
| `Green38.pow_367_div_five_mem_validCardinalities` | Repository fifth-power block product membership theorem | **Proved** (selected in `comparator.json`) |
| `Green38.pow_367_div_five_le_largestAdmissible` | Repository non-asymptotic `sSup` lower bound for all $n \in \mathbb{N}$ | **Proved** (selected in `comparator.json`) |
| `Green38.green_38.variants.best_lower` | `FormalConjectures/GreensOpenProblems/38.lean` (L116–117) | **Proved** (verbatim signature) |
| `Green38.green_38_variants_best_lower` | Repository flat underscore alias of `green_38.variants.best_lower` | **Proved** (selected in `comparator.json`) |

- **Non-Vacuity of `sSup` on `ℕ`:** `Nat` is a `ConditionallyCompleteLinearOrderBot`; `Green38.green_38.test_zero_mem_validCardinalities` and `Green38.green_38.test_bound_above` certify non-emptiness and `BddAbove (ValidCardinalities n)` (bounded by $7^n$), ensuring `sSup (ValidCardinalities n)` equals the maximum admissible cardinality for every $n \in \mathbb{N}$.
- **Scope of `Audit.lean`:** `Audit.lean` is a purely intra-repository compile-time check: it verifies via `collectAxioms` that the nine `Solution.lean` theorems selected in `comparator.json` depend only on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`, `0` custom axioms; deliberate `sorry` placeholders appear only in `Challenge.lean`) and checks string equality of the definition block (`abbrev 𝔽₇` through `noncomputable def C₁`) between the submitted `Challenge.lean` and `Solution.lean` within this repository. Agreement with upstream `google-deepmind/formal-conjectures` is established by direct comparison against commit `6a5b92145f554e549ed442c6643794b8ecf62431` rather than by `Audit.lean`.
