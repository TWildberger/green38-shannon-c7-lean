# Ben Green's Open Problem 38: Polak–Schrijver $367^{1/5}$ Shannon Capacity Lower Bound for $C_7$ (`green38-shannon-c7-lean`)

Stock-Mathlib **Lean `v4.36.0`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization of the Polak–Schrijver $C_1 = 367^{1/5} \approx 3.2578659668$ fifth-power lower bound on the Shannon capacity of the $7$-cycle $C_7$ (**Ben Green's Open Problem 38**, variant `Green38.green_38.variants.best_lower`). All proof modules (`Solution.lean` and `Green38Proofs/*`) contain zero `sorry`s, zero `native_decide`, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only; `Challenge.lean` contains only the deliberate Comparator challenge `sorry` placeholders).

To remain standalone over stock Mathlib without importing `FormalConjecturesUtil`, `Challenge.lean` and `Solution.lean` inline `𝔽₇ n := Fin n → ZMod 7` definitionally from [`FormalConjecturesForMathlib/Data/ZMod/Fp.lean`](https://github.com/google-deepmind/formal-conjectures/blob/6a5b92145f554e549ed442c6643794b8ecf62431/FormalConjecturesForMathlib/Data/ZMod/Fp.lean) and match [`FormalConjectures/GreensOpenProblems/38.lean`](https://github.com/google-deepmind/formal-conjectures/blob/6a5b92145f554e549ed442c6643794b8ecf62431/FormalConjectures/GreensOpenProblems/38.lean) in `google-deepmind/formal-conjectures` (at commit `6a5b92145f554e549ed442c6643794b8ecf62431`) verbatim on `Green38.IntersectsOnlyAtZero`, `Green38.ValidCardinalities`, `Green38.LargestAdmissibleCardinality`, `Green38.C₁`, `Green38.green_38.test_zero_mem_validCardinalities`, `Green38.green_38.test_bound_above`, and `Green38.green_38.variants.best_lower`, while exporting six additional public theorems/aliases listed in `comparator.json`.

**Scope & Prior-Art Note:** The exact Shannon capacity $\Theta(C_7)$ remains an open mathematical problem. Subsequent 2026 constructions improved the lower bound beyond $367^{1/5}$ (see `green_38.lower` in `FormalConjectures/GreensOpenProblems/38.lean`, including Buys, Polak, and Zuiddam's independent Lean formalization [`spectra-research/shannon-capacity-lean`](https://github.com/spectra-research/shannon-capacity-lean), arXiv:2607.29681, and `PALOMAR-2026-12-04-000055` for Lovász's upper bound `green_38.variants.best_upper`). Formalization priority for the specific fifth-power declaration `Green38.green_38.variants.best_lower` beyond a December 2026 search of Mathlib, `google-deepmind/formal-conjectures`, the Palomar Registry, and GitHub is unknown.

## Verified Public Theorems (`Solution.lean` / `comparator.json`)

Inside `namespace Green38` (with `abbrev 𝔽₇ (n : ℕ) := Fin n → ZMod 7`):

1. **`Green38.green_38.test_zero_mem_validCardinalities`** & **`Green38.green_38.test_bound_above`**
   $$0 \in \mathrm{ValidCardinalities}\;n \quad\text{and}\quad \mathrm{BddAbove}(\mathrm{ValidCardinalities}\;n)$$
   Upstream non-emptiness and $7^n$ upper-bound sanity checks ensuring `sSup (ValidCardinalities n)` is non-vacuous for every $n \in \mathbb{N}$.
2. **`Green38.card_367_mem_validCardinalities_five`**
   $$367 \in \mathrm{ValidCardinalities}\;5$$
   Proves the existence of a `367`-element admissible subset in $\mathbb{F}_7^5$ (an independent set in $C_7^{\boxtimes 5}$), witnessed explicitly by `Green38Proofs.witnessFinset367` (found via a `65,536`-shift NVIDIA CUDA 5-axis Kronecker sweep and verified in `23` WHNF-sliced `:= rfl` suffix chunks without constructing `A - A` in kernel WHNF).
3. **`Green38.validCardinalities_mul`** & **`Green38.validCardinalities_succ`**
   $$a \in \mathrm{ValidCardinalities}\;m \to b \in \mathrm{ValidCardinalities}\;k \to a \cdot b \in \mathrm{ValidCardinalities}\;(m + k)$$
   $$a \in \mathrm{ValidCardinalities}\;m \to a \in \mathrm{ValidCardinalities}\;(m + 1)$$
4. **`Green38.pow_367_div_five_mem_validCardinalities`** & **`Green38.pow_367_div_five_le_largestAdmissible`**
   $$\forall n \in \mathbb{N},\quad 367^{\lfloor n / 5 \rfloor} \in \mathrm{ValidCardinalities}\;n \quad\text{and}\quad (367 : \mathbb{R})^{\lfloor n / 5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$$
5. **`Green38.green_38.variants.best_lower`** (and flat alias **`Green38.green_38_variants_best_lower`**)
   $$\forall \varepsilon \in (0, C_1),\; \forall^{\infty} n \in \mathbb{N},\quad (C_1 - \varepsilon)^n \le \mathrm{LargestAdmissibleCardinality}\;n, \qquad C_1 = 367^{1/5}.$$

## Repository Layout (Palomar `v0.4`)

- `Challenge.lean` — Frozen Comparator challenge module (with deliberate `sorry` placeholders) matching `FormalConjectures/GreensOpenProblems/38.lean` (commit `6a5b92145f554e549ed442c6643794b8ecf62431`) on the upstream definitions and `green_38.variants.best_lower` / sanity tests, plus the intermediate fifth-power declarations.
- `Solution.lean` — Complete `sorry`-free solution exporting the identical definition block and discharging all nine declarations in `comparator.json`.
- `Green38Proofs/Defs.lean` — Pairwise coordinate-separation characterization of `IntersectsOnlyAtZero` and $7^n$ upper bound.
- `Green38Proofs/Witness367.lean` — WHNF-sliced `23`-chunk base-7 certificate for `367 ∈ ValidCardinalities 5`.
- `Green38Proofs/Supermultiplicativity.lean` — Strong-product concatenation and zero-padding supermultiplicativity.
- `Green38Proofs/AnalyticLowerBound.lean` — Geometric decay bridge proving $(C_1 - \varepsilon)^n \le 367^{\lfloor n / 5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$.
- `Audit.lean` — Intra-repository compile-time check verifying via `collectAxioms` that all nine `Solution.lean` theorems selected in `comparator.json` depend only on `[propext, Classical.choice, Quot.sound]`, and checking string equality of the local definition block (`abbrev 𝔽₇` through `noncomputable def C₁`) between `Challenge.lean` and `Solution.lean` within this repository (upstream agreement with `google-deepmind/formal-conjectures` commit `6a5b92145f554e549ed442c6643794b8ecf62431` is checked by direct source inspection).
- `comparator.json` & `formalization.yaml` — Palomar `v0.4` multi-kernel comparator configuration and formalization metadata.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md` — Mathematical exposition and WHNF engineering audit.

## Building & Auditing

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`). Solo author: **Tyler Wildberger** ([ORCID 0009-0004-8896-0539](https://orcid.org/0009-0004-8896-0539)).
