# Ben Green's Open Problem 38: Shannon Capacity of $C_7$ (`green38-shannon-c7-lean`)

Unconditional, `sorry`-free, `native_decide`-free, custom-axiom-free **Lean `v4.36.0` (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)** formalization of the Polak–Schrijver $367^{1/5} \approx 3.2578659668$ lower bound on the Shannon capacity of the $7$-cycle $C_7$ (**Ben Green's Open Problem 38** / **Terence Tao's Optimization Constant `9a`**), matching [`FormalConjectures/GreensOpenProblems/38.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/38.lean) in `google-deepmind/formal-conjectures` verbatim on all definitions and theorem types.

## Verified Public Theorems (`Solution.lean`)

Inside `namespace Green38` (with `abbrev 𝔽₇ (n : ℕ) := Fin n → ZMod 7`):

1. **`Green38.card_367_mem_validCardinalities_five`**
   $$367 \in \mathrm{ValidCardinalities}\;5$$
   Certifies a `367`-element independent set in $C_7^{\boxtimes 5} \subset \mathbb{F}_7^5$ discovered via a `65,536`-shift NVIDIA CUDA 5-axis Kronecker sweep and verified in `23` WHNF-sliced `:= rfl` suffix chunks (`16` rows per chunk, zero kernel evaluation of `A - A`).
2. **`Green38.validCardinalities_mul`** & **`Green38.validCardinalities_succ`**
   $$a \in \mathrm{ValidCardinalities}\;m \to b \in \mathrm{ValidCardinalities}\;k \to a \cdot b \in \mathrm{ValidCardinalities}\;(m + k)$$
   $$a \in \mathrm{ValidCardinalities}\;m \to a \in \mathrm{ValidCardinalities}\;(m + 1)$$
3. **`Green38.pow_367_div_five_mem_validCardinalities`** & **`Green38.pow_367_div_five_le_largestAdmissible`**
   $$\forall n \in \mathbb{N},\quad 367^{\lfloor n / 5 \rfloor} \in \mathrm{ValidCardinalities}\;n \quad\text{and}\quad (367 : \mathbb{R})^{\lfloor n / 5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$$
4. **`Green38.green_38.variants.best_lower`** (and flat alias **`Green38.green_38_variants_best_lower`**)
   $$\forall \varepsilon \in (0, C_1),\; \forall^{\infty} n \in \mathbb{N},\quad (C_1 - \varepsilon)^n \le \mathrm{LargestAdmissibleCardinality}\;n, \qquad C_1 = 367^{1/5}.$$

## Repository Layout (Palomar `v0.4`)

- `Challenge.lean` — Frozen challenge specification matching `FormalConjectures/GreensOpenProblems/38.lean`.
- `Solution.lean` — Complete solution exporting the identical definition block and discharging every theorem.
- `Green38Proofs/Defs.lean` — Pairwise coordinate-separation characterization of `IntersectsOnlyAtZero` and `7^n` upper bound.
- `Green38Proofs/Witness367.lean` — 6-kernel WHNF-safe `23`-chunk base-7 certificate for `367 ∈ ValidCardinalities 5`.
- `Green38Proofs/Supermultiplicativity.lean` — Strong-product concatenation and zero-padding supermultiplicativity.
- `Green38Proofs/AnalyticLowerBound.lean` — Geometric decay bridge proving $(C_1 - \varepsilon)^n \le 367^{\lfloor n / 5 \rfloor} \le \mathrm{LargestAdmissibleCardinality}\;n$.
- `Audit.lean` — Compile-time `collectAxioms` check (`[propext, Classical.choice, Quot.sound]` only) and `Challenge.lean`/`Solution.lean` prefix identity check.
- `comparator.json` & `formalization.yaml` — Palomar `v0.4` multi-kernel comparator configuration and formalization metadata.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md` — Mathematical exposition and 6-kernel WHNF engineering audit.

## Building & Auditing

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`). Solo author: **Tyler Wildberger** ([ORCID 0009-0004-8896-0539](https://orcid.org/0009-0004-8896-0539)).
