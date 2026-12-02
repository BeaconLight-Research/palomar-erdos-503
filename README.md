# Erdős Problem 503 — General and Tight Lower Bounds in Lean 4

Machine-checked Lean 4 / Mathlib formalization of general and tight lower bounds for **Erdős Problem 503** (maximal cardinality of an isosceles subset $A \subseteq \mathbb{R}^n$, where every three distinct points determine an isosceles triangle).

## Verified Theorems

All theorems are exported from `Solution.lean` and matched against `Challenge.lean` via `comparator.json`:

| Declaration | Bound | Construction |
|---|---|---|
| `Erdos503.erdos_503.variants.lower_bound` | $\binom{n+1}{2}$ for all $n \in \mathbb{N}$ | Verbatim upstream signature from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/503.lean`, pinned commit `fd5737c6`, existential witness formulation) |
| `Erdos503.erdos_503.variants.lower_bound_plus_one` | $\binom{n+1}{2} + 1$ for all $n \in \mathbb{N}$ | **Local extension:** regular $n$-simplex edge midpoints $\{e_i + e_j\}$ plus centroid $\frac{2}{n+1}\mathbf{1}_{n+1}$ in $\sum x_k = 2 \subset \mathbb{R}^{n+1}$ (and $\{0\}$, $\{0,1\}$ for $n = 0, 1$) |
| `Erdos503.erdos_503.variants.R6_lower` | $28$ in $\mathbb{R}^6$ | **Local extension:** 27 vertices of the Schläfli polytope $2_{21}$ (spherical two-distance set) plus circumcenter, embedded isometrically from $\sum_{k<6} x_k = 2 \subset \mathbb{R}^7$; matches Blokhuis's $\binom{8}{2} = 28$ upper bound |
| `Erdos503.erdos_503.variants.R8_lower` | $45$ in $\mathbb{R}^8$ | **Local extension:** Lisoněk's (1997) purely rational 45-point two-distance set ($36$ vectors $e_i + e_j$ plus $9$ vectors $-e_m + \frac{1}{3}\mathbf{1}_9$) in $\sum x_k = 2 \subset \mathbb{R}^9$; matches Blokhuis's $\binom{10}{2} = 45$ upper bound |

## Verification

- **Toolchain:** `leanprover/lean4:v4.35.0` with Mathlib `v4.35.0`
- **Build:**
  ```bash
  lake exe cache get
  lake --wfail build Erdos503Lower Solution
  lake build Challenge
  ```
  (`0` errors and `0` warnings for `Erdos503Lower` and `Solution`; `Challenge.lean` contains only the deliberate Palomar `sorry` placeholders)
- **Axioms:** standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); `0` `sorry` in `Erdos503Lower` and `Solution`, `0` `admit`, `0` `native_decide`

## Layout

- `Challenge.lean` — Palomar challenge statements (depends only on Lean core and Mathlib)
- `Erdos503Lower/Defs.lean` — Upstream-compatible definitions (`Set.Triplewise`, `IsIsosceles`, `Set.IsIsosceles`)
- `Erdos503Lower.lean` — Complete constructive proofs
- `Solution.lean` — Palomar solution exports matching `Challenge.lean`
- `comparator.json` — Palomar Comparator configuration
- `formalization.yaml` — Palomar Registry metadata (`v0.4`)

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream definitions `Set.Triplewise`, `IsIsosceles`, `Set.IsIsosceles`, and the theorem signature `Erdos503.erdos_503.variants.lower_bound` originate from `google-deepmind/formal-conjectures` (Apache-2.0).
