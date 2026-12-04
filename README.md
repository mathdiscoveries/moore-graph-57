# Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57 (`MooreGraph57`)

**Companion page:** https://mathdiscoveries.org/results/moore-graph-57  
**Author:** Tyler B. Hughes  
**License:** Apache-2.0  
**Toolchain:** Lean `v4.35.0` with Mathlib `v4.35.0` (`lean-toolchain`)  
**Status:** Unrefereed. Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

A diameter-2 Moore graph of degree `57` is a strongly regular graph $\Gamma = \operatorname{srg}(3250, 57, 0, 1)$. Its existence has remained open since Hoffman and Singleton (1960). This Lean 4 + Mathlib package formalizes **33 Palomar-compared theorems** across **265 public declarations** (`17` `.lean` files; `33/35` = `94.3%` exact) inside the pure Lean 4 kernel (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

- **21 unconditional theorems (`11` binder-bearing with separate non-vacuity witnesses and `10` closed):**
  - Hoffman–Singleton degree theorem (`d ∈ {2, 3, 7, 57}`),
  - depth-2 matching system extraction from any finite graph satisfying `IsMooreGraph G k` (coinciding with diameter-2 Moore graphs for `k ≥ 2`, and also admitting `K₂` at `k = 1` with `Fin 0`),
  - spectral denominator factorizations (`750, 975, 3250`) and Petersen `p = 3, 5` Brauer counterexamples,
  - self-contained pure-$\mathbb{Z}$ prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`),
  - strict `2`-regularity of displacement sets (`dispSet_two_regular`) and non-abelian Frobenius `F_{21}, F_{39}, F_{55}, F_{57}` disjointness (`frobenius_all_four_disjoint`) for any `IsMooreGraph G d`,
  - `3584 / 9` edge-subconstituent 4-class Delsarte Farkas certificate (`edge_subconstituent_delsarte_farkas`) and exact rational Krein evaluations `(0, 0, 35 / 18)` (with five-coordinate primal sum `3584 / 9`, `edge_subconstituent_krein_exact_values`),
  - rational objective-`400`, selected block-PSD quadratic-form, and scalar Krein checks across both vertex- and edge-rooted branches (`terwilliger_400_primal_barrier_witnesses`; assembly into a full feasible rooted moment matrix is not formalized),
  - `C_15` `E_7` spectral cut from `24` to `17` admissible pairs (`c15_e7_cut_24_to_17`),
  - universal non-perfect wreath-product and group-free half-fiber imprimitivity obstructions eliminating all `28` nontrivial regular block groups of order `m ≥ 2` dividing `56`, plus non-regular `S_3` sign ambiguity,
  - exact post-`F_1`-normalization `S_q × S_q` gauge-action stabilizer equivalence and exact order `2 * ((q - 2)!)^2` for `q ≥ 4`,
  - all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations (`64` vertex, `125` edge), and `41` valency-sum equations (`16` vertex, `25` edge) for the supplied subconstituent arrays (`|V| = 3192` and `|V| = 3136`; `vertexSubconstituent_scheme_structure_identities`, `edgeSubconstituent_scheme_structure_identities`),
  - full `0..343` `4`-cell rational PSD scan (`four_cell_rational_psd_scan_0_to_343`) certifying cell-size sum `3250`, symmetry and row sums of `fourCellEdges t` and compressed spectral numerators `M_7(t)` / `M_{-8}(t)`, nonnegativity of all `10,320` principal minors (`344 × 2 × 15`) and full rational quadratic-form PSD on `0 ≤ t ≤ 343`, and strict negativity of the `{0, 3}` minor and quadratic form of `M_{-8}(t)` for `344 ≤ t ≤ 399`,
  - complete `19`-semiprime displacement census (`semiprime_19_displacement_census`) certifying all `15` cyclic semiprimes `C_{pq}` (`12` eliminated with `0` survivors, `C_15`: `24 → 17`, `C_35`: unique profile, `C_55`: unique profile) and all `4` non-abelian Frobenius semiprimes `F_{pq} = C_p ⋊ C_q` (`F_21: 6`, `F_39: 1`, `F_55: 19`, `F_57: 1`) over `{3, 5, 7, 11, 13, 19}`, retiring former barrier `E3` completely.
- **12 theorems for any degree-57 Moore graph, if one exists (equivalently, conditional on the negation of the registered open problem `MooreGraph57.Moore57Nonexistence`):**
  - spectral idempotent algebra, `ℤ_p`-integrality scope (`p ∈ {2, 3, 5, 7, 11, 13, 19}`), negative trace `tr(P_g E_{-8}) = -1` whenever `a_0(g) = 0` and `a_1(g) = 65`, and Hoffman `400`-coclique rigidity,
  - neighborhood faithfulness, order-`7` star-fixing & Brauer traces, computer-free `C_49` elimination, order-`49` subgroup reduction to `|Fix(E)| = 2`, and `343 ∤ |Aut(Γ)|`,
  - odd-order `a_1 ≤ 500` and extremal `p = 5, a_0 = 0, a_1 = 500` strict equitability,
  - order-`3` pinning, order-`5` trichotomy, `C_15` fixed-point collapse, elimination of commuting order-`3` and order-`25` subgroups, and elimination of `C_65`,
  - edge-subconstituent coclique bound `α(Γ[R_{uv}]) ≤ 398` and vertex-subconstituent bound `α(Γ₂(v₀)) ≤ 399`,
  - symmetry-free bordered-PSD upper bound `tr X ≤ 400`,
  - `R_{uv}` `55`-regularity (`3136` vertices) and edge-disjoint `400`-coclique `48 × 48` `8`-regular subgrid incidence rigidity,
  - induced forest (`≤ 499`), induced bipartite (`≤ 800`, pinned at `800`/`799`), and disjoint `400`-coclique packing (`≤ 7`) bounds,
  - `400`-coclique `343`-intersection gap, order-`7` projective-plane incidence axioms, `Q_{343}` strict equitability, and `2793` anti-flag bijection,
  - induced `r`-regular profile (`nPSD r` for `r ≤ 56`), exact `n_max(56) = 3192` uniqueness at `Γ₂(v₀)`, bipartite average degree `≤ 8`, `χ(Γ) ≥ 9`, and any proper `9`-coloring with seven `400`-cocliques forces the remaining two color classes to be `225` and `225` joined by a `1`-regular perfect matching,
  - per-fiber `(28, 28)` half-fiber imprimitivity no-go around every vertex `v₀`.

## Package Layout

- `Challenge.lean` — standalone Palomar specification declaring the pure definitions, registered open problem `Moore57Nonexistence`, and all 33 compared theorem statements (`sorry` in theorem bodies only).
- `Solution.lean` — imports and re-exports the proved `MooreGraph57` library (`0 sorry`).
- `comparator.json` — Palomar Comparator manifest mapping all 33 compared theorems with permitted axioms `["propext", "Quot.sound", "Classical.choice"]`.
- `MooreGraph57.lean` — root umbrella module importing all ten public `MooreGraph57.*` library modules.
- `MooreGraph57/Defs.lean` — shared pure specification definitions (`IsMooreGraph`, `IsMoore57`, `Moore57Nonexistence`, spectral idempotents, `Depth2MatchingSystem`, `nPSD`, `Fix`/`dispSet`/`a0`/`a1`, `gaugeAct`, `c15SchurAdmissible`, vertex/edge association-scheme arrays, `4`-cell spectral Gram/minor definitions, and `19`-semiprime admissibility predicates) aligned verbatim with `Challenge.lean`.
- `MooreGraph57/Basic.lean` — `Cycle5`/`Petersen` witnesses, rational spectral idempotent identities, `ℤ_p`-integrality scope, and Hoffman coclique rigidity.
- `MooreGraph57/WreathImprimitivity.lean` — depth-2 matching systems, wreath-product and half-fiber imprimitivity no-go theorems, and non-perfectness of every finite group of order `m ≥ 2` dividing `56`.
- `MooreGraph57/SubgraphRigidity.lean` — induced forest/bipartite/packing bounds, `343`-intersection projective-plane boundary, `nPSD` profile, `n_max(56) = 3192`, and `9`-coloring rigidity.
- `MooreGraph57/BrauerAutomorphisms.lean` — rational cyclotomic linear algebra, Hoffman–Singleton degree theorem, `343 ∤ |Aut(Γ)|`, `p = 5` equitability, and Frobenius disjointness.
- `MooreGraph57/BrauerTraceRank.lean` — public pure-`ℤ` prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`).
- `MooreGraph57/Extensions.lean` — `α(Γ[R_{uv}]) ≤ 398`, `α(Γ₂(v₀)) ≤ 399`, `3584 / 9` Farkas certificate and exact Krein evaluations `(0, 0, 35 / 18)`, bordered-PSD `≤ 400` bound and rational block-PSD/Krein checks, `48 × 48` subgrid incidence rigidity, `C_15`/`C_65`/commuting `C_3 × P_{25}` obstructions, `24 → 17` cut, exact `S_q × S_q` gauge stabilizer, and unified compared theorem surface.
- `MooreGraph57/TableIdentitiesCore.lean` & `MooreGraph57/TableIdentities.lean` — zero-Mathlib pure-kernel certification and public `Finset.sum` bridge proving all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations (`64` vertex, `125` edge), and `41` valency-sum equations (`16` vertex, `25` edge) for the supplied subconstituent arrays (`|V| = 3192` and `|V| = 3136`).
- `MooreGraph57/FourCell.lean` — pure-kernel symbolic certification of the `0..343` `4`-cell rational PSD scan (`four_cell_rational_psd_scan_0_to_343`: all `10,320` principal minors, full quadratic-form PSD, and sharp failure on `344..399`).
- `MooreGraph57/SemiprimeCert.lean` & `MooreGraph57/SemiprimeCensus.lean` — zero-Mathlib pure-kernel finite list certificates and public certification of the complete `19`-semiprime displacement census (`semiprime_19_displacement_census`: all `15` cyclic `C_{pq}` and all `4` non-abelian Frobenius `F_{pq}` over `{3, 5, 7, 11, 13, 19}`, retiring former barrier `E3` completely).
- `MooreGraph57/Sanity.lean` — ordinary `∃ …, True` non-vacuity witnesses for all 11 binder-bearing unconditional theorems, `L ↔ ¬ Moore57Nonexistence` receipts for all 12 `IsMoore57`-hypothesized theorems, and affirmative + negative tests for all 44 non-exempt definitions in `Challenge.lean` (`112` theorems total incl. `base_moore57_iff`).
- `MooreGraph57/Verify.lean` — `#check @...` and `#print axioms ...` covering 100% (`265 / 265`) of public library declarations.
- `MooreGraph57/BARRIERS.md` — honest accounting of upgrades, the two remaining genuine irreducible literature barriers (`E1`–`E2`; zero compute-scale barriers), and open hardening debt outside Lean.
- `https://mathdiscoveries.org/results/moore-graph-57` — companion write-up and canonical claim ledger scoped to exact checked quantifiers.

## Verification

```sh
lake build MooreGraph57 Challenge Solution MooreGraph57.Sanity MooreGraph57.Verify
```

See `formalization.yaml` and `MooreGraph57/BARRIERS.md` for full scope, sources, and barrier boundaries.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
