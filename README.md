# Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57 (`MooreGraph57`)

**Companion page:** https://mathdiscoveries.org/results/moore-graph-57  
**Author:** Tyler B. Hughes  
**License:** Apache-2.0  
**Toolchain:** Lean `v4.35.0` with Mathlib `v4.35.0` (`lean-toolchain`)  
**Status:** Unrefereed. Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

A diameter-2 Moore graph of degree `57` is a strongly regular graph $\Gamma = \operatorname{srg}(3250, 57, 0, 1)$. Its existence has remained open since Hoffman and Singleton (1960). This Lean 4 + Mathlib package formalizes **32 Palomar-compared theorems** across **265 declarations explicitly listed in `MooreGraph57/Verify.lean`** (`17` `.lean` files; `32/34` = `94.1%` compared ledger claims exact, plus `1` separate library helper outside `comparator.json`) inside the pure Lean 4 kernel (`0 sorry` in `Solution.lean` and library modules, `0 admit`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

- **20 unconditional theorems (`11` binder-bearing with separate non-vacuity witnesses and `9` closed):**
  - Hoffman–Singleton degree theorem (`d ∈ {2, 3, 7, 57}`),
  - depth-2 matching system extraction from any finite graph satisfying `IsMooreGraph G k` (coinciding with diameter-2 Moore graphs for `k ≥ 2`, and also admitting `K₂` at `k = 1` with `Fin 0`),
  - spectral denominator factorizations (`750, 975, 3250`) and Petersen `p = 3, 5` Brauer counterexamples,
  - self-contained pure-$\mathbb{Z}$ prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`),
  - strict `2`-regularity of displacement sets (`dispSet_two_regular`) and non-abelian Frobenius `F_{21}, F_{39}, F_{55}, F_{57}` disjointness (`frobenius_all_four_disjoint`) for any `IsMooreGraph G d`,
  - `3584 / 9` edge-subconstituent 4-class Delsarte Farkas certificate (`edge_subconstituent_delsarte_farkas`), proving the rational Farkas identity and dual-eigenmatrix Delsarte LP eigenvalue inequalities `Q a ≥ 0` (linear forms `P_{h, i}/v_i` on candidate inner distributions, not association-scheme Krein parameters `q_{ij}^k ≥ 0`),
  - rational objective-`400`, selected block-PSD quadratic-form, and scalar dual-eigenmatrix Delsarte LP eigenvalue checks (`Q a ≥ 0`, not Krein parameters) across both vertex- and edge-rooted branches (`terwilliger_400_primal_barrier_witnesses`; assembly into a full feasible rooted moment matrix is not formalized),
  - `C_15` `E_7` spectral cut from `24` to `17` admissible pairs (`c15_e7_cut_24_to_17`),
  - universal non-perfect wreath-product and group-free half-fiber imprimitivity obstructions eliminating all `28` nontrivial regular block groups of order `m ≥ 2` dividing `56`, plus non-regular `S_3` sign ambiguity,
  - exact post-`F_1`-normalization `S_q × S_q` gauge-action stabilizer equivalence and exact order `2 * ((q - 2)!)^2` for `q ≥ 4`,
  - all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations (`64` vertex, `125` edge), and `41` valency-sum equations (`16` vertex, `25` edge) for the supplied subconstituent arrays (`|V| = 3192` and `|V| = 3136`; `vertexSubconstituent_scheme_structure_identities`, `edgeSubconstituent_scheme_structure_identities`),
  - full `0..343` `4`-cell rational PSD scan (`four_cell_rational_psd_scan_0_to_343`) certifying cell-size sum `3250`, symmetry and row sums of `fourCellEdges t` and compressed spectral numerators `M_7(t)` / `M_{-8}(t)`, nonnegativity of all `10,320` principal minors (`344 × 2 × 15`) and full rational quadratic-form PSD on `0 ≤ t ≤ 343`, and strict negativity of the `{0, 3}` minor and quadratic form of `M_{-8}(t)` for `344 ≤ t ≤ 399`,
  - complete `19`-semiprime arithmetic-predicate census (`semiprime_19_displacement_census`) certifying exact solution counts to the supplied predicates `cyclicSemiprimeAdmissible` (`12` of the `15` cyclic `C_{pq}` cases have `0` solutions to `cyclicSemiprimeAdmissible`, `C_15`: `24 → 17`, `C_35`: unique profile, `C_55`: unique profile) and `frobeniusSemiprimeAdmissible` (`F_21: 6`, `F_39: 1`, `F_55: 19`, `F_57: 1`) over `{3, 5, 7, 11, 13, 19}` (deriving these predicates from `IsMoore57 G` remains open work tracked in `MooreGraph57/BARRIERS.md`; graph-level automorphism exclusions proved directly from `IsMoore57 G` are listed separately below).
- **12 theorems for any degree-57 Moore graph, if one exists (equivalently, conditional on the negation of the registered open problem `MooreGraph57.Moore57Nonexistence`):**
  - spectral idempotent algebra, `ℤ_p`-integrality scope (`p ∈ {2, 3, 5, 7, 11, 13, 19}`), conditional negative trace `tr(P_g E_{-8}) = -1` for any automorphism `g` with `a_0(g) = 0` and `a_1(g) = 65` (existence of such an automorphism left open), and Hoffman `400`-coclique rigidity,
  - **graph-level automorphism exclusions proved directly from `IsMoore57 G`:** neighborhood faithfulness, order-`7` star-fixing & Brauer traces, computer-free `C_49` elimination, order-`49` subgroup reduction to `|Fix(E)| = 2`, and `343 ∤ |Aut(Γ)|` (`moore57_automorphism_order7_49_343`); order-`3` pinning, order-`5` trichotomy, `C_15` fixed-point collapse, elimination of commuting order-`3` and order-`25` subgroups, and elimination of `C_65` (`moore57_c15_c65_automorphism_obstructions`),
  - odd-order `a_1 ≤ 500` and extremal `p = 5, a_0 = 0, a_1 = 500` strict equitability,
  - edge-subconstituent coclique bound `α(Γ[R_{uv}]) ≤ 398` and vertex-subconstituent bound `α(Γ₂(v₀)) ≤ 399`,
  - symmetry-free bordered-PSD upper bound `tr X ≤ 400`,
  - `R_{uv}` `55`-regularity (`3136` vertices) and edge-disjoint `400`-coclique `48 × 48` `8`-regular subgrid incidence rigidity,
  - induced forest (`≤ 499`), induced bipartite (`≤ 800`, pinned at `800`/`799`), and disjoint `400`-coclique packing (`≤ 7`) bounds,
  - `400`-coclique `343`-intersection gap, order-`7` projective-plane incidence axioms, `Q_{343}` strict equitability, and `2793` anti-flag bijection,
  - induced `r`-regular profile (`nPSD r` for `r ≤ 56`), exact `n_max(56) = 3192` uniqueness at `Γ₂(v₀)`, bipartite average degree `≤ 8`, `χ(Γ) ≥ 9`, and any proper `9`-coloring with seven `400`-cocliques forces the remaining two color classes to be `225` and `225` joined by a `1`-regular perfect matching,
  - per-fiber `(28, 28)` half-fiber imprimitivity no-go around every vertex `v₀`.

## Package Layout

- `Challenge.lean` — standalone Palomar specification declaring the pure definitions, registered open problem `Moore57Nonexistence`, and all 32 compared theorem statements (`sorry` in theorem bodies only).
- `Solution.lean` — imports and re-exports the proved `MooreGraph57` library (`0 sorry`).
- `comparator.json` — Palomar Comparator manifest mapping all 32 compared theorems with permitted axioms `["propext", "Quot.sound", "Classical.choice"]`.
- `MooreGraph57.lean` — root umbrella module importing all ten public `MooreGraph57.*` library modules.
- `MooreGraph57/Defs.lean` — shared pure specification definitions (`IsMooreGraph`, `IsMoore57`, `Moore57Nonexistence`, spectral idempotents, `Depth2MatchingSystem`, `nPSD`, `Fix`/`dispSet`/`a0`/`a1`, `gaugeAct`, `c15SchurAdmissible`, vertex/edge association-scheme arrays, `4`-cell spectral Gram/minor definitions, and `19`-semiprime admissibility predicates) aligned verbatim with `Challenge.lean`.
- `MooreGraph57/Basic.lean` — `Cycle5`/`Petersen` witnesses, rational spectral idempotent identities, `ℤ_p`-integrality scope, and Hoffman coclique rigidity.
- `MooreGraph57/WreathImprimitivity.lean` — depth-2 matching systems, wreath-product and half-fiber imprimitivity no-go theorems, and non-perfectness of every finite group of order `m ≥ 2` dividing `56`.
- `MooreGraph57/SubgraphRigidity.lean` — induced forest/bipartite/packing bounds, `343`-intersection projective-plane boundary, `nPSD` profile, `n_max(56) = 3192`, and `9`-coloring rigidity.
- `MooreGraph57/BrauerAutomorphisms.lean` — rational cyclotomic linear algebra, Hoffman–Singleton degree theorem, `343 ∤ |Aut(Γ)|`, `p = 5` equitability, and Frobenius disjointness.
- `MooreGraph57/BrauerTraceRank.lean` — public pure-`ℤ` prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`).
- `MooreGraph57/Extensions.lean` — `α(Γ[R_{uv}]) ≤ 398`, `α(Γ₂(v₀)) ≤ 399`, `3584 / 9` Farkas certificate with dual-eigenmatrix Delsarte LP eigenvalue inequalities `Q a ≥ 0` (not Krein parameters; a separate internal library helper `edge_subconstituent_krein_exact_values` outside `comparator.json` records the exact rational evaluations `(0, 0, 35 / 18)`), bordered-PSD `≤ 400` bound and rational block-PSD / scalar Delsarte LP eigenvalue checks, `48 × 48` subgrid incidence rigidity, `C_15`/`C_65`/commuting `C_3 × P_{25}` obstructions, `24 → 17` cut, exact `S_q × S_q` gauge stabilizer, and unified compared theorem surface.
- `MooreGraph57/TableIdentitiesCore.lean` & `MooreGraph57/TableIdentities.lean` — zero-Mathlib pure-kernel certification and public `Finset.sum` bridge proving all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations (`64` vertex, `125` edge), and `41` valency-sum equations (`16` vertex, `25` edge) for the supplied subconstituent arrays (`|V| = 3192` and `|V| = 3136`).
- `MooreGraph57/FourCell.lean` — pure-kernel symbolic certification of the `0..343` `4`-cell rational PSD scan (`four_cell_rational_psd_scan_0_to_343`: all `10,320` principal minors, full quadratic-form PSD, and sharp failure on `344..399`).
- `MooreGraph57/SemiprimeCert.lean` & `MooreGraph57/SemiprimeCensus.lean` — zero-Mathlib pure-kernel finite list certificates and public certification of the complete `19`-semiprime displacement census (`semiprime_19_displacement_census`: all `15` cyclic `C_{pq}` and all `4` non-abelian Frobenius `F_{pq}` over `{3, 5, 7, 11, 13, 19}`, retiring former barrier `E3` completely).
- `MooreGraph57/Sanity.lean` — ordinary `∃ …, True` non-vacuity witnesses for all 11 binder-bearing unconditional theorems, `L ↔ ¬ Moore57Nonexistence` receipts for all 12 `IsMoore57`-hypothesized theorems, and affirmative + negative tests for all 44 non-exempt definitions in `Challenge.lean` (`112` theorems total incl. `base_moore57_iff`).
- `MooreGraph57/Verify.lean` — `#check @...` and `#print axioms ...` covering all `265` declarations explicitly listed in `MooreGraph57/Verify.lean`.
- `MooreGraph57/BARRIERS.md` — honest accounting of upgrades, the two remaining genuine irreducible literature barriers (`E1`–`E2`; zero compute-scale barriers), and open hardening debt outside Lean.
- `https://mathdiscoveries.org/results/moore-graph-57` — companion write-up and canonical claim ledger scoped to exact checked quantifiers.

## Verification

```sh
lake build MooreGraph57 Challenge Solution MooreGraph57.Sanity MooreGraph57.Verify
```

See `formalization.yaml` and `MooreGraph57/BARRIERS.md` for full scope, sources, and barrier boundaries.

## Prior Work and Antecedents

- **Alan J. Hoffman and Robert R. Singleton**, *"On Moore graphs with diameters 2 and 3"* (`doi:10.1147/rd.45.0497`) — Proves that every diameter-2 Moore graph of degree d >= 2 has d in {2, 3, 7, 57} and leaves d = 57 open; independently proved in Lean via hoffman_singleton_degree.
- **Yawara Ishida**, *"No involutions in the missing Moore graph"* (`https://arxiv.org/abs/2606.29183`) — Establishes the prime-order Brauer trace-rank identity for strongly regular graphs and applies it to odd-order automorphisms of a degree-57 Moore graph; the prime-order trace-rank identity and order-7 spectral traces are independently proved via pure-Z lattices in Lean.
- **Willem H. Haemers**, *"Interlacing eigenvalues and graphs"* (`https://doi.org/10.1016/0024-3795(95)00199-2`) — Classical eigenvalue interlacing and Hoffman-Delsarte coclique bounds referenced in the spectral and subgraph rigidity analysis.
- **Aleksandr A. Makhnev and Dmitrii V. Paduchikh**, *"On the automorphism group of the Aschbacher graph"* (`https://www.mathnet.ru/eng/timm232`) — Classical automorphism-order analysis of a degree-57 Moore graph (order-7, 49, and 343 obstructions independently proved in moore57_automorphism_order7_49_343).
- **Martin Mačaj and Jozef Širáň**, *"Search for properties of the missing Moore graph"* (`https://zbmath.org/5689452`) — Establishes the classical upper bound |Aut(Gamma)| <= 375 and prime-power obstructions for odd-order automorphism groups (order-7, 49, and 343 obstructions independently proved in moore57_automorphism_order7_49_343).
- **Cristina Dalfó**, *"A survey on the missing Moore graph"* (`https://zbmath.org/7060500`) — Surveys distance-regularity, 400-cocliques, and structural properties of a degree-57 Moore graph.
- **Vance Faber and John Keegan**, *"Existence of a Moore graph of degree 57 is still open"* (`https://arxiv.org/abs/2210.09577`) — Confirms that the existence of a degree-57 Moore graph remains open.
- **Derek H. Smith and Roberto Montemanni**, *"The Moore Graph of Diameter 2 and Degree 57 via Cyclic Derangements"* (`doi:10.3390/axioms15050332`) — Contextual background establishing the cyclic C_56 derangement obstruction for depth-2 cross-branch matchings; motivated our independent wreath-product and Sylow-theoretic non-perfect block-group obstruction across all 28 nontrivial groups of order m >= 2 dividing 56 (which does not adapt their proof technique).
- **Paul Stankovski Wagner**, *"Less is Moore"* (`https://arxiv.org/abs/2610.04815`) — Develops radius-2 cross-fiber matching CSP search and symmetry reduction; motivates the exact post-F_1-normalization gauge stabilizer 2((q-2)!)^2 proved here.
- **W. A. Pierce**, *"The impossibility of Fano's configuration in a projective plane with eight points per line"* (`doi:10.1090/S0002-9939-1953-0058985-2`) — Classical exclusion of Fano subplanes in projective planes of order 7, cited as part of the Pierce-Hall uniqueness barrier (E2) for PG(2, 7).
- **Marshall Hall**, *"Uniqueness of the Projective Plane with 57 Points"* (`doi:10.2307/2031829`) — Classical uniqueness of the projective plane PG(2, 7) of order 7, cited as part of the Pierce-Hall uniqueness barrier (E2).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
