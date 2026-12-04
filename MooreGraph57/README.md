# `MooreGraph57` — Pure-Kernel Lean 4 Formalization for the Open Degree-57 Moore Graph

**Author:** Tyler B. Hughes (Generated and checked by AI systems.)  
**Review status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` with Mathlib `v4.35.0` (`lean-toolchain`)  
**Verification gate:** Pure-kernel Lean 4 (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) across **`265` of `265` public declarations** checked in `MooreGraph57/Verify.lean`, with **33 Palomar-compared theorems** in `Challenge.lean` / `Solution.lean` / `comparator.json` (`33/35` = `94.3%` exact: `21` unconditional — `11` binder-bearing with separate non-vacuity witnesses and `10` closed — and `12` for any degree-`57` Moore graph, if one exists, equivalently conditional on the negation of the registered open problem `MooreGraph57.Moore57Nonexistence`), `11` ordinary non-vacuity witnesses, `12` conditional `L ↔ ¬ Moore57Nonexistence` receipts, and `88` affirmative/negative definition tests across all `44` non-exempt definitions in `MooreGraph57/Sanity.lean`. See `MooreGraph57/BARRIERS.md` and the companion archive at `https://mathdiscoveries.org/results/moore-graph-57` for full scope, remaining irreducible literature barriers (`E1`–`E2`; zero compute-scale barriers), and open hardening debt.

---

## 1. Scope and Coverage

This library formalizes structural, spectral, wreath-imprimitivity, subgraph-rigidity, and automorphism-obstruction theorems for a hypothetical $57$-regular Moore graph $\Gamma = \operatorname{srg}(3250, 57, 0, 1)$, matching the companion claim ledger at `https://mathdiscoveries.org/results/moore-graph-57`:

- **33 compared theorems in pure-kernel Lean 4 (`C01`–`C33`; `33/35` = `94.3%` exact):**
  - **21 unconditional theorems (`C01`–`C21`: `11` binder-bearing with separate non-vacuity witnesses and `10` closed):** Hoffman–Singleton degree theorem (`d ∈ {2, 3, 7, 57}`), depth-2 matching system extraction (`IsMooreGraph G k`), spectral denominator factorizations (`750, 975, 3250`), Petersen `p = 3, 5` Brauer counterexamples, pure-$\mathbb{Z}$ prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`), displacement-set strict `2`-regularity (`dispSet_two_regular`) and Frobenius `F_{21}, F_{39}, F_{55}, F_{57}` disjointness (`frobenius_all_four_disjoint`) for any `IsMooreGraph G d`, `3584 / 9` edge-subconstituent 4-class Delsarte Farkas certificate (`edge_subconstituent_delsarte_farkas`) and exact rational Krein evaluations `(0, 0, 35 / 18)` (`edge_subconstituent_krein_exact_values`), rational objective-`400`, selected block-PSD quadratic-form, and scalar Krein checks across both vertex- and edge-rooted branches (`terwilliger_400_primal_barrier_witnesses`; assembly into a full feasible rooted moment matrix is not formalized), `C_15` `E_7` spectral cut `24 → 17` (`c15_e7_cut_24_to_17`), universal non-perfect wreath-product imprimitivity obstruction, non-perfectness of every finite group of order `m ≥ 2` dividing `56`, elimination of all `28` nontrivial regular block groups of order `m ≥ 2` dividing `56`, group-free half-fiber imprimitivity no-go, non-regular `S_3` sign ambiguity, exact post-`F_1`-normalization `S_q × S_q` gauge-action stabilizer (`2 * ((q - 2)!)^2`), full pure-kernel certification of all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations, and `41` valency-sum equations for the supplied subconstituent arrays (`vertexSubconstituent_scheme_structure_identities`, `edgeSubconstituent_scheme_structure_identities`), the full `0..343` `4`-cell rational PSD scan certifying all `10,320` principal minors, full quadratic-form PSD on `0 ≤ t ≤ 343`, and strict failure on `344 ≤ t ≤ 399` (`four_cell_rational_psd_scan_0_to_343`), and the complete `19`-semiprime displacement census across all `15` cyclic `C_{pq}` (`12` eliminated, `C_15`: `24 → 17`, `C_35`: `1`, `C_55`: `1`) and all `4` non-abelian Frobenius `F_{pq}` (`F_21: 6`, `F_39: 1`, `F_55: 19`, `F_57: 1`) over `{3, 5, 7, 11, 13, 19}` (`semiprime_19_displacement_census`).
  - **12 theorems for any degree-`57` Moore graph, if one exists (equivalently, conditional on `¬ MooreGraph57.Moore57Nonexistence`, `C22`–`C33`):** spectral idempotent algebra / `ℤ_p`-integrality scope / negative trace `tr(P_g E_{-8}) = -1` at `(a_0, a_1) = (0, 65)` / Hoffman `400`-coclique rigidity, neighborhood faithfulness and order-`7`/`49`/`343` automorphism obstructions (`343 ∤ |Aut(Γ)|`), odd-order `a_1 ≤ 500` and extremal `p = 5` strict equitability, order-`3`/`5`/`C_15`/commuting-`C_3 × P_{25}`/`C_65` obstructions, edge-subconstituent coclique bound `α(Γ[R_{uv}]) ≤ 398`, vertex-subconstituent bound `α(Γ₂(v₀)) ≤ 399`, symmetry-free bordered-PSD upper bound `tr X ≤ 400`, `R_{uv}` `55`-regularity and edge-disjoint `400`-coclique `48 × 48` subgrid incidence rigidity, induced forest (`≤ 499`) / bipartite (`≤ 800`, pinned at `800`/`799`) / disjoint `400`-coclique packing (`≤ 7`) bounds, `343`-intersection gap with order-`7` projective-plane incidence axioms / `Q_{343}` equitability / `2793` anti-flag bijection, induced `r`-regular profile (`nPSD r` for `r ≤ 56`) / exact `n_max(56) = 3192` uniqueness at `Γ₂(v₀)` / `χ(Γ) ≥ 9` / any proper `9`-coloring with seven `400`-cocliques forcing the remaining two classes to be `225` and `225` joined by a `1`-regular perfect matching, and per-fiber `(28, 28)` half-fiber imprimitivity no-go.
- **Registered open problem (`MooreGraph57.Moore57Nonexistence`):** Neither proved nor refuted in this package; every `IsMoore57`-hypothesized theorem carries an axiom-clean `L ↔ ¬ Moore57Nonexistence` receipt in `MooreGraph57/Sanity.lean`.
- **2 genuine irreducible literature barriers outside Lean (`E1`–`E2`; zero compute-scale barriers, see `MooreGraph57/BARRIERS.md`):**
  - `E1` (`external_literature_not_in_mathlib`): general prime-power `p^k` (`k ≥ 2`) / `p`-group Broué–Bouc–Thévenaz Brauer-quotient lattice theorem (Krull–Schmidt for `ℤ_p P`-lattices not yet in Mathlib `v4.35.0`).
  - `E2` (`external_literature_not_in_mathlib`): isomorphism of the order-7 projective plane `(X, Y)` at `|C₁ ∩ C₂| = 343` to `PG(2, 7)` (classical uniqueness of Pierce 1953 / Hall 1953–1954 not yet in Mathlib `v4.35.0`).
  *(Former barrier `E3` has been retired completely into pure-kernel Lean 4 via `C20` and `C21`.)*
- **Open hardening debt (outside this package):** assembling the checked block-PSD / Krein witnesses in `terwilliger_400_primal_barrier_witnesses` into a full feasible rooted moment matrix, deriving `vertexSchemeP`, `edgeSchemeP`, `fourCellEdges`, `p ∈ {11, 13, 19}` Ishida prime profiles, and general `C_{pq}`/`F_{pq}` character-orthogonality identities from graph incidence on an arbitrary `IsMoore57 G`, and small finite auxiliary Python certificates (`p = 7` `8`-cell intervals, `C_7 × C_7` `18/35` profiles, fixed `2`-cell/`9`-cell checks, `50`-vertex Hoffman–Singleton `p = 5` witness, and Sidon/Petersen census) are tracked separately in `MooreGraph57/BARRIERS.md` Section 3.

Non-vacuity of `IsMooreGraph G k` is constructively witnessed in `Basic.lean` by the `5`-cycle (`Cycle5`, `k = 2, v = 5`) and the Petersen graph (`Petersen`, `k = 3, v = 10`).

---

## 2. File Inventory (`17` `.lean` files, `265` Verified Public Declarations)

| File | Lines | Public Decls in `Verify.lean` | Role |
| :--- | ---: | ---: | :--- |
| `Challenge.lean` | 1,202 | — | Frozen Palomar specification (`33` compared theorems, `45` definitions/structures incl. `Moore57Nonexistence`) |
| `Solution.lean` | 17 | — | Palomar solution re-exporting `MooreGraph57` (`0 sorry`) |
| `MooreGraph57.lean` | 18 | — | Root umbrella module |
| `MooreGraph57/Defs.lean` | 549 | *(counted with `Basic`, `TableIdentities`, `FourCell`, & `SemiprimeCensus`)* | Shared pure specification definitions matching `Challenge.lean` |
| `MooreGraph57/Basic.lean` | 1,277 | 119 | `Cycle5`/`Petersen` witnesses, rational spectral idempotents, `ℤ_p`-integrality scope, Hoffman coclique rigidity |
| `MooreGraph57/WreathImprimitivity.lean` | 1,222 | 23 | Depth-2 matching systems, universal `S_r ≀ G` no-go, non-perfectness of every finite group of order `m ≥ 2` dividing `56`, half-fiber no-go, `S_3` ambiguity |
| `MooreGraph57/SubgraphRigidity.lean` | 1,228 | 20 | Forest/bipartite/packing bounds, `343`-intersection projective-plane boundary, `nPSD`, `n_max(56) = 3192`, `9`-coloring rigidity |
| `MooreGraph57/BrauerAutomorphisms.lean` | 4,084 | *(counted with `BrauerTraceRank`)* | Rational cyclotomic linear algebra, Hoffman–Singleton degree theorem, `343 ∤ |Aut(Γ)|`, `p = 5` equitability, Frobenius disjointness |
| `MooreGraph57/BrauerTraceRank.lean` | 43 | 48 | Pure-`ℤ` prime-order Brauer trace–rank theorem (`prime_order_brauer_trace_rank`) |
| `MooreGraph57/Extensions.lean` | 2,407 | 33 | `α(Γ[R_{uv}]) ≤ 398`, `α(Γ₂(v₀)) ≤ 399`, `3584 / 9` Farkas certificate & exact Krein evaluations `(0, 0, 35 / 18)`, bordered-PSD `≤ 400` bound & rational block-PSD/Krein checks, `48 × 48` subgrid incidence rigidity, `C_15`/`C_65`/commuting `C_3 × P_{25}` obstructions, `24 → 17` cut, exact `S_q × S_q` gauge stabilizer, unified compared surface |
| `MooreGraph57/TableIdentitiesCore.lean` | 290 | *(private core)* | Zero-Mathlib pure-kernel `Init`-only certification of all `189` structure-constant equations (`64` vertex, `125` edge), `189` eigenmatrix homomorphism equations (`64` vertex, `125` edge), and `41` valency-sum equations (`16` vertex, `25` edge) |
| `MooreGraph57/TableIdentities.lean` | 198 | 10 | Public `Finset.sum` bridge exposing `vertexSubconstituent_scheme_structure_identities` and `edgeSubconstituent_scheme_structure_identities` (+ `8` scheme defs in `Defs.lean`) |
| `MooreGraph57/FourCell.lean` | 667 | 5 | Pure-kernel symbolic certification of the `0..343` `4`-cell rational PSD scan (`four_cell_rational_psd_scan_0_to_343`: all `10,320` principal minors, full quadratic-form PSD, and sharp failure on `344..399`; + `4` four-cell defs in `Defs.lean`) |
| `MooreGraph57/SemiprimeCert.lean` | 422 | *(private core)* | Zero-Mathlib pure-kernel `Init`-only finite list, nodup, filter, and parameter-coverage certificates for `C_15` (`24 → 17`), `F_21` (`6`), and `F_55` (`19`) |
| `MooreGraph57/SemiprimeCensus.lean` | 1,253 | 7 | Pure-kernel certification of the complete `19`-semiprime displacement census (`semiprime_19_displacement_census`: all `15` cyclic `C_{pq}` and `4` non-abelian Frobenius `F_{pq}` over `{3, 5, 7, 11, 13, 19}`; + `6` semiprime defs in `Defs.lean`) |
| `MooreGraph57/Sanity.lean` | 769 | — | `11` ordinary non-vacuity witnesses, `12` `L ↔ ¬ Moore57Nonexistence` receipts, `88` pos/neg definition tests across `44` non-exempt definitions (`112` theorems total incl. `base_moore57_iff`) |
| `MooreGraph57/Verify.lean` | 566 | — | `#check @...` and `#print axioms ...` on all `265` public declarations |
| **Total** | **16,212** | **265** | **Palomar Comparator target (`33 / 33`), pure Lean 4 kernel (`33 / 35` = `94.3%` exact)** |

---

## 3. Verification Commands

```sh
lake build MooreGraph57 Challenge Solution MooreGraph57.Sanity MooreGraph57.Verify
```

Every proof in `MooreGraph57` uses only `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 admit`, `0 native_decide`).
