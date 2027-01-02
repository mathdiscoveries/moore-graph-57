/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Palomar Challenge: Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57 Standalone specification of the public definitions and 32 compared declarations (21 main results + 10 supporting lemmas/certificates + 1 named-witness Petersen strengthening; pure constant-arithmetic helpers `denom_factorizations` and `edge_subconstituent_krein_exact_values` remain audited library helpers in `MooreGraph57/Verify.lean` outside `comparator.json`) for the hypothetical diameter-2 Moore graph of degree `57` (`srg(3250, 57, 0, 1)`): - **20 unconditional declarations (`11` binder-bearing with separate non-vacuity witnesses and `9` closed):** Hoffman–Singleton degree theorem (`d ∈ {2, 3, 7, 57}`), depth-2 matching system extraction, Petersen `p = 3, 5` Brauer counterexamples (existential plus named-witness strengthening `petersenGraph_p3_p5_brauer_counterexamples`), prime-order pure-`ℤ` Brauer trace–rank theorem, strict `2`-regularity of displacement sets, non-abelian Frobenius `F_{21}, F_{39}, F_{55}, F_{57}` displacement–fixed disjointness, `R_{uv}` 4-class Delsarte Farkas certificate (`3584 / 9`) with dual-eigenmatrix Delsarte LP eigenvalue inequalities `Qᵀ a ≥ 0` (checked as the normalized linear forms `(L a)ₕ = (Qᵀ a)ₕ / mₕ ≥ 0` with `L_{h, i} = P_{h, i}/k_i`, valencies `k_i` and multiplicities `mₕ > 0`, on candidate inner distributions, not association-scheme Krein parameters `q_{ij}^k ≥ 0`), rational objective-`400` / block-PSD / scalar Delsarte LP eigenvalue checks (`Qᵀ a ≥ 0`, in the vertex-rooted cases only for the eigenvalues `7` and `-8`, not Krein parameters) across both vertex- and edge-rooted branches (without assembling a full feasible rooted moment matrix), `C_15` `E_7 ⪰ 0` spectral cut (`24 → 17`), universal non-perfect wreath-product imprimitivity obstruction, non-perfectness of all nontrivial groups of order dividing `56`, elimination of all `28` nontrivial regular block groups dividing `56`, group-free half-fiber imprimitivity no-go, non-regular `S_3` sign ambiguity, exact post-`F_1`-normalization `S_q × S_q` gauge-action stabilizer (`2 * ((q - 2)!)^2`), full pure-kernel verification of all `64` vertex-subconstituent and `125` edge-subconstituent denominator-cleared structure-constant and eigenmatrix identities, the full `0..343` `4`-cell rational PSD scan certifying all `10,320` principal minors, full quadratic-form PSD, and sharp failure for `344 ≤ t ≤ 399`, and the complete `19`-semiprime predicate census over the supplied cyclic (`12` of `15` cases have `0` solutions to `cyclicSemiprimeAdmissible`, `C_15`: `24 → 17` after filtering by `a_1(g) ≤ 500`, where the `24`-entry list includes a profile with `a_1(g) = 755`, `C_35`: `1`, `C_55`: `1`) and Frobenius (`frobeniusSemiprimeAdmissible`, with no composite-generator displacement bound: `F_21: 6, F_39: 1, F_55: 19, F_57: 1`) arithmetic predicates over `{3, 5, 7, 11, 13, 19}` (deriving the `p ∈ {11, 13, 19}` prime profiles of Ishida (2026) and the general `C_{pq}`/`F_{pq}` admissibility predicates from `IsMoore57 G` is outside this Lean package; tracked in `MooreGraph57/BARRIERS.md`). - **12 conditional declarations for any degree-57 Moore graph, if one exists (10 main results + 2 supporting propositions; equivalently, conditional on the negation of `Moore57Nonexistence`):** spectral idempotent algebra, conditional `tr(P_g E_{-8}) = -1` for any automorphism with `a_0 = 0, a_1 = 65` (existence open), and Hoffman `400`-coclique rigidity; graph-level automorphism exclusions proved directly from `IsMoore57 G` (neighborhood faithfulness, order-`7` traces, computer-free `C_49` elimination, `343 ∤ |Aut(Γ)|`, order-`3`/`5`/`C_15` pinning, no commuting `C_3 × P_{25}`, and no `C_65`); odd-order `a_1 ≤ 500` and extremal `p = 5` strict equitability; edge-subconstituent bound `α(Γ[R_{uv}]) ≤ 398`; vertex-subconstituent bound `α(Γ₂(v₀)) ≤ 399`; bordered-PSD Terwilliger bound `tr X ≤ 400` for every `IsMoore57 G` (no assumption on `Aut(G)`); edge-disjoint `400`-coclique `48 × 48` `8`-regular subgrid rigidity; induced forest/bipartite/packing bounds; `343`-intersection gap and order-`7` projective-plane boundary rigidity; induced `r`-regular profile / `n_max(56) = 3192` uniqueness / conditional `9`-coloring rigidity (for proper `9`-colorings with seven `400`-coclique classes); and per-fiber `(28, 28)` half-fiber imprimitivity no-go. Generated and checked by AI systems. -/
@[expose] public section
namespace MooreGraph57
open Finset Matrix SimpleGraph
/-! ## Section 1: Pure Public Definitions -/
/-- The Moore predicate on a nonempty finite `k`-regular graph: `0` common neighbors for adjacent pairs (triangle-free) and `1` common neighbor for distinct non-adjacent pairs ($C_4$-free); this defines a finite diameter-2 Moore graph for `k ≥ 2` and also admits `K₁` (`k = 0`) and `K₂` (`k = 1`). -/
structure IsMooreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop where
  nonempty : Nonempty V
  regular : G.IsRegularOfDegree k
  of_adj : ∀ v w, G.Adj v w → Fintype.card (G.commonNeighbors v w) = 0
  of_not_adj : Pairwise fun v w => ¬G.Adj v w → Fintype.card (G.commonNeighbors v w) = 1
/-- Specialization to the open diameter-2 Moore graph of degree `57` (`srg(3250, 57, 0, 1)`). -/
abbrev IsMoore57 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsMooreGraph G 57
/-- Open problem (Hoffman and Singleton, 1960): no diameter-2 Moore graph of degree `57` exists. Nothing in this package asserts or refutes this proposition. -/
def Moore57Nonexistence : Prop :=
  ¬ ∃ (W : Type) (hF : Fintype W) (H : SimpleGraph W) (hD : DecidableRel H.Adj),
      @IsMoore57 W hF H hD
/-- Common second neighborhood `R_{uv} = Γ₂(u) ∩ Γ₂(v)` of two vertices `u, v`. -/
def edgeSubconstituent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Finset V :=
  Finset.univ.filter fun w => w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w
/-- Rational adjacency matrix of `G`. -/
def adjQ {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  G.adjMatrix ℚ
/-- All-ones rational matrix `J` on `V`. -/
def allOnes (V : Type*) : Matrix V V ℚ :=
  Matrix.of fun _ _ => (1 : ℚ)
/-- Integer numerator matrix `N_7 = 400 I + 50 A - J` for the eigenvalue-`7` idempotent. -/
def N7 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (400 : ℚ) • (1 : Matrix V V ℚ) + (50 : ℚ) • adjQ G - allOnes V
/-- Integer numerator matrix `N_{-8} = 455 I - 65 A + J` for the eigenvalue-`-8` idempotent. -/
def Nm8 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (455 : ℚ) • (1 : Matrix V V ℚ) - (65 : ℚ) • adjQ G + allOnes V
/-- Principal spectral idempotent `E_{57} = (1 / 3250) J` of rank `1`. -/
def E57 (V : Type*) : Matrix V V ℚ :=
  (1 / 3250 : ℚ) • allOnes V
/-- Spectral idempotent `E_7 = (1 / 750) (400 I + 50 A - J)` of rank `1729`. -/
def E7 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (1 / 750 : ℚ) • N7 G
/-- Spectral idempotent `E_{-8} = (1 / 975) (455 I - 65 A + J)` of rank `1520`. -/
def Em8 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (1 / 975 : ℚ) • Nm8 G
/-- A rational matrix `M` is `ℤ_p`-integral iff `p` divides no reduced denominator of its entries. -/
def IsZpIntegralMat {V : Type*} (p : ℕ) (M : Matrix V V ℚ) : Prop :=
  ∀ u w, ¬ p ∣ (M u w).den
/-- Rational permutation matrix `(P_g)_{u, v} = δ_{g(u), v}` of a graph automorphism `g`. -/
def permMatrix {V : Type*} [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : Matrix V V ℚ :=
  Matrix.of fun u v => if g u = v then 1 else 0
/-- Directed edge count `e(S, T) = ∑_{u ∈ S} |N(u) ∩ T|`. -/
def edgesBetween {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ T).card
/-- A vertex subset `C` is a coclique (independent set) in `G` iff no two vertices of `C` are adjacent. -/
def IsCoclique {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬G.Adj u v
/-- A normalized depth-2 cross-fiber matching system on `q` fibers and `q` coordinates. -/
structure Depth2MatchingSystem (q : ℕ) where
  P : Fin q → Fin q → Equiv.Perm (Fin q)
  diag : ∀ x, P x x = 1
  inv : ∀ x y, P y x = (P x y)⁻¹
  row_bij : ∀ x a, Function.Bijective (fun y : Fin q => P x y a)
  two_step_ne_self : ∀ {x y z : Fin q}, x ≠ z → y ≠ x → y ≠ z → ∀ a, P y z (P x y a) ≠ a
  two_step_ne_direct : ∀ {x y z : Fin q}, x ≠ z → y ≠ x → y ≠ z → ∀ a, P y z (P x y a) ≠ P x z a
  two_step_inj : ∀ {x z : Fin q}, x ≠ z → ∀ a, ∀ {y₁ y₂ : Fin q},
    y₁ ≠ x → y₁ ≠ z → y₂ ≠ x → y₂ ≠ z →
    P y₁ z (P x y₁ a) = P y₂ z (P x y₂ a) → y₁ = y₂
/-- A map `block : Fin q → G` is a balanced block partition of block size `r` iff every fiber `block⁻¹(h)` has cardinality `r`. -/
def IsBalancedPartition {q : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (block : Fin q → G) (r : ℕ) : Prop :=
  ∀ h : G, (Finset.univ.filter (fun a : Fin q => block a = h)).card = r
/-- A permutation `σ : Equiv.Perm (Fin q)` lies in the imprimitive wreath product `S_r ≀ G` with regular right-translation quotient action iff there exists `g : G` with `block (σ a) = block a * g` for all `a`. -/
def InWreathProduct {q : ℕ} {G : Type*} [Group G] (block : Fin q → G)
    (σ : Equiv.Perm (Fin q)) : Prop :=
  ∃ g : G, ∀ a : Fin q, block (σ a) = block a * g
/-- Combined spectral (`400 + 50 r`), complement degree-sum, and handshaking-parity upper bound `n_PSD(r)` on the vertex count of an induced `r`-regular subgraph of a degree-57 Moore graph (`0 ≤ r ≤ 56`; for `r = 50..56`, complement degree-sum counting and, at `r = 55`, handshaking parity sharpen `400 + 50 r`). -/
def nPSD (r : ℕ) : ℕ :=
  if r ≤ 49 then 400 + 50 * r
  else if r = 50 then 2894
  else if r = 51 then 2940
  else if r = 52 then 2987
  else if r = 53 then 3036
  else if r = 54 then 3087
  else if r = 55 then 3138
  else 3193
/-- Fixed-vertex set `Fix(g) = {v ∈ V | g v = v}` of a graph automorphism `g`. -/
def Fix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : Finset V :=
  Finset.univ.filter (fun v => g v = v)
/-- Number of fixed vertices `a_0(g) = |Fix(g)|`. -/
def a0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : ℕ :=
  (Fix g).card
/-- `k`-step adjacent displacement set `S_k(g) = {v ∈ V | v ~ g^k(v)}`. -/
def dispSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : G ≃g G) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.Adj v ((g ^ k) v))
/-- Adjacent displacement count `a_1(g) = |S_1(g)| = |{v ∈ V | v ~ g(v)}|`. -/
def a1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) : ℕ :=
  (dispSet G g 1).card
/-- Permutation matrix of an arbitrary permutation `σ : Equiv.Perm V`. -/
def permMat {V : Type*} [DecidableEq V] (σ : Equiv.Perm V) : Matrix V V ℚ :=
  Matrix.of fun u v => if σ u = v then 1 else 0
/-- A symmetric off-diagonal derangement family on `q` fibers and `q` coordinates. -/
def IsSymmDerangementFamily {q : ℕ} (P : Fin q → Fin q → Equiv.Perm (Fin q)) : Prop :=
  (∀ x, P x x = 1) ∧
  (∀ x y, P y x = (P x y)⁻¹) ∧
  (∀ x y, x ≠ y → ∀ a, P x y a ≠ a)
/-- Action of the post-`F_1`-normalization gauge group `S_q^{\mathrm{fib}} × S_q^{\mathrm{coord}}` on normalized matching families: `(π, τ)` sends `P` to `(x, y) ↦ τ * P (π⁻¹ x) (π⁻¹ y) * τ⁻¹`. -/
def gaugeAct {q : ℕ} (π τ : Equiv.Perm (Fin q))
    (P : Fin q → Fin q → Equiv.Perm (Fin q)) :
    Fin q → Fin q → Equiv.Perm (Fin q) :=
  fun x y => τ * P (π⁻¹ x) (π⁻¹ y) * τ⁻¹
/-- Exact `C_15` (`a_0(5) = 0, a_0(3) = 10, a_0(15) = 0, a_1(3) = 0`) Schur character-integrality and abelian orbit-disjointness admissibility predicate on displacement pairs `(a1x, a1g)` (`a1x = a_1(5) ≤ 500`, `a1g = a_1(15)`). -/
def c15SchurAdmissible (a1x a1g : ℕ) : Prop :=
  a1x ≤ 500 ∧
  ∃ (tx : ℕ), a1x = 50 + 75 * tx ∧
  ∃ (c7x cm8x c7g cm8g : ℤ),
    15 * c7x = (a1x : ℤ) - 65 ∧
    15 * cm8x = 50 - (a1x : ℤ) ∧
    15 * c7g = (a1g : ℤ) - 65 ∧
    15 * cm8g = 50 - (a1g : ℤ) ∧
    (15 : ℤ) ∣ (1729 + 4 * c7x + 2 * 1 + 8 * c7g) ∧
    0 ≤ 1729 + 4 * c7x + 2 * 1 + 8 * c7g ∧
    (15 : ℤ) ∣ (1729 - c7x + 2 * 1 - 2 * c7g) ∧
    0 ≤ 1729 - c7x + 2 * 1 - 2 * c7g ∧
    (15 : ℤ) ∣ (1729 + 4 * c7x - 1 - 4 * c7g) ∧
    0 ≤ 1729 + 4 * c7x - 1 - 4 * c7g ∧
    (15 : ℤ) ∣ (1729 - c7x - 1 + c7g) ∧
    0 ≤ 1729 - c7x - 1 + c7g ∧
    (15 : ℤ) ∣ (1520 + 4 * cm8x + 2 * 8 + 8 * cm8g) ∧
    0 ≤ 1520 + 4 * cm8x + 2 * 8 + 8 * cm8g ∧
    (15 : ℤ) ∣ (1520 - cm8x + 2 * 8 - 2 * cm8g) ∧
    0 ≤ 1520 - cm8x + 2 * 8 - 2 * cm8g ∧
    (15 : ℤ) ∣ (1520 + 4 * cm8x - 8 - 4 * cm8g) ∧
    0 ≤ 1520 + 4 * cm8x - 8 - 4 * cm8g ∧
    (15 : ℤ) ∣ (1520 - cm8x - 8 + cm8g) ∧
    0 ≤ 1520 - cm8x - 8 + cm8g ∧
    ∃ (kx kg : ℕ), a1x = 5 + 15 * kx ∧ a1g = 5 + 15 * kg ∧ 4 * kg + 2 * kx ≤ 216
/-- Valencies `(1, 55, 56, 3080)` of the `3`-class association scheme on `Γ₂(v₀)` (`|V| = 3192`). -/
def vertexSchemeVal (t : Fin 4) : ℤ :=
  if t.val = 0 then 1
  else if t.val = 1 then 55
  else if t.val = 2 then 56
  else 3080
/-- Spectral multiplicities `(1, 56, 1672, 1463)` of the `3`-class association scheme on `Γ₂(v₀)`. -/
def vertexSchemeMult (h : Fin 4) : ℤ :=
  if h.val = 0 then 1
  else if h.val = 1 then 56
  else if h.val = 2 then 1672
  else 1463
/-- First eigenmatrix `P_{h, i}` (`4 × 4`) of the `3`-class association scheme on `Γ₂(v₀)`. -/
def vertexSchemeP (h i : Fin 4) : ℤ :=
  if h.val = 0 then
    if i.val = 0 then 1 else if i.val = 1 then 55 else if i.val = 2 then 56 else 3080
  else if h.val = 1 then
    if i.val = 0 then 1 else if i.val = 1 then 55 else if i.val = 2 then -1 else -55
  else if h.val = 2 then
    if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then 7 else -7
  else
    if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then -8 else 8
/-- Supplied `64`-entry intersection-number table `p_{ij}^t` (`4 × 4 × 4`) of the `3`-class association scheme on `Γ₂(v₀)`. -/
def vertexSchemePijk (i j t : Fin 4) : ℤ :=
  if i.val = 0 then
    if t.val = j.val then 1 else 0
  else if j.val = 0 then
    if t.val = i.val then 1 else 0
  else if i.val = 1 then
    if j.val = 1 then (if t.val = 0 then 55 else if t.val = 1 then 54 else 0)
    else if j.val = 2 then (if t.val = 3 then 1 else 0)
    else (if t.val = 2 then 55 else if t.val = 3 then 54 else 0)
  else if i.val = 2 then
    if j.val = 1 then (if t.val = 3 then 1 else 0)
    else if j.val = 2 then (if t.val = 0 then 56 else if t.val = 3 then 1 else 0)
    else (if t.val = 1 then 56 else if t.val = 2 then 55 else if t.val = 3 then 54 else 0)
  else
    if j.val = 1 then (if t.val = 2 then 55 else if t.val = 3 then 54 else 0)
    else if j.val = 2 then (if t.val = 1 then 56 else if t.val = 2 then 55 else if t.val = 3 then 54 else 0)
    else (if t.val = 0 then 3080 else if t.val = 1 then 3024 else if t.val = 2 then 2970 else 2971)
/-- Valencies `(1, 55, 2970, 55, 55)` of the `4`-class association scheme on `R_{uv}` (`|V| = 3136`). -/
def edgeSchemeVal (t : Fin 5) : ℤ :=
  if t.val = 0 then 1
  else if t.val = 1 then 55
  else if t.val = 2 then 2970
  else if t.val = 3 then 55
  else 55
/-- Spectral multiplicities `(1, 1617, 55, 55, 1408)` of the `4`-class association scheme on `R_{uv}`. -/
def edgeSchemeMult (h : Fin 5) : ℤ :=
  if h.val = 0 then 1
  else if h.val = 1 then 1617
  else if h.val = 2 then 55
  else if h.val = 3 then 55
  else 1408
/-- First eigenmatrix `P_{h, i}` (`5 × 5`) of the `4`-class association scheme on `R_{uv}`. -/
def edgeSchemeP (h i : Fin 5) : ℤ :=
  if h.val = 0 then
    if i.val = 0 then 1 else if i.val = 1 then 55 else if i.val = 2 then 2970 else if i.val = 3 then 55 else 55
  else if h.val = 1 then
    if i.val = 0 then 1 else if i.val = 1 then 7 else if i.val = 2 then -6 else if i.val = 3 then -1 else -1
  else if h.val = 2 then
    if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then -54 else if i.val = 3 then 55 else -1
  else if h.val = 3 then
    if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then -54 else if i.val = 3 then -1 else 55
  else
    if i.val = 0 then 1 else if i.val = 1 then -8 else if i.val = 2 then 9 else if i.val = 3 then -1 else -1
/-- Supplied `125`-entry intersection-number table `p_{ij}^t` (`5 × 5 × 5`) of the `4`-class association scheme on `R_{uv}`. -/
def edgeSchemePijk (i j t : Fin 5) : ℤ :=
  if i.val = 0 then
    if t.val = j.val then 1 else 0
  else if j.val = 0 then
    if t.val = i.val then 1 else 0
  else if i.val = 1 then
    if j.val = 1 then (if t.val = 0 then 55 else if t.val = 2 then 1 else 0)
    else if j.val = 2 then (if t.val = 0 then 0 else if t.val = 2 then 52 else 54)
    else if j.val = 3 then (if t.val = 2 then 1 else if t.val = 4 then 1 else 0)
    else (if t.val = 2 then 1 else if t.val = 3 then 1 else 0)
  else if i.val = 2 then
    if j.val = 1 then (if t.val = 0 then 0 else if t.val = 2 then 52 else 54)
    else if j.val = 2 then (if t.val = 0 then 2970 else if t.val = 1 then 2808 else if t.val = 2 then 2811 else 2862)
    else if j.val = 3 then (if t.val = 1 then 54 else if t.val = 2 then 53 else if t.val = 4 then 54 else 0)
    else (if t.val = 1 then 54 else if t.val = 2 then 53 else if t.val = 3 then 54 else 0)
  else if i.val = 3 then
    if j.val = 1 then (if t.val = 2 then 1 else if t.val = 4 then 1 else 0)
    else if j.val = 2 then (if t.val = 1 then 54 else if t.val = 2 then 53 else if t.val = 4 then 54 else 0)
    else if j.val = 3 then (if t.val = 0 then 55 else if t.val = 3 then 54 else 0)
    else (if t.val = 1 then 1 else if t.val = 2 then 1 else 0)
  else
    if j.val = 1 then (if t.val = 2 then 1 else if t.val = 3 then 1 else 0)
    else if j.val = 2 then (if t.val = 1 then 54 else if t.val = 2 then 53 else if t.val = 3 then 54 else 0)
    else if j.val = 3 then (if t.val = 1 then 1 else if t.val = 2 then 1 else 0)
    else (if t.val = 0 then 55 else if t.val = 4 then 54 else 0)
/-- Cell sizes `(t, 400 - t, 400 - t, 2450 + t)` of the `4`-cell partition `(S, X, Y, W)` associated with two `400`-cocliques intersecting in `t` vertices in a degree-`57` Moore graph. -/
def fourCellSize (t : ℤ) (i : Fin 4) : ℤ :=
  if i.val = 0 then t
  else if i.val = 1 then 400 - t
  else if i.val = 2 then 400 - t
  else 2450 + t
/-- Directed edge-count matrix `e(V_i, V_j)` on the `4`-cell partition `(S, X, Y, W)` for intersection size `t`, forced by degree `57`, coclique non-adjacency, and Hoffman degree `8`. -/
def fourCellEdges (t : ℤ) (i j : Fin 4) : ℤ :=
  if i.val = 0 then
    if j.val = 3 then 57 * t else 0
  else if i.val = 1 then
    if j.val = 2 then 8 * (400 - t)
    else if j.val = 3 then 49 * (400 - t)
    else 0
  else if i.val = 2 then
    if j.val = 1 then 8 * (400 - t)
    else if j.val = 3 then 49 * (400 - t)
    else 0
  else
    if j.val = 0 then 57 * t
    else if j.val = 1 then 49 * (400 - t)
    else if j.val = 2 then 49 * (400 - t)
    else 57 * (2450 + t) - 57 * t - 98 * (400 - t)
/-- Compressed `4 × 4` spectral numerator matrix `Hᵀ (a I + b A + c J) H` on the `4`-cell partition `(S, X, Y, W)` with parameter `t`: `(400, 50, -1)` gives the `E_7` numerator compression `750 · Hᵀ E_7 H` and `(455, -65, 1)` gives the `E_{-8}` numerator compression `975 · Hᵀ E_{-8} H`. -/
def fourCellGram (t a b c : ℤ) (i j : Fin 4) : ℤ :=
  (if i.val = j.val then a * fourCellSize t i else 0) +
    b * fourCellEdges t i j +
    c * fourCellSize t i * fourCellSize t j
/-- All `15` nonempty principal minors of a `4 × 4` integer matrix `M : Fin 4 → Fin 4 → ℤ`: `0..3` are the four `1 × 1` minors `{0}, {1}, {2}, {3}`; `4..9` are the six `2 × 2` minors `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}`; `10..13` are the four `3 × 3` minors `{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}`; `14` is the `4 × 4` determinant `{0,1,2,3}` (exact `24`-term cofactor expansion). -/
def fourCellPrincipalMinor (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) : ℤ :=
  if k.val = 0 then M 0 0
  else if k.val = 1 then M 1 1
  else if k.val = 2 then M 2 2
  else if k.val = 3 then M 3 3
  else if k.val = 4 then M 0 0 * M 1 1 - M 0 1 * M 1 0
  else if k.val = 5 then M 0 0 * M 2 2 - M 0 2 * M 2 0
  else if k.val = 6 then M 0 0 * M 3 3 - M 0 3 * M 3 0
  else if k.val = 7 then M 1 1 * M 2 2 - M 1 2 * M 2 1
  else if k.val = 8 then M 1 1 * M 3 3 - M 1 3 * M 3 1
  else if k.val = 9 then M 2 2 * M 3 3 - M 2 3 * M 3 2
  else if k.val = 10 then
    M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
    M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
  else if k.val = 11 then
    M 0 0 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) -
    M 0 1 * (M 1 0 * M 3 3 - M 1 3 * M 3 0) +
    M 0 3 * (M 1 0 * M 3 1 - M 1 1 * M 3 0)
  else if k.val = 12 then
    M 0 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
    M 0 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
    M 0 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
  else if k.val = 13 then
    M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
    M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
    M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)
  else
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
             M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
             M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
    M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
             M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
             M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
    M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
             M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
             M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
    M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
             M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
             M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
/-- Admissible post-Ishida prime-order automorphism displacement profile `(a0, a1, ef)` (`a_0 = |Fix(x)|`, `a_1 = |S_1(x)|`, `ef = |E(Fix(x))|`) for an odd prime `p ∈ {3, 5, 7, 11, 13, 19}` on a hypothetical degree-`57` Moore graph: - `p = 3`: Petersen (`a_0 = 10, a_1 = 0, ef = 15`); - `p = 5`: `Fix(x) ∈ {∅, C_5, HoSi}` with `a_1 ≤ 500`, vertex-disjointness `2 a_1 + 58 a_0 ≤ 3250 + 2 ef`, and integer `V_7, V_{-8}` traces congruent to `1729, 1520 (mod 5)` (`19` profiles: `7 + 7 + 5`); - `p = 7`: star `K_{1, a_0 - 1}` with `2 ≤ a_0`, `a_0 ≡ 2 (mod 7)`, `a_1 = 7 a_0 + 35`, `ef = a_0 - 1`, and `3 a_1 + 58 a_0 ≤ 3250 + 2 ef` (`6` profiles: `a_0 ∈ {2, 9, 16, 23, 30, 37}`); - `p = 11`: `C_5` (`a_0 = 5, a_1 = 55, ef = 5`); - `p = 13`: `∅` (`a_0 = 0, a_1 = 65, ef = 0`); - `p = 19`: `K_1` (`a_0 = 1, a_1 = 57, ef = 0`). -/
def moore57PrimeProfile (p a0 a1 ef : ℕ) : Prop :=
  (p = 3 ∧ a0 = 10 ∧ a1 = 0 ∧ ef = 15) ∨
  (p = 5 ∧ ((a0 = 0 ∧ ef = 0) ∨ (a0 = 5 ∧ ef = 5) ∨ (a0 = 50 ∧ ef = 175)) ∧
    a1 ≤ 500 ∧ 2 * a1 + 58 * a0 ≤ 3250 + 2 * ef ∧
    ∃ c7 cm8 : ℤ,
      15 * c7 = 8 * (a0 : ℤ) + (a1 : ℤ) - 65 ∧
      15 * cm8 = 7 * (a0 : ℤ) - (a1 : ℤ) + 50 ∧
      (5 : ℤ) ∣ (1729 - c7) ∧ (5 : ℤ) ∣ (1520 - cm8)) ∨
  (p = 7 ∧ 2 ≤ a0 ∧ a0 % 7 = 2 ∧ a1 = 7 * a0 + 35 ∧ ef = a0 - 1 ∧
    3 * a1 + 58 * a0 ≤ 3250 + 2 * ef) ∨
  (p = 11 ∧ a0 = 5 ∧ a1 = 55 ∧ ef = 5) ∨
  (p = 13 ∧ a0 = 0 ∧ a1 = 65 ∧ ef = 0) ∨
  (p = 19 ∧ a0 = 1 ∧ a1 = 57 ∧ ef = 0)
/-- Geodesically closed fixed-subgraph compatibility: an order-`r` automorphism of a proper geodesically closed subgraph `F = (a0F, efF)` of a degree-`57` Moore graph can fix `H = (a0H, efH)` (`∅, K_1, K_{1, m}, C_5, Petersen, HoSi`) obeying vertex/edge inclusion, orbit divisibility `r ∣ (a0F - a0H)` and `r ∣ (efF - efH)`, acyclicity of subgraphs of stars, and vertex-degree congruence `deg_H(u) ≤ deg_F(u)` with `r ∣ (deg_F(u) - deg_H(u))`. -/
def fixedSubgraphCompat (r a0F efF a0H efH : ℕ) : Prop :=
  a0H ≤ a0F ∧ efH ≤ efF ∧ r ∣ (a0F - a0H) ∧ r ∣ (efF - efH) ∧
  ((a0H = 0 ∧ efH = 0) ∨
   (a0H = 1 ∧ efH = 0) ∨
   (1 ≤ efH ∧ efH ≤ 56 ∧ a0H = efH + 1) ∨
   (a0H = 5 ∧ efH = 5) ∨
   (a0H = 10 ∧ efH = 15) ∨
   (a0H = 50 ∧ efH = 175)) ∧
  (a0H = 0 ∨
   ((efF + 1 = a0F → efH + 1 = a0H) ∧
    ((a0F = 5 ∧ efF = 5) →
      (a0H = 1 ∧ r ∣ 2) ∨
      (1 ≤ efH ∧ a0H = efH + 1 ∧ efH ≤ 2 ∧ r ∣ (2 - efH) ∧ r ∣ 1) ∨
      (a0H = 5 ∧ efH = 5)) ∧
    ((a0F = 10 ∧ efF = 15) →
      (a0H = 1 ∧ r ∣ 3) ∨
      (1 ≤ efH ∧ a0H = efH + 1 ∧ efH ≤ 3 ∧ r ∣ (3 - efH) ∧ r ∣ 2) ∨
      (a0H = 5 ∧ efH = 5 ∧ r ∣ 1) ∨
      (a0H = 10 ∧ efH = 15)) ∧
    ((a0F = 50 ∧ efF = 175) →
      (a0H = 1 ∧ r ∣ 7) ∨
      (1 ≤ efH ∧ a0H = efH + 1 ∧ efH ≤ 7 ∧ r ∣ (7 - efH) ∧ r ∣ 6) ∨
      (a0H = 5 ∧ efH = 5 ∧ r ∣ 5) ∨
      (a0H = 10 ∧ efH = 15 ∧ r ∣ 4) ∨
      (a0H = 50 ∧ efH = 175)) ∧
    ((1 ≤ efF ∧ a0F = efF + 1) →
      (a0H = 1 ∧ r ∣ efF) ∨
      (1 ≤ efH ∧ a0H = efH + 1 ∧ efH ≤ efF ∧ r ∣ (efF - efH)))))
/-- Exact Ramanujan-sum Schur character-multiplicity integrality and nonnegativity on the cyclic semiprime group `C_{p q}` for a rational representation of degree `d0` with traces `(cx, cy, cg)` on elements of orders `(p, q, p * q)`. -/
def cyclicSchurMultsOk (p q : ℕ) (d0 cx cy cg : ℤ) : Prop :=
  let n : ℤ := (p : ℤ) * (q : ℤ)
  let m0 : ℤ :=
    d0 + ((p : ℤ) - 1) * cx + ((q : ℤ) - 1) * cy + ((p : ℤ) - 1) * ((q : ℤ) - 1) * cg
  let m1 : ℤ := d0 - cx + ((q : ℤ) - 1) * cy - ((q : ℤ) - 1) * cg
  let m2 : ℤ := d0 + ((p : ℤ) - 1) * cx - cy - ((p : ℤ) - 1) * cg
  let m3 : ℤ := d0 - cx - cy + cg
  (0 ≤ m0 ∧ n ∣ m0) ∧ (0 ≤ m1 ∧ n ∣ m1) ∧ (0 ≤ m2 ∧ n ∣ m2) ∧ (0 ≤ m3 ∧ n ∣ m3)
/-- Exact Schur character-multiplicity integrality and nonnegativity on the non-abelian Frobenius semiprime group `F_{p q} = C_p ⋊ C_q` (`q ∣ p - 1`) for a rational representation of degree `d0` with traces `(cx, cy)` on elements of orders `(p, q)`. -/
def frobeniusSchurMultsOk (p q : ℕ) (d0 cx cy : ℤ) : Prop :=
  let n : ℤ := (p : ℤ) * (q : ℤ)
  let mTriv : ℤ := d0 + ((p : ℤ) - 1) * cx + (p : ℤ) * ((q : ℤ) - 1) * cy
  let mLin : ℤ := d0 + ((p : ℤ) - 1) * cx - (p : ℤ) * cy
  let mDegQ : ℤ := d0 - cx
  (0 ≤ mTriv ∧ n ∣ mTriv) ∧ (0 ≤ mLin ∧ n ∣ mLin) ∧ (0 ≤ mDegQ ∧ (p : ℤ) ∣ mDegQ)
/-- Complete cyclic semiprime `C_{p q}` (`q < p`) displacement-profile admissibility predicate on `(px, py, pg)` where each triple encodes `(a_0, a_1, |E(Fix)|)` for commuting generators `x` (order `p`), `y` (order `q`), and `g = x y` (order `p * q`), enforcing post-Ishida prime profiles, geodesically closed fixed-subgraph compatibility (`Fix(g) = Fix(x) ∩ Fix(y)`), Ramanujan-sum Schur integrality across `(π_V, π_E, V_7, V_{-8})`, non-free displacement contributions and Galois invariance (`a_1(g^2) = a_1(g)`), and Abelian Orbit Degree-2 Disjointness (`((p - 1)(q - 1)/2) k_g + ((p - 1)/2) k_x + ((q - 1)/2) k_y ≤ freeOrbs`). -/
def cyclicSemiprimeAdmissible (p q : ℕ) (px py pg : ℕ × ℕ × ℕ) : Prop :=
  q < p ∧
  moore57PrimeProfile p px.1 px.2.1 px.2.2 ∧
  moore57PrimeProfile q py.1 py.2.1 py.2.2 ∧
  fixedSubgraphCompat q px.1 px.2.2 pg.1 pg.2.2 ∧
  fixedSubgraphCompat p py.1 py.2.2 pg.1 pg.2.2 ∧
  (∃ (c7x cm8x c7y cm8y c7g cm8g : ℤ),
    15 * c7x = 8 * (px.1 : ℤ) + (px.2.1 : ℤ) - 65 ∧
    15 * cm8x = 7 * (px.1 : ℤ) - (px.2.1 : ℤ) + 50 ∧
    15 * c7y = 8 * (py.1 : ℤ) + (py.2.1 : ℤ) - 65 ∧
    15 * cm8y = 7 * (py.1 : ℤ) - (py.2.1 : ℤ) + 50 ∧
    15 * c7g = 8 * (pg.1 : ℤ) + (pg.2.1 : ℤ) - 65 ∧
    15 * cm8g = 7 * (pg.1 : ℤ) - (pg.2.1 : ℤ) + 50 ∧
    cyclicSchurMultsOk p q 3250 px.1 py.1 pg.1 ∧
    cyclicSchurMultsOk p q 92625 px.2.2 py.2.2 pg.2.2 ∧
    cyclicSchurMultsOk p q 1729 c7x c7y c7g ∧
    cyclicSchurMultsOk p q 1520 cm8x cm8y cm8g) ∧
  (∃ (a1x_nf a1x2_nf a1y_nf a1y2_nf kx ky kg kg2 freeOrbs : ℕ),
    ((py.1 = pg.1 ∧ a1x_nf = 0 ∧ a1x2_nf = 0) ∨
     (py.1 = 10 ∧ py.2.2 = 15 ∧ pg.1 = 0 ∧ p = 5 ∧ a1x_nf = 5 ∧ a1x2_nf = 5) ∨
     (py.1 = 50 ∧ py.2.2 = 175 ∧ pg.1 = 1 ∧ p = 7 ∧ a1x_nf = 7 ∧ a1x2_nf = 7)) ∧
    ((px.1 = pg.1 ∧ a1y_nf = 0 ∧ a1y2_nf = 0) ∨
     (px.2.2 + 1 = px.1 ∧ pg.1 = 1 ∧ a1y_nf = 0 ∧ a1y2_nf = 0) ∨
     (px.1 = 5 ∧ px.2.2 = 5 ∧ pg.1 = 0 ∧ q = 5 ∧
       ((a1y_nf = 5 ∧ a1y2_nf = 0) ∨ (a1y_nf = 0 ∧ a1y2_nf = 5)))) ∧
    3250 + pg.1 = px.1 + py.1 + (p * q) * freeOrbs ∧
    px.2.1 = a1x_nf + (p * q) * kx ∧
    py.2.1 = a1y_nf + (p * q) * ky ∧
    pg.2.1 = a1x_nf + a1y_nf + (p * q) * kg ∧
    pg.2.1 = a1x2_nf + a1y2_nf + (p * q) * kg2 ∧
    (((p - 1) * (q - 1)) / 2) * kg + ((p - 1) / 2) * kx + ((q - 1) / 2) * ky ≤ freeOrbs)
/-- Complete non-abelian Frobenius semiprime `F_{p q} = C_p ⋊ C_q` (`q < p`, `q ∣ p - 1`) displacement-profile admissibility predicate on `(px, py)` enforcing post-Ishida prime profiles and Frobenius Schur character-multiplicity integrality and nonnegativity across `(π_V, π_E, V_7, V_{-8})`. -/
def frobeniusSemiprimeAdmissible (p q : ℕ) (px py : ℕ × ℕ × ℕ) : Prop :=
  q < p ∧ q ∣ (p - 1) ∧
  moore57PrimeProfile p px.1 px.2.1 px.2.2 ∧
  moore57PrimeProfile q py.1 py.2.1 py.2.2 ∧
  ∃ (c7x cm8x c7y cm8y : ℤ),
    15 * c7x = 8 * (px.1 : ℤ) + (px.2.1 : ℤ) - 65 ∧
    15 * cm8x = 7 * (px.1 : ℤ) - (px.2.1 : ℤ) + 50 ∧
    15 * c7y = 8 * (py.1 : ℤ) + (py.2.1 : ℤ) - 65 ∧
    15 * cm8y = 7 * (py.1 : ℤ) - (py.2.1 : ℤ) + 50 ∧
    frobeniusSchurMultsOk p q 3250 px.1 py.1 ∧
    frobeniusSchurMultsOk p q 92625 px.2.2 py.2.2 ∧
    frobeniusSchurMultsOk p q 1729 c7x c7y ∧
    frobeniusSchurMultsOk p q 1520 cm8x cm8y
/-- The Petersen graph on `Fin 10`: the outer 5-cycle `0 - 1 - 2 - 3 - 4 - 0`, the inner
pentagram `5 - 7 - 9 - 6 - 8 - 5`, and the spokes `i - (i + 5)` for `i < 5`. Row `v` lists the
three neighbours of `v` in increasing order; `SimpleGraph.fromRel` symmetrizes the relation and
drops loops. Reducible so that Mathlib's `DecidableRel (SimpleGraph.fromRel r).Adj` instance
applies to it. -/
abbrev petersenGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun v w => w ∈ (match v.val with
    | 0 => [1, 4, 5]
    | 1 => [0, 2, 6]
    | 2 => [1, 3, 7]
    | 3 => [2, 4, 8]
    | 4 => [0, 3, 9]
    | 5 => [0, 7, 8]
    | 6 => [1, 8, 9]
    | 7 => [2, 5, 9]
    | 8 => [3, 5, 6]
    | 9 => [4, 6, 7]
    | _ => [] : List (Fin 10))
/-! ## Section 2: Unconditional Theorems (20) -/
section HoffmanSingletonSection
variable {V : Type*} [Fintype V]
/-- **Hoffman–Singleton Degree Theorem (Hoffman & Singleton, 1960):** Every diameter-2 Moore graph of degree `d ≥ 2` has `d ∈ {2, 3, 7, 57}`. -/
theorem hoffman_singleton_degree {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : IsMooreGraph H d) (hd : 2 ≤ d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  sorry
end HoffmanSingletonSection
/-- **Depth-2 Matching System Extraction:** For every diameter-2 Moore graph `G` of degree `k` and every edge `v₀ ~ v₁`, the `k - 1` depth-2 fibers around `v₀` admit a `Depth2MatchingSystem (k - 1)` encoding cross-fiber adjacency. -/
theorem exists_depth2MatchingSystem_of_isMooreGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraph G k)
    (v₀ v₁ : V) (h01 : G.Adj v₀ v₁) :
    ∃ (eQ : Fin (k - 1) ≃ { u : V // u ∈ (G.neighborFinset v₀).erase v₁ })
      (eF1 : Fin (k - 1) ≃ { a : V // a ∈ (G.neighborFinset v₁).erase v₀ })
      (coord : Fin (k - 1) → Fin (k - 1) → V)
      (M : Depth2MatchingSystem (k - 1)),
      (∀ x a, G.Adj (eQ x).1 (coord x a) ∧ G.Adj (coord x a) (eF1 a).1) ∧
      (∀ x y, x ≠ y → ∀ a b, G.Adj (coord x a) (coord y b) ↔ M.P x y a = b) := by
  sorry
/-- **Petersen Graph `p = 3, 5` Brauer Trace–Rank Failure Counterexamples:** There exists a degree-3 Moore graph `G` on `Fin 10` (the Petersen graph) admitting automorphisms `g3` of order `3` (on non-`ℤ_3`-integral `E_1`) and `g5` of order `5` (on non-`ℤ_5`-integral `E_{-2}`) both yielding negative spectral trace `-1`. This compared existential statement asserts only existence; the named witness is pinned by `petersenGraph_p3_p5_brauer_counterexamples` below, which states the same facts about the explicit adjacency `petersenGraph`. -/
theorem exists_petersen_p3_p5_brauer_counterexamples :
    ∃ (G : SimpleGraph (Fin 10)) (hD : DecidableRel G.Adj),
      @IsMooreGraph (Fin 10) _ G hD 3 ∧
      (∃ g3 : G ≃g G,
        let E1 : Matrix (Fin 10) (Fin 10) ℚ :=
          (1 / 6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
            (2 : ℚ) • @adjQ (Fin 10) G hD - allOnes (Fin 10))
        orderOf g3 = 3 ∧ E1 * E1 = E1 ∧ ¬IsZpIntegralMat 3 E1 ∧
        a0 g3 = 1 ∧ @a1 (Fin 10) _ G hD g3 = 0 ∧ (permMatrix g3 * E1).trace = -1) ∧
      (∃ g5 : G ≃g G,
        let Em2 : Matrix (Fin 10) (Fin 10) ℚ :=
          (1 / 15 : ℚ) • ((5 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) -
            (5 : ℚ) • @adjQ (Fin 10) G hD + allOnes (Fin 10))
        orderOf g5 = 5 ∧ Em2 * Em2 = Em2 ∧ ¬IsZpIntegralMat 5 Em2 ∧
        a0 g5 = 0 ∧ @a1 (Fin 10) _ G hD g5 = 5 ∧ (permMatrix g5 * Em2).trace = -1) := by
  sorry
/-- **Petersen Graph `p = 3, 5` Brauer Trace–Rank Failure Counterexamples (named graph):** the
Petersen graph `petersenGraph` is a degree-3 Moore graph and admits (1) an automorphism `g3` of
exact order `3` whose spectral idempotent `E_1` (`E_1^2 = E_1`, not `ℤ_3`-integral) has
`a_0(g3) = 1`, `a_1(g3) = 0` and `tr(P_{g3} E_1) = -1`, and (2) an automorphism `g5` of exact
order `5` whose spectral idempotent `E_{-2}` (`E_{-2}^2 = E_{-2}`, not `ℤ_5`-integral) has
`a_0(g5) = 0`, `a_1(g5) = 5` and `tr(P_{g5} E_{-2}) = -1`. -/
theorem petersenGraph_p3_p5_brauer_counterexamples :
    IsMooreGraph petersenGraph 3 ∧
      (∃ g3 : petersenGraph ≃g petersenGraph,
        let E1 : Matrix (Fin 10) (Fin 10) ℚ :=
          (1 / 6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
            (2 : ℚ) • adjQ petersenGraph - allOnes (Fin 10))
        orderOf g3 = 3 ∧ E1 * E1 = E1 ∧ ¬IsZpIntegralMat 3 E1 ∧
        a0 g3 = 1 ∧ a1 petersenGraph g3 = 0 ∧ (permMatrix g3 * E1).trace = -1) ∧
      (∃ g5 : petersenGraph ≃g petersenGraph,
        let Em2 : Matrix (Fin 10) (Fin 10) ℚ :=
          (1 / 15 : ℚ) • ((5 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) -
            (5 : ℚ) • adjQ petersenGraph + allOnes (Fin 10))
        orderOf g5 = 5 ∧ Em2 * Em2 = Em2 ∧ ¬IsZpIntegralMat 5 Em2 ∧
        a0 g5 = 0 ∧ a1 petersenGraph g5 = 5 ∧ (permMatrix g5 * Em2).trace = -1) := by
  sorry
/-- **Prime-Order Brauer Trace–Rank Theorem (Ishida, 2026):** For any prime `p`, permutation `σ` with `σ ^ p = 1`, and rational idempotent `E` commuting with `σ` such that `D • E = N ∈ M_V(ℤ)` with `¬ p ∣ D`, `tr(P_σ E)` equals the `𝔽_p`-rank of `N` restricted to `Fix(σ)`. -/
theorem prime_order_brauer_trace_rank {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1)
    (E : Matrix V V ℚ) (hE_sq : E * E = E)
    (hE_comm : ∀ u v, E (σ u) (σ v) = E u v)
    (D : ℕ) (hD_pos : 0 < D) (hDp : ¬ p ∣ D)
    (N : Matrix V V ℤ) (hEN : ∀ u v, (D : ℚ) * E u v = (N u v : ℚ)) :
    (permMat σ * E).trace =
      (Matrix.rank (Matrix.of fun (u v : { x : V // σ x = x }) => (N u.1 v.1 : ZMod p)) : ℚ) := by
  sorry
section DisplacementAndFrobenius
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- **`C_4`-Isolation / Strict `2`-Regularity of Displacement Sets:** In any diameter-2 Moore graph `G`, if `(g ^ (2 * k)) u ≠ u` on `dispSet G g k`, then the induced subgraph on `dispSet G g k` is strictly `2`-regular. -/
theorem dispSet_two_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (g : G ≃g G) (k : ℕ)
    (hno_inv : ∀ u ∈ dispSet G g k, (g ^ (2 * k)) u ≠ u) :
    ∀ u ∈ dispSet G g k, (G.neighborFinset u ∩ dispSet G g k).card = 2 := by
  sorry
/-- **Frobenius `F_{21}, F_{39}, F_{55}, F_{57}` Displacement–Fixed Disjointness:** In any diameter-2 Moore graph `G`, for every non-abelian Frobenius action `y * x * y⁻¹ = x ^ r` on `C_p ⋊ C_q` with `(p, q) ∈ {(7, 3), (13, 3), (19, 3), (11, 5)}`, `Fix y` is disjoint from every displacement set `dispSet G x k`. -/
theorem frobenius_all_four_disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x y : G ≃g G) {p r : ℕ}
    (hcase : (p = 7 ∧ (r % 7 = 2 ∨ r % 7 = 4)) ∨
             (p = 13 ∧ (r % 13 = 3 ∨ r % 13 = 9)) ∨
             (p = 19 ∧ (r % 19 = 7 ∨ r % 19 = 11)) ∨
             (p = 11 ∧ (r % 11 = 3 ∨ r % 11 = 4 ∨ r % 11 = 5 ∨ r % 11 = 9)))
    (hxp : x ^ p = 1) (hconj : y * x * y⁻¹ = x ^ r) (k : ℕ) :
    Disjoint (Fix y) (dispSet G x k) := by
  sorry
end DisplacementAndFrobenius
/-- **4-Class Delsarte LP Farkas Certificate on `R_{uv}` (`3584 / 9 = 398 + 2/9`):** Exact rational Farkas identity and dual-eigenmatrix Delsarte LP eigenvalue inequalities `Qᵀ a ≥ 0` (checked as the normalized linear forms `(L a)ₕ = (Qᵀ a)ₕ / mₕ ≥ 0` with `L_{h, i} = P_{h, i}/k_i`, valencies `k_i` and multiplicities `mₕ > 0`, on candidate inner distributions, not association-scheme Krein parameters `q_{ij}^k ≥ 0`) for the 4-class edge-subconstituent Delsarte linear program. -/
theorem edge_subconstituent_delsarte_farkas (a₂ a₃ : ℚ) :
    1 + a₂ + a₃ = (3584 / 9 : ℚ) -
      385 * (1 - a₂ / 495 - a₃ / 55) - (110 / 9) * (1 - a₂ / 55 + 27 * a₃ / 55) ∧
    ((1 : ℚ) + 385 + 55 / 9 + 55 / 9 = 3584 / 9 ∧
     (0 : ℚ) ≤ 1 + (-6 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 385 + (55 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) ∧
     (0 : ℚ) ≤ 1 + (9 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9)) := by
  sorry
/-- **Rational Objective-`400`, Block-PSD, and Scalar Delsarte LP Eigenvalue Checks Across Vertex- and Edge-Rooted Branches:** Verifies the listed objective-`400` sums, selected block-PSD quadratic-form inequalities, and scalar dual-eigenmatrix Delsarte LP eigenvalue inequalities `Qᵀ a ≥ 0` (in the vertex-rooted cases only for the eigenvalues `7` and `-8`; not association-scheme Krein parameters `q_{ij}^k ≥ 0`) across both vertex-rooted `T(v₀)` cases and both edge-rooted `T(e)` branches (does not assemble a full feasible rooted moment matrix or prove a reconstruction theorem). -/
theorem terwilliger_400_primal_barrier_witnesses :
    ((1 : ℚ) + 0 + 399 = 400 ∧
     (∀ w : Fin 4 → ℚ, 0 ≤ (w 0 + w 1 + 399 * w 3) ^ 2) ∧
     (0 : ℚ) ≤ (399 / 3192) * (1 - 6 / 55 - 392 / 440) ∧
     (0 : ℚ) ≤ (399 / 3192) * (1 - 6 / 55 + 392 / 385)) ∧
    ((0 : ℚ) + 8 + 392 = 400 ∧
     (∀ w : Fin 4 → ℚ, 0 ≤ (w 0 + 8 * w 2 + 392 * w 3) ^ 2) ∧
     (∀ z : Fin 2 → ℚ,
       0 ≤ (7 / 57 : ℚ) * z 0 * z 0 + 2 * (-56 / 57 : ℚ) * z 0 * z 1 +
           ((392 / 3192 : ℚ) * (56 + 56 * 7 - 384)) * z 1 * z 1) ∧
     (0 : ℚ) ≤ (392 / 3192) * (1 - 7 / 55 - 384 / 440) ∧
     (0 : ℚ) ≤ (392 / 3192) * (1 - 7 / 55 + 384 / 385)) ∧
    ((1 : ℚ) + 0 + 0 + 7 + 392 = 400 ∧
     (∀ w : Fin 6 → ℚ, 0 ≤ (w 0 + w 1 + 7 * w 4 + 392 * w 5) ^ 2) ∧
     (∀ z : Fin 2 → ℚ, 0 ≤ (49 / 8 : ℚ) * (z 0 - 8 * z 1) ^ 2) ∧
     (0 : ℚ) ≤ 1 + (-6 / 2970) * 378 + (-1 / 55) * 6 + (-1 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 378 + (55 / 55) * 6 + (-1 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 378 + (-1 / 55) * 6 + (55 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (9 / 2970) * 378 + (-1 / 55) * 6 + (-1 / 55) * 7) ∧
    ((0 : ℚ) + 0 + 8 + 8 + 384 = 400 ∧
     (∀ w : Fin 6 → ℚ, 0 ≤ (w 0 + 8 * w 3 + 8 * w 4 + 384 * w 5) ^ 2) ∧
     (∀ z : Fin 2 → ℚ, 0 ≤ (48 / 7 : ℚ) * (z 0 - 8 * z 1) ^ 2) ∧
     (0 : ℚ) ≤ 1 + (-6 / 2970) * 369 + (-1 / 55) * 7 + (-1 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 369 + (55 / 55) * 7 + (-1 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 369 + (-1 / 55) * 7 + (55 / 55) * 7 ∧
     (0 : ℚ) ≤ 1 + (9 / 2970) * 369 + (-1 / 55) * 7 + (-1 / 55) * 7) := by
  sorry
/-- **`C_15` `E_7 ⪰ 0` Spectral Cut (`24 → 17`):** Exactly `24` displacement pairs `(a_1(5), a_1(15))` satisfy `c15SchurAdmissible`, and imposing the odd-order `E_7 ⪰ 0` bound `a_1(15) ≤ 500` leaves exactly `17`. -/
theorem c15_e7_cut_24_to_17 :
    ∃ (S24 S17 : Finset (ℕ × ℕ)),
      S24.card = 24 ∧
      S17.card = 17 ∧
      (∀ p : ℕ × ℕ, c15SchurAdmissible p.1 p.2 ↔ p ∈ S24) ∧
      (∀ p : ℕ × ℕ, (c15SchurAdmissible p.1 p.2 ∧ p.2 ≤ 500) ↔ p ∈ S17) := by
  sorry
/-- **Universal Non-Perfect Imprimitive Wreath-Product Obstruction:** For every `q ≥ 3`, `r ≥ 1`, non-perfect finite group `G`, and balanced block partition `block : Fin q → G`, no `Depth2MatchingSystem q` lies in the wreath product `S_r ≀ G`. -/
theorem no_wreath_matching_exists_of_not_isPerfect {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnp : ¬Group.IsPerfect G)
    (block : Fin q → G) (hbal : IsBalancedPartition block r) :
    ¬ ∃ M : Depth2MatchingSystem q, ∀ x y : Fin q, InWreathProduct block (M.P x y) := by
  sorry
/-- **Non-Perfectness of All Nontrivial Groups of Order Dividing `56`:** Every finite group `G` with `|G| ∣ 56` and `|G| ≥ 2` is not perfect. -/
theorem not_isPerfect_of_dvd_56 {G : Type*} [Group G] [Fintype G]
    (hdvd : Fintype.card G ∣ 56) (hge : 2 ≤ Fintype.card G) :
    ¬Group.IsPerfect G := by
  sorry
/-- **Elimination of All 28 Nontrivial Regular Block Groups Dividing `56`:** For every finite group `G` of order `m ∣ 56` (`m ≥ 2`) and balanced block partition of `Fin 56`, no `Depth2MatchingSystem 56` lies in `S_{56/m} ≀ G`. -/
theorem moore57_no_wreath_exists_dvd_56 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hdvd : Fintype.card G ∣ 56) (hge : 2 ≤ Fintype.card G)
    (block : Fin 56 → G) (hbal : IsBalancedPartition block (56 / Fintype.card G)) :
    ¬ ∃ M : Depth2MatchingSystem 56, ∀ x y : Fin 56, InWreathProduct block (M.P x y) := by
  sorry
/-- **Group-Free Half-Fiber Imprimitivity No-Go:** For every even `q ≥ 4` and half-size subset `B ⊆ Fin q` (`|B| = q / 2`), no `Depth2MatchingSystem q` preserves `{B, Bᶜ}` across all cross-fiber matchings. -/
theorem no_half_fiber_bipartition_exists {q : ℕ} (hq : 4 ≤ q) (heven : Even q)
    (B : Finset (Fin q)) (hB : B.card = q / 2) :
    ¬ ∃ M : Depth2MatchingSystem q, ∀ x y : Fin q,
      (∀ a : Fin q, M.P x y a ∈ B ↔ a ∈ B) ∨ (∀ a : Fin q, M.P x y a ∈ B ↔ a ∉ B) := by
  sorry
/-- **Non-Regular Quotient Sign Ambiguity (`S_3`):** Witnesses two permutations in `S_3` both sending `0 ↦ 1` with opposite signs `-1` and `+1`. -/
theorem nonregular_S3_sign_ambiguity :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin 3),
      σ₁ 0 = 1 ∧ σ₂ 0 = 1 ∧
      Equiv.Perm.sign σ₁ = -1 ∧ Equiv.Perm.sign σ₂ = 1 := by
  sorry
/-- **Exact Post-`F_1`-Normalization Gauge Action & Residual Stabilizer (`2 * ((q - 2)!)^2`):** For every `q ≥ 4` and distinct anchor indices `z0 ≠ z1 : Fin q`, the gauge action of `S_q × S_q` preserves `IsSymmDerangementFamily`, preserves the anchor `P z0 z1 z0 = z1` universally iff `(π, τ)` fixes or simultaneously swaps `(z0, z1)` in both factors, and that residual stabilizer has exact cardinality `2 * ((q - 2)!)^2`. -/
theorem gauge_action_stabilizer_exact {q : ℕ} (hq : 4 ≤ q) (z0 z1 : Fin q) (hz01 : z0 ≠ z1) :
    (∀ (π τ : Equiv.Perm (Fin q)) (P : Fin q → Fin q → Equiv.Perm (Fin q)),
      IsSymmDerangementFamily P → IsSymmDerangementFamily (gaugeAct π τ P)) ∧
    (∀ (π τ : Equiv.Perm (Fin q)),
      (∀ P : Fin q → Fin q → Equiv.Perm (Fin q),
        IsSymmDerangementFamily P → P z0 z1 z0 = z1 → gaugeAct π τ P z0 z1 z0 = z1) ↔
      ((π z0 = z0 ∧ π z1 = z1 ∧ τ z0 = z0 ∧ τ z1 = z1) ∨
       (π z0 = z1 ∧ π z1 = z0 ∧ τ z0 = z1 ∧ τ z1 = z0))) ∧
    (Finset.univ.filter fun p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) =>
      (p.1 z0 = z0 ∧ p.1 z1 = z1 ∧ p.2 z0 = z0 ∧ p.2 z1 = z1) ∨
      (p.1 z0 = z1 ∧ p.1 z1 = z0 ∧ p.2 z0 = z1 ∧ p.2 z1 = z0)).card =
      2 * ((q - 2).factorial) ^ 2 := by
  sorry
/-- **Vertex-Subconstituent `64`-Entry Association-Scheme Structure-Constant Identities:** For the supplied `3`-class association-scheme parameters (`|V| = 3192`, valencies `vertexSchemeVal`, spectral multiplicities `vertexSchemeMult`, first eigenmatrix `vertexSchemeP`, and `64`-entry intersection-number table `vertexSchemePijk`), certifies unconditionally in `ℤ`: 1. valencies and multiplicities each sum to `3192`; 2. every entry `p_{ij}^t` is nonnegative and symmetric (`p_{ij}^t = p_{ji}^t`); 3. all `64` denominator-cleared structure-constant identities `∑_h m_h P_{hi} P_{hj} P_{ht} = 3192 · k_t · p_{ij}^t`; 4. all `64` eigenmatrix homomorphism identities `P_{hi} P_{hj} = ∑_t p_{ij}^t P_{ht}` and all `16` valency-sum identities `∑_t p_{ij}^t k_t = k_i k_j`. Certifies the supplied arrays; deriving those eigenmatrices from graph incidence on a degree-`57` Moore graph is a separate claim. -/
theorem vertexSubconstituent_scheme_structure_identities :
    (∑ t : Fin 4, vertexSchemeVal t) = 3192 ∧
    (∑ h : Fin 4, vertexSchemeMult h) = 3192 ∧
    (∀ i j t : Fin 4,
      0 ≤ vertexSchemePijk i j t ∧
      vertexSchemePijk i j t = vertexSchemePijk j i t ∧
      (∑ h : Fin 4,
        vertexSchemeMult h * vertexSchemeP h i * vertexSchemeP h j * vertexSchemeP h t) =
        3192 * vertexSchemeVal t * vertexSchemePijk i j t) ∧
    (∀ h i j : Fin 4,
      vertexSchemeP h i * vertexSchemeP h j =
        ∑ t : Fin 4, vertexSchemePijk i j t * vertexSchemeP h t) ∧
    (∀ i j : Fin 4,
      (∑ t : Fin 4, vertexSchemePijk i j t * vertexSchemeVal t) =
        vertexSchemeVal i * vertexSchemeVal j) := by
  sorry
/-- **Edge-Subconstituent `125`-Entry Association-Scheme Structure-Constant Identities:** For the supplied `4`-class association-scheme parameters (`|V| = 3136`, valencies `edgeSchemeVal`, spectral multiplicities `edgeSchemeMult`, first eigenmatrix `edgeSchemeP`, and `125`-entry intersection-number table `edgeSchemePijk`), certifies unconditionally in `ℤ`: 1. valencies and multiplicities each sum to `3136`; 2. every entry `p_{ij}^t` is nonnegative and symmetric (`p_{ij}^t = p_{ji}^t`); 3. all `125` denominator-cleared structure-constant identities `∑_h m_h P_{hi} P_{hj} P_{ht} = 3136 · k_t · p_{ij}^t`; 4. all `125` eigenmatrix homomorphism identities `P_{hi} P_{hj} = ∑_t p_{ij}^t P_{ht}` and all `25` valency-sum identities `∑_t p_{ij}^t k_t = k_i k_j`. Certifies the supplied arrays; deriving those eigenmatrices from graph incidence on a degree-`57` Moore graph is a separate claim. -/
theorem edgeSubconstituent_scheme_structure_identities :
    (∑ t : Fin 5, edgeSchemeVal t) = 3136 ∧
    (∑ h : Fin 5, edgeSchemeMult h) = 3136 ∧
    (∀ i j t : Fin 5,
      0 ≤ edgeSchemePijk i j t ∧
      edgeSchemePijk i j t = edgeSchemePijk j i t ∧
      (∑ h : Fin 5,
        edgeSchemeMult h * edgeSchemeP h i * edgeSchemeP h j * edgeSchemeP h t) =
        3136 * edgeSchemeVal t * edgeSchemePijk i j t) ∧
    (∀ h i j : Fin 5,
      edgeSchemeP h i * edgeSchemeP h j =
        ∑ t : Fin 5, edgeSchemePijk i j t * edgeSchemeP h t) ∧
    (∀ i j : Fin 5,
      (∑ t : Fin 5, edgeSchemePijk i j t * edgeSchemeVal t) =
        edgeSchemeVal i * edgeSchemeVal j) := by
  sorry
/-- **Four-Cell Rational PSD Scan (`0 ≤ t ≤ 343`, All `10,320` Principal Minors & Exact Quadratic Forms):** For the `4`-cell partition `(S, X, Y, W)` of sizes `(t, 400 - t, 400 - t, 2450 + t)` and directed edge counts `fourCellEdges t` induced by two `400`-cocliques intersecting in `t` vertices: 1. Cell sizes sum to `3250`, `fourCellEdges t` is symmetric with row sums `57 · fourCellSize t i`, and both compressed `4 × 4` spectral numerator matrices `M_7(t) = fourCellGram t 400 50 (-1)` (`750 · Hᵀ E_7 H`) and `M_{-8}(t) = fourCellGram t 455 (-65) 1` (`975 · Hᵀ E_{-8} H`) are symmetric with zero row sums. 2. **All `10,320` principal minors (`344 × 2 × 15`) nonnegative on `0 ≤ t ≤ 343`:** For every `t : Fin 344` and every nonempty principal minor index `k : Fin 15`, both `fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 400 50 (-1)) k` and `fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 455 (-65) 1) k` are nonnegative. 3. **Full rational positive semidefiniteness on `0 ≤ t ≤ 343`:** For every `t : Fin 344` and every `x : Fin 4 → ℚ`, both quadratic forms `xᵀ M_7(t) x` and `xᵀ M_{-8}(t) x` are nonnegative. 4. **Sharp PSD failure on `344 ≤ t ≤ 399`:** For every integer `344 ≤ t ≤ 399`, the `{0, 3}` principal minor (`k = 6`) of `M_{-8}(t)` is strictly negative and there exists `x : Fin 4 → ℚ` with `xᵀ M_{-8}(t) x < 0`. Certifies the compressed `4`-cell spectral matrices directly; deriving those quotient entries from graph incidence on an arbitrary `IsMoore57 G` is a separate conditional step. -/
theorem four_cell_rational_psd_scan_0_to_343 :
    (∀ t : ℤ,
      (∑ i : Fin 4, fourCellSize t i) = 3250 ∧
      (∀ i j : Fin 4, fourCellEdges t i j = fourCellEdges t j i) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, fourCellEdges t i j) = 57 * fourCellSize t i) ∧
      (∀ i j : Fin 4, fourCellGram t 400 50 (-1) i j = fourCellGram t 400 50 (-1) j i) ∧
      (∀ i j : Fin 4, fourCellGram t 455 (-65) 1 i j = fourCellGram t 455 (-65) 1 j i) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, fourCellGram t 400 50 (-1) i j) = 0) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, fourCellGram t 455 (-65) 1 i j) = 0)) ∧
    (∀ (t : Fin 344) (k : Fin 15),
      0 ≤ fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 400 50 (-1)) k ∧
      0 ≤ fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 455 (-65) 1) k) ∧
    (∀ (t : Fin 344) (x : Fin 4 → ℚ),
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
            x i * (fourCellGram (t.val : ℤ) 400 50 (-1) i j : ℚ) * x j ∧
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
            x i * (fourCellGram (t.val : ℤ) 455 (-65) 1 i j : ℚ) * x j) ∧
    (∀ t : ℤ, 344 ≤ t → t ≤ 399 →
      fourCellPrincipalMinor (fourCellGram t 455 (-65) 1) (6 : Fin 15) < 0 ∧
      ∃ x : Fin 4 → ℚ,
        ∑ i : Fin 4, ∑ j : Fin 4,
          x i * (fourCellGram t 455 (-65) 1 i j : ℚ) * x j < 0) := by
  sorry
/-- **Complete `19`-Semiprime Arithmetic-Predicate Census (`15` Cyclic & `4` Non-Abelian Frobenius Cases over `{3, 5, 7, 11, 13, 19}`):** Certifies unconditionally in pure-kernel Lean 4 exact solution counts to the supplied arithmetic predicates `cyclicSemiprimeAdmissible` and `frobeniusSemiprimeAdmissible`: 1. **All `15` cyclic pairs (`p > q ∈ {3, 5, 7, 11, 13, 19}`):** - `12` cyclic pairs (`C_21, C_33, C_39, C_57, C_65, C_95, C_77, C_91, C_133, C_143, C_209, C_247`) — and indeed every `(p, q) ∉ {(5, 3), (7, 5), (11, 5)}` — have `0` solutions to `cyclicSemiprimeAdmissible`. - `C_15` (`p = 5, q = 3`) has exactly `24` solutions to `cyclicSemiprimeAdmissible` before `a_1(g) ≤ 500` (including a profile with `a_1(g) = 755`) and exactly `17` solutions after enforcing `a_1(g) ≤ 500`. - `C_35` (`p = 7, q = 5`) has the unique solution `px = (16, 147, 15), py = (50, 175, 175), pg = (1, 42, 0)` (`42 ≤ 500`). - `C_55` (`p = 11, q = 5`) has the unique solution `px = (5, 55, 5), py = (5, 385, 5), pg = (5, 55, 5)` (`55 ≤ 500`). 2. **All `4` non-abelian Frobenius pairs (`q ∣ p - 1`; `frobeniusSemiprimeAdmissible` imposes no composite-generator displacement bound):** - Only `(p, q) ∈ {(7, 3), (13, 3), (11, 5), (19, 3)}` (`F_21, F_39, F_55, F_57`) admit any solution to `frobeniusSemiprimeAdmissible`. - `F_21` (`p = 7, q = 3`) has exactly `6` solutions. - `F_39` (`p = 13, q = 3`) has the unique solution `px = (0, 65, 0), py = (10, 0, 15)`. - `F_55` (`p = 11, q = 5`) has exactly `19` solutions. - `F_57` (`p = 19, q = 3`) has the unique solution `px = (1, 57, 0), py = (10, 0, 15)`. Certifies the solution counts of the supplied arithmetic predicates directly; deriving the `p ∈ {11, 13, 19}` prime profiles of Ishida (2026) and general `C_{pq}`/`F_{pq}` character-orthogonality identities from `IsMoore57 G` is outside this Lean package (tracked in `MooreGraph57/BARRIERS.md`; graph-level automorphism exclusions proved directly from `IsMoore57 G` are stated separately in `moore57_automorphism_order7_49_343` and `moore57_c15_c65_automorphism_obstructions`). -/
theorem semiprime_19_displacement_census :
    (∀ (p q : ℕ) (px py pg : ℕ × ℕ × ℕ),
      cyclicSemiprimeAdmissible p q px py pg →
      (p = 5 ∧ q = 3) ∨ (p = 7 ∧ q = 5) ∨ (p = 11 ∧ q = 5)) ∧
    (∃ (S15_24 S15_17 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))),
      S15_24.card = 24 ∧
      S15_17.card = 17 ∧
      (∀ t, cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 ↔ t ∈ S15_24) ∧
      (∀ t, (cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 ∧ t.2.2.2.1 ≤ 500) ↔ t ∈ S15_17)) ∧
    (∀ px py pg,
      cyclicSemiprimeAdmissible 7 5 px py pg ↔
        (px = (16, 147, 15) ∧ py = (50, 175, 175) ∧ pg = (1, 42, 0))) ∧
    (∀ px py pg,
      cyclicSemiprimeAdmissible 11 5 px py pg ↔
        (px = (5, 55, 5) ∧ py = (5, 385, 5) ∧ pg = (5, 55, 5))) ∧
    (∀ (p q : ℕ) (px py : ℕ × ℕ × ℕ),
      frobeniusSemiprimeAdmissible p q px py →
      (p = 7 ∧ q = 3) ∨ (p = 13 ∧ q = 3) ∨ (p = 11 ∧ q = 5) ∨ (p = 19 ∧ q = 3)) ∧
    (∃ SF21 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      SF21.card = 6 ∧
      (∀ t, frobeniusSemiprimeAdmissible 7 3 t.1 t.2 ↔ t ∈ SF21)) ∧
    (∀ px py,
      frobeniusSemiprimeAdmissible 13 3 px py ↔
        (px = (0, 65, 0) ∧ py = (10, 0, 15))) ∧
    (∃ SF55 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      SF55.card = 19 ∧
      (∀ t, frobeniusSemiprimeAdmissible 11 5 t.1 t.2 ↔ t ∈ SF55)) ∧
    (∀ px py,
      frobeniusSemiprimeAdmissible 19 3 px py ↔
        (px = (1, 57, 0) ∧ py = (10, 0, 15))) := by
  sorry
/-! ## Section 3: Theorems for Any Degree-57 Moore Graph (`IsMoore57 G`, Conditional on `¬ Moore57Nonexistence`) (12) -/
/-- **Spectral Idempotent Algebra, `ℤ_p`-Integrality Scope, & Hoffman Coclique Rigidity on `IsMoore57 G`:** Combines exact vertex/edge counts (`3250, 92625`), resolution of identity and spectral traces (`1, 1729, 1520`), exact `ℤ_p`-integrality scope for `p ∈ {2, 3, 5, 7, 11, 13, 19}`, the conditional trace formula `tr(P_g E_{-8}) = -1` for any automorphism `g` satisfying `a_0(g) = 0` and `a_1(g) = 65` (leaving the existence of such an automorphism open), and Hoffman's coclique bound `|C| ≤ 400` with exact degree-`8` equality characterization (Haemers, 1995; Dalfó, 2019). -/
theorem moore57_spectral_and_hoffman_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    Fintype.card V = 3250 ∧
    G.edgeFinset.card = 92625 ∧
    E57 V + E7 G + Em8 G = 1 ∧
    (E57 V).trace = 1 ∧ (E7 G).trace = 1729 ∧ (Em8 G).trace = 1520 ∧
    ((IsZpIntegralMat 7 (E7 G) ∧ IsZpIntegralMat 7 (Em8 G)) ∧
     (IsZpIntegralMat 11 (E7 G) ∧ IsZpIntegralMat 11 (Em8 G)) ∧
     (IsZpIntegralMat 19 (E7 G) ∧ IsZpIntegralMat 19 (Em8 G)) ∧
     (IsZpIntegralMat 13 (E7 G) ∧ ¬IsZpIntegralMat 13 (Em8 G)) ∧
     (¬IsZpIntegralMat 2 (E7 G) ∧ IsZpIntegralMat 2 (Em8 G)) ∧
     (¬IsZpIntegralMat 3 (E7 G) ∧ ¬IsZpIntegralMat 3 (Em8 G)) ∧
     (¬IsZpIntegralMat 5 (E7 G) ∧ ¬IsZpIntegralMat 5 (Em8 G))) ∧
    (∀ g : G ≃g G, a0 g = 0 → a1 G g = 65 → (permMatrix g * Em8 G).trace = -1) ∧
    (∀ C : Finset V, IsCoclique G C → C.card ≤ 400) ∧
    (∀ C : Finset V, IsCoclique G C → C.card = 400 →
      ∀ v ∉ C, (G.neighborFinset v ∩ C).card = 8) ∧
    (∀ C : Finset V, IsCoclique G C →
      (∀ v ∉ C, (G.neighborFinset v ∩ C).card = 8) → C.card = 400) := by
  sorry
/-- **Neighborhood Faithfulness & Order-`7` / `49` / `343` Automorphism Obstructions on `IsMoore57 G`:** Combines neighborhood faithfulness, order-`7` star-fixing & Brauer spectral traces, computer-free elimination of order-`49` automorphisms (`C_49`), reduction of order-`49` subgroups to `|Fix(E)| = 2`, and `343 = 7^3 ∤ |Aut(G)|` for every `IsMoore57 G` (no assumption on `Aut(G)`) (Makhnev & Paduchikh, 2009; Mačaj & Širáň, 2010; Ishida, 2026). -/
theorem moore57_automorphism_order7_49_343 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ (h : G ≃g G) (v₀ : V), h v₀ = v₀ → (∀ u ∈ G.neighborFinset v₀, h u = u) → h = 1) ∧
    (∀ x : G ≃g G, orderOf x = 7 →
      (a0 x) % 7 = 2 ∧
      (∃ c ∈ Fix x, 2 ≤ a0 x ∧ a0 x ≤ 58 ∧ ∀ u ∈ Fix x, u ≠ c → G.Adj c u) ∧
      (permMatrix x * Em8 G).trace = 1 ∧
      (permMatrix x * E7 G).trace = (a0 x : ℚ) - 2 ∧
      a1 G x = 7 * a0 x + 35) ∧
    (∀ g : G ≃g G, orderOf g ≠ 49) ∧
    (∀ (E : Subgroup (G ≃g G)), Nat.card E = 49 →
      haveI := Classical.decPred (fun v : V => ∀ g ∈ E, g v = v)
      (Finset.univ.filter fun v : V => ∀ g ∈ E, g v = v).card = 2) ∧
    (∀ P : Subgroup (G ≃g G), Nat.card P ≠ 343) ∧
    ¬ 343 ∣ Nat.card (G ≃g G) := by
  sorry
/-- **Odd-Order `a_1 ≤ 500` Bound & Extremal `p = 5, a_0 = 0, a_1 = 500` Equitability:** Every odd-order automorphism of `IsMoore57 G` satisfies `a_1(g) ≤ 500`, and any order-`5` automorphism with `a_0(g) = 0, a_1(g) = 500` forces `e(S_1, S_2) = 5000` and strict equitability of `(S_1, S_2, R)` with quotient matrix `[[2,10,45],[10,2,45],[10,10,37]]`. -/
theorem moore57_odd_order_and_p5_equitability {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ g : G ≃g G, Odd (orderOf g) → a1 G g ≤ 500) ∧
    (∀ g : G ≃g G, orderOf g = 5 → a0 g = 0 → a1 G g = 500 →
      let S₁ := dispSet G g 1
      let S₂ := dispSet G g 2
      let R := (S₁ ∪ S₂)ᶜ
      Disjoint S₁ S₂ ∧ S₁.card = 500 ∧ S₂.card = 500 ∧ R.card = 2250 ∧
      edgesBetween G S₁ S₂ = 5000 ∧
      (∀ u ∈ S₁, (G.neighborFinset u ∩ S₁).card = 2 ∧ (G.neighborFinset u ∩ S₂).card = 10 ∧
        (G.neighborFinset u ∩ R).card = 45) ∧
      (∀ u ∈ S₂, (G.neighborFinset u ∩ S₁).card = 10 ∧ (G.neighborFinset u ∩ S₂).card = 2 ∧
        (G.neighborFinset u ∩ R).card = 45) ∧
      (∀ u ∈ R, (G.neighborFinset u ∩ S₁).card = 10 ∧ (G.neighborFinset u ∩ S₂).card = 10 ∧
        (G.neighborFinset u ∩ R).card = 37)) := by
  sorry
/-- **Order-`3`, Order-`5`, `C_15`, Commuting Order-`3`/`25`, & `C_65` Obstructions on `IsMoore57 G`:** Combines order-`3` pinning (`a_0 = 10, a_1 = 0`), order-`5` trichotomy (`a_0 ∈ {0, 5, 50}`), `C_15` fixed-point collapse `(0, 10, 0)` with `a_1(5) ≤ 500, a_1(15) ≤ 500` for every `IsMoore57 G` (no assumption on `Aut(G)`), elimination of commuting order-`3` and order-`25` subgroups, and elimination of `C_65`. -/
theorem moore57_c15_c65_automorphism_obstructions {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ y : G ≃g G, orderOf y = 3 → a0 y = 10 ∧ a1 G y = 0) ∧
    (∀ x : G ≃g G, orderOf x = 5 → a0 x = 0 ∨ a0 x = 5 ∨ a0 x = 50) ∧
    (∀ x y : G ≃g G, orderOf x = 5 → orderOf y = 3 → x * y = y * x →
      a0 x = 0 ∧ a0 y = 10 ∧ a0 (x * y) = 0 ∧ orderOf (x * y) = 15 ∧
      a1 G x ≤ 500 ∧ a1 G (x * y) ≤ 500) ∧
    (¬ ∃ (y : G ≃g G) (P : Subgroup (G ≃g G)),
      orderOf y = 3 ∧ Nat.card P = 25 ∧ ∀ g ∈ P, g * y = y * g) ∧
    (¬ ∃ x z : G ≃g G, orderOf x = 5 ∧ orderOf z = 13 ∧ x * z = z * x) := by
  sorry
/-- **Edge-Subconstituent Coclique Bound `α(Γ[R_{uv}]) ≤ 398`:** For every edge `u ~ v` in `IsMoore57 G`, every coclique `C ⊆ R_{uv}` satisfies `|C| ≤ 398`. -/
theorem coclique_edge_subconstituent_le_398 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {u v : V} (huv : G.Adj u v) {C : Finset V}
    (hC : IsCoclique G C) (hsub : C ⊆ edgeSubconstituent G u v) :
    C.card ≤ 398 := by
  sorry
/-- **Vertex-Subconstituent Coclique Bound `α(Γ₂(v₀)) ≤ 399`:** For every vertex `v₀` in `IsMoore57 G`, every coclique `C ⊆ Γ₂(v₀)` satisfies `|C| ≤ 399`. -/
theorem coclique_secondNeighborhood_le_399 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (v₀ : V) {C : Finset V}
    (hC : IsCoclique G C) (hsub : C ⊆ (insert v₀ (G.neighborFinset v₀))ᶜ) :
    C.card ≤ 399 := by
  sorry
/-- **Bordered-PSD / Terwilliger SDP Upper Bound `≤ 400` for Every `IsMoore57 G` (No Assumption on `Aut(G)`):** For every rational PSD matrix `X : Matrix V V ℚ` vanishing on all edges of `IsMoore57 G` with `(tr X)^2 ≤ ∑_{u, v} X_{u v}`, we have `tr X ≤ 400`. -/
theorem terwilliger_bordered_psd_trace_le_400 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (X : Matrix V V ℚ)
    (hpsd : ∀ w : V → ℚ, 0 ≤ dotProduct w (X.mulVec w))
    (hedge : ∀ u v : V, G.Adj u v → X u v = 0)
    (hschur : X.trace ^ 2 ≤ ∑ u : V, ∑ v : V, X u v) :
    X.trace ≤ 400 := by
  sorry
/-- **Edge Subconstituent `R_{uv}` Regularity & `48 × 48` `8`-Regular Subgrid Rigidity:** For every edge `u ~ v` in `IsMoore57 G`, `R_{uv}` has `3136` vertices and is `55`-regular, and any `400`-coclique disjoint from `{u, v}` meets `F_u, F_v, R_{uv}` in `(8, 8, 384)` vertices and restricts to an exact `8`-regular `48 × 48` subgrid on `(F_u \ C) × (F_v \ C)`. -/
theorem moore57_edge_disjoint_400_coclique_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ u v : V, G.Adj u v →
      (edgeSubconstituent G u v).card = 3136 ∧
      ∀ w ∈ edgeSubconstituent G u v,
        (G.neighborFinset w ∩ edgeSubconstituent G u v).card = 55) ∧
    (∀ (u v : V) (C : Finset V), G.Adj u v → IsCoclique G C → C.card = 400 → u ∉ C → v ∉ C →
      let Fu := (G.neighborFinset u).erase v
      let Fv := (G.neighborFinset v).erase u
      let R := edgeSubconstituent G u v
      (C ∩ Fu).card = 8 ∧ (C ∩ Fv).card = 8 ∧ (C ∩ R).card = 384 ∧
      (Fu \ C).card = 48 ∧ (Fv \ C).card = 48 ∧
      (∀ x ∈ Fu \ C, (G.neighborFinset x ∩ (C ∩ R)).card = 8) ∧
      (∀ x ∈ Fu ∩ C, (G.neighborFinset x ∩ (C ∩ R)).card = 0) ∧
      (∀ y ∈ Fv \ C, (G.neighborFinset y ∩ (C ∩ R)).card = 8) ∧
      (∀ y ∈ Fv ∩ C, (G.neighborFinset y ∩ (C ∩ R)).card = 0)) := by
  sorry
/-- **Induced Forest (`≤ 499`), Induced Bipartite (`≤ 800`, Pinned at `800`/`799`), & Coclique-Packing (`≤ 7`) Bounds:** Unifies all three subgraph and packing rigidity bounds on `IsMoore57 G`. -/
theorem moore57_subgraph_and_packing_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ S : Finset V, (G.induce (S : Set V)).IsAcyclic → S.card ≤ 499) ∧
    (∀ X Y : Finset V, IsCoclique G X → IsCoclique G Y → X.card + Y.card ≤ 800) ∧
    (∀ X Y : Finset V, Disjoint X Y → IsCoclique G X → IsCoclique G Y →
      X.card + Y.card = 800 →
      X.card = 400 ∧ Y.card = 400 ∧ edgesBetween G X Y = 3200 ∧
      (∀ x ∈ X, (G.neighborFinset x ∩ Y).card = 8) ∧
      (∀ y ∈ Y, (G.neighborFinset y ∩ X).card = 8)) ∧
    (∀ X Y : Finset V, Disjoint X Y → IsCoclique G X → IsCoclique G Y →
      X.card ≤ Y.card → X.card + Y.card = 799 →
      X.card = 399 ∧ Y.card = 400 ∧ edgesBetween G X Y = 3192) ∧
    (∀ (t : ℕ) (C : Fin t → Finset V),
      (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∀ i, IsCoclique G (C i)) → (∀ i, (C i).card = 400) → t ≤ 7) := by
  sorry
/-- **`400`-Coclique `343`-Intersection Gap & Order-7 Projective-Plane Boundary Rigidity:** Any two distinct `400`-cocliques in `IsMoore57 G` satisfy `|C₁ ∩ C₂| ≤ 343 = 7³`, and equality forces the order-7 projective-plane incidence axioms on `(X, Y)`, strict equitability of `(S, X, Y, W)` with quotient matrix `Q_{343}`, and existence of a bijection of `W` with the `2793` anti-flags. -/
theorem moore57_coclique_343_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ C₁ C₂ : Finset V, IsCoclique G C₁ → IsCoclique G C₂ →
      C₁.card = 400 → C₂.card = 400 → C₁ ≠ C₂ → (C₁ ∩ C₂).card ≤ 343) ∧
    (∀ C₁ C₂ : Finset V, IsCoclique G C₁ → IsCoclique G C₂ →
      C₁.card = 400 → C₂.card = 400 → (C₁ ∩ C₂).card = 343 →
      let S := C₁ ∩ C₂
      let X := C₁ \ C₂
      let Y := C₂ \ C₁
      let W := (C₁ ∪ C₂)ᶜ
      X.card = 57 ∧ Y.card = 57 ∧ W.card = 2793 ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → ∃! y : V, y ∈ Y ∧ G.Adj x₁ y ∧ G.Adj y x₂) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ∃! x : V, x ∈ X ∧ G.Adj y₁ x ∧ G.Adj x y₂) ∧
      (∀ s ∈ S, (G.neighborFinset s ∩ S).card = 0 ∧ (G.neighborFinset s ∩ X).card = 0 ∧
        (G.neighborFinset s ∩ Y).card = 0 ∧ (G.neighborFinset s ∩ W).card = 57) ∧
      (∀ x ∈ X, (G.neighborFinset x ∩ S).card = 0 ∧ (G.neighborFinset x ∩ X).card = 0 ∧
        (G.neighborFinset x ∩ Y).card = 8 ∧ (G.neighborFinset x ∩ W).card = 49) ∧
      (∀ y ∈ Y, (G.neighborFinset y ∩ S).card = 0 ∧ (G.neighborFinset y ∩ X).card = 8 ∧
        (G.neighborFinset y ∩ Y).card = 0 ∧ (G.neighborFinset y ∩ W).card = 49) ∧
      (∀ w ∈ W, (G.neighborFinset w ∩ S).card = 7 ∧ (G.neighborFinset w ∩ X).card = 1 ∧
        (G.neighborFinset w ∩ Y).card = 1 ∧ (G.neighborFinset w ∩ W).card = 48) ∧
      Nonempty ({ w : V // w ∈ W } ≃
        { p : { x : V // x ∈ X } × { y : V // y ∈ Y } // ¬G.Adj p.1.1 p.2.1 })) := by
  sorry
/-- **Induced `r`-Regular Profile, Exact `n_max(56) = 3192` Uniqueness, Bipartite Average Degree `≤ 8`, & Conditional `9`-Coloring Rigidity:** Combines `|H| ≤ nPSD r` (`r ≤ 56`), exact `n_max(56) = 3192` uniquely at `Γ₂(v₀)`, bipartite average degree `≤ 8`, `χ(Γ) ≥ 9`, and `(400^7, 225, 225)` `1`-regular `9`-coloring rigidity for any proper `9`-coloring that already has seven color classes of size `400` (forcing the two remaining classes to have sizes `225` and `225` with a `1`-regular perfect matching between them). -/
theorem moore57_regular_and_coloring_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (∀ (H : Finset V) (r : ℕ), r ≤ 56 →
      (∀ u ∈ H, (G.neighborFinset u ∩ H).card = r) → H.card ≤ nPSD r) ∧
    (∀ H : Finset V, (∀ u ∈ H, (G.neighborFinset u ∩ H).card = 56) →
      H.card ≤ 3192 ∧ (H.card = 3192 ↔ ∃ v₀ : V, H = (insert v₀ (G.neighborFinset v₀))ᶜ)) ∧
    (∀ v₀ : V,
      let H := (insert v₀ (G.neighborFinset v₀))ᶜ
      H.card = 3192 ∧ ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 56) ∧
    (∀ X Y : Finset V, Disjoint X Y → IsCoclique G X → IsCoclique G Y →
      edgesBetween G X Y ≤ 4 * (X.card + Y.card)) ∧
    (∀ (k : ℕ) (c : V → Fin k), (∀ u v, G.Adj u v → c u ≠ c v) → 9 ≤ k) ∧
    (∀ (c : V → Fin 9), (∀ u v, G.Adj u v → c u ≠ c v) →
      ∀ (I : Finset (Fin 9)), I.card = 7 →
      (∀ i ∈ I, (Finset.univ.filter (fun v => c v = i)).card = 400) →
      ∀ j₁ j₂ : Fin 9, j₁ ∉ I → j₂ ∉ I → j₁ ≠ j₂ →
        let C₁ := Finset.univ.filter (fun v => c v = j₁)
        let C₂ := Finset.univ.filter (fun v => c v = j₂)
        C₁.card = 225 ∧ C₂.card = 225 ∧ edgesBetween G C₁ C₂ = 225 ∧
        (∀ u ∈ C₁, (G.neighborFinset u ∩ C₂).card = 1) ∧
        (∀ w ∈ C₂, (G.neighborFinset w ∩ C₁).card = 1)) := by
  sorry
/-- **Per-Fiber `(28, 28)` Half-Fiber Imprimitivity No-Go on `IsMoore57 G`:** For every vertex `v₀` of `IsMoore57 G`, no collection of `(28, 28)` bipartitions of the `57` depth-2 fibers around `v₀` is preserved simultaneously by all cross-fiber matchings. -/
theorem moore57_no_per_fiber_half_bipartition_exists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (v₀ : V) :
    ¬ ∃ (B : { u : V // u ∈ G.neighborFinset v₀ } → Finset V),
      (∀ u, B u ⊆ (G.neighborFinset u.1).erase v₀) ∧
      (∀ u, (B u).card = 28) ∧
      (∀ u w : { u : V // u ∈ G.neighborFinset v₀ }, u ≠ w →
        (∀ x ∈ (G.neighborFinset u.1).erase v₀, ∀ y ∈ (G.neighborFinset w.1).erase v₀,
          G.Adj x y → (x ∈ B u ↔ y ∈ B w)) ∨
        (∀ x ∈ (G.neighborFinset u.1).erase v₀, ∀ y ∈ (G.neighborFinset w.1).erase v₀,
          G.Adj x y → (x ∈ B u ↔ y ∉ B w))) := by
  sorry
end MooreGraph57
