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

/-!
# Shared Public Specification Definitions for `MooreGraph57` (`MooreGraph57.Defs`)

Verbatim specification definitions and structures extracted byte-for-byte from
`Challenge.lean` Section 1 under the exact same 25 public Mathlib imports (zero
`Mathlib.Tactic` import), open/namespace scopes, and declaration order, so that
every transitive constant in `Solution` matches `Challenge` identically at the
Lean 4 kernel `Expr` level.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix SimpleGraph

/-! ## Section 1: Pure Public Definitions -/

/-- The Moore predicate on a nonempty finite `k`-regular graph: `0` common neighbors for
adjacent pairs (triangle-free) and `1` common neighbor for distinct non-adjacent pairs
($C_4$-free); this defines a finite diameter-2 Moore graph for `k ≥ 2` and also admits `K₁` (`k = 0`) and `K₂` (`k = 1`). -/
structure IsMooreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop where
  nonempty : Nonempty V
  regular : G.IsRegularOfDegree k
  of_adj : ∀ v w, G.Adj v w → Fintype.card (G.commonNeighbors v w) = 0
  of_not_adj : Pairwise fun v w => ¬G.Adj v w → Fintype.card (G.commonNeighbors v w) = 1

/-- Specialization to the open diameter-2 Moore graph of degree `57` (`srg(3250, 57, 0, 1)`). -/
abbrev IsMoore57 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsMooreGraph G 57

/-- Open problem (Hoffman and Singleton, 1960): no diameter-2 Moore graph of degree `57` exists.
Nothing in this package asserts or refutes this proposition. -/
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

/-- A map `block : Fin q → G` is a balanced block partition of block size `r` iff every fiber
`block⁻¹(h)` has cardinality `r`. -/
def IsBalancedPartition {q : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (block : Fin q → G) (r : ℕ) : Prop :=
  ∀ h : G, (Finset.univ.filter (fun a : Fin q => block a = h)).card = r

/-- A permutation `σ : Equiv.Perm (Fin q)` lies in the imprimitive wreath product `S_r ≀ G`
with regular right-translation quotient action iff there exists `g : G` with
`block (σ a) = block a * g` for all `a`. -/
def InWreathProduct {q : ℕ} {G : Type*} [Group G] (block : Fin q → G)
    (σ : Equiv.Perm (Fin q)) : Prop :=
  ∃ g : G, ∀ a : Fin q, block (σ a) = block a * g

/-- Combined spectral (`400 + 50 r`), complement degree-sum, and handshaking-parity upper bound
`n_PSD(r)` on the vertex count of an induced `r`-regular subgraph of a degree-57 Moore graph
(`0 ≤ r ≤ 56`; for `r = 50..56`, complement degree-sum counting and, at `r = 55`, handshaking
parity sharpen `400 + 50 r`). -/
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

/-- Action of the post-`F_1`-normalization gauge group `S_q^{\mathrm{fib}} × S_q^{\mathrm{coord}}`
on normalized matching families: `(π, τ)` sends `P` to `(x, y) ↦ τ * P (π⁻¹ x) (π⁻¹ y) * τ⁻¹`. -/
def gaugeAct {q : ℕ} (π τ : Equiv.Perm (Fin q))
    (P : Fin q → Fin q → Equiv.Perm (Fin q)) :
    Fin q → Fin q → Equiv.Perm (Fin q) :=
  fun x y => τ * P (π⁻¹ x) (π⁻¹ y) * τ⁻¹

/-- Exact `C_15` (`a_0(5) = 0, a_0(3) = 10, a_0(15) = 0, a_1(3) = 0`) Schur character-integrality
and abelian orbit-disjointness admissibility predicate on displacement pairs `(a1x, a1g)`
(`a1x = a_1(5) ≤ 500`, `a1g = a_1(15)`). -/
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

/-- Supplied `64`-entry intersection-number table `p_{ij}^t` (`4 × 4 × 4`) of the `3`-class
association scheme on `Γ₂(v₀)`. -/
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

/-- Supplied `125`-entry intersection-number table `p_{ij}^t` (`5 × 5 × 5`) of the `4`-class
association scheme on `R_{uv}`. -/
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

/-- Cell sizes `(t, 400 - t, 400 - t, 2450 + t)` of the `4`-cell partition `(S, X, Y, W)`
associated with two `400`-cocliques intersecting in `t` vertices in a degree-`57` Moore graph. -/
def fourCellSize (t : ℤ) (i : Fin 4) : ℤ :=
  if i.val = 0 then t
  else if i.val = 1 then 400 - t
  else if i.val = 2 then 400 - t
  else 2450 + t

/-- Directed edge-count matrix `e(V_i, V_j)` on the `4`-cell partition `(S, X, Y, W)` for
intersection size `t`, forced by degree `57`, coclique non-adjacency, and Hoffman degree `8`. -/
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

/-- Compressed `4 × 4` spectral numerator matrix `Hᵀ (a I + b A + c J) H` on the `4`-cell
partition `(S, X, Y, W)` with parameter `t`: `(400, 50, -1)` gives the `E_7` numerator
compression `750 · Hᵀ E_7 H` and `(455, -65, 1)` gives the `E_{-8}` numerator compression
`975 · Hᵀ E_{-8} H`. -/
def fourCellGram (t a b c : ℤ) (i j : Fin 4) : ℤ :=
  (if i.val = j.val then a * fourCellSize t i else 0) +
    b * fourCellEdges t i j +
    c * fourCellSize t i * fourCellSize t j

/-- All `15` nonempty principal minors of a `4 × 4` integer matrix `M : Fin 4 → Fin 4 → ℤ`:
`0..3` are the four `1 × 1` minors `{0}, {1}, {2}, {3}`;
`4..9` are the six `2 × 2` minors `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}`;
`10..13` are the four `3 × 3` minors `{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}`;
`14` is the `4 × 4` determinant `{0,1,2,3}` (exact `24`-term cofactor expansion). -/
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

/-- Admissible post-Ishida prime-order automorphism displacement profile `(a0, a1, ef)`
(`a_0 = |Fix(x)|`, `a_1 = |S_1(x)|`, `ef = |E(Fix(x))|`) for an odd prime
`p ∈ {3, 5, 7, 11, 13, 19}` on a hypothetical degree-`57` Moore graph:
- `p = 3`: Petersen (`a_0 = 10, a_1 = 0, ef = 15`);
- `p = 5`: `Fix(x) ∈ {∅, C_5, HoSi}` with `a_1 ≤ 500`, vertex-disjointness
  `2 a_1 + 58 a_0 ≤ 3250 + 2 ef`, and integer `V_7, V_{-8}` traces congruent to
  `1729, 1520 (mod 5)` (`19` profiles: `7 + 7 + 5`);
- `p = 7`: star `K_{1, a_0 - 1}` with `2 ≤ a_0`, `a_0 ≡ 2 (mod 7)`, `a_1 = 7 a_0 + 35`,
  `ef = a_0 - 1`, and `3 a_1 + 58 a_0 ≤ 3250 + 2 ef` (`6` profiles: `a_0 ∈ {2, 9, 16, 23, 30, 37}`);
- `p = 11`: `C_5` (`a_0 = 5, a_1 = 55, ef = 5`);
- `p = 13`: `∅` (`a_0 = 0, a_1 = 65, ef = 0`);
- `p = 19`: `K_1` (`a_0 = 1, a_1 = 57, ef = 0`). -/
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

/-- Geodesically closed fixed-subgraph compatibility: an order-`r` automorphism of a proper
geodesically closed subgraph `F = (a0F, efF)` of a degree-`57` Moore graph can fix
`H = (a0H, efH)` (`∅, K_1, K_{1, m}, C_5, Petersen, HoSi`) obeying vertex/edge inclusion,
orbit divisibility `r ∣ (a0F - a0H)` and `r ∣ (efF - efH)`, acyclicity of subgraphs of
stars, and vertex-degree congruence `deg_H(u) ≤ deg_F(u)` with `r ∣ (deg_F(u) - deg_H(u))`. -/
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

/-- Exact Ramanujan-sum Schur character-multiplicity integrality and nonnegativity on the cyclic
semiprime group `C_{p q}` for a rational representation of degree `d0` with traces `(cx, cy, cg)`
on elements of orders `(p, q, p * q)`. -/
def cyclicSchurMultsOk (p q : ℕ) (d0 cx cy cg : ℤ) : Prop :=
  let n : ℤ := (p : ℤ) * (q : ℤ)
  let m0 : ℤ :=
    d0 + ((p : ℤ) - 1) * cx + ((q : ℤ) - 1) * cy + ((p : ℤ) - 1) * ((q : ℤ) - 1) * cg
  let m1 : ℤ := d0 - cx + ((q : ℤ) - 1) * cy - ((q : ℤ) - 1) * cg
  let m2 : ℤ := d0 + ((p : ℤ) - 1) * cx - cy - ((p : ℤ) - 1) * cg
  let m3 : ℤ := d0 - cx - cy + cg
  (0 ≤ m0 ∧ n ∣ m0) ∧ (0 ≤ m1 ∧ n ∣ m1) ∧ (0 ≤ m2 ∧ n ∣ m2) ∧ (0 ≤ m3 ∧ n ∣ m3)

/-- Exact Schur character-multiplicity integrality and nonnegativity on the non-abelian Frobenius
semiprime group `F_{p q} = C_p ⋊ C_q` (`q ∣ p - 1`) for a rational representation of degree `d0`
with traces `(cx, cy)` on elements of orders `(p, q)`. -/
def frobeniusSchurMultsOk (p q : ℕ) (d0 cx cy : ℤ) : Prop :=
  let n : ℤ := (p : ℤ) * (q : ℤ)
  let mTriv : ℤ := d0 + ((p : ℤ) - 1) * cx + (p : ℤ) * ((q : ℤ) - 1) * cy
  let mLin : ℤ := d0 + ((p : ℤ) - 1) * cx - (p : ℤ) * cy
  let mDegQ : ℤ := d0 - cx
  (0 ≤ mTriv ∧ n ∣ mTriv) ∧ (0 ≤ mLin ∧ n ∣ mLin) ∧ (0 ≤ mDegQ ∧ (p : ℤ) ∣ mDegQ)

/-- Complete cyclic semiprime `C_{p q}` (`q < p`) displacement-profile admissibility predicate
on `(px, py, pg)` where each triple encodes `(a_0, a_1, |E(Fix)|)` for commuting generators
`x` (order `p`), `y` (order `q`), and `g = x y` (order `p * q`), enforcing post-Ishida
prime profiles, geodesically closed fixed-subgraph compatibility (`Fix(g) = Fix(x) ∩ Fix(y)`),
Ramanujan-sum Schur integrality across `(π_V, π_E, V_7, V_{-8})`, non-free displacement
contributions and Galois invariance (`a_1(g^2) = a_1(g)`), and Abelian Orbit Degree-2
Disjointness (`((p - 1)(q - 1)/2) k_g + ((p - 1)/2) k_x + ((q - 1)/2) k_y ≤ freeOrbs`). -/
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

/-- Complete non-abelian Frobenius semiprime `F_{p q} = C_p ⋊ C_q` (`q < p`, `q ∣ p - 1`)
displacement-profile admissibility predicate on `(px, py)` enforcing post-Ishida prime
profiles and Frobenius Schur character-multiplicity integrality and nonnegativity across
`(π_V, π_E, V_7, V_{-8})`. -/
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

end MooreGraph57
