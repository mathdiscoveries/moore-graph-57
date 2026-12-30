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
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MooreGraph57.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-!
# Diameter-2 Moore Graphs, Spectral Idempotents, $\mathbb{Z}_p$-Integrality Scope, & Rational PSD Bounds (`MooreGraph57.Basic`)

Foundational pure-kernel Lean 4 definitions and theorems for the degree-57 Moore graph
library (`MooreGraph57`):

1. **Moore graph predicate** `IsMooreGraph G k` over Mathlib `SimpleGraph V` (nonempty,
   `k`-regular, `0` common neighbors for adjacent pairs, `1` common neighbor for distinct
   non-adjacent pairs; diameter-2 Moore graphs for `k ≥ 2`, also admitting `K₁` at `k = 0` and `K₂` at `k = 1`),
   deriving `triangle_free`, `c4_free`, exact vertex count `|V| = k^2 + 1`, edge count
   `2|E| = k(k^2 + 1)`, and `SimpleGraph.IsSRGWith`. Specialized to `IsMoore57 G`
   (`|V| = 3250, k = 57, |E| = 92625`), with concrete witnesses `Cycle5` (`k = 2`) and `Petersen` (`k = 3`).
2. **Exact spectral idempotent algebra over `Matrix V V ℚ`:** derives
   `A^2 + A - 56 • I = J` directly from `IsMoore57 G`, defines
   `E57 = (1/3250) J`, `E7 = (1/750)(400 I + 50 A - J)`, `Em8 = (1/975)(455 I - 65 A + J)`,
   and proves symmetry, idempotence, pairwise orthogonality, resolution of identity,
   spectral decomposition `A = 57 E57 + 7 E7 - 8 Em8`, and exact traces `1, 1729, 1520`.
3. **$\mathbb{Z}_p$-integrality scope:** proves exact denominator
   factorizations `750 = 2·3·5^3`, `975 = 3·5^2·13`, `3250 = 2·5^3·13`, characterizes
   `IsZpIntegralMat p` for `E57, E7, Em8`, proves concrete trace–rank failure witnesses
   on `Petersen` (`p = 3` on `E1`, `p = 5` on `Em2`), and proves on `IsMoore57` the
   conditional trace formula `tr(P_g E_{-8}) = -1` for any automorphism `g` with
   `a_0(g) = 0` and `a_1(g) = 65` (leaving existence of such an automorphism open).
4. **Pure-`ℚ` PSD quadratic forms & Hoffman–Delsarte spectral bounds:** proves
   `vᵀ E v = ‖E v‖² ≥ 0` with equality iff `E v = 0` directly over `ℚ` for every symmetric
   idempotent `E`, yielding exact subset inequalities for `E7` and `Em8`, Hoffman's coclique
   bound `|C| ≤ 400` with equality iff every `v ∉ C` has `8` neighbors in `C` (whereas the spectral equation `E7 *ᵥ 1_C = 0` holds iff `C` is empty or has size `400`, hence for nonempty `C` iff `|C| = 400`),
   and the induced `r`-regular linear bound `|H| ≤ 400 + 50 r`.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix SimpleGraph

/-! ## Section 1: Diameter-2 Moore Graphs & Combinatorial Foundations -/

section MooreGraph

variable {V : Type*} [Fintype V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Cardinality of `G.commonNeighbors v w` rewritten via `Finset.filter`, useful for
decidable computation and counting. -/
theorem card_commonNeighbors_eq_card_filter (v w : V) :
    Fintype.card (G.commonNeighbors v w) =
      (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj w u)).card :=
  Fintype.card_subtype _

/-- Every diameter-2 Moore graph is triangle-free. -/
theorem IsMooreGraph.triangle_free (hG : IsMooreGraph G k) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬G.Adj u w := by
  intro huw
  have h0 := hG.of_adj u w huw
  have hmem : v ∈ G.commonNeighbors u w := ⟨huv, hvw.symm⟩
  have hpos : 0 < Fintype.card (G.commonNeighbors u w) :=
    Fintype.card_pos_iff.mpr ⟨⟨v, hmem⟩⟩
  omega

/-- Every diameter-2 Moore graph is $C_4$-free. -/
theorem IsMooreGraph.c4_free (hG : IsMooreGraph G k) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) :
    ¬G.Adj d a := by
  intro hda
  by_cases hadj : G.Adj a c
  · exact hG.triangle_free hab hbc hadj
  · have h1 := hG.of_not_adj hac hadj
    have hb : b ∈ G.commonNeighbors a c := ⟨hab, hbc.symm⟩
    have hd : d ∈ G.commonNeighbors a c := ⟨hda.symm, hcd⟩
    have hsub : Subsingleton (G.commonNeighbors a c) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have heq : (⟨b, hb⟩ : G.commonNeighbors a c) = ⟨d, hd⟩ := Subsingleton.elim _ _
    exact hbd (congrArg Subtype.val heq)

/-- Distinct non-adjacent vertices in a diameter-2 Moore graph have a unique common neighbor. -/
theorem IsMooreGraph.existsUnique_commonNeighbor (hG : IsMooreGraph G k) {v w : V}
    (hne : v ≠ w) (hna : ¬G.Adj v w) :
    ∃! u : V, G.Adj v u ∧ G.Adj u w := by
  have h1 := hG.of_not_adj hne hna
  obtain ⟨⟨u, hu⟩, huniq⟩ := Fintype.card_eq_one_iff.mp h1
  refine ⟨u, ⟨hu.1, hu.2.symm⟩, ?_⟩
  intro u' ⟨hvu', hu'w⟩
  have hmem : u' ∈ G.commonNeighbors v w := ⟨hvu', hu'w.symm⟩
  exact congrArg Subtype.val (huniq ⟨u', hmem⟩)

/-- Every vertex in `V` is either `v₀`, adjacent to `v₀`, or has a unique neighbor in
`G.neighborFinset v₀`. This proves the Moore bound `|V| = k^2 + 1`. -/
theorem IsMooreGraph.card_eq [DecidableEq V] (hG : IsMooreGraph G k) :
    Fintype.card V = k ^ 2 + 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  let N1 : Finset V := G.neighborFinset v₀
  let N2 : Finset V := (insert v₀ N1)ᶜ
  have hv₀_not_N1 : v₀ ∉ N1 := by simp [N1]
  have hcard_N1 : N1.card = k := by simpa [N1] using hG.regular v₀
  have hcard_part : 1 + k + N2.card = Fintype.card V := by
    have h1 : (insert v₀ N1).card = 1 + k := by
      rw [Finset.card_insert_of_notMem hv₀_not_N1, hcard_N1, add_comm]
    have h2 : (insert v₀ N1).card + N2.card = Fintype.card V := by
      simpa [N2] using Finset.card_add_card_compl (insert v₀ N1)
    omega
  have hleft : ∀ u ∈ N1, (N2.filter (fun w => G.Adj u w)).card = k - 1 := by
    intro u hu
    have huv₀ : G.Adj v₀ u := (mem_neighborFinset G v₀ u).mp hu
    have hsub : N2.filter (fun w => G.Adj u w) = (G.neighborFinset u).erase v₀ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, mem_neighborFinset,
        Finset.mem_erase, not_or, N1, N2]
      constructor
      · rintro ⟨⟨hwv₀, _⟩, huw⟩
        exact ⟨hwv₀, huw⟩
      · rintro ⟨hwv₀, huw⟩
        exact ⟨⟨hwv₀, fun hv₀w => hG.triangle_free huv₀ huw hv₀w⟩, huw⟩
    rw [hsub, Finset.card_erase_of_mem ((mem_neighborFinset G u v₀).mpr huv₀.symm)]
    simpa using congrArg (· - 1) (hG.regular u)
  have hright : ∀ w ∈ N2, (N1.filter (fun u => G.Adj u w)).card = 1 := by
    intro w hw
    simp only [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset, not_or, N1, N2] at hw
    obtain ⟨hwv₀, hna⟩ := hw
    obtain ⟨u, ⟨hv₀u, huw⟩, huniq⟩ := hG.existsUnique_commonNeighbor (Ne.symm hwv₀) hna
    have hset : N1.filter (fun u' => G.Adj u' w) = {u} := by
      ext u'
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton, N1]
      exact ⟨fun h => huniq u' h, fun h => h ▸ ⟨hv₀u, huw⟩⟩
    rw [hset, Finset.card_singleton]
  have hdouble :
      ∑ u ∈ N1, (N2.filter (fun w => G.Adj u w)).card =
        ∑ w ∈ N2, (N1.filter (fun u => G.Adj u w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcard_N1, mul_one] at hdouble
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_mul] at hdouble
    omega
  · have hk2 : k * (k - 1) + k = k ^ 2 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      calc k * (k - 1) + k = k * ((k - 1) + 1) := by ring
        _ = k * k := by rw [← this]
        _ = k ^ 2 := by ring
    omega

/-- Every diameter-2 Moore graph of degree `k` is strongly regular with parameters
`(k^2 + 1, k, 0, 1)`. -/
theorem IsMooreGraph.toIsSRGWith [DecidableEq V] (hG : IsMooreGraph G k) :
    G.IsSRGWith (k ^ 2 + 1) k 0 1 where
  card := hG.card_eq
  regular := hG.regular
  of_adj := hG.of_adj
  of_not_adj := hG.of_not_adj

/-- Handshaking identity for diameter-2 Moore graphs: `2|E| = k(k^2 + 1)`. -/
theorem IsMooreGraph.two_mul_card_edgeFinset [DecidableEq V] (hG : IsMooreGraph G k) :
    2 * G.edgeFinset.card = k * (k ^ 2 + 1) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = Fintype.card V * k := by
    rw [Finset.sum_congr rfl (fun v _ => hG.regular v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hdeg, hG.card_eq] at hsum
  linarith

/-- Any degree-57 Moore graph has exactly `3250` vertices. -/
theorem IsMoore57.card_eq [DecidableEq V] (hG : IsMoore57 G) : Fintype.card V = 3250 := by
  simpa using IsMooreGraph.card_eq hG

/-- Any degree-57 Moore graph has exactly `92625` edges. -/
theorem IsMoore57.card_edgeFinset [DecidableEq V] (hG : IsMoore57 G) :
    G.edgeFinset.card = 92625 := by
  have h := IsMooreGraph.two_mul_card_edgeFinset hG
  omega

/-- Any degree-57 Moore graph is `srg(3250, 57, 0, 1)`. -/
theorem IsMoore57.toIsSRGWith [DecidableEq V] (hG : IsMoore57 G) :
    G.IsSRGWith 3250 57 0 1 := by
  simpa using IsMooreGraph.toIsSRGWith hG

/-- Every degree-57 Moore graph contains a distinct non-adjacent pair of vertices. -/
theorem IsMoore57.exists_nonadj_ne [DecidableEq V] (hG : IsMoore57 G) :
    ∃ u w : V, u ≠ w ∧ ¬G.Adj u w := by
  obtain ⟨u⟩ := hG.nonempty
  have hlt : (insert u (G.neighborFinset u)).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree, hG.regular u, hG.card_eq]
    omega
  have hne : (insert u (G.neighborFinset u))ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_add_card_compl (insert u (G.neighborFinset u))
    rw [hemp, Finset.card_empty, add_zero] at hcard
    omega
  obtain ⟨w, hw⟩ := hne
  simp only [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset, not_or] at hw
  exact ⟨u, w, Ne.symm hw.1, hw.2⟩

end MooreGraph

/-! ## Section 2: Concrete Non-Vacuity Witnesses (`C_5` and Petersen Graph) -/

section ConcreteWitnesses

/-- The 5-cycle $C_5$ on `Fin 5` (unique diameter-2 Moore graph of degree `2`). -/
def Cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u - v : Fin 5) = 1 ∨ (v - u : Fin 5) = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> simp at h⟩

instance instDecidableRelCycle5 : DecidableRel Cycle5.Adj := fun u v => by
  unfold Cycle5
  infer_instance

/-- `Cycle5` is a diameter-2 Moore graph of degree `2` (`|V| = 5`), confirming `IsMooreGraph`
is non-vacuous. -/
theorem cycle5_isMooreGraph : IsMooreGraph Cycle5 2 where
  nonempty := ⟨0⟩
  regular := by
    intro v
    have : ∀ u : Fin 5, (Finset.univ.filter (Cycle5.Adj u)).card = 2 := by decide
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_def] using this v
  of_adj := by
    intro v w h
    rw [card_commonNeighbors_eq_card_filter]
    have : ∀ a b : Fin 5, Cycle5.Adj a b →
        (Finset.univ.filter (fun u => Cycle5.Adj a u ∧ Cycle5.Adj b u)).card = 0 := by decide
    exact this v w h
  of_not_adj := by
    intro v w hne hna
    rw [card_commonNeighbors_eq_card_filter]
    have : ∀ a b : Fin 5, a ≠ b → ¬Cycle5.Adj a b →
        (Finset.univ.filter (fun u => Cycle5.Adj a u ∧ Cycle5.Adj b u)).card = 1 := by decide
    exact this v w hne hna

/-- Explicit `Fin 10` encoding of the Petersen graph: outer 5-cycle `0..4`, inner pentagram
`5..9` (step 2 mod 5), and spokes `i ~ i + 5`. -/
def petersenAdjBool (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  if a < 5 && b < 5 then
    (a + 1) % 5 == b || (b + 1) % 5 == a
  else if 5 ≤ a && 5 ≤ b then
    (a - 5 + 2) % 5 == b - 5 || (b - 5 + 2) % 5 == a - 5
  else if a < 5 then
    a + 5 == b
  else
    b + 5 == a

/-- The Petersen graph on `Fin 10` (unique diameter-2 Moore graph of degree `3`). -/
def Petersen : SimpleGraph (Fin 10) where
  Adj u v := petersenAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelPetersen : DecidableRel Petersen.Adj := fun u v => by
  unfold Petersen
  infer_instance

/-- `Petersen` is a diameter-2 Moore graph of degree `3` (`|V| = 10`). -/
theorem petersen_isMooreGraph : IsMooreGraph Petersen 3 where
  nonempty := ⟨0⟩
  regular := by
    intro v
    have : ∀ u : Fin 10, (Finset.univ.filter (Petersen.Adj u)).card = 3 := by decide
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_def] using this v
  of_adj := by
    intro v w h
    rw [card_commonNeighbors_eq_card_filter]
    have : ∀ a b : Fin 10, Petersen.Adj a b →
        (Finset.univ.filter (fun u => Petersen.Adj a u ∧ Petersen.Adj b u)).card = 0 := by decide
    exact this v w h
  of_not_adj := by
    intro v w hne hna
    rw [card_commonNeighbors_eq_card_filter]
    have : ∀ a b : Fin 10, a ≠ b → ¬Petersen.Adj a b →
        (Finset.univ.filter (fun u => Petersen.Adj a u ∧ Petersen.Adj b u)).card = 1 := by decide
    exact this v w hne hna

end ConcreteWitnesses

/-! ## Section 3: Adjacency Matrix Equation & Spectral Idempotent Algebra over `ℚ` -/

section SpectralAlgebra

variable {V : Type*}

@[simp]
theorem allOnes_apply (u v : V) : allOnes V u v = 1 := rfl

theorem adjQ_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] : (adjQ G).IsSymm :=
  G.isSymm_adjMatrix

theorem allOnes_isSymm (V : Type*) : (allOnes V).IsSymm := by
  ext u v
  rfl

theorem adjQ_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : adjQ G v v = 0 := by
  simp [adjQ, adjMatrix_apply]

theorem adjQ_trace [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : (adjQ G).trace = 0 := by
  simp [Matrix.trace, adjQ_diag]

theorem allOnes_trace [Fintype V] : (allOnes V).trace = (Fintype.card V : ℚ) := by
  simp [Matrix.trace]

theorem one_trace [Fintype V] [DecidableEq V] : (1 : Matrix V V ℚ).trace = (Fintype.card V : ℚ) := by
  simp [Matrix.trace]

theorem allOnes_mul_allOnes [Fintype V] :
    allOnes V * allOnes V = (Fintype.card V : ℚ) • allOnes V := by
  ext u v
  simp [Matrix.mul_apply, allOnes]

theorem adjQ_mul_allOnes [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    adjQ G * allOnes V = (k : ℚ) • allOnes V := by
  ext u v
  simp only [Matrix.mul_apply, adjQ, adjMatrix_apply, allOnes_apply, mul_one, Matrix.smul_apply,
    smul_eq_mul]
  have hsum : (∑ x : V, if G.Adj u x then (1 : ℚ) else 0) = ((G.neighborFinset u).card : ℚ) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x => G.Adj u x) = G.neighborFinset u := by
      ext x; simp [mem_neighborFinset]
    rw [hfilt]
    simp
  rw [hsum, card_neighborFinset_eq_degree, hreg u]

theorem allOnes_mul_adjQ [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    allOnes V * adjQ G = (k : ℚ) • allOnes V := by
  have h := congrArg Matrix.transpose (adjQ_mul_allOnes hreg)
  rw [Matrix.transpose_mul, Matrix.transpose_smul, (adjQ_isSymm G).eq, (allOnes_isSymm V).eq] at h
  exact h

/-- Master Moore adjacency-matrix identity over `ℚ`: for every diameter-2 Moore graph of
degree `k`, `A^2 + A - (k - 1) I = J`. -/
theorem IsMooreGraph.adjQ_sq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsMooreGraph G k) :
    adjQ G * adjQ G + adjQ G - ((k : ℚ) - 1) • (1 : Matrix V V ℚ) = allOnes V := by
  have hsrg := hG.toIsSRGWith.matrix_eq (α := ℚ)
  rw [sq] at hsrg
  ext u v
  have hent := congrFun (congrFun hsrg u) v
  simp only [Matrix.add_apply, Matrix.smul_apply] at hent
  simp only [nsmul_eq_mul, adjMatrix_apply, Matrix.one_apply, compl_adj,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at hent
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    adjQ, adjMatrix_apply, allOnes_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, G.loopless.irrefl u, ne_eq, not_true_eq_false, false_and,
      mul_one, add_zero] at hent ⊢
    linarith
  · simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, mul_zero,
      zero_add, sub_zero] at hent ⊢
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, not_true_eq_false] at hent ⊢
      linarith
    · simp only [hadj, ↓reduceIte, not_false_eq_true] at hent ⊢
      linarith

/-- Adjacency-matrix equation `A^2 + A - 56 I = J` for `IsMoore57 G`. -/
theorem IsMoore57.adjQ_sq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    adjQ G * adjQ G + adjQ G - (56 : ℚ) • (1 : Matrix V V ℚ) = allOnes V := by
  have h := IsMooreGraph.adjQ_sq hG
  norm_num at h
  exact h

theorem IsMoore57.adjQ_mul_adjQ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMoore57 G) :
    adjQ G * adjQ G = (56 : ℚ) • (1 : Matrix V V ℚ) - adjQ G + allOnes V := by
  have h := hG.adjQ_sq
  calc adjQ G * adjQ G
      = (adjQ G * adjQ G + adjQ G - (56 : ℚ) • (1 : Matrix V V ℚ)) - adjQ G +
          (56 : ℚ) • (1 : Matrix V V ℚ) := by abel
    _ = allOnes V - adjQ G + (56 : ℚ) • (1 : Matrix V V ℚ) := by rw [h]
    _ = (56 : ℚ) • (1 : Matrix V V ℚ) - adjQ G + allOnes V := by abel

theorem N7_isSymm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (N7 G).IsSymm := by
  unfold N7
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, (adjQ_isSymm G).eq, (allOnes_isSymm V).eq]

theorem Nm8_isSymm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (Nm8 G).IsSymm := by
  unfold Nm8
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, (adjQ_isSymm G).eq, (allOnes_isSymm V).eq]

theorem E57_isSymm (V : Type*) : (E57 V).IsSymm := by
  unfold E57
  rw [Matrix.IsSymm, Matrix.transpose_smul, (allOnes_isSymm V).eq]

theorem E7_isSymm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (E7 G).IsSymm := by
  unfold E7
  rw [Matrix.IsSymm, Matrix.transpose_smul, (N7_isSymm G).eq]

theorem Em8_isSymm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (Em8 G).IsSymm := by
  unfold Em8
  rw [Matrix.IsSymm, Matrix.transpose_smul, (Nm8_isSymm G).eq]

/-- Helper expanding linear combinations of `(1, A, J)` multiplied together on `IsMoore57 G`. -/
private theorem bose_mesner_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMoore57 G) (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ) :
    (a₁ • (1 : Matrix V V ℚ) + b₁ • adjQ G + c₁ • allOnes V) *
        (a₂ • (1 : Matrix V V ℚ) + b₂ • adjQ G + c₂ • allOnes V) =
      (a₁ * a₂ + 56 * b₁ * b₂) • (1 : Matrix V V ℚ) +
        (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • adjQ G +
        (a₁ * c₂ + c₁ * a₂ + 57 * b₁ * c₂ + 57 * c₁ * b₂ + b₁ * b₂ + 3250 * c₁ * c₂) •
          allOnes V := by
  have hAA : adjQ G * adjQ G = (56 : ℚ) • (1 : Matrix V V ℚ) - adjQ G + allOnes V :=
    hG.adjQ_mul_adjQ
  have hAJ : adjQ G * allOnes V = (57 : ℚ) • allOnes V := adjQ_mul_allOnes hG.regular
  have hJA : allOnes V * adjQ G = (57 : ℚ) • allOnes V := allOnes_mul_adjQ hG.regular
  have hJJ : allOnes V * allOnes V = (3250 : ℚ) • allOnes V := by
    rw [allOnes_mul_allOnes, hG.card_eq]
    norm_num
  ext u v
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hAA, hAJ, hJA, hJJ, smul_add, smul_sub, smul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem E57_lin' [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    E57 V = (0 : ℚ) • (1 : Matrix V V ℚ) + (0 : ℚ) • adjQ G + (1 / 3250 : ℚ) • allOnes V := by
  simp [E57]

private theorem E7_lin [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    E7 G = (400 / 750 : ℚ) • (1 : Matrix V V ℚ) + (50 / 750 : ℚ) • adjQ G +
      (-1 / 750 : ℚ) • allOnes V := by
  ext u v
  simp only [E7, N7, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem Em8_lin [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Em8 G = (455 / 975 : ℚ) • (1 : Matrix V V ℚ) + (-65 / 975 : ℚ) • adjQ G +
      (1 / 975 : ℚ) • allOnes V := by
  ext u v
  simp only [Em8, Nm8, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem adjQ_lin [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjQ G = (0 : ℚ) • (1 : Matrix V V ℚ) + (1 : ℚ) • adjQ G + (0 : ℚ) • allOnes V := by
  simp

theorem E57_sq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E57 V * E57 V = E57 V := by
  rw [E57_lin' G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E7_sq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E7 G * E7 G = E7 G := by
  rw [E7_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Em8_sq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    Em8 G * Em8 G = Em8 G := by
  rw [Em8_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E57_mul_E7 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E57 V * E7 G = 0 := by
  rw [E57_lin' G, E7_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem E7_mul_E57 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E7 G * E57 V = 0 := by
  rw [E7_lin G, E57_lin' G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem E57_mul_Em8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E57 V * Em8 G = 0 := by
  rw [E57_lin' G, Em8_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem Em8_mul_E57 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    Em8 G * E57 V = 0 := by
  rw [Em8_lin G, E57_lin' G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem E7_mul_Em8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    E7 G * Em8 G = 0 := by
  rw [E7_lin G, Em8_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem Em8_mul_E7 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    Em8 G * E7 G = 0 := by
  rw [Em8_lin G, E7_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

/-- Resolution of the identity `E_{57} + E_7 + E_{-8} = I`. -/
theorem E57_add_E7_add_Em8 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    E57 V + E7 G + Em8 G = 1 := by
  rw [E57_lin' G, E7_lin G, Em8_lin G]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem adjQ_mul_E57 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    adjQ G * E57 V = (57 : ℚ) • E57 V := by
  rw [adjQ_lin G, E57_lin' G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem adjQ_mul_E7 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    adjQ G * E7 G = (7 : ℚ) • E7 G := by
  rw [adjQ_lin G, E7_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem adjQ_mul_Em8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    adjQ G * Em8 G = (-8 : ℚ) • Em8 G := by
  rw [adjQ_lin G, Em8_lin G, bose_mesner_mul hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Spectral decomposition `A = 57 E_{57} + 7 E_7 - 8 E_{-8}`. -/
theorem adjQ_spectral_decomp [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjQ G = (57 : ℚ) • E57 V + (7 : ℚ) • E7 G + (-8 : ℚ) • Em8 G := by
  rw [E57_lin' G, E7_lin G, Em8_lin G]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact trace `tr(E_{57}) = 1` (multiplicity of eigenvalue `57`). -/
theorem trace_E57 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    (E57 V).trace = 1 := by
  rw [E57, Matrix.trace_smul, allOnes_trace, hG.card_eq]
  norm_num

/-- Exact trace `tr(E_7) = 1729` (multiplicity of eigenvalue `7`). -/
theorem trace_E7 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    (E7 G).trace = 1729 := by
  rw [E7, N7, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, one_trace, adjQ_trace, allOnes_trace, hG.card_eq]
  norm_num

/-- Exact trace `tr(E_{-8}) = 1520` (multiplicity of eigenvalue `-8`). -/
theorem trace_Em8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) :
    (Em8 G).trace = 1520 := by
  rw [Em8, Nm8, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, one_trace, adjQ_trace, allOnes_trace, hG.card_eq]
  norm_num

end SpectralAlgebra

/-! ## Section 4: Exact $\mathbb{Z}_p$-Integrality Scope & Counterexamples -/

section ZpIntegrality

variable {V : Type*}

/-- Exact denominator prime factorizations from Ishida (`arXiv:2606.29183v2` §5) and
the companion paper. -/
theorem denom_factorizations :
    750 = 2 * 3 * 5 ^ 3 ∧ 975 = 3 * 5 ^ 2 * 13 ∧ 3250 = 2 * 5 ^ 3 * 13 ∧
      Nat.gcd 750 975 = 75 := by
  decide

theorem E57_nonadj_entry (u w : V) :
    E57 V u w = 1 / 3250 := by
  simp [E57]

theorem E7_nonadj_entry [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hne : u ≠ w) (hna : ¬G.Adj u w) :
    E7 G u w = -1 / 750 := by
  simp [E7, N7, adjQ, adjMatrix_apply, Matrix.one_apply_ne hne, hna]
  ring

theorem Em8_nonadj_entry [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hne : u ≠ w) (hna : ¬G.Adj u w) :
    Em8 G u w = 1 / 975 := by
  simp [Em8, Nm8, adjQ, adjMatrix_apply, Matrix.one_apply_ne hne, hna]

/-- `E_7` is $\mathbb{Z}_p$-integral iff `p ∉ {2, 3, 5}`. -/
theorem E7_isZpIntegral_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} (hp : p.Prime) :
    IsZpIntegralMat p (E7 G) ↔ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
  constructor
  · intro h
    obtain ⟨u, w, hne, hna⟩ := hG.exists_nonadj_ne
    have hden : (E7 G u w).den = 750 := by
      rw [E7_nonadj_entry hne hna]
      norm_num
    have hndvd : ¬ p ∣ 750 := hden ▸ h u w
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hndvd (by decide)
  · rintro ⟨hp2, hp3, hp5⟩ u w
    have h750 : ¬ p ∣ 750 := by
      intro hdvd
      have hfac : p ∣ 2 * 3 * 5 ^ 3 := by simpa using hdvd
      rcases hp.dvd_mul.mp hfac with h23 | h53
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h53))
    have hdvd_den : (E7 G u w).den ∣ 750 := by
      by_cases huv : u = w
      · subst huv
        have hval : E7 G u u = 399 / 750 := by
          simp [E7, N7, adjQ, adjMatrix_apply]; ring
        rw [hval]; norm_num
      · by_cases hadj : G.Adj u w
        · have hval : E7 G u w = 49 / 750 := by
            simp [E7, N7, adjQ, adjMatrix_apply, Matrix.one_apply_ne huv, hadj]; ring
          rw [hval]; norm_num
        · rw [E7_nonadj_entry huv hadj]; norm_num
    exact fun hpden => h750 (dvd_trans hpden hdvd_den)

/-- `E_{-8}` is $\mathbb{Z}_p$-integral iff `p ∉ {3, 5, 13}`. -/
theorem Em8_isZpIntegral_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} (hp : p.Prime) :
    IsZpIntegralMat p (Em8 G) ↔ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 13 := by
  constructor
  · intro h
    obtain ⟨u, w, hne, hna⟩ := hG.exists_nonadj_ne
    have hden : (Em8 G u w).den = 975 := by
      rw [Em8_nonadj_entry hne hna]
      norm_num
    have hndvd : ¬ p ∣ 975 := hden ▸ h u w
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hndvd (by decide)
  · rintro ⟨hp3, hp5, hp13⟩ u w
    have h975 : ¬ p ∣ 975 := by
      intro hdvd
      have hfac : p ∣ 3 * 5 ^ 2 * 13 := by simpa using hdvd
      rcases hp.dvd_mul.mp hfac with h35 | h13
      · rcases hp.dvd_mul.mp h35 with h3 | h52
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h52))
      · exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13)
    have hdvd_den : (Em8 G u w).den ∣ 975 := by
      by_cases huv : u = w
      · subst huv
        have hval : Em8 G u u = 456 / 975 := by
          simp [Em8, Nm8, adjQ, adjMatrix_apply]; ring
        rw [hval]; norm_num
      · by_cases hadj : G.Adj u w
        · have hval : Em8 G u w = -64 / 975 := by
            simp [Em8, Nm8, adjQ, adjMatrix_apply, Matrix.one_apply_ne huv, hadj]; ring
          rw [hval]; norm_num
        · rw [Em8_nonadj_entry huv hadj]; norm_num
    exact fun hpden => h975 (dvd_trans hpden hdvd_den)

/-- `E_{57}` is $\mathbb{Z}_p$-integral iff `p ∉ {2, 5, 13}`. -/
theorem E57_isZpIntegral_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} (hp : p.Prime) :
    IsZpIntegralMat p (E57 V) ↔ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13 := by
  constructor
  · intro h
    obtain ⟨u, w, _, _⟩ := hG.exists_nonadj_ne
    have hden : (E57 V u w).den = 3250 := by
      rw [E57_nonadj_entry]; norm_num
    have hndvd : ¬ p ∣ 3250 := hden ▸ h u w
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hndvd (by decide)
  · rintro ⟨hp2, hp5, hp13⟩ u w
    have h3250 : ¬ p ∣ 3250 := by
      intro hdvd
      have hfac : p ∣ 2 * 5 ^ 3 * 13 := by simpa using hdvd
      rcases hp.dvd_mul.mp hfac with h25 | h13
      · rcases hp.dvd_mul.mp h25 with h2 | h53
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h53))
      · exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13)
    have hden : (E57 V u w).den = 3250 := by
      rw [E57_nonadj_entry]; norm_num
    rwa [hden]

/-- Summary of $\mathbb{Z}_p$-integrality across all prime divisors `p ∈ {2, 3, 5, 7, 11, 13, 19}`
of `|Aut(Γ)|`. -/
theorem zpIntegral_scope_summary [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMoore57 G) :
    (IsZpIntegralMat 7 (E7 G) ∧ IsZpIntegralMat 7 (Em8 G)) ∧
    (IsZpIntegralMat 11 (E7 G) ∧ IsZpIntegralMat 11 (Em8 G)) ∧
    (IsZpIntegralMat 19 (E7 G) ∧ IsZpIntegralMat 19 (Em8 G)) ∧
    (IsZpIntegralMat 13 (E7 G) ∧ ¬IsZpIntegralMat 13 (Em8 G)) ∧
    (¬IsZpIntegralMat 2 (E7 G) ∧ IsZpIntegralMat 2 (Em8 G)) ∧
    (¬IsZpIntegralMat 3 (E7 G) ∧ ¬IsZpIntegralMat 3 (Em8 G)) ∧
    (¬IsZpIntegralMat 5 (E7 G) ∧ ¬IsZpIntegralMat 5 (Em8 G)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (E7_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (Em8_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (E7_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (Em8_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (E7_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (Em8_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · exact (E7_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · rw [Em8_isZpIntegral_iff hG (by decide)]; decide
  · rw [E7_isZpIntegral_iff hG (by decide)]; decide
  · exact (Em8_isZpIntegral_iff hG (by decide)).mpr (by decide)
  · rw [E7_isZpIntegral_iff hG (by decide)]; decide
  · rw [Em8_isZpIntegral_iff hG (by decide)]; decide
  · rw [E7_isZpIntegral_iff hG (by decide)]; decide
  · rw [Em8_isZpIntegral_iff hG (by decide)]; decide

theorem permMatrix_mul_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G)
    (M : Matrix V V ℚ) (u v : V) :
    (permMatrix g * M) u v = M (g u) v := by
  simp [Matrix.mul_apply, permMatrix]

theorem trace_permMatrix_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G)
    (M : Matrix V V ℚ) :
    (permMatrix g * M).trace = ∑ u : V, M (g u) u := by
  simp [Matrix.trace, permMatrix_mul_apply]

/-- Spectral idempotent `E_1 = (1/6)(4 I + 2 A - J)` of the Petersen graph (`3 ∣ 6`). -/
def petersenE1 : Matrix (Fin 10) (Fin 10) ℚ :=
  (1 / 6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) + (2 : ℚ) • adjQ Petersen -
    allOnes (Fin 10))

/-- Spectral idempotent `E_{-2} = (1/15)(5 I - 5 A + J)` of the Petersen graph (`5 ∣ 15`). -/
def petersenEm2 : Matrix (Fin 10) (Fin 10) ℚ :=
  (1 / 15 : ℚ) • ((5 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) - (5 : ℚ) • adjQ Petersen +
    allOnes (Fin 10))

/-- Explicit order-3 automorphism of the Petersen graph fixing vertex `0` (`a_0 = 1, a_1 = 0`).
In `Fin 10` (outer 5-cycle `0..4`, inner pentagram `5..9`), fixing `0` cycles its three
neighbors `(1, 5, 4)` and correspondingly `(2, 8, 9)` and `(6, 7, 3)`. -/
def petersenAut3Fun : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 5
  | ⟨5, _⟩ => 4
  | ⟨4, _⟩ => 1
  | ⟨2, _⟩ => 8
  | ⟨8, _⟩ => 9
  | ⟨9, _⟩ => 2
  | ⟨6, _⟩ => 7
  | ⟨7, _⟩ => 3
  | ⟨3, _⟩ => 6

/-- Inverse of `petersenAut3Fun`. -/
def petersenAut3Inv : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0
  | ⟨5, _⟩ => 1
  | ⟨4, _⟩ => 5
  | ⟨1, _⟩ => 4
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 8
  | ⟨2, _⟩ => 9
  | ⟨7, _⟩ => 6
  | ⟨3, _⟩ => 7
  | ⟨6, _⟩ => 3

/-- Authentic order-3 automorphism of the Petersen graph. -/
def petersenAut3 : Petersen ≃g Petersen where
  toFun := petersenAut3Fun
  invFun := petersenAut3Inv
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- Authentic order-5 rotational automorphism of the Petersen graph (`a_0 = 0, a_1 = 5`). -/
def petersenAut5Fun (v : Fin 10) : Fin 10 :=
  if h : v.val < 5 then ⟨(v.val + 1) % 5, by omega⟩
  else ⟨5 + (v.val - 5 + 1) % 5, by omega⟩

/-- Inverse of `petersenAut5Fun`. -/
def petersenAut5Inv (v : Fin 10) : Fin 10 :=
  if h : v.val < 5 then ⟨(v.val + 4) % 5, by omega⟩
  else ⟨5 + (v.val - 5 + 4) % 5, by omega⟩

/-- Authentic order-5 automorphism of the Petersen graph. -/
def petersenAut5 : Petersen ≃g Petersen where
  toFun := petersenAut5Fun
  invFun := petersenAut5Inv
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- Helper expressing `tr(P_g * (a I + b A + c J))` in terms of `a_0(g)` and `a_1(g)`. -/
private theorem trace_permMatrix_lin [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (g : G ≃g G) (a b c : ℚ) :
    (permMatrix g * (a • (1 : Matrix V V ℚ) + b • adjQ G + c • allOnes V)).trace =
      a * ((Finset.univ.filter (fun v => g v = v)).card : ℚ) +
        b * ((Finset.univ.filter (fun v => G.Adj v (g v))).card : ℚ) +
        c * (Fintype.card V : ℚ) := by
  rw [trace_permMatrix_mul]
  have h1 : (∑ u : V, (1 : Matrix V V ℚ) (g u) u) =
      ((Finset.univ.filter (fun u => g u = u)).card : ℚ) := by
    have : (∑ u : V, if g u = u then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun u => g u = u)).card : ℚ) := by
      rw [← Finset.sum_filter]; simp
    simp [Matrix.one_apply, this]
  have hA : (∑ u : V, adjQ G (g u) u) =
      ((Finset.univ.filter (fun u => G.Adj u (g u))).card : ℚ) := by
    have : (∑ u : V, if G.Adj u (g u) then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun u => G.Adj u (g u))).card : ℚ) := by
      rw [← Finset.sum_filter]; simp
    have hsym : ∀ u : V, adjQ G (g u) u = if G.Adj u (g u) then 1 else 0 := fun u => by
      simp [adjQ, adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    exact this
  have hJ : (∑ u : V, allOnes V (g u) u) = (Fintype.card V : ℚ) := by
    simp [allOnes]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1, hA, hJ]

/-- Petersen's `E_1` is NOT $\mathbb{Z}_3$-integral, and `petersenAut3`
has `a_0 = 1, a_1 = 0`, and `tr(P_g E_1) = -1 < 0` (cannot equal any $\mathbb{F}_3$-rank). -/
theorem petersen_p3_counterexample :
    ¬IsZpIntegralMat 3 petersenE1 ∧
    (Finset.univ.filter (fun v => petersenAut3 v = v)).card = 1 ∧
    (Finset.univ.filter (fun v => Petersen.Adj v (petersenAut3 v))).card = 0 ∧
    (permMatrix petersenAut3 * petersenE1).trace = -1 := by
  have ha0 : (Finset.univ.filter (fun v => petersenAut3 v = v)).card = 1 := by decide
  have ha1 : (Finset.univ.filter (fun v => Petersen.Adj v (petersenAut3 v))).card = 0 := by decide
  refine ⟨?_, ha0, ha1, ?_⟩
  · intro h
    have h02 : petersenE1 0 2 = -1 / 6 := by
      simp [petersenE1, adjQ, adjMatrix_apply, Petersen, petersenAdjBool]
      norm_num
    have hden : (petersenE1 0 2).den = 6 := by rw [h02]; norm_num
    exact h 0 2 (by rw [hden]; decide)
  · have hE : petersenE1 = (4 / 6 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
        (2 / 6 : ℚ) • adjQ Petersen + (-1 / 6 : ℚ) • allOnes (Fin 10) := by
      ext u v; simp [petersenE1]; ring
    rw [hE, trace_permMatrix_lin, ha0, ha1]
    norm_num

/-- Petersen's `E_{-2}` is NOT $\mathbb{Z}_5$-integral, and
`petersenAut5` has `a_0 = 0, a_1 = 5`, and `tr(P_g E_{-2}) = -1 < 0`. -/
theorem petersen_p5_counterexample :
    ¬IsZpIntegralMat 5 petersenEm2 ∧
    (Finset.univ.filter (fun v => petersenAut5 v = v)).card = 0 ∧
    (Finset.univ.filter (fun v => Petersen.Adj v (petersenAut5 v))).card = 5 ∧
    (permMatrix petersenAut5 * petersenEm2).trace = -1 := by
  have ha0 : (Finset.univ.filter (fun v => petersenAut5 v = v)).card = 0 := by decide
  have ha1 : (Finset.univ.filter (fun v => Petersen.Adj v (petersenAut5 v))).card = 5 := by decide
  refine ⟨?_, ha0, ha1, ?_⟩
  · intro h
    have h02 : petersenEm2 0 2 = 1 / 15 := by
      simp [petersenEm2, adjQ, adjMatrix_apply, Petersen, petersenAdjBool]
    have hden : (petersenEm2 0 2).den = 15 := by rw [h02]; norm_num
    exact h 0 2 (by rw [hden]; decide)
  · have hE : petersenEm2 = (5 / 15 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
        (-5 / 15 : ℚ) • adjQ Petersen + (1 / 15 : ℚ) • allOnes (Fin 10) := by
      ext u v; simp [petersenEm2]; ring
    rw [hE, trace_permMatrix_lin, ha0, ha1]
    norm_num

/-- Conditional trace formula on `IsMoore57 G` at `(a_0, a_1) = (0, 65)` (matching the
`p = 13` profile of Ishida `arXiv:2606.29183v2` §5): for any automorphism `g : G ≃g G`
satisfying `a_0(g) = 0` and `a_1(g) = 65`, `tr(P_g E_{-8}) = -1 < 0` (leaving the existence
of such an automorphism open). -/
theorem moore57_p13_trace_Em8_eq_neg_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMoore57 G) (g : G ≃g G)
    (ha0 : (Finset.univ.filter (fun v => g v = v)).card = 0)
    (ha1 : (Finset.univ.filter (fun v => G.Adj v (g v))).card = 65) :
    (permMatrix g * Em8 G).trace = -1 := by
  rw [trace_permMatrix_mul]
  have h1 : (∑ u : V, (1 : Matrix V V ℚ) (g u) u) = 0 := by
    have : (∑ u : V, if g u = u then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun u => g u = u)).card : ℚ) := by
      rw [← Finset.sum_filter]; simp
    simp [Matrix.one_apply, this, ha0]
  have hA : (∑ u : V, adjQ G (g u) u) = 65 := by
    have : (∑ u : V, if G.Adj u (g u) then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun u => G.Adj u (g u))).card : ℚ) := by
      rw [← Finset.sum_filter]; simp
    have hsym : ∀ u : V, adjQ G (g u) u = if G.Adj u (g u) then 1 else 0 := fun u => by
      simp [adjQ, adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    simp [this, ha1]
  have hJ : (∑ u : V, allOnes V (g u) u) = 3250 := by
    simp [allOnes, hG.card_eq]
  simp only [Em8, Nm8, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, hA, hJ]
  norm_num

end ZpIntegrality

/-! ## Section 5: Pure-`ℚ` PSD Quadratic Forms & Hoffman–Delsarte Spectral Bounds -/

section SpectralBounds

variable {V : Type*} [Fintype V]

/-- For every symmetric idempotent rational matrix `E`, `vᵀ E v = ∑ (E v)_x^2 ≥ 0`. -/
theorem symm_idemp_quadForm_eq_sum_sq {E : Matrix V V ℚ} (hsym : E.IsSymm) (hidemp : E * E = E)
    (v : V → ℚ) :
    dotProduct v (E.mulVec v) = ∑ x : V, (E.mulVec v x) ^ 2 := by
  have h1 : dotProduct v (E.mulVec v) = dotProduct (E.mulVec v) (E.mulVec v) := by
    calc dotProduct v (E.mulVec v)
        = dotProduct v ((E * E).mulVec v) := by rw [hidemp]
      _ = dotProduct v (E.mulVec (E.mulVec v)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (Eᵀ.mulVec v) (E.mulVec v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct (E.mulVec v) (E.mulVec v) := by rw [hsym.eq]
  rw [h1, dotProduct]
  refine Finset.sum_congr rfl fun x _ => (sq _).symm

/-- Nonnegativity of `vᵀ E v` for every symmetric idempotent rational matrix `E`. -/
theorem symm_idemp_quadForm_nonneg {E : Matrix V V ℚ} (hsym : E.IsSymm) (hidemp : E * E = E)
    (v : V → ℚ) :
    0 ≤ dotProduct v (E.mulVec v) := by
  rw [symm_idemp_quadForm_eq_sum_sq hsym hidemp]
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

/-- Equality characterization `vᵀ E v = 0 ↔ E v = 0` for symmetric idempotent `E` over `ℚ`. -/
theorem symm_idemp_quadForm_eq_zero_iff {E : Matrix V V ℚ} (hsym : E.IsSymm) (hidemp : E * E = E)
    (v : V → ℚ) :
    dotProduct v (E.mulVec v) = 0 ↔ E.mulVec v = 0 := by
  rw [symm_idemp_quadForm_eq_sum_sq hsym hidemp]
  constructor
  · intro h
    ext x
    have hmem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (E.mulVec v i))).mp h x hmem
    exact sq_eq_zero_iff.mp hx
  · intro h
    simp [h]

variable [DecidableEq V]

/-- Master `E_7` PSD quadratic form inequality: `vᵀ (400 I + 50 A - J) v ≥ 0`. -/
theorem N7_quadForm_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (v : V → ℚ) :
    0 ≤ dotProduct v ((N7 G).mulVec v) := by
  have h := symm_idemp_quadForm_nonneg (E7_isSymm G) (E7_sq hG) v
  rw [E7, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- Equality `vᵀ N_7 v = 0 ↔ N_7 v = 0` (equivalently `E_7 v = 0`). -/
theorem N7_quadForm_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (v : V → ℚ) :
    dotProduct v ((N7 G).mulVec v) = 0 ↔ (N7 G).mulVec v = 0 := by
  have h := symm_idemp_quadForm_eq_zero_iff (E7_isSymm G) (E7_sq hG) v
  rw [E7, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  constructor
  · intro hv
    have h0 : (1 / 750 : ℚ) • (N7 G).mulVec v = 0 := h.mp (by rw [hv, mul_zero])
    ext x
    have hx := congrFun h0 x
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
    linarith
  · intro hv
    rw [hv, dotProduct_zero]

/-- Master `E_{-8}` PSD quadratic form inequality: `vᵀ (455 I - 65 A + J) v ≥ 0`. -/
theorem Nm8_quadForm_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (v : V → ℚ) :
    0 ≤ dotProduct v ((Nm8 G).mulVec v) := by
  have h := symm_idemp_quadForm_nonneg (Em8_isSymm G) (Em8_sq hG) v
  rw [Em8, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- Equality `vᵀ N_{-8} v = 0 ↔ N_{-8} v = 0` (equivalently `E_{-8} v = 0`). -/
theorem Nm8_quadForm_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (v : V → ℚ) :
    dotProduct v ((Nm8 G).mulVec v) = 0 ↔ (Nm8 G).mulVec v = 0 := by
  have h := symm_idemp_quadForm_eq_zero_iff (Em8_isSymm G) (Em8_sq hG) v
  rw [Em8, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  constructor
  · intro hv
    have h0 : (1 / 975 : ℚ) • (Nm8 G).mulVec v = 0 := h.mp (by rw [hv, mul_zero])
    ext x
    have hx := congrFun h0 x
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
    linarith
  · intro hv
    rw [hv, dotProduct_zero]

/-- Rayleigh lower bound for `A`: `vᵀ A v ≥ -8 vᵀ v` for every rational vector `v`
(since `A + 8 I = 65 E_{57} + 15 E_7`). -/
theorem quadForm_A_add_eight_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (v : V → ℚ) :
    -8 * dotProduct v v ≤ dotProduct v ((adjQ G).mulVec v) := by
  have hdecomp : adjQ G + (8 : ℚ) • (1 : Matrix V V ℚ) =
      (65 : ℚ) • E57 V + (15 : ℚ) • E7 G := by
    have hA := adjQ_spectral_decomp G
    have hI := E57_add_E7_add_Em8 G
    ext u w
    have hAu := congrFun (congrFun hA u) w
    have hIu := congrFun (congrFun hI u) w
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAu hIu ⊢
    linarith
  have h57 := symm_idemp_quadForm_nonneg (E57_isSymm V) (E57_sq hG) v
  have h7 := symm_idemp_quadForm_nonneg (E7_isSymm G) (E7_sq hG) v
  have htot : 0 ≤ dotProduct v ((adjQ G + (8 : ℚ) • (1 : Matrix V V ℚ)).mulVec v) := by
    rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at htot
  linarith

/-- Indicator vector `1_S : V → ℚ` of a finite vertex subset `S`. -/
def indVec (S : Finset V) : V → ℚ := fun v => if v ∈ S then 1 else 0

/-- Twice the number of internal edges in `S`: `∑_{u ∈ S} |N(u) ∩ S|`. -/
def directedEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ S).card

theorem edgesBetween_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    edgesBetween G S T = edgesBetween G T S := by
  unfold edgesBetween
  have hcard : ∀ u : V, (G.neighborFinset u ∩ T).card = ∑ v ∈ T, if G.Adj u v then 1 else 0 := by
    intro u
    rw [← Finset.sum_filter]
    have : T.filter (fun v => G.Adj u v) = G.neighborFinset u ∩ T := by
      ext v; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    rw [this]; simp
  have hcard' : ∀ v : V, (G.neighborFinset v ∩ S).card = ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
    intro v
    rw [← Finset.sum_filter]
    have : S.filter (fun u => G.Adj v u) = G.neighborFinset v ∩ S := by
      ext u; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    rw [this]; simp
  simp_rw [hcard, hcard']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
    simp [G.adj_comm]

theorem directedEdgesIn_eq_edgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    directedEdgesIn G S = edgesBetween G S S := rfl

theorem directedEdgesIn_eq_two_mul_induce_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    directedEdgesIn G S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hhand]
  unfold directedEdgesIn
  rw [← Finset.sum_attach S]
  refine Finset.sum_equiv (Equiv.refl { x // x ∈ S }) (by simp) fun u _ => ?_
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw => (⟨w, (Finset.mem_inter.mp hw).2⟩ : { x // x ∈ S })) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_inter, mem_neighborFinset] at hw
    rw [mem_neighborFinset]
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨w.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 w.1).mpr hw, w.2⟩, rfl⟩

theorem even_directedEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (directedEdgesIn G S) := by
  rw [directedEdgesIn_eq_two_mul_induce_edges]
  exact even_two_mul _

theorem dotProduct_indVec_self (S : Finset V) :
    dotProduct (indVec S) (indVec S) = (S.card : ℚ) := by
  simp only [dotProduct, indVec, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_self, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem mulVec_allOnes_indVec (S : Finset V) (u : V) :
    ((allOnes V).mulVec (indVec S)) u = (S.card : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, allOnes_apply, indVec, one_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem dotProduct_indVec_allOnes_indVec (S : Finset V) :
    dotProduct (indVec S) ((allOnes V).mulVec (indVec S)) = (S.card : ℚ) ^ 2 := by
  simp only [dotProduct, mulVec_allOnes_indVec, indVec, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem mulVec_adjQ_indVec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    ((adjQ G).mulVec (indVec S)) u = ((G.neighborFinset u ∩ S).card : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, adjQ, adjMatrix_apply, indVec]
  have hterm : ∀ v : V, (if G.Adj u v then (1 : ℚ) else 0) * (if v ∈ S then 1 else 0) =
      if v ∈ G.neighborFinset u ∩ S then 1 else 0 := by
    intro v
    by_cases h1 : G.Adj u v <;> by_cases h2 : v ∈ S <;>
      simp [h1, h2, Finset.mem_inter, mem_neighborFinset]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem dotProduct_indVec_adjQ_indVec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    dotProduct (indVec S) ((adjQ G).mulVec (indVec S)) = (directedEdgesIn G S : ℚ) := by
  simp only [dotProduct, mulVec_adjQ_indVec, indVec, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, directedEdgesIn,
    Nat.cast_sum]

theorem dotProduct_indVec_adjQ_indVec_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    dotProduct (indVec S) ((adjQ G).mulVec (indVec T)) = (edgesBetween G S T : ℚ) := by
  simp only [dotProduct, mulVec_adjQ_indVec, indVec, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, edgesBetween,
    Nat.cast_sum]

/-- Exact `E_7` quadratic form identity on an indicator vector `1_S`:
`1_Sᵀ N_7 1_S = 400 |S| + 50 · (2e(S)) - |S|^2`. -/
theorem N7_quadForm_indVec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    dotProduct (indVec S) ((N7 G).mulVec (indVec S)) =
      400 * (S.card : ℚ) + 50 * (directedEdgesIn G S : ℚ) - (S.card : ℚ) ^ 2 := by
  unfold N7
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_indVec_self, dotProduct_indVec_adjQ_indVec,
    dotProduct_indVec_allOnes_indVec]

/-- Exact `E_{-8}` quadratic form identity on an indicator vector `1_S`:
`1_Sᵀ N_{-8} 1_S = 455 |S| - 65 · (2e(S)) + |S|^2`. -/
theorem Nm8_quadForm_indVec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    dotProduct (indVec S) ((Nm8 G).mulVec (indVec S)) =
      455 * (S.card : ℚ) - 65 * (directedEdgesIn G S : ℚ) + (S.card : ℚ) ^ 2 := by
  unfold Nm8
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_indVec_self, dotProduct_indVec_adjQ_indVec,
    dotProduct_indVec_allOnes_indVec]

/-- Master `E_7` subset inequality in `ℕ`: `|S|^2 ≤ 400 |S| + 50 · (2e(S))`. -/
theorem E7_subset_ineq_nat {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (S : Finset V) :
    S.card ^ 2 ≤ 400 * S.card + 50 * directedEdgesIn G S := by
  have h := N7_quadForm_nonneg hG (indVec S)
  rw [N7_quadForm_indVec] at h
  have hq : ((S.card ^ 2 : ℕ) : ℚ) ≤ ((400 * S.card + 50 * directedEdgesIn G S : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- Master `E_{-8}` subset inequality in `ℕ`: `65 · (2e(S)) ≤ 455 |S| + |S|^2`. -/
theorem Em8_subset_ineq_nat {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (S : Finset V) :
    65 * directedEdgesIn G S ≤ 455 * S.card + S.card ^ 2 := by
  have h := Nm8_quadForm_nonneg hG (indVec S)
  rw [Nm8_quadForm_indVec] at h
  have hq : ((65 * directedEdgesIn G S : ℕ) : ℚ) ≤ ((455 * S.card + S.card ^ 2 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

theorem IsCoclique.directedEdgesIn_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : IsCoclique G C) :
    directedEdgesIn G C = 0 := by
  unfold directedEdgesIn
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [Finset.mem_inter, mem_neighborFinset] at hv
  exact hC u hu v hv.2 hv.1

/-- Hoffman's coclique bound for `IsMoore57 G`: every coclique `C` satisfies `|C| ≤ 400`. -/
theorem hoffman_coclique_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    {C : Finset V} (hC : IsCoclique G C) :
    C.card ≤ 400 := by
  have h := E7_subset_ineq_nat hG C
  rw [hC.directedEdgesIn_eq_zero, mul_zero, add_zero] at h
  nlinarith

/-- Hoffman equality characterization (spectral): a `400`-coclique satisfies `N_7 *ᵥ 1_C = 0`
(equivalently `E_7 *ᵥ 1_C = 0`). -/
theorem hoffman_coclique_eq_N7_zero {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    {C : Finset V} (hC : IsCoclique G C) (hcard : C.card = 400) :
    (N7 G).mulVec (indVec C) = 0 := by
  rw [← N7_quadForm_eq_zero_iff hG, N7_quadForm_indVec, hC.directedEdgesIn_eq_zero, hcard]
  norm_num

/-- Hoffman equality characterization (combinatorial): in any `400`-coclique `C`, every vertex
`v ∉ C` has **exactly `8` neighbors** in `C`. -/
theorem hoffman_coclique_eq_deg_eight {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    {C : Finset V} (hC : IsCoclique G C) (hcard : C.card = 400) {v : V} (hv : v ∉ C) :
    (G.neighborFinset v ∩ C).card = 8 := by
  have h0 := congrFun (hoffman_coclique_eq_N7_zero hG hC hcard) v
  unfold N7 at h0
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    indVec, hv, ↓reduceIte, mul_zero, zero_add, mulVec_adjQ_indVec, mulVec_allOnes_indVec,
    hcard] at h0
  have hq : ((G.neighborFinset v ∩ C).card : ℚ) = 8 := by
    norm_num at h0
    linarith
  exact_mod_cast hq

/-- Converse of Hoffman equality: a coclique `C` in which every `v ∉ C` has exactly `8`
neighbors in `C` must have cardinality `400`. -/
theorem hoffman_coclique_card_eq_400_of_deg_eight {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique G C)
    (hdeg : ∀ v ∉ C, (G.neighborFinset v ∩ C).card = 8) :
    C.card = 400 := by
  have h1 : edgesBetween G C Cᶜ = 57 * C.card := by
    unfold edgesBetween
    have heq : ∀ u ∈ C, (G.neighborFinset u ∩ Cᶜ).card = 57 := by
      intro u hu
      have hsub : G.neighborFinset u ⊆ Cᶜ := by
        intro w hw
        rw [Finset.mem_compl]
        intro hwC
        exact hC u hu w hwC ((mem_neighborFinset G u w).mp hw)
      rw [Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hG.regular u]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : edgesBetween G Cᶜ C = 8 * (3250 - C.card) := by
    unfold edgesBetween
    have heq : ∀ v ∈ Cᶜ, (G.neighborFinset v ∩ C).card = 8 := fun v hv =>
      hdeg v (Finset.mem_compl.mp hv)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, Finset.card_compl, hG.card_eq,
      mul_comm]
  have hcomm := edgesBetween_comm G C Cᶜ
  rw [h1, h2] at hcomm
  have hle : C.card ≤ 3250 := by
    simpa [hG.card_eq] using Finset.card_le_univ C
  omega

/-- Induced `r`-regular linear PSD upper bound: if every vertex in `H` has `r` neighbors in `H`,
then `|H| ≤ 400 + 50 r`. -/
theorem induced_regular_card_le_linear {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {H : Finset V} {r : ℕ}
    (hreg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = r) :
    H.card ≤ 400 + 50 * r := by
  have h := E7_subset_ineq_nat hG H
  have hedge : directedEdgesIn G H = H.card * r := by
    unfold directedEdgesIn
    rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul]
  rw [hedge] at h
  rcases Nat.eq_zero_or_pos H.card with h0 | hpos
  · omega
  · nlinarith

end SpectralBounds

end MooreGraph57
