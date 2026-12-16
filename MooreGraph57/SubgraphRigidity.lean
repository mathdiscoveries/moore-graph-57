/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import MooreGraph57.Defs
public import MooreGraph57.Basic

import Mathlib.Tactic.Bound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
/-!
# Subgraph, Coclique-Intersection, Regular-Subgraph, & 9-Coloring Rigidity (`MooreGraph57.SubgraphRigidity`)

Pure-kernel Lean 4 formalization of subgraph rigidity, coclique-intersection boundary,
and chromatic/regular-subgraph theorems for any diameter-2 Moore graph of degree `57` (`IsMoore57 G`):

1. **Induced Forest Bound (`|V(T)| ≤ 499`):**
   - Proves `IsAcyclic.card_edgeFinset_le` for arbitrary finite nonempty acyclic graphs via
     maximal acyclic supergraphs (`SimpleGraph.IsTree.card_edgeFinset`), and deduces from
     `E7_subset_ineq_nat` that every induced forest `T ⊆ Γ` has `|V(T)| ≤ 499`.
2. **Induced Bipartite Rigidity:**
   - Average degree bound `e(X, Y) ≤ 4(|X| + |Y|)` from `A + 8 I ⪰ 0`,
   - Order bound `|X| + |Y| ≤ 800`,
   - Exact pinning at `|X| + |Y| = 800` to `(|X|, |Y|, e) = (400, 400, 3200)` (`8`-regular),
   - Exact pinning at `|X| + |Y| = 799` (`|X| ≤ |Y|`) to `(399, 400, 3192)`.
3. **Disjoint `400`-Coclique Packing Bound (`t ≤ 7`):**
   - At most `7` pairwise disjoint `400`-cocliques exist in `Γ` (`t = 8` ruled out via
     `8 × 8 = 64 > 57`).
4. **Coclique Intersection Upper Bound (`≤ 343`) & Order-7 Projective Plane
   Equality-Case Anti-Flag Boundary Rigidity:**
   - For any two distinct `400`-cocliques `C₁ ≠ C₂`, proves `|C₁ ∩ C₂| ≤ 343 = 7^3`
     (eliminating all `56` sizes `344..399`).
   - At equality `|C₁ ∩ C₂| = 343` (`S = C₁ ∩ C₂, X = C₁ \ C₂, Y = C₂ \ C₁, W = (C₁ ∪ C₂)ᶜ`),
     proves the full projective plane incidence axioms on `(X, Y)` (`57` points, `57` lines,
     `8` per line/point, unique line through two points, unique point on two lines),
     strict equitability of `(S, X, Y, W)` with quotient matrix
     `[[0, 0, 0, 57], [0, 0, 8, 49], [0, 8, 0, 49], [7, 1, 1, 48]]`, and an explicit bijection
     between `W` (`2793` vertices) and the anti-flags `{(x, y) ∈ X × Y | ¬G.Adj x y}`.
5. **Induced `r`-Regular Profile, Exact `n_max(56) = 3192`, & Conditional
   `(400^7, 225, 225)` `9`-Coloring Rigidity:**
   - Exact 2-cell degree-sum + parity upper bounds `n_PSD(r)` for all `0 ≤ r ≤ 56`
     (matching `400 + 50 r` for `r ≤ 49` and strictly tighter
     `(2894, 2940, 2987, 3036, 3087, 3138, 3193)` for `r = 50..56`),
   - Combinatorial sharpening `n_max(56) = 3192` with attainment by every second neighborhood
     `Γ₂(v₀)` and exact uniqueness (`|H| = 3192 ↔ ∃ v₀, H = Γ₂(v₀)`),
   - Chromatic lower bound `χ(Γ) ≥ 9`, and for any proper `9`-coloring that already has seven
     color classes of size `400`, the remaining two classes are forced to have sizes `225` and
     `225` with `225` edges between them (`1`-regular matching exported in `Extensions.lean`).
-/

@[expose] public section

namespace MooreGraph57

open Finset SimpleGraph

section AcyclicEdgeBound

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every finite nonempty acyclic graph satisfies `|E(H)| + 1 ≤ |W|`.
Proved by taking a maximal acyclic supergraph `F ≥ H`, which must be connected (hence a tree)
by `IsAcyclic.sup_edge_of_not_reachable`, and applying `IsTree.card_edgeFinset`. -/
theorem isAcyclic_card_edgeFinset_add_one_le (H : SimpleGraph W) [DecidableRel H.Adj]
    (hacyc : H.IsAcyclic) [Nonempty W] :
    H.edgeFinset.card + 1 ≤ Fintype.card W := by
  classical
  let acycSuper : Finset (SimpleGraph W) :=
    Finset.univ.filter (fun F => H ≤ F ∧ F.IsAcyclic)
  have hH_mem : H ∈ acycSuper := Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hacyc⟩
  obtain ⟨F, hF_mem, hF_max⟩ :=
    Finset.exists_max_image acycSuper (fun G' => G'.edgeFinset.card) ⟨H, hH_mem⟩
  obtain ⟨_, hHF, hF_acyc⟩ := Finset.mem_filter.mp hF_mem
  have hF_conn : F.Connected := by
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    have huv : u ≠ v := fun h => hnr (h ▸ SimpleGraph.Reachable.refl u)
    have hna : ¬F.Adj u v := fun h => hnr h.reachable
    let F' : SimpleGraph W := F ⊔ SimpleGraph.edge u v
    have hF'_acyc : F'.IsAcyclic := hF_acyc.sup_edge_of_not_reachable hnr
    have hF'_mem : F' ∈ acycSuper :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ F', le_trans hHF le_sup_left, hF'_acyc⟩
    have hsub : F.edgeFinset ⊆ F'.edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono le_sup_left he
    have hnew : s(u, v) ∈ F'.edgeFinset ∧ s(u, v) ∉ F.edgeFinset := by
      refine ⟨?_, ?_⟩
      · rw [mem_edgeFinset, SimpleGraph.edgeSet_sup]
        exact Or.inr (by simp [SimpleGraph.edgeSet_edge, huv])
      · rw [mem_edgeFinset]
        exact hna
    have hlt : F.edgeFinset.card < F'.edgeFinset.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
        hnew.2 (heq ▸ hnew.1)⟩)
    have hle : F'.edgeFinset.card ≤ F.edgeFinset.card := by
      convert hF_max F' hF'_mem
    omega
  have htree : F.IsTree := ⟨hF_conn, hF_acyc⟩
  have hcard_F : F.edgeFinset.card + 1 = Fintype.card W := by
    have ht := htree.card_edgeFinset
    simpa [SimpleGraph.edgeFinset] using ht
  have hcard_le : H.edgeFinset.card ≤ F.edgeFinset.card := by
    apply Finset.card_le_card
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hHF he
  omega

end AcyclicEdgeBound

section ForestBipartitePackingBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Induced Forest Bound:** Every induced forest `T ⊆ Γ` has at most `499` vertices. -/
theorem induced_forest_card_le_499 (hG : IsMoore57 G) {S : Finset V}
    (hacyc : (G.induce (S : Set V)).IsAcyclic) :
    S.card ≤ 499 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : Nonempty { x : V // x ∈ S } := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hedge_le : (G.induce (S : Set V)).edgeFinset.card + 1 ≤ S.card := by
      have h := isAcyclic_card_edgeFinset_add_one_le (G.induce (S : Set V)) hacyc
      simpa using h
    have hdir : directedEdgesIn G S + 2 ≤ 2 * S.card := by
      rw [directedEdgesIn_eq_two_mul_induce_edges]
      omega
    have hspec := E7_subset_ineq_nat hG S
    nlinarith

/-- **Bipartite Average Degree Bound:** Every induced bipartite
subgraph `Γ[X ⊔ Y]` satisfies `e(X, Y) ≤ 4(|X| + |Y|)` (average degree `≤ 8`). -/
theorem induced_bipartite_edges_le (hG : IsMoore57 G) {X Y : Finset V}
    (hdisj : Disjoint X Y) (hX : IsCoclique G X) (hY : IsCoclique G Y) :
    edgesBetween G X Y ≤ 4 * (X.card + Y.card) := by
  let v : V → ℚ := indVec X - indVec Y
  have hray := quadForm_A_add_eight_nonneg hG v
  have hXY0 : dotProduct (indVec X) (indVec Y) = 0 := by
    simp only [dotProduct, indVec]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hx : u ∈ X
    · have hy : u ∉ Y := Finset.disjoint_left.mp hdisj hx
      simp [hx, hy]
    · simp [hx]
  have hYX0 : dotProduct (indVec Y) (indVec X) = 0 := by
    rw [dotProduct_comm, hXY0]
  have hvv : dotProduct v v = (X.card : ℚ) + (Y.card : ℚ) := by
    simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_indVec_self, hXY0, hYX0]
    ring
  have hAX : dotProduct (indVec X) ((adjQ G).mulVec (indVec X)) = 0 := by
    rw [dotProduct_indVec_adjQ_indVec, hX.directedEdgesIn_eq_zero]; simp
  have hAY : dotProduct (indVec Y) ((adjQ G).mulVec (indVec Y)) = 0 := by
    rw [dotProduct_indVec_adjQ_indVec, hY.directedEdgesIn_eq_zero]; simp
  have hvAv : dotProduct v ((adjQ G).mulVec v) = -2 * (edgesBetween G X Y : ℚ) := by
    simp only [v, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      dotProduct_indVec_adjQ_indVec_two, edgesBetween_comm G Y X, hAX, hAY]
    ring
  rw [hvv, hvAv] at hray
  have hq : ((edgesBetween G X Y : ℕ) : ℚ) ≤ ((4 * (X.card + Y.card) : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- **Induced Bipartite Order Bound:** Every induced bipartite subgraph `Γ[X ⊔ Y]` has
`|X| + |Y| ≤ 800`. -/
theorem induced_bipartite_card_le_800 (hG : IsMoore57 G) {X Y : Finset V}
    (hX : IsCoclique G X) (hY : IsCoclique G Y) :
    X.card + Y.card ≤ 800 := by
  have hx := hoffman_coclique_bound hG hX
  have hy := hoffman_coclique_bound hG hY
  omega

/-- **Order-`800` Induced Bipartite Rigidity:** An induced bipartite subgraph `Γ[X ⊔ Y]` of order `800` is
uniquely pinned to an `8`-regular bipartite graph with `(|X|, |Y|, e) = (400, 400, 3200)`. -/
theorem induced_bipartite_pin_800 (hG : IsMoore57 G) {X Y : Finset V}
    (hdisj : Disjoint X Y) (hX : IsCoclique G X) (hY : IsCoclique G Y)
    (hcard : X.card + Y.card = 800) :
    X.card = 400 ∧ Y.card = 400 ∧ edgesBetween G X Y = 3200 ∧
    (∀ x ∈ X, (G.neighborFinset x ∩ Y).card = 8) ∧
    (∀ y ∈ Y, (G.neighborFinset y ∩ X).card = 8) := by
  have hxle := hoffman_coclique_bound hG hX
  have hyle := hoffman_coclique_bound hG hY
  have hx : X.card = 400 := by omega
  have hy : Y.card = 400 := by omega
  have hdegX : ∀ x ∈ X, (G.neighborFinset x ∩ Y).card = 8 := fun x hxm =>
    hoffman_coclique_eq_deg_eight hG hY hy (Finset.disjoint_left.mp hdisj hxm)
  have hdegY : ∀ y ∈ Y, (G.neighborFinset y ∩ X).card = 8 := fun y hym =>
    hoffman_coclique_eq_deg_eight hG hX hx (Finset.disjoint_right.mp hdisj hym)
  have hedges : edgesBetween G X Y = 3200 := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hdegX, Finset.sum_const, smul_eq_mul, hx]
  exact ⟨hx, hy, hedges, hdegX, hdegY⟩

/-- **Order-`799` Induced Bipartite Rigidity:** An induced bipartite subgraph `Γ[X ⊔ Y]` of order `799`
(`|X| ≤ |Y|`) is uniquely pinned to `(|X|, |Y|, e) = (399, 400, 3192)`. -/
theorem induced_bipartite_pin_799 (hG : IsMoore57 G) {X Y : Finset V}
    (hdisj : Disjoint X Y) (_hX : IsCoclique G X) (hY : IsCoclique G Y)
    (hle : X.card ≤ Y.card) (hcard : X.card + Y.card = 799) :
    X.card = 399 ∧ Y.card = 400 ∧ edgesBetween G X Y = 3192 := by
  have hyle := hoffman_coclique_bound hG hY
  have hy : Y.card = 400 := by omega
  have hx : X.card = 399 := by omega
  have hdegX : ∀ x ∈ X, (G.neighborFinset x ∩ Y).card = 8 := fun x hxm =>
    hoffman_coclique_eq_deg_eight hG hY hy (Finset.disjoint_left.mp hdisj hxm)
  have hedges : edgesBetween G X Y = 3192 := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hdegX, Finset.sum_const, smul_eq_mul, hx]
  exact ⟨hx, hy, hedges⟩

/-- **Disjoint `400`-Coclique Packing Bound:** At most `7` pairwise disjoint `400`-cocliques exist in `Γ`
(`t = 8` is impossible because any of the `50` outside vertices would have `≥ 8 × 8 = 64 > 57`
neighbors). -/
theorem disjoint_400_cocliques_le_seven (hG : IsMoore57 G) {t : ℕ}
    (C : Fin t → Finset V)
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcoc : ∀ i, IsCoclique G (C i))
    (hcard : ∀ i, (C i).card = 400) :
    t ≤ 7 := by
  let U : Finset V := Finset.univ.biUnion C
  have hU_card : U.card = t * 400 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp [hcard]
  have hU_le : U.card ≤ 3250 := by
    simpa [hG.card_eq] using Finset.card_le_univ U
  by_contra hgt
  have ht8 : 8 ≤ t := by omega
  have ht_eq : t = 8 := by omega
  have hcompl_ne : Uᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hadd := Finset.card_add_card_compl U
    rw [hemp, Finset.card_empty, add_zero, hU_card, ht_eq, hG.card_eq] at hadd
    omega
  obtain ⟨z, hz⟩ := hcompl_ne
  have hz_not : ∀ i : Fin t, z ∉ C i := by
    intro i hi
    exact (Finset.mem_compl.mp hz) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  let Nz : Finset V := G.neighborFinset z
  have hsub : (Finset.univ.biUnion fun i : Fin t => Nz ∩ C i) ⊆ Nz := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_inter.mp hwi).1
  have hdisj_N : Pairwise fun i j => Disjoint (Nz ∩ C i) (Nz ∩ C j) := fun i j hij =>
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj hij)
  have hcard_union : (Finset.univ.biUnion fun i : Fin t => Nz ∩ C i).card = t * 8 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj_N hij)]
    have hdeg : ∀ i : Fin t, (Nz ∩ C i).card = 8 := fun i =>
      hoffman_coclique_eq_deg_eight hG (hcoc i) (hcard i) (hz_not i)
    simp [hdeg]
  have hNz_card : Nz.card = 57 := by
    simpa [Nz] using hG.regular z
  have hle := Finset.card_le_card hsub
  rw [hcard_union, hNz_card, ht_eq] at hle
  omega

end ForestBipartitePackingBounds

section Coclique343IntersectionRigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For any two `400`-cocliques `C₁, C₂`, every vertex in `C₁ \ C₂` has exactly `8` neighbors
in `C₂ \ C₁` (since it has `8` in `C₂` and `0` in `C₁ ∩ C₂ ⊆ C₁`). -/
theorem coclique_400_sdiff_deg_eight (hG : IsMoore57 G) {C₁ C₂ : Finset V}
    (hC₁ : IsCoclique G C₁) (hC₂ : IsCoclique G C₂)
    (_h1 : C₁.card = 400) (h2 : C₂.card = 400)
    {x : V} (hx : x ∈ C₁ \ C₂) :
    (G.neighborFinset x ∩ (C₂ \ C₁)).card = 8 := by
  have hx1 : x ∈ C₁ := (Finset.mem_sdiff.mp hx).1
  have hx2 : x ∉ C₂ := (Finset.mem_sdiff.mp hx).2
  have heq : G.neighborFinset x ∩ (C₂ \ C₁) = G.neighborFinset x ∩ C₂ := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨hxy, hy2, _⟩; exact ⟨hxy, hy2⟩
    · rintro ⟨hxy, hy2⟩
      exact ⟨hxy, hy2, fun hy1 => hC₁ x hx1 y hy1 hxy⟩
  rw [heq]
  exact hoffman_coclique_eq_deg_eight hG hC₂ h2 hx2

/-- **Unconditional `343` Coclique Intersection Gap:**
Any two distinct `400`-cocliques `C₁ ≠ C₂` in `Γ` satisfy `|C₁ ∩ C₂| ≤ 343 = 7^3`,
eliminating all `56` intersection sizes `344..399`. -/
theorem coclique_400_inter_le_343 (hG : IsMoore57 G) {C₁ C₂ : Finset V}
    (hC₁ : IsCoclique G C₁) (hC₂ : IsCoclique G C₂)
    (h1 : C₁.card = 400) (h2 : C₂.card = 400) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).card ≤ 343 := by
  let X : Finset V := C₁ \ C₂
  let Y : Finset V := C₂ \ C₁
  have hX_add : (C₁ ∩ C₂).card + X.card = 400 := by
    have h := Finset.card_sdiff_add_card_inter C₁ C₂
    change X.card + (C₁ ∩ C₂).card = C₁.card at h
    omega
  have hX_ne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : C₁ ⊆ C₂ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let Ny : Finset V := G.neighborFinset x₀ ∩ Y
  have hNy_card : Ny.card = 8 := coclique_400_sdiff_deg_eight hG hC₁ hC₂ h1 h2 hx₀
  let fiber : V → Finset V := fun y => (G.neighborFinset y ∩ X).erase x₀
  have hfib_card : ∀ y ∈ Ny, (fiber y).card = 7 := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_inter.mp hy).2
    have hx₀y : G.Adj x₀ y := (mem_neighborFinset G x₀ y).mp (Finset.mem_inter.mp hy).1
    have hdeg : (G.neighborFinset y ∩ X).card = 8 :=
      coclique_400_sdiff_deg_eight hG hC₂ hC₁ h2 h1 hyY
    have hmem : x₀ ∈ G.neighborFinset y ∩ X :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G y x₀).mpr hx₀y.symm, hx₀⟩
    rw [Finset.card_erase_of_mem hmem, hdeg]
  have hfib_disj : Set.PairwiseDisjoint (Ny : Set V) fiber := by
    intro y₁ hy₁ y₂ hy₂ hyne
    change Disjoint (fiber y₁) (fiber y₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [fiber, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hx1 hx2
    have h1x : G.Adj x₀ y₁ := (mem_neighborFinset G x₀ y₁).mp (Finset.mem_inter.mp hy₁).1
    have h2x : G.Adj x₀ y₂ := (mem_neighborFinset G x₀ y₂).mp (Finset.mem_inter.mp hy₂).1
    exact hG.c4_free (Ne.symm hx1.1) hyne h1x hx1.2.1 hx2.2.1.symm h2x.symm
  have hx₀_not : x₀ ∉ Ny.biUnion fiber := by
    simp [fiber]
  have hsub : insert x₀ (Ny.biUnion fiber) ⊆ X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hx₀
    · obtain ⟨y, _, hxy⟩ := Finset.mem_biUnion.mp hx'
      exact (Finset.mem_inter.mp (Finset.mem_erase.mp hxy).2).2
  have hcard_lb : (insert x₀ (Ny.biUnion fiber)).card = 57 := by
    rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_biUnion hfib_disj,
      Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hNy_card]
  have hX_ge : 57 ≤ X.card := by
    rw [← hcard_lb]
    exact Finset.card_le_card hsub
  omega

/-- **Order-7 Projective Plane Incidence Axioms at
`|C₁ ∩ C₂| = 343`:** When two `400`-cocliques meet in `343` vertices, `X = C₁ \ C₂` (`57`
points) and `Y = C₂ \ C₁` (`57` lines) form an `8`-regular projective plane incidence
structure: every pair of distinct points in `X` has a unique common neighbor in `Y`, and
dually every pair of distinct lines in `Y` has a unique common neighbor in `X`. -/
theorem coclique_343_projective_plane_axioms (hG : IsMoore57 G) {C₁ C₂ : Finset V}
    (hC₁ : IsCoclique G C₁) (hC₂ : IsCoclique G C₂)
    (h1 : C₁.card = 400) (h2 : C₂.card = 400) (hinter : (C₁ ∩ C₂).card = 343) :
    (C₁ \ C₂).card = 57 ∧ (C₂ \ C₁).card = 57 ∧ ((C₁ ∪ C₂)ᶜ).card = 2793 ∧
    (∀ x₁ ∈ C₁ \ C₂, ∀ x₂ ∈ C₁ \ C₂, x₁ ≠ x₂ →
      ∃! y : V, y ∈ C₂ \ C₁ ∧ G.Adj x₁ y ∧ G.Adj y x₂) ∧
    (∀ y₁ ∈ C₂ \ C₁, ∀ y₂ ∈ C₂ \ C₁, y₁ ≠ y₂ →
      ∃! x : V, x ∈ C₁ \ C₂ ∧ G.Adj y₁ x ∧ G.Adj x y₂) := by
  have hX_card : (C₁ \ C₂).card = 57 := by
    have h := Finset.card_sdiff_add_card_inter C₁ C₂
    omega
  have hY_card : (C₂ \ C₁).card = 57 := by
    have h := Finset.card_sdiff_add_card_inter C₂ C₁
    rw [Finset.inter_comm] at h
    omega
  have hW_card : ((C₁ ∪ C₂)ᶜ).card = 2793 := by
    have hunion := Finset.card_union_add_card_inter C₁ C₂
    have hcompl := Finset.card_add_card_compl (C₁ ∪ C₂)
    rw [hG.card_eq] at hcompl
    omega
  -- Symmetric helper: every two distinct vertices on the left side share a unique common
  -- neighbor on the right side.
  have huniq_side : ∀ {A B : Finset V}, IsCoclique G A → IsCoclique G B →
      A.card = 400 → B.card = 400 → (A \ B).card = 57 →
      ∀ a₁ ∈ A \ B, ∀ a₂ ∈ A \ B, a₁ ≠ a₂ →
        ∃! b : V, b ∈ B \ A ∧ G.Adj a₁ b ∧ G.Adj b a₂ := by
    intro A B hA hB hAc hBc hABc a₁ ha₁ a₂ ha₂ hne
    let Nb : Finset V := G.neighborFinset a₁ ∩ (B \ A)
    have hNb_card : Nb.card = 8 := coclique_400_sdiff_deg_eight hG hA hB hAc hBc ha₁
    let fib : V → Finset V := fun b => (G.neighborFinset b ∩ (A \ B)).erase a₁
    have hfib_card : ∀ b ∈ Nb, (fib b).card = 7 := by
      intro b hb
      have hbB : b ∈ B \ A := (Finset.mem_inter.mp hb).2
      have hab : G.Adj a₁ b := (mem_neighborFinset G a₁ b).mp (Finset.mem_inter.mp hb).1
      have hdeg := coclique_400_sdiff_deg_eight hG hB hA hBc hAc hbB
      have hmem : a₁ ∈ G.neighborFinset b ∩ (A \ B) :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G b a₁).mpr hab.symm, ha₁⟩
      rw [Finset.card_erase_of_mem hmem, hdeg]
    have hfib_disj : Set.PairwiseDisjoint (Nb : Set V) fib := by
      intro b₁ hb₁ b₂ hb₂ hbne
      change Disjoint (fib b₁) (fib b₂)
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [fib, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at ha1 ha2
      have h1a : G.Adj a₁ b₁ := (mem_neighborFinset G a₁ b₁).mp (Finset.mem_inter.mp hb₁).1
      have h2a : G.Adj a₁ b₂ := (mem_neighborFinset G a₁ b₂).mp (Finset.mem_inter.mp hb₂).1
      exact hG.c4_free (Ne.symm ha1.1) hbne h1a ha1.2.1 ha2.2.1.symm h2a.symm
    have ha₁_not : a₁ ∉ Nb.biUnion fib := by simp [fib]
    have hsub : insert a₁ (Nb.biUnion fib) ⊆ A \ B := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact ha₁
      · obtain ⟨b, _, hab⟩ := Finset.mem_biUnion.mp ha'
        exact (Finset.mem_inter.mp (Finset.mem_erase.mp hab).2).2
    have hcard_eq : (insert a₁ (Nb.biUnion fib)).card = (A \ B).card := by
      rw [Finset.card_insert_of_notMem ha₁_not, Finset.card_biUnion hfib_disj,
        Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hNb_card, hABc]
    have heq : insert a₁ (Nb.biUnion fib) = A \ B :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have ha₂_in : a₂ ∈ insert a₁ (Nb.biUnion fib) := heq ▸ ha₂
    rcases Finset.mem_insert.mp ha₂_in with hEq | ha₂_bi
    · exact absurd hEq.symm hne
    · obtain ⟨b, hbNb, ha₂b⟩ := Finset.mem_biUnion.mp ha₂_bi
      have hbBA : b ∈ B \ A := (Finset.mem_inter.mp hbNb).2
      have ha₁b : G.Adj a₁ b := (mem_neighborFinset G a₁ b).mp (Finset.mem_inter.mp hbNb).1
      have hba₂ : G.Adj b a₂ :=
        (mem_neighborFinset G b a₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp ha₂b).2).1
      refine ⟨b, ⟨hbBA, ha₁b, hba₂⟩, ?_⟩
      intro b' ⟨_, ha₁b', hb'a₂⟩
      have hna : ¬G.Adj a₁ a₂ := hA a₁ (Finset.mem_sdiff.mp ha₁).1 a₂ (Finset.mem_sdiff.mp ha₂).1
      obtain ⟨u, _, hu_uniq⟩ := hG.existsUnique_commonNeighbor hne hna
      have hb_eq : b = u := hu_uniq b ⟨ha₁b, hba₂⟩
      have hb'_eq : b' = u := hu_uniq b' ⟨ha₁b', hb'a₂⟩
      exact hb'_eq.trans hb_eq.symm
  exact ⟨hX_card, hY_card, hW_card,
    huniq_side hC₁ hC₂ h1 h2 hX_card,
    huniq_side hC₂ hC₁ h2 h1 hY_card⟩

/-- **Strict Equitability of `(S, X, Y, W)` at `|C₁ ∩ C₂| = 343`:**
Every vertex in `(S, X, Y, W)` (`343 + 57 + 57 + 2793`) has exact neighbor counts given by
the equitable quotient matrix
`Q_{343} = [[0, 0, 0, 57], [0, 0, 8, 49], [0, 8, 0, 49], [7, 1, 1, 48]]`. -/
theorem coclique_343_equitable_quotient (hG : IsMoore57 G) {C₁ C₂ : Finset V}
    (hC₁ : IsCoclique G C₁) (hC₂ : IsCoclique G C₂)
    (h1 : C₁.card = 400) (h2 : C₂.card = 400) (hinter : (C₁ ∩ C₂).card = 343) :
    let S := C₁ ∩ C₂
    let X := C₁ \ C₂
    let Y := C₂ \ C₁
    let W := (C₁ ∪ C₂)ᶜ
    (∀ s ∈ S, (G.neighborFinset s ∩ S).card = 0 ∧ (G.neighborFinset s ∩ X).card = 0 ∧
      (G.neighborFinset s ∩ Y).card = 0 ∧ (G.neighborFinset s ∩ W).card = 57) ∧
    (∀ x ∈ X, (G.neighborFinset x ∩ S).card = 0 ∧ (G.neighborFinset x ∩ X).card = 0 ∧
      (G.neighborFinset x ∩ Y).card = 8 ∧ (G.neighborFinset x ∩ W).card = 49) ∧
    (∀ y ∈ Y, (G.neighborFinset y ∩ S).card = 0 ∧ (G.neighborFinset y ∩ X).card = 8 ∧
      (G.neighborFinset y ∩ Y).card = 0 ∧ (G.neighborFinset y ∩ W).card = 49) ∧
    (∀ w ∈ W, (G.neighborFinset w ∩ S).card = 7 ∧ (G.neighborFinset w ∩ X).card = 1 ∧
      (G.neighborFinset w ∩ Y).card = 1 ∧ (G.neighborFinset w ∩ W).card = 48) := by
  intro S X Y W
  obtain ⟨hX_card, hY_card, hW_card, hX_proj, hY_proj⟩ :=
    coclique_343_projective_plane_axioms hG hC₁ hC₂ h1 h2 hinter
  -- Partition decomposition of `N(v)` across `(S, X, Y, W)`.
  have hpart : ∀ v : V,
      (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ X).card +
      (G.neighborFinset v ∩ Y).card + (G.neighborFinset v ∩ W).card = 57 := by
    intro v
    have hSX : S ∪ X = C₁ := by
      ext u; simp [S, X]; tauto
    have hSXY : C₁ ∪ Y = C₁ ∪ C₂ := by
      ext u; simp [Y]
    have hdisj_SX : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ X) := by
      rw [Finset.disjoint_left]; intro u h1u h2u
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2u).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1u).2).2
    have hdisj_SXY : Disjoint (G.neighborFinset v ∩ C₁) (G.neighborFinset v ∩ Y) := by
      rw [Finset.disjoint_left]; intro u h1u h2u
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2u).2).2 (Finset.mem_inter.mp h1u).2
    have hdisj_W : Disjoint (G.neighborFinset v ∩ (C₁ ∪ C₂)) (G.neighborFinset v ∩ W) := by
      rw [Finset.disjoint_left]; intro u h1u h2u
      exact Finset.mem_compl.mp (Finset.mem_inter.mp h2u).2 (Finset.mem_inter.mp h1u).2
    have hc1 : (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ X).card =
        (G.neighborFinset v ∩ C₁).card := by
      rw [← Finset.card_union_of_disjoint hdisj_SX, ← Finset.inter_union_distrib_left, hSX]
    have hc2 : (G.neighborFinset v ∩ C₁).card + (G.neighborFinset v ∩ Y).card =
        (G.neighborFinset v ∩ (C₁ ∪ C₂)).card := by
      rw [← Finset.card_union_of_disjoint hdisj_SXY, ← Finset.inter_union_distrib_left, hSXY]
    have hc3 : (G.neighborFinset v ∩ (C₁ ∪ C₂)).card + (G.neighborFinset v ∩ W).card = 57 := by
      rw [← Finset.card_union_of_disjoint hdisj_W, ← Finset.inter_union_distrib_left]
      have huniv : (C₁ ∪ C₂) ∪ W = Finset.univ := Finset.union_compl (C₁ ∪ C₂)
      rw [huniv, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular v]
    omega
  have hS_row : ∀ s ∈ S, (G.neighborFinset s ∩ S).card = 0 ∧ (G.neighborFinset s ∩ X).card = 0 ∧
      (G.neighborFinset s ∩ Y).card = 0 ∧ (G.neighborFinset s ∩ W).card = 57 := by
    intro s hs
    have hs1 : s ∈ C₁ := (Finset.mem_inter.mp hs).1
    have hs2 : s ∈ C₂ := (Finset.mem_inter.mp hs).2
    have h0S : (G.neighborFinset s ∩ S).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₁ s hs1 u (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G s u).mp (Finset.mem_inter.mp hu).1)
    have h0X : (G.neighborFinset s ∩ X).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₁ s hs1 u (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G s u).mp (Finset.mem_inter.mp hu).1)
    have h0Y : (G.neighborFinset s ∩ Y).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₂ s hs2 u (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G s u).mp (Finset.mem_inter.mp hu).1)
    have h57 := hpart s
    exact ⟨h0S, h0X, h0Y, by omega⟩
  have hX_row : ∀ x ∈ X, (G.neighborFinset x ∩ S).card = 0 ∧ (G.neighborFinset x ∩ X).card = 0 ∧
      (G.neighborFinset x ∩ Y).card = 8 ∧ (G.neighborFinset x ∩ W).card = 49 := by
    intro x hx
    have hx1 : x ∈ C₁ := (Finset.mem_sdiff.mp hx).1
    have h0S : (G.neighborFinset x ∩ S).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₁ x hx1 u (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G x u).mp (Finset.mem_inter.mp hu).1)
    have h0X : (G.neighborFinset x ∩ X).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₁ x hx1 u (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G x u).mp (Finset.mem_inter.mp hu).1)
    have h8Y : (G.neighborFinset x ∩ Y).card = 8 :=
      coclique_400_sdiff_deg_eight hG hC₁ hC₂ h1 h2 hx
    have h57 := hpart x
    exact ⟨h0S, h0X, h8Y, by omega⟩
  have hY_row : ∀ y ∈ Y, (G.neighborFinset y ∩ S).card = 0 ∧ (G.neighborFinset y ∩ X).card = 8 ∧
      (G.neighborFinset y ∩ Y).card = 0 ∧ (G.neighborFinset y ∩ W).card = 49 := by
    intro y hy
    have hy2 : y ∈ C₂ := (Finset.mem_sdiff.mp hy).1
    have h0S : (G.neighborFinset y ∩ S).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₂ y hy2 u (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2
        ((mem_neighborFinset G y u).mp (Finset.mem_inter.mp hu).1)
    have h0Y : (G.neighborFinset y ∩ Y).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hC₂ y hy2 u (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).1
        ((mem_neighborFinset G y u).mp (Finset.mem_inter.mp hu).1)
    have h8X : (G.neighborFinset y ∩ X).card = 8 :=
      coclique_400_sdiff_deg_eight hG hC₂ hC₁ h2 h1 hy
    have h57 := hpart y
    exact ⟨h0S, h8X, h0Y, by omega⟩
  -- For `w ∈ W`: the `57` sets `N(x) ∩ W` (`x ∈ X`) are pairwise disjoint (since distinct
  -- `x₁, x₂ ∈ X` already share a common neighbor in `Y`) and have total size `57 * 49 = 2793 = |W|`.
  have hW_X_disj : Set.PairwiseDisjoint (X : Set V) (fun x => G.neighborFinset x ∩ W) := by
    intro x₁ hx₁ x₂ hx₂ hxne
    change Disjoint (G.neighborFinset x₁ ∩ W) (G.neighborFinset x₂ ∩ W)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1w : G.Adj x₁ w := (mem_neighborFinset G x₁ w).mp (Finset.mem_inter.mp hw1).1
    have h2w : G.Adj x₂ w := (mem_neighborFinset G x₂ w).mp (Finset.mem_inter.mp hw2).1
    have hwW : w ∈ W := (Finset.mem_inter.mp hw1).2
    obtain ⟨y, ⟨hyY, hx₁y, hyx₂⟩, _⟩ := hX_proj x₁ hx₁ x₂ hx₂ hxne
    have hna : ¬G.Adj x₁ x₂ := hC₁ x₁ (Finset.mem_sdiff.mp hx₁).1 x₂ (Finset.mem_sdiff.mp hx₂).1
    obtain ⟨u, _, hu_uniq⟩ := hG.existsUnique_commonNeighbor hxne hna
    have hwy : w = y := (hu_uniq w ⟨h1w, h2w.symm⟩).trans (hu_uniq y ⟨hx₁y, hyx₂⟩).symm
    have hy_in : y ∈ C₁ ∪ C₂ := Finset.mem_union_right C₁ (Finset.mem_sdiff.mp hyY).1
    exact Finset.mem_compl.mp hwW (hwy ▸ hy_in)
  have hW_X_cover : X.biUnion (fun x => G.neighborFinset x ∩ W) = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨x, _, hxw⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_inter.mp hxw).2
    · rw [Finset.card_biUnion hW_X_disj,
        Finset.sum_congr rfl (fun x hx => (hX_row x hx).2.2.2),
        Finset.sum_const, smul_eq_mul, hX_card, hW_card]
  have hW_Y_disj : Set.PairwiseDisjoint (Y : Set V) (fun y => G.neighborFinset y ∩ W) := by
    intro y₁ hy₁ y₂ hy₂ hyne
    change Disjoint (G.neighborFinset y₁ ∩ W) (G.neighborFinset y₂ ∩ W)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1w : G.Adj y₁ w := (mem_neighborFinset G y₁ w).mp (Finset.mem_inter.mp hw1).1
    have h2w : G.Adj y₂ w := (mem_neighborFinset G y₂ w).mp (Finset.mem_inter.mp hw2).1
    have hwW : w ∈ W := (Finset.mem_inter.mp hw1).2
    obtain ⟨x, ⟨hxX, hy₁x, hxy₂⟩, _⟩ := hY_proj y₁ hy₁ y₂ hy₂ hyne
    have hna : ¬G.Adj y₁ y₂ := hC₂ y₁ (Finset.mem_sdiff.mp hy₁).1 y₂ (Finset.mem_sdiff.mp hy₂).1
    obtain ⟨u, _, hu_uniq⟩ := hG.existsUnique_commonNeighbor hyne hna
    have hwx : w = x := (hu_uniq w ⟨h1w, h2w.symm⟩).trans (hu_uniq x ⟨hy₁x, hxy₂⟩).symm
    have hx_in : x ∈ C₁ ∪ C₂ := Finset.mem_union_left C₂ (Finset.mem_sdiff.mp hxX).1
    exact Finset.mem_compl.mp hwW (hwx ▸ hx_in)
  have hW_Y_cover : Y.biUnion (fun y => G.neighborFinset y ∩ W) = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨y, _, hyw⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_inter.mp hyw).2
    · rw [Finset.card_biUnion hW_Y_disj,
        Finset.sum_congr rfl (fun y hy => (hY_row y hy).2.2.2),
        Finset.sum_const, smul_eq_mul, hY_card, hW_card]
  have hW_row : ∀ w ∈ W, (G.neighborFinset w ∩ S).card = 7 ∧ (G.neighborFinset w ∩ X).card = 1 ∧
      (G.neighborFinset w ∩ Y).card = 1 ∧ (G.neighborFinset w ∩ W).card = 48 := by
    intro w hw
    have hw_not_union : w ∉ C₁ ∪ C₂ := Finset.mem_compl.mp hw
    have hw_not_C1 : w ∉ C₁ := fun h => hw_not_union (Finset.mem_union_left C₂ h)
    have hw_in_Xbi : w ∈ X.biUnion (fun x => G.neighborFinset x ∩ W) := hW_X_cover.symm ▸ hw
    obtain ⟨x₀, hx₀X, hwx₀⟩ := Finset.mem_biUnion.mp hw_in_Xbi
    have h1X : G.neighborFinset w ∩ X = {x₀} := by
      ext x
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hwx, hxX⟩
        by_contra hne
        have hdisj := hW_X_disj hxX hx₀X hne
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w).mpr hwx.symm, hw⟩) hwx₀
      · intro hx_eq
        rw [hx_eq]
        exact ⟨((mem_neighborFinset G x₀ w).mp (Finset.mem_inter.mp hwx₀).1).symm, hx₀X⟩
    have hcardX : (G.neighborFinset w ∩ X).card = 1 := by rw [h1X, Finset.card_singleton]
    have hw_in_Ybi : w ∈ Y.biUnion (fun y => G.neighborFinset y ∩ W) := hW_Y_cover.symm ▸ hw
    obtain ⟨y₀, hy₀Y, hwy₀⟩ := Finset.mem_biUnion.mp hw_in_Ybi
    have h1Y : G.neighborFinset w ∩ Y = {y₀} := by
      ext y
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hwy, hyY⟩
        by_contra hne
        have hdisj := hW_Y_disj hyY hy₀Y hne
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G y w).mpr hwy.symm, hw⟩) hwy₀
      · intro hy_eq
        rw [hy_eq]
        exact ⟨((mem_neighborFinset G y₀ w).mp (Finset.mem_inter.mp hwy₀).1).symm, hy₀Y⟩
    have hcardY : (G.neighborFinset w ∩ Y).card = 1 := by rw [h1Y, Finset.card_singleton]
    have h8C1 : (G.neighborFinset w ∩ C₁).card = 8 :=
      hoffman_coclique_eq_deg_eight hG hC₁ h1 hw_not_C1
    have hSX : S ∪ X = C₁ := by ext u; simp [S, X]; tauto
    have hdisj_SX : Disjoint (G.neighborFinset w ∩ S) (G.neighborFinset w ∩ X) := by
      rw [Finset.disjoint_left]; intro u h1u h2u
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2u).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1u).2).2
    have hSX_add : (G.neighborFinset w ∩ S).card + (G.neighborFinset w ∩ X).card = 8 := by
      rw [← Finset.card_union_of_disjoint hdisj_SX, ← Finset.inter_union_distrib_left, hSX, h8C1]
    have h57 := hpart w
    exact ⟨by omega, hcardX, hcardY, by omega⟩
  exact ⟨hS_row, hX_row, hY_row, hW_row⟩

/-- **Canonical Anti-Flag Bijection at `|C₁ ∩ C₂| = 343`:**
The `2793`-vertex remainder `W = (C₁ ∪ C₂)ᶜ` bijects canonically with the `2793` anti-flags
`{(x, y) ∈ X × Y | ¬G.Adj x y}` of the order-7 projective plane `(X, Y)`. -/
theorem coclique_343_antiflag_bijection (hG : IsMoore57 G) {C₁ C₂ : Finset V}
    (hC₁ : IsCoclique G C₁) (hC₂ : IsCoclique G C₂)
    (h1 : C₁.card = 400) (h2 : C₂.card = 400) (hinter : (C₁ ∩ C₂).card = 343) :
    let X := C₁ \ C₂
    let Y := C₂ \ C₁
    let W := (C₁ ∪ C₂)ᶜ
    Nonempty ({ w : V // w ∈ W } ≃
      { p : { x : V // x ∈ X } × { y : V // y ∈ Y } // ¬G.Adj p.1.1 p.2.1 }) := by
  intro X Y W
  have heq := coclique_343_equitable_quotient hG hC₁ hC₂ h1 h2 hinter
  have hW_row := heq.2.2.2
  -- For every `w ∈ W`, extract its unique neighbors in `X` and `Y`.
  have hx_uniq : ∀ w : { w : V // w ∈ W }, ∃! x : { x : V // x ∈ X }, G.Adj w.1 x.1 := by
    intro w
    have hcard : (G.neighborFinset w.1 ∩ X).card = 1 := (hW_row w.1 w.2).2.1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx_mem : x ∈ G.neighborFinset w.1 ∩ X := hx.symm ▸ Finset.mem_singleton_self x
    refine ⟨⟨x, (Finset.mem_inter.mp hx_mem).2⟩,
      (mem_neighborFinset G w.1 x).mp (Finset.mem_inter.mp hx_mem).1, ?_⟩
    intro x' hx'
    have hmem' : x'.1 ∈ G.neighborFinset w.1 ∩ X :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w.1 x'.1).mpr hx', x'.2⟩
    rw [hx, Finset.mem_singleton] at hmem'
    exact Subtype.ext hmem'
  have hy_uniq : ∀ w : { w : V // w ∈ W }, ∃! y : { y : V // y ∈ Y }, G.Adj w.1 y.1 := by
    intro w
    have hcard : (G.neighborFinset w.1 ∩ Y).card = 1 := (hW_row w.1 w.2).2.2.1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hy_mem : y ∈ G.neighborFinset w.1 ∩ Y := hy.symm ▸ Finset.mem_singleton_self y
    refine ⟨⟨y, (Finset.mem_inter.mp hy_mem).2⟩,
      (mem_neighborFinset G w.1 y).mp (Finset.mem_inter.mp hy_mem).1, ?_⟩
    intro y' hy'
    have hmem' : y'.1 ∈ G.neighborFinset w.1 ∩ Y :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w.1 y'.1).mpr hy', y'.2⟩
    rw [hy, Finset.mem_singleton] at hmem'
    exact Subtype.ext hmem'
  -- Forward map: `w ↦ (p(w), ℓ(w))`.
  let toFun : { w : V // w ∈ W } →
      { p : { x : V // x ∈ X } × { y : V // y ∈ Y } // ¬G.Adj p.1.1 p.2.1 } := fun w =>
    let x := (hx_uniq w).choose
    let y := (hy_uniq w).choose
    ⟨(x, y), fun hadj =>
      hG.triangle_free (hx_uniq w).choose_spec.1 hadj (hy_uniq w).choose_spec.1⟩
  -- Inverse map: anti-flag `(x, y)` ↦ unique common neighbor `w ∈ W`.
  have hw_uniq : ∀ p : { p : { x : V // x ∈ X } × { y : V // y ∈ Y } // ¬G.Adj p.1.1 p.2.1 },
      ∃! w : { w : V // w ∈ W }, G.Adj p.1.1.1 w.1 ∧ G.Adj w.1 p.1.2.1 := by
    intro p
    have hne : p.1.1.1 ≠ p.1.2.1 := fun h =>
      (Finset.mem_sdiff.mp p.1.1.2).2 (h ▸ (Finset.mem_sdiff.mp p.1.2.2).1)
    obtain ⟨w, ⟨hxw, hwy⟩, hw_u⟩ := hG.existsUnique_commonNeighbor hne p.2
    have hwW : w ∈ W := by
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hw1 | hw2)
      · exact hC₁ p.1.1.1 (Finset.mem_sdiff.mp p.1.1.2).1 w hw1 hxw
      · exact hC₂ p.1.2.1 (Finset.mem_sdiff.mp p.1.2.2).1 w hw2 hwy.symm
    refine ⟨⟨w, hwW⟩, ⟨hxw, hwy⟩, ?_⟩
    intro w' hw'
    exact Subtype.ext (hw_u w'.1 hw')
  let invFun : { p : { x : V // x ∈ X } × { y : V // y ∈ Y } // ¬G.Adj p.1.1 p.2.1 } →
      { w : V // w ∈ W } := fun p => (hw_uniq p).choose
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · intro w
    have hspec := (hw_uniq (toFun w)).choose_spec.2
    exact (hspec w ⟨((hx_uniq w).choose_spec.1).symm, (hy_uniq w).choose_spec.1⟩).symm
  · intro p
    ext : 1
    apply Prod.ext
    · exact (hx_uniq (invFun p)).choose_spec.2 p.1.1 ((hw_uniq p).choose_spec.1.1).symm |>.symm
    · exact (hy_uniq (invFun p)).choose_spec.2 p.1.2 (hw_uniq p).choose_spec.1.2 |>.symm

end Coclique343IntersectionRigidity

section RegularSubgraphAndColoringRigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Complement Degree-Sum & Handshaking Parity Bounds:**
Every induced `r`-regular subgraph `H ⊆ Γ` (`r ≤ 56`) satisfies
`|H| * (114 - r) ≤ 185250` and `Even (|H| * r)`. -/
theorem induced_regular_degree_sum_and_parity (hG : IsMoore57 G) {H : Finset V} {r : ℕ}
    (hr : r ≤ 56) (hreg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = r) :
    H.card * (114 - r) ≤ 185250 ∧ Even (H.card * r) := by
  have heven : Even (H.card * r) := by
    have hdir : directedEdgesIn G H = H.card * r := by
      unfold directedEdgesIn
      rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul]
    rw [← hdir]
    exact even_directedEdgesIn G H
  have hbetween_H : edgesBetween G H Hᶜ = H.card * (57 - r) := by
    unfold edgesBetween
    have heq : ∀ u ∈ H, (G.neighborFinset u ∩ Hᶜ).card = 57 - r := by
      intro u hu
      have hdisj : Disjoint (G.neighborFinset u ∩ H) (G.neighborFinset u ∩ Hᶜ) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
      have hadd : (G.neighborFinset u ∩ H).card + (G.neighborFinset u ∩ Hᶜ).card = 57 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
          Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular u]
      have hru := hreg u hu
      omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
  have hbetween_compl : edgesBetween G Hᶜ H ≤ 57 * Hᶜ.card := by
    unfold edgesBetween
    calc ∑ v ∈ Hᶜ, (G.neighborFinset v ∩ H).card
        ≤ ∑ v ∈ Hᶜ, (G.neighborFinset v).card :=
          Finset.sum_le_sum fun v _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ v ∈ Hᶜ, 57 := Finset.sum_congr rfl fun v _ => by
            rw [card_neighborFinset_eq_degree, hG.regular v]
      _ = 57 * Hᶜ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← edgesBetween_comm G H Hᶜ, hbetween_H, Finset.card_compl, hG.card_eq] at hbetween_compl
  have hle3250 : H.card ≤ 3250 := by
    simpa [hG.card_eq] using Finset.card_le_univ H
  refine ⟨?_, heven⟩
  have h1 : H.card * (114 - r) = H.card * (57 - r) + 57 * H.card := by
    have : 114 - r = (57 - r) + 57 := by omega
    rw [this, mul_add, mul_comm H.card 57]
  omega

/-- **Combined Spectral, Complement Degree-Sum, & Handshaking-Parity Induced `r`-Regular Upper
Bound:** Every induced `r`-regular subgraph `H ⊆ Γ` (`0 ≤ r ≤ 56`) satisfies `|H| ≤ nPSD r`.
For `r ≤ 49` this is the linear spectral bound `400 + 50 r`; for `50 ≤ r ≤ 56`
(`(2894, 2940, 2987, 3036, 3087, 3138, 3193)`), the complement degree-sum inequality (and at
`r = 55` handshaking parity, reducing `3139` to `3138`) strictly sharpens `400 + 50 r`. -/
theorem induced_regular_card_le_nPSD (hG : IsMoore57 G) {H : Finset V} {r : ℕ}
    (hr : r ≤ 56) (hreg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = r) :
    H.card ≤ nPSD r := by
  have hlin := induced_regular_card_le_linear hG hreg
  obtain ⟨hdeg, heven⟩ := induced_regular_degree_sum_and_parity hG hr hreg
  unfold nPSD
  split_ifs with h49 h50 h51 h52 h53 h54 h55
  · exact hlin
  · subst h50; omega
  · subst h51; omega
  · subst h52; omega
  · subst h53; omega
  · subst h54; omega
  · subst h55
    obtain ⟨k, hk⟩ := heven
    omega
  · have h56 : r = 56 := by omega
    subst h56; omega

/-- **Exact Combinatorial Upper Bound `n_max(56) ≤ 3192`:**
Every induced `56`-regular subgraph `H ⊆ Γ` satisfies `|H| ≤ 3192`, strictly improving the
complement degree-sum bound `3193`. -/
theorem induced_56_regular_card_le_3192 (hG : IsMoore57 G) {H : Finset V}
    (hreg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 56) :
    H.card ≤ 3192 := by
  let S : Finset V := Hᶜ
  have hHS : H.card + S.card = 3250 := by
    have h := Finset.card_add_card_compl H
    change H.card + S.card = Fintype.card V at h
    rw [h, hG.card_eq]
  -- Every `z ∈ H` has exactly `1` neighbor in `S`.
  have hH_to_S : ∀ z ∈ H, (G.neighborFinset z ∩ S).card = 1 := by
    intro z hz
    have hdisj : Disjoint (G.neighborFinset z ∩ H) (G.neighborFinset z ∩ S) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hadd : (G.neighborFinset z ∩ H).card + (G.neighborFinset z ∩ S).card = 57 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular z]
    have h56 := hreg z hz
    omega
  -- Exact internal directed edge count of `S`: `directedEdgesIn G S = 58 * |S| - 3250`.
  have hbetween : edgesBetween G S H = H.card := by
    rw [edgesBetween_comm]
    unfold edgesBetween
    rw [Finset.sum_congr rfl hH_to_S, Finset.sum_const, smul_eq_mul, mul_one]
  have hdirS : directedEdgesIn G S + H.card = 57 * S.card := by
    have hsum : directedEdgesIn G S + edgesBetween G S H = 57 * S.card := by
      unfold directedEdgesIn edgesBetween
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ u ∈ S, (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ H).card = 57 := by
        intro u _
        have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ H) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_left
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
          Finset.union_comm S H, Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree,
          hG.regular u]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- `S` is nonempty (since `H.card ≤ 3193 < 3250`).
  have hH_le_3193 : H.card ≤ 3193 := by
    simpa [nPSD] using induced_regular_card_le_nPSD hG (by omega : 56 ≤ 56) hreg
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  -- Geodesic closure of `S`: any distinct non-adjacent `u, v ∈ S` share their unique common
  -- neighbor inside `S` (since vertices in `H` have only `1` neighbor in `S`).
  have hgeo : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬G.Adj u v →
      ∃ w ∈ S, G.Adj u w ∧ G.Adj w v := by
    intro u hu v hv hne hna
    obtain ⟨w, ⟨huw, hwv⟩, _⟩ := hG.existsUnique_commonNeighbor hne hna
    refine ⟨w, ?_, huw, hwv⟩
    by_contra hwS
    have hwH : w ∈ H := by simpa [S] using hwS
    have h1 := hH_to_S w hwH
    have hu_in : u ∈ G.neighborFinset w ∩ S :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w u).mpr huw.symm, hu⟩
    have hv_in : v ∈ G.neighborFinset w ∩ S :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w v).mpr hwv, hv⟩
    have hsub : {u, v} ⊆ G.neighborFinset w ∩ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_in
      · rw [Finset.mem_singleton.mp hx']; exact hv_in
    have h2 : 2 ≤ (G.neighborFinset w ∩ S).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (G.neighborFinset w ∩ S).card := Finset.card_le_card hsub
    omega
  -- Lower bound `directedEdgesIn G S ≥ 2 * (|S| - 1)` from diameter `≤ 2` rooted at `u₀ ∈ S`.
  obtain ⟨u₀, hu₀⟩ := hS_ne
  let NS : Finset V := G.neighborFinset u₀ ∩ S
  let MS : Finset V := S \ insert u₀ NS
  have hu₀_not_NS : u₀ ∉ NS := by simp [NS]
  have hsub_ins : insert u₀ NS ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu₀
    · exact (Finset.mem_inter.mp hx').2
  have hMS_card : 1 + NS.card + MS.card = S.card := by
    have h1 : (insert u₀ NS).card = 1 + NS.card := by
      rw [Finset.card_insert_of_notMem hu₀_not_NS, add_comm]
    have h2 := Finset.card_sdiff_add_card_eq_card hsub_ins
    change MS.card + (insert u₀ NS).card = S.card at h2
    omega
  -- Each `m ∈ MS` has at least `1` neighbor in `NS`, and `u₀` has `NS.card` neighbors in `NS`.
  have hM_deg : ∀ m ∈ MS, 1 ≤ (G.neighborFinset m ∩ NS).card := by
    intro m hm
    have hmS : m ∈ S := (Finset.mem_sdiff.mp hm).1
    have hm_not : m ∉ insert u₀ NS := (Finset.mem_sdiff.mp hm).2
    have hne : u₀ ≠ m := fun h => hm_not (h ▸ Finset.mem_insert_self u₀ NS)
    have hna : ¬G.Adj u₀ m := fun hadj =>
      hm_not (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ m).mpr hadj, hmS⟩))
    obtain ⟨w, hwS, hu₀w, hwm⟩ := hgeo u₀ hu₀ m hmS hne hna
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G m w).mpr hwm.symm,
       Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ w).mpr hu₀w, hwS⟩⟩⟩
  have hdir_lb : 2 * (S.card - 1) ≤ directedEdgesIn G S := by
    have hsplit : directedEdgesIn G S =
        NS.card +
        ∑ x ∈ NS, (G.neighborFinset x ∩ S).card +
        ∑ m ∈ MS, (G.neighborFinset m ∩ S).card := by
      unfold directedEdgesIn
      have hS_eq : S = insert u₀ NS ∪ MS := (Finset.union_sdiff_of_subset hsub_ins).symm
      have hdisj1 : Disjoint (insert u₀ NS) MS := Finset.disjoint_sdiff
      nth_rw 1 [hS_eq]
      rw [Finset.sum_union hdisj1, Finset.sum_insert hu₀_not_NS]
    have hNS_sum : NS.card + MS.card ≤ ∑ x ∈ NS, (G.neighborFinset x ∩ S).card := by
      have h1 : ∀ x ∈ NS,
          1 + (G.neighborFinset x ∩ MS).card ≤ (G.neighborFinset x ∩ S).card := by
        intro x hx
        have hxu₀ : u₀ ∈ G.neighborFinset x ∩ S :=
          Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G x u₀).mpr ((mem_neighborFinset G u₀ x).mp (Finset.mem_inter.mp hx).1).symm,
             hu₀⟩
        have hu₀_not_MS : u₀ ∉ G.neighborFinset x ∩ MS := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_self u₀ NS)
        have hsub' : insert u₀ (G.neighborFinset x ∩ MS) ⊆ G.neighborFinset x ∩ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hxu₀
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy').1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy').2).1⟩
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hu₀_not_MS] at hc
        omega
      calc NS.card + MS.card
          ≤ NS.card + edgesBetween G MS NS := by
            have hle : MS.card ≤ edgesBetween G MS NS := by
              unfold edgesBetween
              calc MS.card = ∑ _m ∈ MS, 1 := by simp
                _ ≤ ∑ m ∈ MS, (G.neighborFinset m ∩ NS).card := Finset.sum_le_sum hM_deg
            omega
        _ = NS.card + edgesBetween G NS MS := by rw [edgesBetween_comm]
        _ = ∑ x ∈ NS, (1 + (G.neighborFinset x ∩ MS).card) := by
            unfold edgesBetween
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ NS, (G.neighborFinset x ∩ S).card := Finset.sum_le_sum h1
    have hMS_sum : MS.card ≤ ∑ m ∈ MS, (G.neighborFinset m ∩ S).card := by
      calc MS.card = ∑ _m ∈ MS, 1 := by simp
        _ ≤ ∑ m ∈ MS, (G.neighborFinset m ∩ NS).card := Finset.sum_le_sum hM_deg
        _ ≤ ∑ m ∈ MS, (G.neighborFinset m ∩ S).card := Finset.sum_le_sum fun m _ =>
            Finset.card_le_card (Finset.inter_subset_inter_left (fun x hx => (Finset.mem_inter.mp hx).2))
    omega
  omega

/-- **Exact Attainment `n_max(56) = 3192`:**
For every vertex `v₀ ∈ V`, its second neighborhood `Γ₂(v₀) = (insert v₀ (G.neighborFinset v₀))ᶜ`
is an induced `56`-regular subgraph of exact cardinality `3192`. -/
theorem secondNeighborhood_is_56_regular_3192 (hG : IsMoore57 G) (v₀ : V) :
    let H := (insert v₀ (G.neighborFinset v₀))ᶜ
    H.card = 3192 ∧ ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 56 := by
  intro H
  have hS_card : (insert v₀ (G.neighborFinset v₀)).card = 58 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      card_neighborFinset_eq_degree, hG.regular v₀]
  have hH_card : H.card = 3192 := by
    have h := Finset.card_add_card_compl (insert v₀ (G.neighborFinset v₀))
    change (insert v₀ (G.neighborFinset v₀)).card + H.card = Fintype.card V at h
    rw [hS_card, hG.card_eq] at h
    omega
  refine ⟨hH_card, fun u hu => ?_⟩
  have hu_not : u ∉ insert v₀ (G.neighborFinset v₀) := Finset.mem_compl.mp hu
  have huv₀ : v₀ ≠ u := fun h => hu_not (h ▸ Finset.mem_insert_self v₀ _)
  have hna : ¬G.Adj v₀ u := fun h =>
    hu_not (Finset.mem_insert_of_mem ((mem_neighborFinset G v₀ u).mpr h))
  obtain ⟨w, ⟨hv₀w, hwu⟩, hw_uniq⟩ := hG.existsUnique_commonNeighbor huv₀ hna
  have hinter_S : G.neighborFinset u ∩ insert v₀ (G.neighborFinset v₀) = {w} := by
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hux, rfl | hv₀x⟩
      · exact absurd hux.symm hna
      · exact hw_uniq x ⟨hv₀x, hux.symm⟩
    · rintro rfl
      exact ⟨hwu.symm, Or.inr hv₀w⟩
  have hdisj : Disjoint (G.neighborFinset u ∩ insert v₀ (G.neighborFinset v₀))
      (G.neighborFinset u ∩ H) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hadd : (G.neighborFinset u ∩ insert v₀ (G.neighborFinset v₀)).card +
      (G.neighborFinset u ∩ H).card = 57 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular u]
  rw [hinter_S, Finset.card_singleton] at hadd
  omega

/-- **Exact Uniqueness of `n_max(56) = 3192`:**
An induced `56`-regular subgraph `H ⊆ Γ` has `|H| = 3192` iff `H = Γ₂(v₀)` for some `v₀ ∈ V`. -/
theorem induced_56_regular_eq_3192_iff (hG : IsMoore57 G) {H : Finset V}
    (hreg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 56) :
    H.card = 3192 ↔ ∃ v₀ : V, H = (insert v₀ (G.neighborFinset v₀))ᶜ := by
  constructor
  · intro hcard
    let S : Finset V := Hᶜ
    have hS_card : S.card = 58 := by
      have h := Finset.card_add_card_compl H
      change H.card + S.card = Fintype.card V at h
      rw [hcard, hG.card_eq] at h
      omega
    have hH_to_S : ∀ z ∈ H, (G.neighborFinset z ∩ S).card = 1 := by
      intro z hz
      have hdisj : Disjoint (G.neighborFinset z ∩ H) (G.neighborFinset z ∩ S) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
      have hadd : (G.neighborFinset z ∩ H).card + (G.neighborFinset z ∩ S).card = 57 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
          Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular z]
      have h56 := hreg z hz
      omega
    have hbetween : edgesBetween G S H = 3192 := by
      rw [edgesBetween_comm]
      unfold edgesBetween
      rw [Finset.sum_congr rfl hH_to_S, Finset.sum_const, smul_eq_mul, hcard, mul_one]
    have hdirS : directedEdgesIn G S = 114 := by
      have hsum : directedEdgesIn G S + edgesBetween G S H = 57 * S.card := by
        unfold directedEdgesIn edgesBetween
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ u ∈ S,
            (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ H).card = 57 := by
          intro u _
          have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ H) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_left
          rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
            Finset.union_comm S H, Finset.union_compl, Finset.inter_univ,
            card_neighborFinset_eq_degree, hG.regular u]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    -- Since `∑_{u ∈ S} deg_S(u) = 114 < 2 * 58 = 116`, `S` contains a vertex `u₀` with `deg_S(u₀) ≤ 1`.
    have hex_deg : ∃ u₀ ∈ S, (G.neighborFinset u₀ ∩ S).card ≤ 1 := by
      by_contra hall
      push Not at hall
      have hge : 116 ≤ directedEdgesIn G S := by
        unfold directedEdgesIn
        calc 116 = 58 * 2 := by norm_num
          _ = ∑ _u ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
          _ ≤ ∑ u ∈ S, (G.neighborFinset u ∩ S).card := Finset.sum_le_sum fun u hu => hall u hu
      omega
    obtain ⟨u₀, hu₀S, hu₀deg⟩ := hex_deg
    -- Geodesic closure of `S`.
    have hgeo : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬G.Adj u v →
        ∃ w ∈ S, G.Adj u w ∧ G.Adj w v := by
      intro u hu v hv hne hna
      obtain ⟨w, ⟨huw, hwv⟩, _⟩ := hG.existsUnique_commonNeighbor hne hna
      refine ⟨w, ?_, huw, hwv⟩
      by_contra hwS
      have hwH : w ∈ H := by simpa [S] using hwS
      have h1 := hH_to_S w hwH
      have hsub : {u, v} ⊆ G.neighborFinset w ∩ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxu | hx'
        · rw [hxu]
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G w u).mpr huw.symm, hu⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G w v).mpr hwv, hv⟩
      have h2 : 2 ≤ (G.neighborFinset w ∩ S).card := by
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ (G.neighborFinset w ∩ S).card := Finset.card_le_card hsub
      omega
    -- `deg_S(u₀)` cannot be `0` because `|S| = 58 ≥ 2` and `S` is geodesically closed.
    have hu₀deg_eq : (G.neighborFinset u₀ ∩ S).card = 1 := by
      rcases Nat.eq_zero_or_pos (G.neighborFinset u₀ ∩ S).card with h0 | hpos
      · have hex : ∃ v ∈ S, v ≠ u₀ := by
          have hne : (S.erase u₀).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hu₀S, hS_card]; omega
          obtain ⟨v, hv⟩ := hne
          exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
        obtain ⟨v, hvS, hne⟩ := hex
        have hna : ¬G.Adj u₀ v := fun hadj => by
          have hmem : v ∈ G.neighborFinset u₀ ∩ S :=
            Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ v).mpr hadj, hvS⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty v hmem
        obtain ⟨w, hwS, hu₀w, _⟩ := hgeo u₀ hu₀S v hvS hne.symm hna
        have hmem : w ∈ G.neighborFinset u₀ ∩ S :=
          Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ w).mpr hu₀w, hwS⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact (Finset.notMem_empty w hmem).elim
      · omega
    obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hu₀deg_eq
    have hv₀_mem : v₀ ∈ G.neighborFinset u₀ ∩ S := hv₀_eq.symm ▸ Finset.mem_singleton_self v₀
    have hv₀S : v₀ ∈ S := (Finset.mem_inter.mp hv₀_mem).2
    have hu₀v₀ : G.Adj u₀ v₀ := (mem_neighborFinset G u₀ v₀).mp (Finset.mem_inter.mp hv₀_mem).1
    -- Every `x ∈ S \ {v₀}` is adjacent to `v₀` (since either `x = u₀` or `¬u₀ ~ x`, forcing
    -- their unique common neighbor in `S` to be the sole neighbor `v₀` of `u₀` in `S`).
    have hS_sub : S ⊆ insert v₀ (G.neighborFinset v₀) := by
      intro x hxS
      by_cases hxv₀ : x = v₀
      · simp [hxv₀]
      · apply Finset.mem_insert_of_mem
        rw [mem_neighborFinset]
        by_cases hxu₀ : x = u₀
        · exact hxu₀ ▸ hu₀v₀.symm
        · have hna : ¬G.Adj u₀ x := fun hadj => by
            have hmem : x ∈ G.neighborFinset u₀ ∩ S :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ x).mpr hadj, hxS⟩
            rw [hv₀_eq, Finset.mem_singleton] at hmem
            exact hxv₀ hmem
          obtain ⟨w, hwS, hu₀w, hwx⟩ := hgeo u₀ hu₀S x hxS (Ne.symm hxu₀) hna
          have hw_eq : w = v₀ := by
            have hmem : w ∈ G.neighborFinset u₀ ∩ S :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ w).mpr hu₀w, hwS⟩
            rw [hv₀_eq, Finset.mem_singleton] at hmem
            exact hmem
          exact hw_eq ▸ hwx
    have hstar_card : (insert v₀ (G.neighborFinset v₀)).card = 58 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        card_neighborFinset_eq_degree, hG.regular v₀]
    have hS_eq : S = insert v₀ (G.neighborFinset v₀) :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    refine ⟨v₀, ?_⟩
    rw [← hS_eq]
    simp [S]
  · rintro ⟨v₀, rfl⟩
    exact (secondNeighborhood_is_56_regular_3192 hG v₀).1

/-- **Chromatic Number Lower Bound `χ(Γ) ≥ 9`:**
Any proper `k`-coloring of `Γ` requires at least `9` colors. -/
theorem chromatic_number_ge_nine (hG : IsMoore57 G) {k : ℕ}
    (c : V → Fin k) (hproper : ∀ u v, G.Adj u v → c u ≠ c v) :
    9 ≤ k := by
  have hclass : ∀ i : Fin k, (Finset.univ.filter (fun v => c v = i)).card ≤ 400 := by
    intro i
    apply hoffman_coclique_bound hG
    intro u hu v hv hadj
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    have hcv : c v = i := (Finset.mem_filter.mp hv).2
    exact hproper u v hadj (hcu.trans hcv.symm)
  have hsum : ∑ i : Fin k, (Finset.univ.filter (fun v => c v = i)).card = 3250 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hG.card_eq] at hpart
    exact hpart.symm
  have hle : 3250 ≤ k * 400 := by
    calc 3250 = ∑ i : Fin k, (Finset.univ.filter (fun v => c v = i)).card := hsum.symm
      _ ≤ ∑ _i : Fin k, 400 := Finset.sum_le_sum fun i _ => hclass i
      _ = k * 400 := by simp
  omega

/-- **Conditional `(400^7, 225, 225)` `9`-Coloring Rigidity:**
In any proper `9`-coloring of `Γ` that already has `7` color classes of size `400`, the remaining
two color classes `C_{j₁}, C_{j₂}` are forced to both have size `225` with `225` edges between
them (`1`-regular matching exported in `Extensions.lean`). -/
theorem proper_9_coloring_seven_400_rigidity (hG : IsMoore57 G)
    (c : V → Fin 9) (hproper : ∀ u v, G.Adj u v → c u ≠ c v)
    (I : Finset (Fin 9)) (hI_card : I.card = 7)
    (hI_400 : ∀ i ∈ I, (Finset.univ.filter (fun v => c v = i)).card = 400)
    {j₁ j₂ : Fin 9} (hj₁ : j₁ ∉ I) (hj₂ : j₂ ∉ I) (hjne : j₁ ≠ j₂) :
    (Finset.univ.filter (fun v => c v = j₁)).card = 225 ∧
    (Finset.univ.filter (fun v => c v = j₂)).card = 225 ∧
    edgesBetween G (Finset.univ.filter (fun v => c v = j₁))
      (Finset.univ.filter (fun v => c v = j₂)) = 225 := by
  let cls : Fin 9 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  have hcoc : ∀ i : Fin 9, IsCoclique G (cls i) := by
    intro i u hu v hv hadj
    exact hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hdisj : Pairwise fun a b : Fin 9 => Disjoint (cls a) (cls b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
  have hcompl_eq : Iᶜ = {j₁, j₂} := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      have hsub : {j₁, j₂} ⊆ Iᶜ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_compl.mpr hj₁
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_compl.mpr hj₂
      have hIc : Iᶜ.card = 2 := by
        have h := Finset.card_add_card_compl I
        rw [hI_card, Fintype.card_fin] at h; omega
      have heq : {j₁, j₂} = Iᶜ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hjne, hIc])
      exact heq.symm ▸ hj
    · have hIc : Iᶜ.card = 2 := by
        have h := Finset.card_add_card_compl I
        rw [hI_card, Fintype.card_fin] at h; omega
      rw [hIc, Finset.card_pair hjne]
  have hsum_all : ∑ i : Fin 9, (cls i).card = 3250 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hG.card_eq] at hpart
    exact hpart.symm
  have hsum_rem : (cls j₁).card + (cls j₂).card = 450 := by
    have hsplit : ∑ i : Fin 9, (cls i).card =
        (∑ i ∈ I, (cls i).card) + (∑ i ∈ Iᶜ, (cls i).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsum_all, Finset.sum_congr rfl hI_400, Finset.sum_const, smul_eq_mul, hI_card,
      hcompl_eq, Finset.sum_pair hjne] at hsplit
    omega
  -- Every vertex `v ∈ cls j₁ ∪ cls j₂` has `8` neighbors in each of the `7` `400`-cocliques,
  -- hence exact degree `57 - 56 = 1` in the opposite remaining class.
  have hdeg_rem : ∀ v : V,
      ∑ i : Fin 9, (G.neighborFinset v ∩ cls i).card = 57 := by
    intro v
    have hpart := Finset.card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have heq : ∀ i : Fin 9, (G.neighborFinset v).filter (fun w => c w = i) =
        G.neighborFinset v ∩ cls i := by
      intro i; ext w; simp [cls]
    simp_rw [heq] at hpart
    rw [← hpart, card_neighborFinset_eq_degree, hG.regular v]
  have hdeg_j1 : ∀ u ∈ cls j₁, (G.neighborFinset u ∩ cls j₂).card = 1 := by
    intro u hu
    have hcu : c u = j₁ := (Finset.mem_filter.mp hu).2
    have htot := hdeg_rem u
    have hsplit : ∑ i : Fin 9, (G.neighborFinset u ∩ cls i).card =
        (∑ i ∈ I, (G.neighborFinset u ∩ cls i).card) +
        (∑ i ∈ Iᶜ, (G.neighborFinset u ∩ cls i).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hI_8 : ∀ i ∈ I, (G.neighborFinset u ∩ cls i).card = 8 := fun i hi =>
      hoffman_coclique_eq_deg_eight hG (hcoc i) (hI_400 i hi)
        (fun hum => hj₁ (hcu ▸ (Finset.mem_filter.mp hum).2 ▸ hi))
    have h0_j1 : (G.neighborFinset u ∩ cls j₁).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hcoc j₁ u hu w (Finset.mem_inter.mp hw).2
        ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1)
    rw [htot, Finset.sum_congr rfl hI_8, Finset.sum_const, smul_eq_mul, hI_card,
      hcompl_eq, Finset.sum_pair hjne, h0_j1] at hsplit
    omega
  have hdeg_j2 : ∀ w ∈ cls j₂, (G.neighborFinset w ∩ cls j₁).card = 1 := by
    intro w hw
    have hcw : c w = j₂ := (Finset.mem_filter.mp hw).2
    have htot := hdeg_rem w
    have hsplit : ∑ i : Fin 9, (G.neighborFinset w ∩ cls i).card =
        (∑ i ∈ I, (G.neighborFinset w ∩ cls i).card) +
        (∑ i ∈ Iᶜ, (G.neighborFinset w ∩ cls i).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hI_8 : ∀ i ∈ I, (G.neighborFinset w ∩ cls i).card = 8 := fun i hi =>
      hoffman_coclique_eq_deg_eight hG (hcoc i) (hI_400 i hi)
        (fun hwm => hj₂ (hcw ▸ (Finset.mem_filter.mp hwm).2 ▸ hi))
    have h0_j2 : (G.neighborFinset w ∩ cls j₂).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hcoc j₂ w hw u (Finset.mem_inter.mp hu).2
        ((mem_neighborFinset G w u).mp (Finset.mem_inter.mp hu).1)
    rw [htot, Finset.sum_congr rfl hI_8, Finset.sum_const, smul_eq_mul, hI_card,
      hcompl_eq, Finset.sum_pair hjne, h0_j2] at hsplit
    omega
  have he1 : edgesBetween G (cls j₁) (cls j₂) = (cls j₁).card := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hdeg_j1, Finset.sum_const, smul_eq_mul, mul_one]
  have he2 : edgesBetween G (cls j₂) (cls j₁) = (cls j₂).card := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hdeg_j2, Finset.sum_const, smul_eq_mul, mul_one]
  have hcomm := edgesBetween_comm G (cls j₁) (cls j₂)
  rw [he1, he2] at hcomm
  change (cls j₁).card = 225 ∧ (cls j₂).card = 225 ∧ edgesBetween G (cls j₁) (cls j₂) = 225
  exact ⟨by omega, by omega, by omega⟩

end RegularSubgraphAndColoringRigidity

end MooreGraph57
