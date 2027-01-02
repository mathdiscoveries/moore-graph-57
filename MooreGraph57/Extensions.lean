/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57.Defs
public import MooreGraph57.Basic
public import MooreGraph57.WreathImprimitivity
public import MooreGraph57.SubgraphRigidity
public import MooreGraph57.BrauerAutomorphisms
public import MooreGraph57.BrauerTraceRank

import Mathlib.Tactic.Bound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Zify
/-!
# Edge-Subconstituent & Terwilliger Bounds, `C_15` / `C_65` Automorphism Obstructions, Exact Gauge Stabilizer, & Unified Theorem Surface (`MooreGraph57.Extensions`)

Pure-kernel Lean 4 extensions and unified Palomar-compared theorems for a hypothetical
diameter-2 Moore graph of degree `57` (`IsMoore57 G`):

1. **Edge-Subconstituent (`R_{uv}`) & Vertex-Subconstituent (`Γ₂(v₀)`) Coclique Bounds:**
   - `edgeSubconstituent_card_and_regular`: `|R_{uv}| = 3136` and `55`-regular.
   - `coclique_edge_subconstituent_le_398`: `α(Γ[R_{uv}]) ≤ 398` (Hoffman/Delsarte bound
     via `A + 8 I ⪰ 0`).
   - `coclique_secondNeighborhood_le_399`: `α(Γ₂(v₀)) ≤ 399`.
   - `edge_subconstituent_delsarte_farkas`: exact rational `3584 / 9` 4-class Delsarte LP
     Farkas identity and dual-eigenmatrix Delsarte LP eigenvalue inequalities `Qᵀ a ≥ 0` (not Krein parameters; compared in `comparator.json`).
   - `edge_subconstituent_krein_exact_values`: separate library helper (outside
     `comparator.json`) proving the exact rational Delsarte LP eigenvalue evaluations `(0, 0, 35 / 18)`
     (and symmetric `0`; normalized linear forms `(L a)ₕ = (Qᵀ a)ₕ / mₕ` with `L_{h, i} = P_{h, i}/k_i`, not Krein parameters `q_{ij}^k`) together with the five-coordinate primal sum `3584 / 9`.
2. **Bordered-PSD `≤ 400` Bound, Rational Block-PSD / Delsarte Eigenvalue Checks, & `48 × 48` Subgrid Rigidity:**
   - `terwilliger_bordered_psd_trace_le_400`: `X.trace ≤ 400` for every `IsMoore57 G`
     (no assumption on `Aut(G)`) and every bordered rational PSD moment matrix `X` vanishing on edges of `G`.
   - `terwilliger_400_primal_barrier_witnesses`: exact rational objective-`400` sums,
     block-PSD quadratic-form inequalities, and scalar Delsarte eigenvalue checks across both
     vertex-rooted and both edge-rooted branches (assembly into a full feasible rooted moment
     matrix is not formalized).
   - `edge_disjoint_400_coclique_48x48_rigidity`: every `400`-coclique disjoint from an edge
     `{u, v}` meets `F_u` and `F_v` in `8` vertices each and restricts to an exact `8`-regular
     `48 × 48` subgrid of `R_{uv}`.
3. **Order-3, Order-5, `C_15`, & `C_65` Automorphism Obstructions:**
   - `order3_fix_card_10_a1_0`, `order5_fix_card_cases`, `c15_fixed_point_collapse`,
     `no_commuting_order3_and_order25`, `no_commuting_order5_and_order13`, and
     `c15_e7_cut_24_to_17` (reducing the `24` `C_15` Schur + orbit-disjointness pairs to `17`
     via the proved `E_7 ⪰ 0` odd-order bound `a_1(g) ≤ 500`).
4. **Strengthened Petersen Counterexamples, `9`-Coloring `1`-Regularity, & Exact Gauge Stabilizer:**
   - `exists_petersen_p3_p5_brauer_counterexamples` (with `IsMooreGraph`, `orderOf`, and
     idempotence exported directly in the statement).
   - `proper_9_coloring_seven_400_full_rigidity` (exporting `1`-regularity of the `225 + 225`
     remainder directly).
   - `gauge_action_stabilizer_exact` (exact `S_q × S_q` gauge-action stabilizer equivalence and
     order `2 * ((q - 2)!)^2` for all `q ≥ 4`).
5. **Unified Compared-Theorem Surface:** Clean top-level wrappers matching `Challenge.lean`
   and `comparator.json`.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix SimpleGraph

/-! ## Section 2: Edge-Subconstituent `α(Γ[R_{uv}]) ≤ 398`, `α(Γ₂(v₀)) ≤ 399`, & Bordered-PSD `≤ 400` Bound -/

section SubconstituentAndTerwilliger

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem dotProduct_smul_left (c : ℚ) (f g : V → ℚ) :
    dotProduct (c • f) g = c * dotProduct f g := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mulVec_smul_right (M : Matrix V V ℚ) (c : ℚ) (f : V → ℚ) :
    M.mulVec (c • f) = c • M.mulVec f := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dotProduct_indVec_of_subset {C W : Finset V} (hsub : C ⊆ W) :
    dotProduct (indVec C) (indVec W) = (C.card : ℚ) := by
  simp only [dotProduct, indVec]
  have hterm : ∀ z : V, (if z ∈ C then (1 : ℚ) else 0) * (if z ∈ W then 1 else 0) =
      if z ∈ C then 1 else 0 := fun z => by
    by_cases hz : z ∈ C
    · simp [hz, hsub hz]
    · simp [hz]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Helper: Hoffman ratio bound on any induced `r`-regular subgraph `W` of `IsMoore57 G`:
any coclique `C ⊆ W` satisfies `(r + 8) * |C| ≤ 8 * |W|`. -/
private theorem coclique_in_induced_regular_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {W C : Finset V} {r : ℕ}
    (hreg : ∀ w ∈ W, (G.neighborFinset w ∩ W).card = r)
    (hC : IsCoclique G C) (hsub : C ⊆ W) :
    (r + 8) * C.card ≤ 8 * W.card := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hCpos
  · rw [h0]; simp
  have hWpos : 0 < W.card := lt_of_lt_of_le hCpos (Finset.card_le_card hsub)
  let a : ℚ := (W.card : ℚ)
  let b : ℚ := (C.card : ℚ)
  let v : V → ℚ := a • indVec C - b • indVec W
  have hCW : dotProduct (indVec C) (indVec W) = b := dotProduct_indVec_of_subset hsub
  have hWC : dotProduct (indVec W) (indVec C) = b := by rw [dotProduct_comm, hCW]
  have hvv : dotProduct v v = a * b * (a - b) := by
    simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_smul, dotProduct_smul_left,
      smul_eq_mul, dotProduct_indVec_self, hCW, hWC]
    dsimp only [a, b]
    ring
  have hAC : dotProduct (indVec C) ((adjQ G).mulVec (indVec C)) = 0 := by
    rw [dotProduct_indVec_adjQ_indVec, hC.directedEdgesIn_eq_zero]; simp
  have hAW : directedEdgesIn G W = W.card * r := by
    unfold directedEdgesIn
    rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul]
  have hECW : edgesBetween G C W = C.card * r := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl (fun u hu => hreg u (hsub hu)), Finset.sum_const, smul_eq_mul]
  have hvAv : dotProduct v ((adjQ G).mulVec v) = -(r : ℚ) * a * b ^ 2 := by
    simp only [v, Matrix.mulVec_sub, mulVec_smul_right, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, dotProduct_smul_left, smul_eq_mul, hAC,
      dotProduct_indVec_adjQ_indVec, dotProduct_indVec_adjQ_indVec_two,
      edgesBetween_comm G W C, hAW, hECW]
    push_cast
    dsimp only [a, b]
    ring
  have hray := quadForm_A_add_eight_nonneg hG v
  rw [hvv, hvAv] at hray
  have ha_pos : (0 : ℚ) < a := Nat.cast_pos.mpr hWpos
  have hb_pos : (0 : ℚ) < b := Nat.cast_pos.mpr hCpos
  have hab_pos : (0 : ℚ) < a * b := mul_pos ha_pos hb_pos
  have hineq : 0 ≤ a * b * (8 * a - ((r : ℚ) + 8) * b) := by linarith
  have hfac : 0 ≤ 8 * a - ((r : ℚ) + 8) * b := by nlinarith
  have hq : (((r + 8) * C.card : ℕ) : ℚ) ≤ ((8 * W.card : ℕ) : ℚ) := by
    push_cast
    dsimp only [a, b] at hfac
    linarith
  exact_mod_cast hq

/-- For every edge `u ~ v` in `IsMoore57 G`, the common second neighborhood
`R_{uv} = edgeSubconstituent G u v` has exact cardinality `3136` and is induced `55`-regular. -/
theorem edgeSubconstituent_card_and_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {u v : V} (huv : G.Adj u v) :
    (edgeSubconstituent G u v).card = 3136 ∧
    ∀ w ∈ edgeSubconstituent G u v,
      (G.neighborFinset w ∩ edgeSubconstituent G u v).card = 55 := by
  let Su := insert u (G.neighborFinset u)
  let Sv := insert v (G.neighborFinset v)
  let S := Su ∪ Sv
  have hSu_card : Su.card = 58 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree, hG.regular u]
  have hSv_card : Sv.card = 58 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hG.regular v]
  have hinter : Su ∩ Sv = {u, v} := by
    ext z
    simp only [Su, Sv, Finset.mem_inter, Finset.mem_insert, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | huz, rfl | hvz⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hvz (hG.triangle_free huv.symm huz)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr huv.symm⟩
      · exact ⟨Or.inr huv, Or.inl rfl⟩
  have hS_card : S.card = 114 := by
    have h := Finset.card_union_add_card_inter Su Sv
    rw [hSu_card, hSv_card, hinter, Finset.card_pair huv.ne] at h
    change S.card + 2 = 58 + 58 at h
    omega
  have hW_eq : edgeSubconstituent G u v = Sᶜ := by
    ext w
    simp only [edgeSubconstituent, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, S, Su, Sv, Finset.mem_union, Finset.mem_insert, mem_neighborFinset]
    tauto
  have hW_card : (edgeSubconstituent G u v).card = 3136 := by
    rw [hW_eq]
    have h := Finset.card_add_card_compl S
    rw [hS_card, hG.card_eq] at h
    omega
  refine ⟨hW_card, fun w hw => ?_⟩
  have hw' := (Finset.mem_filter.mp hw).2
  obtain ⟨x, ⟨hux, hxw⟩, hx_uniq⟩ := hG.existsUnique_commonNeighbor hw'.1.symm hw'.2.2.1
  obtain ⟨y, ⟨hvy, hyw⟩, hy_uniq⟩ := hG.existsUnique_commonNeighbor hw'.2.1.symm hw'.2.2.2
  have hxy : x ≠ y := by
    intro heq
    subst heq
    exact hG.triangle_free huv hvy hux
  have hN_inter_S : G.neighborFinset w ∩ S = {x, y} := by
    ext z
    simp only [Finset.mem_inter, mem_neighborFinset, S, Su, Sv, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwz, (rfl | huz) | (rfl | hvz)⟩
      · exact absurd hwz.symm hw'.2.2.1
      · exact Or.inl (hx_uniq z ⟨huz, hwz.symm⟩)
      · exact absurd hwz.symm hw'.2.2.2
      · exact Or.inr (hy_uniq z ⟨hvz, hwz.symm⟩)
    · rintro (rfl | rfl)
      · exact ⟨hxw.symm, Or.inl (Or.inr hux)⟩
      · exact ⟨hyw.symm, Or.inr (Or.inr hvy)⟩
  have hdisj : Disjoint (G.neighborFinset w ∩ S) (G.neighborFinset w ∩ Sᶜ) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hadd : (G.neighborFinset w ∩ S).card + (G.neighborFinset w ∩ Sᶜ).card = 57 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular w]
  rw [hN_inter_S, Finset.card_pair hxy] at hadd
  rw [hW_eq]
  omega

end SubconstituentAndTerwilliger

/-- **Edge-Subconstituent Coclique Bound `α(Γ[R_{uv}]) ≤ 398`:**
For every edge `u ~ v` in `IsMoore57 G`, every coclique `C` contained in the common second
neighborhood `R_{uv} = edgeSubconstituent G u v` (`3136` vertices, `55`-regular) satisfies
`|C| ≤ 398` (matching `⌊3584 / 9⌋ = 398`). -/
theorem coclique_edge_subconstituent_le_398 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {u v : V} (huv : G.Adj u v) {C : Finset V}
    (hC : IsCoclique G C) (hsub : C ⊆ edgeSubconstituent G u v) :
    C.card ≤ 398 := by
  obtain ⟨hcard, hreg⟩ := edgeSubconstituent_card_and_regular hG huv
  have h := coclique_in_induced_regular_bound hG hreg hC hsub
  rw [hcard] at h
  omega

/-- **Vertex-Subconstituent Coclique Bound `α(Γ₂(v₀)) ≤ 399`:**
For every vertex `v₀` in `IsMoore57 G`, every coclique `C` contained in the second neighborhood
`Γ₂(v₀) = (insert v₀ (G.neighborFinset v₀))ᶜ` (`3192` vertices, `56`-regular) satisfies
`|C| ≤ 399`. -/
theorem coclique_secondNeighborhood_le_399 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (v₀ : V) {C : Finset V}
    (hC : IsCoclique G C) (hsub : C ⊆ (insert v₀ (G.neighborFinset v₀))ᶜ) :
    C.card ≤ 399 := by
  obtain ⟨hcard, hreg⟩ := secondNeighborhood_is_56_regular_3192 hG v₀
  have h := coclique_in_induced_regular_bound hG hreg hC hsub
  rw [hcard] at h
  omega

/-- **Standalone 4-Class Delsarte LP Farkas Certificate on `R_{uv}` (`3584 / 9 = 398 + 2/9`):**
Exact rational Farkas identity with dual weights `7/9` on `495 E_7` and `2/9` on `55 E_{-1}`,
together with dual-eigenmatrix Delsarte LP eigenvalue inequalities `Qᵀ a ≥ 0` (not Krein parameters `q_{ij}^k ≥ 0`) at `(1, 0, 385, 55/9, 55/9)`. -/
theorem edge_subconstituent_delsarte_farkas (a₂ a₃ : ℚ) :
    1 + a₂ + a₃ = (3584 / 9 : ℚ) -
      385 * (1 - a₂ / 495 - a₃ / 55) - (110 / 9) * (1 - a₂ / 55 + 27 * a₃ / 55) ∧
    ((1 : ℚ) + 385 + 55 / 9 + 55 / 9 = 3584 / 9 ∧
     (0 : ℚ) ≤ 1 + (-6 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) ∧
     (0 : ℚ) ≤ 1 + (-54 / 2970) * 385 + (55 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) ∧
     (0 : ℚ) ≤ 1 + (9 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9)) := by
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Exact Rational Delsarte Eigenvalue Evaluations (`0, 0, 35 / 18`) for the `R_{uv}` 4-Class Delsarte LP Primal Vector:**
Complements `edge_subconstituent_delsarte_farkas` (preserved verbatim) by proving that the
five primal coordinates `(1, 0, 385, 55/9, 55/9)` sum to `3584 / 9` and the explicit rational
Delsarte LP eigenvalue linear forms `(Qᵀ a)ₕ / mₕ` (not association-scheme Krein parameters `q_{ij}^k`) evaluate exactly to `0`, `0` (for both symmetric same-row/same-column
constraints), and `35 / 18`. -/
theorem edge_subconstituent_krein_exact_values :
    (1 : ℚ) + 0 + 385 + 55 / 9 + 55 / 9 = 3584 / 9 ∧
    (1 : ℚ) + (-6 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) = 0 ∧
    (1 : ℚ) + (-54 / 2970) * 385 + (55 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) = 0 ∧
    (1 : ℚ) + (-54 / 2970) * 385 + (-1 / 55) * (55 / 9) + (55 / 55) * (55 / 9) = 0 ∧
    (1 : ℚ) + (9 / 2970) * 385 + (-1 / 55) * (55 / 9) + (-1 / 55) * (55 / 9) = 35 / 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Bordered-PSD / Terwilliger SDP Upper Bound `≤ 400` for Every `IsMoore57 G` (No Assumption on `Aut(G)`):**
For every rational PSD matrix `X : Matrix V V ℚ` (`∀ w, 0 ≤ wᵀ X w`) vanishing on all edges
of `IsMoore57 G` and satisfying the bordered Schur-complement inequality
`(tr X)^2 ≤ ∑_{u, v} X_{u v}`, we have `tr X ≤ 400` (for every `IsMoore57 G`, with no assumption on
`Aut(G)` or vertex-transitivity). -/
theorem terwilliger_bordered_psd_trace_le_400 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (X : Matrix V V ℚ)
    (hpsd : ∀ w : V → ℚ, 0 ≤ dotProduct w (X.mulVec w))
    (hedge : ∀ u v : V, G.Adj u v → X u v = 0)
    (hschur : X.trace ^ 2 ≤ ∑ u : V, ∑ v : V, X u v) :
    X.trace ≤ 400 := by
  let E : Matrix V V ℚ := E7 G
  have hsum_nonneg : 0 ≤ ∑ u : V, dotProduct (fun i => E u i) (X.mulVec (fun i => E u i)) :=
    Finset.sum_nonneg fun u _ => hpsd (fun i => E u i)
  have hrewrite :
      (∑ u : V, dotProduct (fun i => E u i) (X.mulVec (fun i => E u i))) =
      ∑ i : V, ∑ j : V, E i j * X i j := by
    have hstep1 :
        (∑ u : V, dotProduct (fun i => E u i) (X.mulVec (fun i => E u i))) =
        ∑ u : V, ∑ i : V, ∑ j : V, (E i u * E u j) * X i j := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : E u i = E i u := by
        have h := congrFun (congrFun (E7_isSymm G).eq i) u
        exact h
      rw [hsym]
      ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    have hsq : ∑ u : V, E i u * E u j = E i j := by
      have h := congrFun (congrFun (E7_sq hG) i) j
      simpa [Matrix.mul_apply] using h
    rw [hsq]
  rw [hrewrite] at hsum_nonneg
  have hE_expand :
      (∑ i : V, ∑ j : V, E i j * X i j) =
      (1 / 750 : ℚ) * (400 * X.trace - ∑ i : V, ∑ j : V, X i j) := by
    have hdiag : (∑ i : V, ∑ j : V, (1 : Matrix V V ℚ) i j * X i j) = X.trace := by
      simp [Matrix.one_apply, Matrix.trace, Matrix.diag]
    have hadj : (∑ i : V, ∑ j : V, adjQ G i j * X i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h : G.Adj i j
      · rw [hedge i j h, mul_zero]
      · simp [adjQ, adjMatrix_apply, h]
    have hterm : ∀ i j : V,
        E i j * X i j =
        (1 / 750 : ℚ) * (400 * ((1 : Matrix V V ℚ) i j * X i j) +
          50 * (adjQ G i j * X i j) - X i j) := fun i j => by
      simp only [E, E7, N7, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        allOnes_apply, smul_eq_mul]
      ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [hdiag, hadj]
    ring
  rw [hE_expand] at hsum_nonneg
  linarith [sq_nonneg (X.trace - 400)]

/-- **Rational Objective-`400`, Block-PSD, and Scalar Delsarte Eigenvalue Checks Across Vertex- and Edge-Rooted Branches:**
Verifies the listed objective-`400` sums, selected block-PSD quadratic-form inequalities, and
scalar Delsarte eigenvalue inequalities across all four branches (does not assemble a full
feasible rooted moment matrix or prove a reconstruction theorem):
1. Vertex-rooted `T(v₀)` Case A (`v₀ ∈ S`: sizes `(1, 0, 399)`, `a = (1, 6, 0, 392)`).
2. Vertex-rooted `T(v₀)` Case B (`v₀ ∉ S`: sizes `(0, 8, 392)`, `a = (1, 7, 0, 384)`).
3. Edge-rooted `T(e)` Branch 1 (`|S ∩ {u, v}| = 1`: sizes `(1, 0, 0, 7, 392)`,
   `a_W = (1, 0, 378, 6, 7)`).
4. Edge-rooted `T(e)` Branch 2 (`|S ∩ {u, v}| = 0`: sizes `(0, 0, 8, 8, 384)`,
   `a_W = (1, 0, 369, 7, 7)`). -/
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
  refine ⟨⟨by norm_num, fun w => sq_nonneg _, by norm_num, by norm_num⟩,
    ⟨by norm_num, fun w => sq_nonneg _, fun z => ?_, by norm_num, by norm_num⟩,
    ⟨by norm_num, fun w => sq_nonneg _, fun z => mul_nonneg (by norm_num) (sq_nonneg _),
      by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, fun w => sq_nonneg _, fun z => mul_nonneg (by norm_num) (sq_nonneg _),
      by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have hsq :
      (7 / 57 : ℚ) * z 0 * z 0 + 2 * (-56 / 57 : ℚ) * z 0 * z 1 +
        ((392 / 3192 : ℚ) * (56 + 56 * 7 - 384)) * z 1 * z 1 =
      (7 / 57 : ℚ) * (z 0 - 8 * z 1) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- **Edge-Disjoint `400`-Coclique `48 × 48` `8`-Regular Subgrid Rigidity:**
For every edge `u ~ v` and every `400`-coclique `C` disjoint from `{u, v}` in `IsMoore57 G`:
- `|C ∩ F_u| = 8`, `|C ∩ F_v| = 8`, and `|C ∩ R_{uv}| = 384`;
- every `x ∈ F_u \ C` (`48` rows) has exact degree `8` into `C ∩ R_{uv}` while every
  `x ∈ F_u ∩ C` has degree `0`;
- every `y ∈ F_v \ C` (`48` columns) has exact degree `8` into `C ∩ R_{uv}` while every
  `y ∈ F_v ∩ C` has degree `0`. -/
theorem edge_disjoint_400_coclique_48x48_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {u v : V} (huv : G.Adj u v) {C : Finset V}
    (hC : IsCoclique G C) (hcard : C.card = 400) (huC : u ∉ C) (hvC : v ∉ C) :
    let Fu := (G.neighborFinset u).erase v
    let Fv := (G.neighborFinset v).erase u
    let R := edgeSubconstituent G u v
    (C ∩ Fu).card = 8 ∧ (C ∩ Fv).card = 8 ∧ (C ∩ R).card = 384 ∧
    (Fu \ C).card = 48 ∧ (Fv \ C).card = 48 ∧
    (∀ x ∈ Fu \ C, (G.neighborFinset x ∩ (C ∩ R)).card = 8) ∧
    (∀ x ∈ Fu ∩ C, (G.neighborFinset x ∩ (C ∩ R)).card = 0) ∧
    (∀ y ∈ Fv \ C, (G.neighborFinset y ∩ (C ∩ R)).card = 8) ∧
    (∀ y ∈ Fv ∩ C, (G.neighborFinset y ∩ (C ∩ R)).card = 0) := by
  intro Fu Fv R
  have hFu_card : Fu.card = 56 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
      card_neighborFinset_eq_degree, hG.regular u]
  have hFv_card : Fv.card = 56 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hG.regular v]
  have hCFu_eq : C ∩ Fu = G.neighborFinset u ∩ C := by
    ext z
    simp only [Fu, Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨hzC, _, huz⟩ => ⟨huz, hzC⟩,
      fun ⟨huz, hzC⟩ => ⟨hzC, fun h => hvC (h ▸ hzC), huz⟩⟩
  have hCFv_eq : C ∩ Fv = G.neighborFinset v ∩ C := by
    ext z
    simp only [Fv, Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨hzC, _, hvz⟩ => ⟨hvz, hzC⟩,
      fun ⟨hvz, hzC⟩ => ⟨hzC, fun h => huC (h ▸ hzC), hvz⟩⟩
  have hCFu_card : (C ∩ Fu).card = 8 := by
    rw [hCFu_eq]; exact hoffman_coclique_eq_deg_eight hG hC hcard huC
  have hCFv_card : (C ∩ Fv).card = 8 := by
    rw [hCFv_eq]; exact hoffman_coclique_eq_deg_eight hG hC hcard hvC
  have hFu_disj_Fv : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact hG.triangle_free huv ((mem_neighborFinset G v z).mp (Finset.mem_erase.mp hzv).2)
      ((mem_neighborFinset G u z).mp (Finset.mem_erase.mp hzu).2)
  have hFu_disj_R : Disjoint Fu R := by
    rw [Finset.disjoint_left]
    intro z hzu hzR
    exact (Finset.mem_filter.mp hzR).2.2.2.1 ((mem_neighborFinset G u z).mp (Finset.mem_erase.mp hzu).2)
  have hFv_disj_R : Disjoint Fv R := by
    rw [Finset.disjoint_left]
    intro z hzv hzR
    exact (Finset.mem_filter.mp hzR).2.2.2.2 ((mem_neighborFinset G v z).mp (Finset.mem_erase.mp hzv).2)
  have hC_sub : C ⊆ Fu ∪ Fv ∪ R := by
    intro z hzC
    by_cases huz : G.Adj u z
    · exact Finset.mem_union_left R (Finset.mem_union_left Fv
        (Finset.mem_erase.mpr ⟨fun h => hvC (h ▸ hzC), (mem_neighborFinset G u z).mpr huz⟩))
    · by_cases hvz : G.Adj v z
      · exact Finset.mem_union_left R (Finset.mem_union_right Fu
          (Finset.mem_erase.mpr ⟨fun h => huC (h ▸ hzC), (mem_neighborFinset G v z).mpr hvz⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, fun h => huC (h ▸ hzC), fun h => hvC (h ▸ hzC), huz, hvz⟩)
  have hCR_card : (C ∩ R).card = 384 := by
    have hC_part : C = (C ∩ Fu) ∪ (C ∩ Fv) ∪ (C ∩ R) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        have hm := hC_sub hz
        simp only [Finset.mem_union] at hm
        tauto
      · tauto
    have hd1 : Disjoint (C ∩ Fu) (C ∩ Fv) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hFu_disj_Fv
    have hd2 : Disjoint ((C ∩ Fu) ∪ (C ∩ Fv)) (C ∩ R) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hFu_disj_R,
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hFv_disj_R⟩
    have hc := congrArg Finset.card hC_part
    rw [hcard, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hCFu_card, hCFv_card] at hc
    omega
  have hFusdiff_card : (Fu \ C).card = 48 := by
    have h := Finset.card_sdiff_add_card_inter Fu C
    rw [Finset.inter_comm, hCFu_card, hFu_card] at h
    omega
  have hFvsdiff_card : (Fv \ C).card = 48 := by
    have h := Finset.card_sdiff_add_card_inter Fv C
    rw [Finset.inter_comm, hCFv_card, hFv_card] at h
    omega
  have hFu_out : ∀ x ∈ Fu \ C, (G.neighborFinset x ∩ (C ∩ R)).card = 8 := by
    intro x hx
    have hxFu : x ∈ Fu := (Finset.mem_sdiff.mp hx).1
    have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
    have hxv : x ≠ v := (Finset.mem_erase.mp hxFu).1
    have hux : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_erase.mp hxFu).2
    have heq : G.neighborFinset x ∩ (C ∩ R) = G.neighborFinset x ∩ C := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hxz, hzC, _⟩; exact ⟨hxz, hzC⟩
      · rintro ⟨hxz, hzC⟩
        refine ⟨hxz, hzC, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          fun h => huC (h ▸ hzC), fun h => hvC (h ▸ hzC), ?_, ?_⟩⟩
        · exact hG.triangle_free hux hxz
        · intro hvz
          have hzu : z ≠ u := fun h => huC (h ▸ hzC)
          exact hG.c4_free hzu.symm hxv.symm huv hvz hxz.symm hux.symm
    rw [heq]
    exact hoffman_coclique_eq_deg_eight hG hC hcard hxC
  have hFu_in : ∀ x ∈ Fu ∩ C, (G.neighborFinset x ∩ (C ∩ R)).card = 0 := by
    intro x hx
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact hC x (Finset.mem_inter.mp hx).2 z (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1
      ((mem_neighborFinset G x z).mp (Finset.mem_inter.mp hz).1)
  have hFv_out : ∀ y ∈ Fv \ C, (G.neighborFinset y ∩ (C ∩ R)).card = 8 := by
    intro y hy
    have hyFv : y ∈ Fv := (Finset.mem_sdiff.mp hy).1
    have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    have hyu : y ≠ u := (Finset.mem_erase.mp hyFv).1
    have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (Finset.mem_erase.mp hyFv).2
    have heq : G.neighborFinset y ∩ (C ∩ R) = G.neighborFinset y ∩ C := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hyz, hzC, _⟩; exact ⟨hyz, hzC⟩
      · rintro ⟨hyz, hzC⟩
        refine ⟨hyz, hzC, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          fun h => huC (h ▸ hzC), fun h => hvC (h ▸ hzC), ?_, ?_⟩⟩
        · intro huz
          have hzv : z ≠ v := fun h => hvC (h ▸ hzC)
          exact hG.c4_free hzv.symm hyu.symm huv.symm huz hyz.symm hvy.symm
        · exact hG.triangle_free hvy hyz
    rw [heq]
    exact hoffman_coclique_eq_deg_eight hG hC hcard hyC
  have hFv_in : ∀ y ∈ Fv ∩ C, (G.neighborFinset y ∩ (C ∩ R)).card = 0 := by
    intro y hy
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact hC y (Finset.mem_inter.mp hy).2 z (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1
      ((mem_neighborFinset G y z).mp (Finset.mem_inter.mp hz).1)
  exact ⟨hCFu_card, hCFv_card, hCR_card, hFusdiff_card, hFvsdiff_card,
    hFu_out, hFu_in, hFv_out, hFv_in⟩

/-! ## Section 3: Order-3, Order-5, `C_15`, & `C_65` Automorphism Obstructions -/

section AutomorphismObstructions

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem prime_perm_orbit_inj' {σ : Equiv.Perm V} {p : ℕ} [hp : Fact p.Prime]
    (hσp : σ ^ p = 1) {u : V} (hnotfix : σ u ≠ u) {i j : ℕ} (hi : i < p) (hj : j < p)
    (heq : (σ ^ i) u = (σ ^ j) u) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : 0 < j - i := by omega
  have hltp : j - i < p := by omega
  have hfix : (σ ^ (j - i)) u = u := by
    have h1 : (σ ^ i) ((σ ^ (j - i)) u) = (σ ^ i) u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
    exact (σ ^ i).injective h1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ((j - i) * s) % p = 1 := by
    refine ⟨(((j - i : ℕ) : ZMod p)⁻¹).val, ?_⟩
    have hnz : ((j - i : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff (j - i) p).mp h0
      have := Nat.le_of_dvd hlt hd
      omega
    have hmul : (((j - i) * (((j - i : ℕ) : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
      push_cast; rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hnz]
    have hval := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hpow_s : ∀ k : ℕ, ((σ ^ (j - i)) ^ k) u = u := fun k => by
    induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
  have h1 := hpow_s s
  rw [← pow_mul] at h1
  have hdiv := (Nat.div_add_mod ((j - i) * s) p).symm
  rw [hdiv, hs, pow_add, pow_mul, hσp, one_pow, one_mul, pow_one] at h1
  exact hnotfix h1

/-- On any `σ`-invariant subset `S`, a permutation `σ` with `σ ^ p = 1` (`p` prime) partitions
the non-fixed points of `S` into orbits of size `p`, so `p ∣ |{u ∈ S | σ u ≠ u}|`. -/
private theorem prime_order_invariant_dvd {σ : Equiv.Perm V} {p : ℕ} [hp : Fact p.Prime]
    (hσp : σ ^ p = 1) (S : Finset V) (hinv : ∀ u ∈ S, σ u ∈ S) :
    p ∣ (S.filter (fun u => σ u ≠ u)).card := by
  let Snf := S.filter (fun u => σ u ≠ u)
  have hSnf_inv : ∀ u ∈ Snf, σ u ∈ Snf := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hinv u hu'.1, fun h => hu'.2 (σ.injective h)⟩
  have hSnf_pow : ∀ i : ℕ, ∀ u ∈ Snf, (σ ^ i) u ∈ Snf := fun i => by
    induction i with
    | zero => intro u hu; exact hu
    | succ i ihi =>
      intro u hu
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hSnf_inv _ (ihi u hu)
  let orb : V → Finset V := fun u => (Finset.range p).image (fun i => (σ ^ i) u)
  have hfib : ∀ u ∈ Snf, (Snf.filter (fun z => orb z = orb u)).card = p := by
    intro u hu
    have hfu : σ u ≠ u := (Finset.mem_filter.mp hu).2
    have heq : Snf.filter (fun z => orb z = orb u) = orb u := by
      ext z
      simp only [Finset.mem_filter, orb, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, hEq⟩
        have hz : z ∈ (Finset.range p).image (fun i => (σ ^ i) z) :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.out.pos, rfl⟩
        rw [hEq] at hz
        obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp hz
        exact ⟨i, Finset.mem_range.mp hi, hzi⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨hSnf_pow i u hu, ?_⟩
        ext w; simp only [Finset.mem_image, Finset.mem_range]; constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + i) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hdiv := (Nat.div_add_mod (j + i) p).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hσp, one_pow, one_mul]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨(j + (p - i)) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hmod_eq : ((j + (p - i)) % p + i) % p = j := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt hi),
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have hdiv := (Nat.div_add_mod ((j + (p - i)) % p + i) p).symm
          conv_lhs => rw [hdiv, hmod_eq, pow_add, pow_mul, hσp, one_pow, one_mul]
    rw [heq]
    have hinj : Set.InjOn (fun i => (σ ^ i) u) ↑(Finset.range p) := fun i hi j hj h =>
      prime_perm_orbit_inj' hσp hfu (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := Snf) (t := Snf.image orb)
    (fun y hy => Finset.mem_image_of_mem orb hy)
  rw [hsum]
  refine Finset.dvd_sum fun O hO => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
  rw [hfib y hy]

private theorem prime_order_invariant_mod {σ : Equiv.Perm V} {p : ℕ} [hp : Fact p.Prime]
    (hσp : σ ^ p = 1) (S : Finset V) (hinv : ∀ u ∈ S, σ u ∈ S) :
    (S.filter (fun u => σ u = u)).card % p = S.card % p := by
  have hdvd := prime_order_invariant_dvd hσp S hinv
  have hdisj : Disjoint (S.filter (fun u => σ u = u)) (S.filter (fun u => σ u ≠ u)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S.filter (fun u => σ u = u) ∪ S.filter (fun u => σ u ≠ u) = S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hu => (em (σ u = u)).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩)⟩
  have hadd : (S.filter (fun u => σ u = u)).card + (S.filter (fun u => σ u ≠ u)).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  obtain ⟨k, hk⟩ := hdvd
  rw [← hadd, hk, Nat.add_mul_mod_self_left]

/-- Helper: if `g : G ≃g G` has prime order `p` not dividing `56`, `Fix g` cannot be a star
`K_{1, m}` (`m ≥ 1`). -/
private theorem prime_order_fix_not_star {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (g : G ≃g G) {p : ℕ} [hp : Fact p.Prime]
    (hgp : g ^ p = 1) (hndvd : ¬ p ∣ 56)
    (c : V) (hcF : c ∈ Fix g) (hge2 : 2 ≤ (Fix g).card)
    (hcstar : ∀ u ∈ Fix g, u ≠ c → G.Adj c u) : False := by
  have hgc : g c = c := (Finset.mem_filter.mp hcF).2
  have herase_pos : 0 < ((Fix g).erase c).card := by
    rw [Finset.card_erase_of_mem hcF]; omega
  obtain ⟨u, hu_er⟩ := Finset.card_pos.mp herase_pos
  have huc : u ≠ c := (Finset.mem_erase.mp hu_er).1
  have huF : u ∈ Fix g := (Finset.mem_erase.mp hu_er).2
  have hgu : g u = u := (Finset.mem_filter.mp huF).2
  have hcu : G.Adj c u := hcstar u huF huc
  let S : Finset V := (G.neighborFinset u).erase c
  have hS_card : S.card = 56 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u c).mpr hcu.symm),
      card_neighborFinset_eq_degree, hG.regular u]
  have hσp : g.toEquiv ^ p = 1 := by rw [← iso_pow_toEquiv g p, hgp]; rfl
  have hS_inv : ∀ w ∈ S, g.toEquiv w ∈ S := by
    intro w hw
    have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
    have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
    refine Finset.mem_erase.mpr ⟨fun heq => hwc (g.injective (heq.trans hgc.symm)), ?_⟩
    rw [mem_neighborFinset]
    have h1 : G.Adj (g u) (g w) := g.map_rel_iff.mpr huw
    rwa [hgu] at h1
  have hS_nofix : S.filter (fun w => g.toEquiv w ≠ w) = S := by
    rw [Finset.filter_eq_self]
    intro w hw hfix
    have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
    have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
    have hwF : w ∈ Fix g := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfix⟩
    exact hG.triangle_free hcu huw (hcstar w hwF hwc)
  have hdvd := prime_order_invariant_dvd hσp S hS_inv
  rw [hS_nofix, hS_card] at hdvd
  exact hndvd hdvd

/-- **Order-3 Automorphism Pinning:** Every order-3 automorphism `y` of `IsMoore57 G` satisfies
`a_0(y) = 10` (`Fix y` is a Petersen subgraph) and `a_1(y) = 0`. -/
theorem order3_fix_card_10_a1_0 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (y : G ≃g G) (hord : orderOf y = 3) :
    a0 y = 10 ∧ a1 G y = 0 := by
  have hy3 : y ^ 3 = 1 := hord ▸ pow_orderOf_eq_one y
  have hy_ne1 : y ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha1 : a1 G y = 0 := by
    unfold a1 dispSet
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have h1 : G.Adj u (y u) := by simpa using (Finset.mem_filter.mp hu).2
    have h2 : G.Adj (y u) (y (y u)) := y.map_rel_iff.mpr h1
    have h3 : G.Adj (y (y u)) u := by
      have h3' : G.Adj (y (y u)) (y (y (y u))) := y.map_rel_iff.mpr h2
      have hcub : y (y (y u)) = u := by
        have h3eq : y ^ 3 = y * (y * y) := by rw [pow_succ', pow_succ', pow_one]
        exact congrArg (fun φ : G ≃g G => φ u) (h3eq.symm.trans hy3)
      rwa [hcub] at h3'
    exact hG.triangle_free h1 h2 h3.symm
  have hσ3 : y.toEquiv ^ 3 = 1 := by rw [← iso_pow_toEquiv y 3, hy3]; rfl
  have hmod3 : a0 y % 3 = 1 := by
    have h := prime_order_invariant_mod hσ3 Finset.univ (fun _ _ => Finset.mem_univ _)
    simpa [a0, Fix, Finset.card_univ, hG.card_eq] using h
  have hdvd15 := (trace_perm_E7_Em8_int hG y).2.2.1
  rw [ha1] at hdvd15
  have hneF : (Fix y).Nonempty := Finset.card_pos.mp (by change 0 < a0 y; omega)
  have hlt3250 : a0 y < 3250 := by
    have hex : ∃ u : V, y u ≠ u := by
      by_contra hall; push Not at hall; exact hy_ne1 (by ext u; exact hall u)
    obtain ⟨u, hu⟩ := hex
    have hnot : u ∉ Fix y := fun hm => hu (Finset.mem_filter.mp hm).2
    have hss : Fix y ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => hnot (by rw [heq]; exact Finset.mem_univ u)
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, hG.card_eq] at hlt
  rcases geodesicallyClosed_classification hG hneF (fix_isGeodesicallyClosed hG y) with
    h1 | ⟨c, hcF, hge2, hcstar⟩ | h5 | h10 | h50 | h3250
  · change (Fix y).card = 1 at h1; change (Fix y).card % 3 = 1 at hmod3
    have ha0_1 : a0 y = 1 := h1
    rw [ha0_1] at hdvd15; omega
  · exact False.elim (prime_order_fix_not_star hG y hy3 (by decide) c hcF hge2 hcstar)
  · change (Fix y).card % 3 = 1 at hmod3; omega
  · exact ⟨h10, ha1⟩
  · change (Fix y).card % 3 = 1 at hmod3; omega
  · change (Fix y).card < 3250 at hlt3250; omega

/-- **Order-5 Fixed-Subgraph Trichotomy:** Every order-5 automorphism `x` of `IsMoore57 G`
satisfies `a_0(x) ∈ {0, 5, 50}`. -/
theorem order5_fix_card_cases {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : G ≃g G) (hord : orderOf x = 5) :
    a0 x = 0 ∨ a0 x = 5 ∨ a0 x = 50 := by
  have hx5 : x ^ 5 = 1 := hord ▸ pow_orderOf_eq_one x
  have hx_ne1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hσ5 : x.toEquiv ^ 5 = 1 := by rw [← iso_pow_toEquiv x 5, hx5]; rfl
  have hmod5 : a0 x % 5 = 0 := by
    have h := prime_order_invariant_mod hσ5 Finset.univ (fun _ _ => Finset.mem_univ _)
    simpa [a0, Fix, Finset.card_univ, hG.card_eq] using h
  rcases Nat.eq_zero_or_pos (a0 x) with h0 | hpos
  · exact Or.inl h0
  have hneF : (Fix x).Nonempty := Finset.card_pos.mp hpos
  have hlt3250 : a0 x < 3250 := by
    have hex : ∃ u : V, x u ≠ u := by
      by_contra hall; push Not at hall; exact hx_ne1 (by ext u; exact hall u)
    obtain ⟨u, hu⟩ := hex
    have hnot : u ∉ Fix x := fun hm => hu (Finset.mem_filter.mp hm).2
    have hss : Fix x ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => hnot (by rw [heq]; exact Finset.mem_univ u)
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, hG.card_eq] at hlt
  rcases geodesicallyClosed_classification hG hneF (fix_isGeodesicallyClosed hG x) with
    h1 | ⟨c, hcF, hge2, hcstar⟩ | h5 | h10 | h50 | h3250
  · change (Fix x).card % 5 = 0 at hmod5; omega
  · exact False.elim (prime_order_fix_not_star hG x hx5 (by decide) c hcF hge2 hcstar)
  · exact Or.inr (Or.inl h5)
  · have hF_deg : ∀ u ∈ Fix x, 2 ≤ (G.neighborFinset u ∩ Fix x).card := by
      -- A 10-vertex geodesically closed subgraph is 3-regular, contradicting deg_{Fix x}(u) ≡ 2 [MOD 5].
      intro u hu
      have hxu : x u = u := (Finset.mem_filter.mp hu).2
      have hNu_inv : ∀ w ∈ G.neighborFinset u, x.toEquiv w ∈ G.neighborFinset u := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        have h1 := x.map_rel_iff.mpr hw
        rwa [hxu] at h1
      have hdeg_mod : (G.neighborFinset u ∩ Fix x).card % 5 = 2 := by
        have h := prime_order_invariant_mod hσ5 (G.neighborFinset u) hNu_inv
        have heq : (G.neighborFinset u).filter (fun w => x.toEquiv w = w) =
            G.neighborFinset u ∩ Fix x := by
          ext w; simp [Fix]
        rw [heq, card_neighborFinset_eq_degree, hG.regular u] at h
        exact h
      omega
    obtain ⟨d, hd2, hM⟩ := geodesicallyClosed_minDeg_ge_two_isMoore hG hneF
      (fix_isGeodesicallyClosed hG x) hF_deg
    have hcard_d : (Fix x).card = d ^ 2 + 1 := by
      simpa using hM.card_eq
    rw [h10] at hcard_d
    have hd3 : d = 3 := by nlinarith
    obtain ⟨u, hu⟩ := hneF
    have hxu : x u = u := (Finset.mem_filter.mp hu).2
    have hNu_inv : ∀ w ∈ G.neighborFinset u, x.toEquiv w ∈ G.neighborFinset u := by
      intro w hw
      rw [mem_neighborFinset] at hw ⊢
      have h1 := x.map_rel_iff.mpr hw
      rwa [hxu] at h1
    have hdeg_mod : (G.neighborFinset u ∩ Fix x).card % 5 = 2 := by
      have h := prime_order_invariant_mod hσ5 (G.neighborFinset u) hNu_inv
      have heq : (G.neighborFinset u).filter (fun w => x.toEquiv w = w) =
          G.neighborFinset u ∩ Fix x := by
        ext w; simp [Fix]
      rw [heq, card_neighborFinset_eq_degree, hG.regular u] at h
      exact h
    have hdeg3 : (G.neighborFinset u ∩ Fix x).card = 3 := by
      have hreg := hM.regular ⟨u, hu⟩
      rw [← card_neighborFinset_eq_degree, hd3] at hreg
      have hbij : ((G.induce (Fix x : Set V)).neighborFinset ⟨u, hu⟩).card =
          (G.neighborFinset u ∩ Fix x).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          rw [mem_neighborFinset] at hw
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w.1).mpr hw, w.2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          exact ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1),
            rfl⟩
      omega
    omega
  · exact Or.inr (Or.inr h50)
  · change (Fix x).card < 3250 at hlt3250; omega

/-- Helper: commuting elements `x, y` satisfy `(x * y) ^ n = x ^ n * y ^ n`. -/
private theorem comm_mul_pow {α : Type*} [Monoid α] {x y : α} (hcomm : x * y = y * x) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n := by
  have hyn : ∀ k : ℕ, y ^ k * x = x * y ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ihm =>
      calc y ^ (m + 1) * x = y ^ m * (y * x) := by rw [pow_succ, mul_assoc]
        _ = y ^ m * (x * y) := by rw [hcomm]
        _ = (y ^ m * x) * y := by rw [← mul_assoc]
        _ = (x * y ^ m) * y := by rw [ihm]
        _ = x * y ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
  induction n with
  | zero => simp
  | succ n ihn =>
    calc (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ (x * y) n
      _ = (x ^ n * y ^ n) * (x * y) := by rw [ihn]
      _ = x ^ n * ((y ^ n * x) * y) := by simp [mul_assoc]
      _ = x ^ n * ((x * y ^ n) * y) := by rw [hyn n]
      _ = (x ^ n * x) * (y ^ n * y) := by simp [mul_assoc]
      _ = x ^ (n + 1) * y ^ (n + 1) := by rw [← pow_succ, ← pow_succ]

/-- **`C_15` Fixed-Point Collapse & Spectral Bounds for Every `IsMoore57 G` (No Assumption on `Aut(G)`):**
If `x, y : G ≃g G` commute with `orderOf x = 5` and `orderOf y = 3`, then:
- `a_0(x) = 0`, `a_0(y) = 10`, `a_0(x * y) = 0`,
- `orderOf (x * y) = 15`,
- `a_1(x) ≤ 500` and `a_1(x * y) ≤ 500`. -/
theorem c15_fixed_point_collapse {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : G ≃g G) (hx : orderOf x = 5) (hy : orderOf y = 3)
    (hcomm : x * y = y * x) :
    a0 x = 0 ∧ a0 y = 10 ∧ a0 (x * y) = 0 ∧ orderOf (x * y) = 15 ∧
    a1 G x ≤ 500 ∧ a1 G (x * y) ≤ 500 := by
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hσ3 : y.toEquiv ^ 3 = 1 := by rw [← iso_pow_toEquiv y 3, hy3]; rfl
  have hσ5 : x.toEquiv ^ 5 = 1 := by rw [← iso_pow_toEquiv x 5, hx5]; rfl
  have ha0y : a0 y = 10 := (order3_fix_card_10_a1_0 hG y hy).1
  -- `Fix (x * y) = Fix x ∩ Fix y`.
  have hFix_eq : Fix (x * y) = Fix x ∩ Fix y := by
    ext v
    simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hxyv
      have hpow : ∀ k : ℕ, ((x * y) ^ k) v = v := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ']
          change (x * y) (((x * y) ^ k) v) = v
          rw [ihk, hxyv]
      have hx3v : (x ^ 3) v = v := by
        have h := hpow 3
        rw [comm_mul_pow hcomm 3, hy3, mul_one] at h
        exact h
      have hxv : x v = v := by
        have hx6 : x ^ 6 = x := by
          calc x ^ 6 = x * x ^ 5 := by rw [← pow_succ']
            _ = x := by rw [hx5, mul_one]
        have h6 : (x ^ 6) v = v := by
          have : x ^ 6 = x ^ 3 * x ^ 3 := by rw [← pow_add]
          rw [this]
          change (x ^ 3) ((x ^ 3) v) = v
          rw [hx3v, hx3v]
        rwa [hx6] at h6
      have hyv : y v = v := by
        have h1 : x (y v) = x v := by
          change (x * y) v = x v
          rw [hxyv, hxv]
        exact x.injective h1
      exact ⟨hxv, hyv⟩
    · rintro ⟨hxv, hyv⟩
      change x (y v) = v
      rw [hyv, hxv]
  -- `x` preserves `Fix y` and `y` preserves `Fix x`.
  have hx_pres_y : ∀ v ∈ Fix y, x.toEquiv v ∈ Fix y := by
    intro v hv
    have hyv : y v = v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := congrArg (fun φ : G ≃g G => φ v) hcomm.symm
    change y (x v) = x (y v) at h
    change y (x v) = x v
    rw [h, hyv]
  have hy_pres_x : ∀ v ∈ Fix x, y.toEquiv v ∈ Fix x := by
    intro v hv
    have hxv : x v = v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := congrArg (fun φ : G ≃g G => φ v) hcomm
    change x (y v) = y (x v) at h
    change x (y v) = y v
    rw [h, hxv]
  have hmod5_g : a0 (x * y) % 5 = 0 := by
    have h := prime_order_invariant_mod hσ5 (Fix y) hx_pres_y
    have heq : (Fix y).filter (fun v => x.toEquiv v = v) = Fix (x * y) := by
      rw [hFix_eq]; ext v; simp [Fix, and_comm]
    rw [heq] at h
    change a0 (x * y) % 5 = a0 y % 5 at h
    rw [ha0y] at h
    exact h
  have hmod3_g : a0 (x * y) % 3 = a0 x % 3 := by
    have h := prime_order_invariant_mod hσ3 (Fix x) hy_pres_x
    have heq : (Fix x).filter (fun v => y.toEquiv v = v) = Fix (x * y) := by
      rw [hFix_eq]; ext v; simp [Fix]
    rw [heq] at h
    exact h
  have hle10 : a0 (x * y) ≤ 10 := by
    have hsub : Fix (x * y) ⊆ Fix y := by rw [hFix_eq]; exact Finset.inter_subset_right
    have hc := Finset.card_le_card hsub
    change a0 (x * y) ≤ a0 y at hc
    omega
  -- Every vertex in `Fix y` (`10` vertices) has exact degree `3` inside `Fix y`.
  have hFy_deg3 : ∀ u ∈ Fix y, (G.neighborFinset u ∩ Fix y).card = 3 := by
    have hFy_ne : (Fix y).Nonempty := Finset.card_pos.mp (by change 0 < a0 y; omega)
    have hFy_ge2 : ∀ u ∈ Fix y, 2 ≤ (G.neighborFinset u ∩ Fix y).card := by
      intro u hu
      have hyu : y u = u := (Finset.mem_filter.mp hu).2
      have hNu_inv : ∀ w ∈ G.neighborFinset u, y.toEquiv w ∈ G.neighborFinset u := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        have h1 := y.map_rel_iff.mpr hw
        rwa [hyu] at h1
      have hmod := prime_order_invariant_mod hσ3 (G.neighborFinset u) hNu_inv
      have heq : (G.neighborFinset u).filter (fun w => y.toEquiv w = w) =
          G.neighborFinset u ∩ Fix y := by ext w; simp [Fix]
      rw [heq, card_neighborFinset_eq_degree, hG.regular u] at hmod
      have hpos : 0 < (G.neighborFinset u ∩ Fix y).card := by
        have her : 0 < ((Fix y).erase u).card := by
          rw [Finset.card_erase_of_mem hu]; change 0 < a0 y - 1; omega
        obtain ⟨w, hw_er⟩ := Finset.card_pos.mp her
        have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
        have hwF : w ∈ Fix y := (Finset.mem_erase.mp hw_er).2
        by_cases hadj : G.Adj u w
        · exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr hadj, hwF⟩⟩
        · obtain ⟨z, hzF, huz, _⟩ := fix_isGeodesicallyClosed hG y u hu w hwF hwu.symm hadj
          exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u z).mpr huz, hzF⟩⟩
      omega
    obtain ⟨d, hd2, hM⟩ := geodesicallyClosed_minDeg_ge_two_isMoore hG hFy_ne
      (fix_isGeodesicallyClosed hG y) hFy_ge2
    have hcard_d : (Fix y).card = d ^ 2 + 1 := by
      simpa using hM.card_eq
    have hd3 : d = 3 := by change a0 y = d ^ 2 + 1 at hcard_d; rw [ha0y] at hcard_d; nlinarith
    intro u hu
    have hreg := hM.regular ⟨u, hu⟩
    rw [← card_neighborFinset_eq_degree, hd3] at hreg
    have hbij : ((G.induce (Fix y : Set V)).neighborFinset ⟨u, hu⟩).card =
        (G.neighborFinset u ∩ Fix y).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w.1).mpr hw, w.2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1),
          rfl⟩
    omega
  -- Rule out `a0 (x * y) = 5` by handshaking (`5 * 3 = 15` is odd!).
  have hne5 : a0 (x * y) ≠ 5 := by
    intro h5
    have hdeg3 : ∀ u ∈ Fix (x * y), (G.neighborFinset u ∩ Fix (x * y)).card = 3 := by
      intro u hu
      have hu' := Finset.mem_inter.mp (hFix_eq ▸ hu)
      have hxu : x u = u := (Finset.mem_filter.mp hu'.1).2
      let S := G.neighborFinset u ∩ Fix y
      have hS_card : S.card = 3 := hFy_deg3 u hu'.2
      have hS_inv : ∀ w ∈ S, x.toEquiv w ∈ S := by
        intro w hw
        have hw' := Finset.mem_inter.mp hw
        refine Finset.mem_inter.mpr ⟨?_, hx_pres_y w hw'.2⟩
        rw [mem_neighborFinset]
        have h1 := x.map_rel_iff.mpr ((mem_neighborFinset G u w).mp hw'.1)
        rwa [hxu] at h1
      have hdvd := prime_order_invariant_dvd hσ5 S hS_inv
      have hle3 : (S.filter (fun w => x.toEquiv w ≠ w)).card ≤ 3 :=
        hS_card ▸ Finset.card_filter_le S _
      have hzero : (S.filter (fun w => x.toEquiv w ≠ w)).card = 0 := by
        obtain ⟨k, hk⟩ := hdvd; omega
      have hsub : S ⊆ Fix (x * y) := by
        intro w hw
        rw [hFix_eq]
        refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hw).2⟩
        by_contra hnot
        have hne : x.toEquiv w ≠ w := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
        have hpos : 0 < (S.filter (fun w => x.toEquiv w ≠ w)).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hne⟩⟩
        omega
      have heq : G.neighborFinset u ∩ Fix (x * y) = S := by
        ext w
        simp only [S, Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (Finset.mem_inter.mp (hFix_eq ▸ h2)).2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hsub (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩
      rw [heq, hS_card]
    have hdir : directedEdgesIn G (Fix (x * y)) = 15 := by
      unfold directedEdgesIn
      rw [Finset.sum_congr rfl hdeg3, Finset.sum_const, smul_eq_mul]
      change a0 (x * y) * 3 = 15
      rw [h5]
    obtain ⟨m, hm⟩ := even_directedEdgesIn G (Fix (x * y))
    omega
  have ha0x : a0 x = 0 := by
    rcases order5_fix_card_cases hG x hx with h0 | h5 | h50
    · exact h0
    · omega
    · omega
  have ha0g : a0 (x * y) = 0 := by
    have hsub : Fix (x * y) ⊆ Fix x := by rw [hFix_eq]; exact Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    change a0 (x * y) ≤ a0 x at hc
    omega
  -- Compute `orderOf (x * y) = 15`.
  have hord15 : orderOf (x * y) = 15 := by
    have hpow15 : (x * y) ^ 15 = 1 := by
      rw [comm_mul_pow hcomm 15]
      have hx15 : x ^ 15 = 1 := by
        calc x ^ 15 = (x ^ 5) ^ 3 := by rw [← pow_mul]
          _ = 1 := by rw [hx5, one_pow]
      have hy15 : y ^ 15 = 1 := by
        calc y ^ 15 = (y ^ 3) ^ 5 := by rw [← pow_mul]
          _ = 1 := by rw [hy3, one_pow]
      rw [hx15, hy15, mul_one]
    have hdvd15 : orderOf (x * y) ∣ 15 := orderOf_dvd_of_pow_eq_one hpow15
    have hpos : 0 < orderOf (x * y) := orderOf_pos (x * y)
    have hne1 : orderOf (x * y) ≠ 1 := by
      intro h1
      have hxy1 : x * y = 1 := orderOf_eq_one_iff.mp h1
      have hx3_1 : x ^ 3 = 1 := by
        have h := congrArg (fun φ : G ≃g G => φ ^ 3) hxy1
        rw [comm_mul_pow hcomm 3, hy3, mul_one, one_pow] at h
        exact h
      have hd := orderOf_dvd_of_pow_eq_one hx3_1
      rw [hx] at hd; omega
    have hne3 : orderOf (x * y) ≠ 3 := by
      intro h3
      have h := h3 ▸ pow_orderOf_eq_one (x * y)
      rw [comm_mul_pow hcomm 3, hy3, mul_one] at h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [hx] at hd; omega
    have hne5' : orderOf (x * y) ≠ 5 := by
      intro h5
      have h := h5 ▸ pow_orderOf_eq_one (x * y)
      rw [comm_mul_pow hcomm 5, hx5, one_mul] at h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [hy] at hd; omega
    have hle15 : orderOf (x * y) ≤ 15 := Nat.le_of_dvd (by omega) hdvd15
    obtain ⟨k, hk⟩ := hdvd15
    have hk_le : k ≤ 15 := by nlinarith
    interval_cases k <;> omega
  have ha1x : a1 G x ≤ 500 := odd_order_a1_le_500 hG x (by rw [hx]; exact ⟨2, rfl⟩)
  have ha1g : a1 G (x * y) ≤ 500 := odd_order_a1_le_500 hG (x * y) (by rw [hord15]; exact ⟨7, rfl⟩)
  exact ⟨ha0x, ha0y, ha0g, hord15, ha1x, ha1g⟩

/-- **Unconditional Elimination of Commuting Order-3 & Order-25 Subgroups (`25 ∤ 3240`):**
No order-3 automorphism `y` of `IsMoore57 G` centralizes a subgroup `P` of order `25`
(unconditionally ruling out abelian automorphism groups of orders `75`, `225`, and `375`). -/
theorem no_commuting_order3_and_order25 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (y : G ≃g G) (hy : orderOf y = 3)
    (P : Subgroup (G ≃g G)) (hcardP : Nat.card P = 25)
    (hcomm : ∀ g ∈ P, g * y = y * g) : False := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcardP' : Fintype.card P = 25 := by rwa [← Nat.card_eq_fintype_card]
  have ha0y : a0 y = 10 := (order3_fix_card_10_a1_0 hG y hy).1
  have hP_free : ∀ g ∈ P, g ≠ 1 → ∀ v : V, g v ≠ v := by
    intro g hgP hne v hgv
    have hdvd : orderOf g ∣ 25 := by
      have := Subgroup.orderOf_dvd_natCard P hgP
      rwa [hcardP] at this
    have h25 : 25 = 5 ^ 2 := by norm_num
    rw [h25] at hdvd
    obtain ⟨k, hk2, hok⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvd
    interval_cases k
    · exact hne (orderOf_eq_one_iff.mp (by simpa using hok))
    · have ha0g := (c15_fixed_point_collapse hG g y (by simpa using hok) hy (hcomm g hgP)).1
      have hpos : 0 < a0 g := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgv⟩⟩
      omega
    · have hord5 : orderOf (g ^ 5) = 5 := by rw [orderOf_pow, hok]; decide
      have hcomm5 : g ^ 5 * y = y * g ^ 5 := by
        have hgy := hcomm g hgP
        have hp : ∀ n : ℕ, g ^ n * y = y * g ^ n := fun n => by
          induction n with
          | zero => simp
          | succ n ihn =>
            calc g ^ (n + 1) * y = g ^ n * (g * y) := by rw [pow_succ, mul_assoc]
              _ = g ^ n * (y * g) := by rw [hgy]
              _ = (g ^ n * y) * g := by rw [← mul_assoc]
              _ = (y * g ^ n) * g := by rw [ihn]
              _ = y * g ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
        exact hp 5
      have ha0g5 := (c15_fixed_point_collapse hG (g ^ 5) y hord5 hy hcomm5).1
      have hg5v : (g ^ 5) v = v := by
        have hp : ∀ n : ℕ, (g ^ n) v = v := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [pow_succ']; change g ((g ^ n) v) = v; rw [ihn, hgv]
        exact hp 5
      have hpos : 0 < a0 (g ^ 5) := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hg5v⟩⟩
      omega
  let S : Finset V := (Fix y)ᶜ
  have hS_card : S.card = 3240 := by
    have h := Finset.card_add_card_compl (Fix y)
    change a0 y + S.card = Fintype.card V at h
    rw [ha0y, hG.card_eq] at h
    omega
  have hP_pres_S : ∀ g ∈ P, ∀ v ∈ S, g v ∈ S := by
    intro g hgP v hvS
    rw [Finset.mem_compl] at hvS ⊢
    intro hgvF
    apply hvS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have h1 : y (g v) = g v := (Finset.mem_filter.mp hgvF).2
    have hc := congrArg (fun φ : G ≃g G => φ v) (hcomm g hgP).symm
    change y (g v) = g (y v) at hc
    rw [hc] at h1
    exact g.injective h1
  let orb : V → Finset V := fun u => Finset.univ.image (fun g : P => g.1 u)
  have h25_dvd : 25 ∣ S.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := S) (t := S.image orb)
      (fun u hu => Finset.mem_image_of_mem orb hu)
    rw [hsum]
    refine Finset.dvd_sum fun O hO => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hO
    have hfib_eq : S.filter (fun z => orb z = orb u) = orb u := by
      ext z
      simp only [Finset.mem_filter, orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩
        have hz : z ∈ Finset.univ.image (fun g : P => g.1 z) :=
          Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
        rw [hEq] at hz
        obtain ⟨g, _, hgz⟩ := Finset.mem_image.mp hz
        exact ⟨g, hgz⟩
      · rintro ⟨g, rfl⟩
        refine ⟨hP_pres_S g.1 g.2 u hu, ?_⟩
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
        · rintro ⟨h, rfl⟩; exact ⟨h * g, rfl⟩
        · rintro ⟨h, rfl⟩
          refine ⟨h * g⁻¹, ?_⟩
          change h.1 ((g.1⁻¹ * g.1) u) = h.1 u
          rw [inv_mul_cancel]; rfl
    rw [hfib_eq]
    have hinj : Function.Injective (fun g : P => g.1 u) := by
      intro g₁ g₂ heq
      by_contra hne
      have hprod_ne : g₁.1⁻¹ * g₂.1 ≠ 1 := fun h => hne (Subtype.ext (by
        calc g₁.1 = g₁.1 * 1 := (mul_one _).symm
          _ = g₁.1 * (g₁.1⁻¹ * g₂.1) := by rw [h]
          _ = g₂.1 := by rw [← mul_assoc, mul_inv_cancel, one_mul]))
      have hprod_mem : g₁.1⁻¹ * g₂.1 ∈ P := P.mul_mem (P.inv_mem g₁.2) g₂.2
      apply hP_free _ hprod_mem hprod_ne u
      change g₁.1⁻¹ (g₂.1 u) = u
      dsimp only at heq
      rw [← heq]
      change (g₁.1⁻¹ * g₁.1) u = u
      rw [inv_mul_cancel]; rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardP']
  rw [hS_card] at h25_dvd
  omega

/-- **Unconditional Elimination of `C_65` (Classical Baseline Recovery):**
No order-5 automorphism `x` of `IsMoore57 G` commutes with an order-13 automorphism `z`
(since `Fix z = ∅` forces `13 ∣ a_1(x)`, whereas `a_1(x) ≡ 50 [MOD 75]` and `a_1(x) ≤ 500`). -/
theorem no_commuting_order5_and_order13 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x z : G ≃g G) (hx : orderOf x = 5) (hz : orderOf z = 13)
    (hcomm : x * z = z * x) : False := by
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz13 : z ^ 13 = 1 := hz ▸ pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hz; omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hσ13 : z.toEquiv ^ 13 = 1 := by rw [← iso_pow_toEquiv z 13, hz13]; rfl
  -- Step 1: `a0 z = 0`.
  have ha0z : a0 z = 0 := by
    have hmod13 : a0 z % 13 = 0 := by
      have h := prime_order_invariant_mod hσ13 Finset.univ (fun _ _ => Finset.mem_univ _)
      simpa [a0, Fix, Finset.card_univ, hG.card_eq] using h
    rcases Nat.eq_zero_or_pos (a0 z) with h0 | hpos
    · exact h0
    have hneF : (Fix z).Nonempty := Finset.card_pos.mp hpos
    have hlt3250 : a0 z < 3250 := by
      have hex : ∃ u : V, z u ≠ u := by
        by_contra hall; push Not at hall; exact hz_ne1 (by ext u; exact hall u)
      obtain ⟨u, hu⟩ := hex
      have hnot : u ∉ Fix z := fun hm => hu (Finset.mem_filter.mp hm).2
      have hss : Fix z ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq => hnot (by rw [heq]; exact Finset.mem_univ u)
      have hlt := Finset.card_lt_card hss
      rwa [Finset.card_univ, hG.card_eq] at hlt
    rcases geodesicallyClosed_classification hG hneF (fix_isGeodesicallyClosed hG z) with
      h1 | ⟨c, hcF, hge2, hcstar⟩ | h5 | h10 | h50 | h3250
    · change (Fix z).card % 13 = 0 at hmod13; omega
    · exact False.elim (prime_order_fix_not_star hG z hz13 (by decide) c hcF hge2 hcstar)
    · change (Fix z).card % 13 = 0 at hmod13; omega
    · change (Fix z).card % 13 = 0 at hmod13; omega
    · change (Fix z).card % 13 = 0 at hmod13; omega
    · change (Fix z).card < 3250 at hlt3250; omega
  have hz_nofix : ∀ v : V, z.toEquiv v ≠ v := by
    intro v hv
    have hpos : 0 < a0 z := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    omega
  -- Step 2: `13 ∣ a0 x`, forcing `a0 x = 0`.
  have ha0x : a0 x = 0 := by
    have hz_pres_x : ∀ v ∈ Fix x, z.toEquiv v ∈ Fix x := by
      intro v hv
      have hxv : x v = v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hc := congrArg (fun φ : G ≃g G => φ v) hcomm
      change x (z v) = z (x v) at hc
      change x (z v) = z v
      rw [hc, hxv]
    have hdvd := prime_order_invariant_dvd hσ13 (Fix x) hz_pres_x
    have heq : (Fix x).filter (fun v => z.toEquiv v ≠ v) = Fix x :=
      Finset.filter_eq_self.mpr (fun v _ => hz_nofix v)
    rw [heq] at hdvd
    change 13 ∣ a0 x at hdvd
    rcases order5_fix_card_cases hG x hx with h0 | h5 | h50
    · exact h0
    · rw [h5] at hdvd; omega
    · rw [h50] at hdvd; omega
  -- Step 3: `13 ∣ a1 G x`.
  have h13_dvd_a1 : 13 ∣ a1 G x := by
    have hz_pres_disp : ∀ v ∈ dispSet G x 1, z.toEquiv v ∈ dispSet G x 1 := by
      intro v hv
      have hadj : G.Adj v (x v) := by simpa [dispSet] using (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : G.Adj (z v) (z (x v)) := z.map_rel_iff.mpr hadj
      have hc := congrArg (fun φ : G ≃g G => φ v) hcomm.symm
      change z (x v) = x (z v) at hc
      simpa [hc] using h1
    have hdvd := prime_order_invariant_dvd hσ13 (dispSet G x 1) hz_pres_disp
    have heq : (dispSet G x 1).filter (fun v => z.toEquiv v ≠ v) = dispSet G x 1 :=
      Finset.filter_eq_self.mpr (fun v _ => hz_nofix v)
    rw [heq] at hdvd
    exact hdvd
  -- Step 4: `a1 G x ≤ 500` and `a1 G x % 75 = 50` (via `prime_order_splitting_data` on `V_7`).
  have ha1_le : a1 G x ≤ 500 := odd_order_a1_le_500 hG x (by rw [hx]; exact ⟨2, rfl⟩)
  let V7 := LinearMap.range (E7 G).toLin'
  have hV7_inv : ∀ v ∈ V7, (permMatrix x).toLin' v ∈ V7 := by
    rintro v ⟨w, rfl⟩
    refine ⟨(permMatrix x).toLin' w, ?_⟩
    calc (E7 G).toLin' ((permMatrix x).toLin' w) = ((E7 G).toLin'.comp (permMatrix x).toLin') w := rfl
      _ = (E7 G * permMatrix x).toLin' w := by rw [← Matrix.toLin'_mul]
      _ = (permMatrix x * E7 G).toLin' w := by rw [permMatrix_comm_E7]
      _ = (permMatrix x).toLin' ((E7 G).toLin' w) := by rw [Matrix.toLin'_mul]; rfl
  let T7 : Module.End ℚ V7 := (permMatrix x).toLin'.restrict hV7_inv
  have hT7_pow : ∀ k (y : V7), (((T7 ^ k) y : V7) : V → ℚ) = ((permMatrix (x ^ k)).toLin') (y : V → ℚ) := by
    intro k y; induction k with
    | zero => simp [permMatrix_one]
    | succ k ihk =>
      rw [pow_succ', Module.End.mul_apply]
      change (permMatrix x).toLin' (((T7 ^ k) y : V7) : V → ℚ) = _
      rw [ihk, permMatrix_pow, permMatrix_pow, pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply]
  have hT7_5 : T7 ^ 5 = 1 := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    rw [hT7_pow 5 ⟨v, hv⟩, hx5, permMatrix_one]; simp
  obtain ⟨m₀, m₁, hm₀, hm₁, htr1, _, _⟩ := prime_order_splitting_data T7 hT7_5
  have hdim_split : Module.finrank ℚ V7 = m₀ + m₁ * (5 - 1) := by
    have hP1 : Polynomial.aeval T7 (Polynomial.X - 1 : Polynomial ℚ) = T7 - 1 := by simp
    have hPp : Polynomial.aeval T7 (Polynomial.cyclotomic 5 ℚ) = ∑ i ∈ Finset.range 5, T7 ^ i := by
      rw [Polynomial.cyclotomic_prime, map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hprod : (Polynomial.X - 1 : Polynomial ℚ) * Polynomial.cyclotomic 5 ℚ =
        Polynomial.X ^ 5 - 1 := by
      rw [mul_comm, Polynomial.cyclotomic_prime_mul_X_sub_one]
    have hann : Polynomial.aeval T7 ((Polynomial.X - 1 : Polynomial ℚ) * Polynomial.cyclotomic 5 ℚ) = 0 := by
      rw [hprod, map_sub, map_pow, Polynomial.aeval_X, map_one, hT7_5, sub_self]
    have hcop : IsCoprime (Polynomial.X - 1 : Polynomial ℚ) (Polynomial.cyclotomic 5 ℚ) := by
      have hX1_irr : Irreducible (Polynomial.X - 1 : Polynomial ℚ) :=
        Polynomial.irreducible_X_sub_C 1
      refine hX1_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have heval0 : (Polynomial.cyclotomic 5 ℚ).eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.eval_one_cyclotomic_prime] at heval0
      norm_num at heval0
    obtain ⟨_, hdim_sum, _⟩ := coprime_ker_splitting T7 hcop hann
    rw [hP1, hPp, hm₀, hm₁] at hdim_sum
    exact hdim_sum
  have hdim_V7 : Module.finrank ℚ V7 = 1729 := by
    have hidemp : IsIdempotentElem (E7 G).toLin' := by
      show (E7 G).toLin'.comp (E7 G).toLin' = (E7 G).toLin'
      rw [← Matrix.toLin'_mul, E7_sq hG]
    have htr := ((LinearMap.isProj_range_iff_isIdempotentElem (E7 G).toLin').mpr hidemp).trace
    rw [Matrix.trace_toLin'_eq, trace_E7 hG] at htr
    exact_mod_cast htr.symm
  have htr_x : (permMatrix x * E7 G).trace = LinearMap.trace ℚ V7 T7 :=
    trace_mul_idemp_eq_trace_restrict (E7_sq hG) (permMatrix_comm_E7 x)
  have htr_eq := trace_perm_E7 hG x
  rw [htr_x, htr1, ha0x] at htr_eq
  have hrel : (a1 G x : ℚ) + 75 * (m₁ : ℚ) = 26000 := by
    have hdm : (m₀ : ℚ) + 4 * (m₁ : ℚ) = 1729 := by
      have : m₀ + 4 * m₁ = 1729 := by omega
      exact_mod_cast this
    push_cast at htr_eq
    linarith
  have hnat : a1 G x + 75 * m₁ = 26000 := by exact_mod_cast hrel
  obtain ⟨q13, hq13⟩ := h13_dvd_a1
  omega

end AutomorphismObstructions

private def c15List24 : List (ℕ × ℕ) := [
  (50, 5), (50, 230), (50, 455), (50, 680),
  (125, 80), (125, 305), (125, 530), (125, 755),
  (200, 155), (200, 380), (200, 605),
  (275, 5), (275, 230), (275, 455), (275, 680),
  (350, 80), (350, 305), (350, 530),
  (425, 155), (425, 380), (425, 605),
  (500, 5), (500, 230), (500, 455)
]

private def c15List17 : List (ℕ × ℕ) := [
  (50, 5), (50, 230), (50, 455),
  (125, 80), (125, 305),
  (200, 155), (200, 380),
  (275, 5), (275, 230), (275, 455),
  (350, 80), (350, 305),
  (425, 155), (425, 380),
  (500, 5), (500, 230), (500, 455)
]

private theorem c15SchurAdmissible_of_params {tx kg : ℕ} (htx : tx ≤ 6)
    (hbd : 2 * kg + 5 * tx ≤ 105) {q : ℤ} (hq : (kg : ℤ) = 5 * (tx : ℤ) + 15 * q) :
    c15SchurAdmissible (50 + 75 * tx) (5 + 15 * kg) := by
  refine ⟨by omega, tx, rfl,
    5 * (tx : ℤ) - 1, -5 * (tx : ℤ), (kg : ℤ) - 4, 3 - (kg : ℤ),
    by omega, by omega, by omega, by omega,
    ⟨113 + 4 * (tx : ℤ) + 8 * q, by omega⟩, by omega,
    ⟨116 - (tx : ℤ) - 2 * q, by omega⟩, by omega,
    ⟨116 - 4 * q, by omega⟩, by omega,
    ⟨115 + q, by omega⟩, by omega,
    ⟨104 - 4 * (tx : ℤ) - 8 * q, by omega⟩, by omega,
    ⟨102 + (tx : ℤ) + 2 * q, by omega⟩, by omega,
    ⟨100 + 4 * q, by omega⟩, by omega,
    ⟨101 - q, by omega⟩, by omega,
    3 + 5 * tx, kg, by omega, rfl, by omega⟩

/-- **`C_15` `E_7 ⪰ 0` Spectral Cut (`24 → 17`):**
Exactly `24` displacement pairs `(a_1(5), a_1(15))` satisfy `c15SchurAdmissible` (Schur
character integrality + abelian orbit-disjointness with `a_1(5) ≤ 500`), and imposing the
proved odd-order `E_7 ⪰ 0` bound `a_1(15) ≤ 500` (`odd_order_a1_le_500`) eliminates `7` pairs
and leaves exactly `17`. -/
theorem c15_e7_cut_24_to_17 :
    ∃ (S24 S17 : Finset (ℕ × ℕ)),
      S24.card = 24 ∧
      S17.card = 17 ∧
      (∀ p : ℕ × ℕ, c15SchurAdmissible p.1 p.2 ↔ p ∈ S24) ∧
      (∀ p : ℕ × ℕ, (c15SchurAdmissible p.1 p.2 ∧ p.2 ≤ 500) ↔ p ∈ S17) := by
  have hnd24 : c15List24.Nodup := by decide
  have hnd17 : c15List17.Nodup := by decide
  let S24 : Finset (ℕ × ℕ) := ⟨(c15List24 : Multiset (ℕ × ℕ)), Multiset.coe_nodup.mpr hnd24⟩
  let S17 : Finset (ℕ × ℕ) := ⟨(c15List17 : Multiset (ℕ × ℕ)), Multiset.coe_nodup.mpr hnd17⟩
  have hcard24 : S24.card = 24 := by
    simp only [S24, Finset.card_mk, Multiset.card_coe]; rfl
  have hcard17 : S17.card = 17 := by
    simp only [S17, Finset.card_mk, Multiset.card_coe]; rfl
  have hmem_ok : ∀ p ∈ c15List24,
      50 ≤ p.1 ∧ p.1 ≤ 500 ∧ (p.1 - 50) % 75 = 0 ∧
      5 ≤ p.2 ∧ (p.2 - 5) % 15 = 0 ∧
      2 * ((p.2 - 5) / 15) + 5 * ((p.1 - 50) / 75) ≤ 105 ∧
      (15 : ℤ) ∣ (((p.2 - 5) / 15 : ℕ) : ℤ) - 5 * (((p.1 - 50) / 75 : ℕ) : ℤ) := by
    decide
  have h17_mem : ∀ p ∈ c15List24, (p ∈ c15List17 ↔ p.2 ≤ 500) := by decide
  have h17_sub : ∀ p ∈ c15List17, p ∈ c15List24 := by decide
  have h24_iff : ∀ p : ℕ × ℕ, c15SchurAdmissible p.1 p.2 ↔ p ∈ S24 := by
    rintro ⟨a1x, a1g⟩
    constructor
    · rintro ⟨hle500, tx, htx, c7x, cm8x, c7g, cm8g, h1, h2, h3, h4,
        _, _, _, _, _, _, hdiv, _, _, _, _, _, _, _, _, _, kx, kg, hkx, hkg, horb⟩
      obtain ⟨q, hq⟩ := hdiv
      have htx_le : tx ≤ 6 := by omega
      have hkg_mod : (kg : ℤ) % 15 = (5 * (tx : ℤ)) % 15 := by omega
      have hkg_le : 2 * kg + 5 * tx ≤ 105 := by omega
      simp only [S24, Finset.mem_mk, Multiset.mem_coe]
      dsimp only at htx hkg
      rw [htx, hkg]
      clear * - htx_le hkg_mod hkg_le
      interval_cases tx
      · have : kg = 0 ∨ kg = 15 ∨ kg = 30 ∨ kg = 45 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · have : kg = 5 ∨ kg = 20 ∨ kg = 35 ∨ kg = 50 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · have : kg = 10 ∨ kg = 25 ∨ kg = 40 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have : kg = 0 ∨ kg = 15 ∨ kg = 30 ∨ kg = 45 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · have : kg = 5 ∨ kg = 20 ∨ kg = 35 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have : kg = 10 ∨ kg = 25 ∨ kg = 40 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have : kg = 0 ∨ kg = 15 ∨ kg = 30 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    · intro hmem
      have hmemL : (a1x, a1g) ∈ c15List24 := by
        simpa [S24, Finset.mem_mk, Multiset.mem_coe] using hmem
      obtain ⟨h50, h500, hmod75, h5, hmod15, hbd, ⟨q, hq⟩⟩ := hmem_ok (a1x, a1g) hmemL
      have ha1x_eq : a1x = 50 + 75 * ((a1x - 50) / 75) := by omega
      have ha1g_eq : a1g = 5 + 15 * ((a1g - 5) / 15) := by omega
      rw [ha1x_eq, ha1g_eq]
      exact c15SchurAdmissible_of_params (by omega) hbd (q := q) (by omega)
  refine ⟨S24, S17, hcard24, hcard17, h24_iff, fun p => ?_⟩
  rw [h24_iff p]
  simp only [S24, S17, Finset.mem_mk, Multiset.mem_coe]
  exact ⟨fun ⟨h24, hle⟩ => (h17_mem p h24).mpr hle,
    fun h17 => ⟨h17_sub p h17, (h17_mem p (h17_sub p h17)).mp h17⟩⟩

/-! ## Section 4: Strengthened Petersen Witness, `9`-Coloring `1`-Regularity, & Exact Gauge Stabilizer -/

section StrengthenedUpgrades

private theorem petersen_bose_mesner_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ) :
    (a₁ • (1 : Matrix (Fin 10) (Fin 10) ℚ) + b₁ • adjQ Petersen + c₁ • allOnes (Fin 10)) *
        (a₂ • (1 : Matrix (Fin 10) (Fin 10) ℚ) + b₂ • adjQ Petersen + c₂ • allOnes (Fin 10)) =
      (a₁ * a₂ + 2 * b₁ * b₂) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
        (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • adjQ Petersen +
        (a₁ * c₂ + c₁ * a₂ + 3 * b₁ * c₂ + 3 * c₁ * b₂ + b₁ * b₂ + 10 * c₁ * c₂) •
          allOnes (Fin 10) := by
  have hAA : adjQ Petersen * adjQ Petersen =
      (2 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) - adjQ Petersen + allOnes (Fin 10) := by
    have h := IsMooreGraph.adjQ_sq petersen_isMooreGraph
    ext u v
    have huv := congrFun (congrFun h u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
    push_cast at huv
    linarith
  have hAJ : adjQ Petersen * allOnes (Fin 10) = (3 : ℚ) • allOnes (Fin 10) :=
    adjQ_mul_allOnes petersen_isMooreGraph.regular
  have hJA : allOnes (Fin 10) * adjQ Petersen = (3 : ℚ) • allOnes (Fin 10) :=
    allOnes_mul_adjQ petersen_isMooreGraph.regular
  have hJJ : allOnes (Fin 10) * allOnes (Fin 10) = (10 : ℚ) • allOnes (Fin 10) := by
    rw [allOnes_mul_allOnes, Fintype.card_fin]
    norm_num
  ext u v
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hAA, hAJ, hJA, hJJ, smul_add, smul_sub, smul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Petersen Graph `p = 3, 5` Brauer Trace–Rank Failure Counterexamples (Strengthened):**
There exists a degree-3 Moore graph `G` on `Fin 10` (the Petersen graph) admitting:
1. an automorphism `g3` of exact order `3` with spectral idempotent `E_1` (`E_1^2 = E_1`,
   not `ℤ_3`-integral) having `a_0(g3) = 1`, `a_1(g3) = 0`, and `tr(P_{g3} E_1) = -1 < 0`;
2. an automorphism `g5` of exact order `5` with spectral idempotent `E_{-2}` (`E_{-2}^2 = E_{-2}`,
   not `ℤ_5`-integral) having `a_0(g5) = 0`, `a_1(g5) = 5`, and `tr(P_{g5} E_{-2}) = -1 < 0`. -/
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
  have hE1_sq : petersenE1 * petersenE1 = petersenE1 := by
    have hlin : petersenE1 = (4 / 6 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
        (2 / 6 : ℚ) • adjQ Petersen + (-1 / 6 : ℚ) • allOnes (Fin 10) := by
      ext u v; simp only [petersenE1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [hlin, petersen_bose_mesner_mul]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hEm2_sq : petersenEm2 * petersenEm2 = petersenEm2 := by
    have hlin : petersenEm2 = (5 / 15 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
        (-5 / 15 : ℚ) • adjQ Petersen + (1 / 15 : ℚ) • allOnes (Fin 10) := by
      ext u v; simp only [petersenEm2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [hlin, petersen_bose_mesner_mul]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hord3 : orderOf petersenAut3 = 3 := by
    have hpow : petersenAut3 ^ 3 = 1 := by
      have h3 : petersenAut3 ^ 3 = petersenAut3 * (petersenAut3 * petersenAut3) := by
        rw [pow_succ', pow_succ', pow_one]
      rw [h3]
      ext v
      change (petersenAut3Fun (petersenAut3Fun (petersenAut3Fun v))).val = v.val
      revert v; decide
    have hne1 : petersenAut3 ≠ 1 := by
      intro h
      have h1 : petersenAut3Fun 1 = 1 := congrArg (fun φ : Petersen ≃g Petersen => φ 1) h
      exact absurd h1 (by decide)
    have hdvd : orderOf petersenAut3 ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf petersenAut3 := orderOf_pos petersenAut3
    have hne : orderOf petersenAut3 ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf petersenAut3 ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk_le : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  have hord5 : orderOf petersenAut5 = 5 := by
    have hpow : petersenAut5 ^ 5 = 1 := by
      have h5 : petersenAut5 ^ 5 =
          petersenAut5 * (petersenAut5 * (petersenAut5 * (petersenAut5 * petersenAut5))) := by
        rw [pow_succ', pow_succ', pow_succ', pow_succ', pow_one]
      rw [h5]
      ext v
      change (petersenAut5Fun (petersenAut5Fun (petersenAut5Fun (petersenAut5Fun (petersenAut5Fun v))))).val = v.val
      revert v; decide
    have hne1 : petersenAut5 ≠ 1 := by
      intro h
      have h0 : petersenAut5Fun 0 = 0 := congrArg (fun φ : Petersen ≃g Petersen => φ 0) h
      exact absurd h0 (by decide)
    have hdvd : orderOf petersenAut5 ∣ 5 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf petersenAut5 := orderOf_pos petersenAut5
    have hne : orderOf petersenAut5 ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf petersenAut5 ≤ 5 := Nat.le_of_dvd (by omega) hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk_le : k ≤ 5 := by nlinarith
    interval_cases k <;> omega
  obtain ⟨h3_nz, h3_a0, h3_a1, h3_tr⟩ := petersen_p3_counterexample
  obtain ⟨h5_nz, h5_a0, h5_a1, h5_tr⟩ := petersen_p5_counterexample
  refine ⟨Petersen, instDecidableRelPetersen, petersen_isMooreGraph,
    ⟨petersenAut3, hord3, hE1_sq, h3_nz, h3_a0, ?_, h3_tr⟩,
    ⟨petersenAut5, hord5, hEm2_sq, h5_nz, h5_a0, ?_, h5_tr⟩⟩
  · simpa [a1, dispSet] using h3_a1
  · simpa [a1, dispSet] using h5_a1

/-- **Conditional `(400^7, 225, 225)` `9`-Coloring Rigidity (with `1`-Regularity Exported):**
In any proper `9`-coloring of `IsMoore57 G` that already has `7` color classes of size `400`, the
remaining two color classes `C_{j₁}, C_{j₂}` both have size `225`, have `225` edges between them,
and form a `1`-regular perfect matching (`225` isolated edges). -/
theorem proper_9_coloring_seven_400_full_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (c : V → Fin 9) (hproper : ∀ u v, G.Adj u v → c u ≠ c v)
    (I : Finset (Fin 9)) (hI_card : I.card = 7)
    (hI_400 : ∀ i ∈ I, (Finset.univ.filter (fun v => c v = i)).card = 400)
    {j₁ j₂ : Fin 9} (hj₁ : j₁ ∉ I) (hj₂ : j₂ ∉ I) (hjne : j₁ ≠ j₂) :
    let C₁ := Finset.univ.filter (fun v => c v = j₁)
    let C₂ := Finset.univ.filter (fun v => c v = j₂)
    C₁.card = 225 ∧ C₂.card = 225 ∧ edgesBetween G C₁ C₂ = 225 ∧
    (∀ u ∈ C₁, (G.neighborFinset u ∩ C₂).card = 1) ∧
    (∀ w ∈ C₂, (G.neighborFinset w ∩ C₁).card = 1) := by
  intro C₁ C₂
  obtain ⟨hc1, hc2, hedges⟩ :=
    proper_9_coloring_seven_400_rigidity hG c hproper I hI_card hI_400 hj₁ hj₂ hjne
  let cls : Fin 9 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  have hcoc : ∀ i : Fin 9, IsCoclique G (cls i) := by
    intro i u hu v hv hadj
    exact hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hcompl_eq : Iᶜ = {j₁, j₂} := by
    have hsub : {j₁, j₂} ⊆ Iᶜ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_compl.mpr hj₁
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_compl.mpr hj₂
    have hIc : Iᶜ.card = 2 := by
      have h := Finset.card_add_card_compl I
      rw [hI_card, Fintype.card_fin] at h; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hjne, hIc])).symm
  have hdeg_tot : ∀ v : V, ∑ i : Fin 9, (G.neighborFinset v ∩ cls i).card = 57 := by
    intro v
    have hpart := Finset.card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have heq : ∀ i : Fin 9, (G.neighborFinset v).filter (fun w => c w = i) =
        G.neighborFinset v ∩ cls i := fun i => by ext w; simp [cls]
    simp_rw [heq] at hpart
    rw [← hpart, card_neighborFinset_eq_degree, hG.regular v]
  have hdeg_j1 : ∀ u ∈ C₁, (G.neighborFinset u ∩ C₂).card = 1 := by
    intro u hu
    have hcu : c u = j₁ := (Finset.mem_filter.mp hu).2
    have hsplit : ∑ i : Fin 9, (G.neighborFinset u ∩ cls i).card =
        (∑ i ∈ I, (G.neighborFinset u ∩ cls i).card) +
        (∑ i ∈ Iᶜ, (G.neighborFinset u ∩ cls i).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hI_8 : ∀ i ∈ I, (G.neighborFinset u ∩ cls i).card = 8 := fun i hi =>
      hoffman_coclique_eq_deg_eight hG (hcoc i) (hI_400 i hi)
        (fun hum => hj₁ (by have h := (Finset.mem_filter.mp hum).2; rw [hcu] at h; rwa [h]))
    have h0_j1 : (G.neighborFinset u ∩ cls j₁).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hcoc j₁ u hu w (Finset.mem_inter.mp hw).2
        ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1)
    rw [hdeg_tot u, Finset.sum_congr rfl hI_8, Finset.sum_const, smul_eq_mul, hI_card,
      hcompl_eq, Finset.sum_pair hjne, h0_j1] at hsplit
    change (G.neighborFinset u ∩ cls j₂).card = 1
    omega
  have hdeg_j2 : ∀ w ∈ C₂, (G.neighborFinset w ∩ C₁).card = 1 := by
    intro w hw
    have hcw : c w = j₂ := (Finset.mem_filter.mp hw).2
    have hsplit : ∑ i : Fin 9, (G.neighborFinset w ∩ cls i).card =
        (∑ i ∈ I, (G.neighborFinset w ∩ cls i).card) +
        (∑ i ∈ Iᶜ, (G.neighborFinset w ∩ cls i).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hI_8 : ∀ i ∈ I, (G.neighborFinset w ∩ cls i).card = 8 := fun i hi =>
      hoffman_coclique_eq_deg_eight hG (hcoc i) (hI_400 i hi)
        (fun hwm => hj₂ (by have h := (Finset.mem_filter.mp hwm).2; rw [hcw] at h; rwa [h]))
    have h0_j2 : (G.neighborFinset w ∩ cls j₂).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hcoc j₂ w hw u (Finset.mem_inter.mp hu).2
        ((mem_neighborFinset G w u).mp (Finset.mem_inter.mp hu).1)
    rw [hdeg_tot w, Finset.sum_congr rfl hI_8, Finset.sum_const, smul_eq_mul, hI_card,
      hcompl_eq, Finset.sum_pair hjne, h0_j2] at hsplit
    change (G.neighborFinset w ∩ cls j₁).card = 1
    omega
  exact ⟨hc1, hc2, hedges, hdeg_j1, hdeg_j2⟩

-- Helpers for `gauge_action_stabilizer_exact` (100% elementary, zero risky Mathlib APIs).
private def shiftPerm {q : ℕ} (hq : 2 ≤ q) : Equiv.Perm (Fin q) where
  toFun i := if h : i.val + 1 < q then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
  invFun i := if h : i.val = 0 then ⟨q - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    by_cases h : i.val + 1 < q
    · ext; simp [h]
    · have hi : i.val = q - 1 := by omega
      have hnot : ¬ (q - 1 + 1 < q) := by omega
      ext; simp [hi, hnot]
  right_inv i := by
    by_cases h : i.val = 0
    · have hnot : ¬ (q - 1 + 1 < q) := by omega
      ext; simp [h, hnot]
    · have hlt : i.val - 1 + 1 < q := by omega
      ext; simp [h, hlt]; omega

private theorem shiftPerm_derangement {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    shiftPerm hq i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases h : i.val + 1 < q
  · simp [shiftPerm, h] at hv
  · simp [shiftPerm, h] at hv; omega

private def pairShiftPerm {q : ℕ} (hq : 4 ≤ q) : Equiv.Perm (Fin q) where
  toFun i :=
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else if h : i.val + 1 < q then ⟨i.val + 1, h⟩
    else ⟨2, by omega⟩
  invFun i :=
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else if i.val = 2 then ⟨q - 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  left_inv i := by
    by_cases h0 : i.val = 0
    · ext; simp [h0]
    · by_cases h1 : i.val = 1
      · ext; simp [h0, h1]
      · by_cases hlt : i.val + 1 < q
        · have hne1 : i.val + 1 ≠ 1 := by omega
          have hne2 : i.val + 1 ≠ 2 := by omega
          ext; simp [h0, h1, hlt, hne1, hne2]
        · have hi : i.val = q - 1 := by omega
          have hne0 : q - 1 ≠ 0 := by omega
          have hne1 : q - 1 ≠ 1 := by omega
          have hnot : ¬ (q - 1 + 1 < q) := by omega
          ext; simp [hi, hne0, hne1, hnot]
  right_inv i := by
    by_cases h0 : i.val = 0
    · ext; simp [h0]
    · by_cases h1 : i.val = 1
      · ext; simp [h0, h1]
      · by_cases h2 : i.val = 2
        · have hne0 : q - 1 ≠ 0 := by omega
          have hne1 : q - 1 ≠ 1 := by omega
          have hnot : ¬ (q - 1 + 1 < q) := by omega
          ext; simp [h0, h1, h2, hne0, hne1, hnot]
        · have hne0 : i.val - 1 ≠ 0 := by omega
          have hne1 : i.val - 1 ≠ 1 := by omega
          have hlt : i.val - 1 + 1 < q := by omega
          ext; simp [h0, h1, h2, hne0, hne1, hlt]; omega

private theorem pairShiftPerm_derangement {q : ℕ} (hq : 4 ≤ q) (i : Fin q) :
    pairShiftPerm hq i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases h0 : i.val = 0
  · simp [pairShiftPerm, h0] at hv
  · by_cases h1 : i.val = 1
    · simp [pairShiftPerm, h0, h1] at hv
    · by_cases hlt : i.val + 1 < q
      · simp [pairShiftPerm, h0, h1, hlt] at hv
      · simp [pairShiftPerm, h0, h1, hlt] at hv; omega

private theorem exists_perm_map2 {q : ℕ} {u v a b : Fin q} (huv : u ≠ v) (hab : a ≠ b) :
    ∃ φ : Equiv.Perm (Fin q), φ u = a ∧ φ v = b := by
  let φ₁ := Equiv.swap u a
  let v' := φ₁ v
  have hφ₁u : φ₁ u = a := Equiv.swap_apply_left u a
  have hv' : v' ≠ a := fun h => huv (φ₁.injective (hφ₁u.trans h.symm))
  let φ₂ := Equiv.swap v' b
  refine ⟨φ₂ * φ₁, ?_, ?_⟩
  · change φ₂ (φ₁ u) = a
    rw [hφ₁u]
    exact Equiv.swap_apply_of_ne_of_ne hv'.symm hab
  · change φ₂ (φ₁ v) = b
    exact Equiv.swap_apply_left v' b

private theorem exists_perm_map4 {q : ℕ} {u₀ u₁ u₂ u₃ a₀ a₁ a₂ a₃ : Fin q}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) :
    ∃ φ : Equiv.Perm (Fin q), φ u₀ = a₀ ∧ φ u₁ = a₁ ∧ φ u₂ = a₂ ∧ φ u₃ = a₃ := by
  obtain ⟨φ₁, h10, h11⟩ := exists_perm_map2 hu01 ha01
  let v₂ := φ₁ u₂
  let v₃ := φ₁ u₃
  have hv20 : v₂ ≠ a₀ := fun h => hu02 (φ₁.injective (h10.trans h.symm))
  have hv21 : v₂ ≠ a₁ := fun h => hu12 (φ₁.injective (h11.trans h.symm))
  let φ₂ := Equiv.swap v₂ a₂
  have h20 : (φ₂ * φ₁) u₀ = a₀ := by
    change φ₂ (φ₁ u₀) = a₀; rw [h10]; exact Equiv.swap_apply_of_ne_of_ne hv20.symm ha02
  have h21 : (φ₂ * φ₁) u₁ = a₁ := by
    change φ₂ (φ₁ u₁) = a₁; rw [h11]; exact Equiv.swap_apply_of_ne_of_ne hv21.symm ha12
  have h22 : (φ₂ * φ₁) u₂ = a₂ := by
    change φ₂ (φ₁ u₂) = a₂; exact Equiv.swap_apply_left v₂ a₂
  let w₃ := (φ₂ * φ₁) u₃
  have hw30 : w₃ ≠ a₀ := fun h => hu03 ((φ₂ * φ₁).injective (h20.trans h.symm))
  have hw31 : w₃ ≠ a₁ := fun h => hu13 ((φ₂ * φ₁).injective (h21.trans h.symm))
  have hw32 : w₃ ≠ a₂ := fun h => hu23 ((φ₂ * φ₁).injective (h22.trans h.symm))
  let φ₃ := Equiv.swap w₃ a₃
  refine ⟨φ₃ * (φ₂ * φ₁), ?_, ?_, ?_, ?_⟩
  · change φ₃ ((φ₂ * φ₁) u₀) = a₀; rw [h20]; exact Equiv.swap_apply_of_ne_of_ne hw30.symm ha03
  · change φ₃ ((φ₂ * φ₁) u₁) = a₁; rw [h21]; exact Equiv.swap_apply_of_ne_of_ne hw31.symm ha13
  · change φ₃ ((φ₂ * φ₁) u₂) = a₂; rw [h22]; exact Equiv.swap_apply_of_ne_of_ne hw32.symm ha23
  · change φ₃ ((φ₂ * φ₁) u₃) = a₃; exact Equiv.swap_apply_left w₃ a₃

private theorem exists_derangement_sending {q : ℕ} (hq : 2 ≤ q) {a b : Fin q} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin q), (∀ i, σ i ≠ i) ∧ σ a = b := by
  let f0 : Fin q := ⟨0, by omega⟩
  let f1 : Fin q := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  obtain ⟨φ, h0, h1⟩ := exists_perm_map2 hf01 hab
  refine ⟨φ * shiftPerm hq * φ⁻¹, fun i hi => ?_, ?_⟩
  · have hstep : shiftPerm hq (φ.symm i) = φ.symm i := by
      apply φ.injective
      change (φ * shiftPerm hq * φ⁻¹) i = φ (φ.symm i)
      rw [hi, φ.apply_symm_apply]
    exact shiftPerm_derangement hq (φ.symm i) hstep
  · change φ (shiftPerm hq (φ.symm a)) = b
    have hinv : φ.symm a = f0 := by rw [← h0, φ.symm_apply_apply]
    have hlt0 : 0 + 1 < q := by omega
    have hsh : shiftPerm hq f0 = f1 := by
      ext; simp [shiftPerm, f0, f1, hlt0]
    rw [hinv, hsh, h1]

private theorem derangement_unique_forced_image {q : ℕ} (hq : 4 ≤ q)
    {z0 z1 a b : Fin q} (hz01 : z0 ≠ z1) (hab : a ≠ b)
    (hforced : ∀ σ : Equiv.Perm (Fin q), (∀ i, σ i ≠ i) → σ z0 = z1 → σ a = b) :
    a = z0 ∧ b = z1 := by
  let f0 : Fin q := ⟨0, by omega⟩
  let f1 : Fin q := ⟨1, by omega⟩
  let f2 : Fin q := ⟨2, by omega⟩
  let f3 : Fin q := ⟨3, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have hf02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have hf03 : f0 ≠ f3 := by simp [f0, f3, Fin.ext_iff]
  have hf12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  have hf13 : f1 ≠ f3 := by simp [f1, f3, Fin.ext_iff]
  have hf23 : f2 ≠ f3 := by simp [f2, f3, Fin.ext_iff]
  have hlt0 : 0 + 1 < q := by omega
  have hlt1 : 1 + 1 < q := by omega
  have hlt2 : 2 + 1 < q := by omega
  have hsh0 : shiftPerm (by omega : 2 ≤ q) f0 = f1 := by ext; simp [shiftPerm, f0, f1, hlt0]
  have hsh1 : shiftPerm (by omega : 2 ≤ q) f1 = f2 := by ext; simp [shiftPerm, f1, f2, hlt1]
  have hsh2 : shiftPerm (by omega : 2 ≤ q) f2 = f3 := by ext; simp [shiftPerm, f2, f3, hlt2]
  have hsh3 : shiftPerm (by omega : 2 ≤ q) f3 ≠ f2 := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases h : 3 + 1 < q
    · simp [shiftPerm, f2, f3, h] at hv
    · simp [shiftPerm, f2, f3, h] at hv
  have hps0 : pairShiftPerm hq f0 = f1 := by ext; simp [pairShiftPerm, f0, f1]
  have hps1 : pairShiftPerm hq f1 = f0 := by ext; simp [pairShiftPerm, f0, f1]
  have ha_eq : a = z0 := by
    by_contra haz0
    by_cases haz1 : a = z1
    · -- `a = z1`: compare `pairShiftPerm` (`z1 ↦ z0`) against `shiftPerm` (`z1 ↦ c ≠ z0`).
      have hcard_rem : 2 ≤ ((Finset.univ.erase z0).erase z1).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase z0).erase z1).card)
      have hcz1 : c ≠ z1 := (Finset.mem_erase.mp hc).1
      have hcz0 : c ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hc]; omega : 0 < (((Finset.univ.erase z0).erase z1).erase c).card)
      have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
      have hdz1 : d ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hdz0 : d ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      obtain ⟨φ, h0, h1, h2, _⟩ :=
        exists_perm_map4 hf01 hf02 hf03 hf12 hf13 hf23 hz01 hcz0.symm hdz0.symm hcz1.symm hdz1.symm hdc.symm
      have hσ1 := hforced (φ * pairShiftPerm hq * φ⁻¹) (fun i hi => by
        have hs : pairShiftPerm hq (φ.symm i) = φ.symm i := by
          apply φ.injective; change (φ * pairShiftPerm hq * φ⁻¹) i = φ (φ.symm i)
          rw [hi, φ.apply_symm_apply]
        exact pairShiftPerm_derangement hq _ hs) (by
        change φ (pairShiftPerm hq (φ.symm z0)) = z1
        rw [show φ.symm z0 = f0 from by rw [← h0, φ.symm_apply_apply], hps0, h1])
      have hσ2 := hforced (φ * shiftPerm (by omega : 2 ≤ q) * φ⁻¹) (fun i hi => by
        have hs : shiftPerm (by omega : 2 ≤ q) (φ.symm i) = φ.symm i := by
          apply φ.injective; change (φ * shiftPerm (by omega : 2 ≤ q) * φ⁻¹) i = φ (φ.symm i)
          rw [hi, φ.apply_symm_apply]
        exact shiftPerm_derangement (by omega : 2 ≤ q) _ hs) (by
        change φ (shiftPerm (by omega : 2 ≤ q) (φ.symm z0)) = z1
        rw [show φ.symm z0 = f0 from by rw [← h0, φ.symm_apply_apply], hsh0, h1])
      have hv1 : (φ * pairShiftPerm hq * φ⁻¹) z1 = z0 := by
        change φ (pairShiftPerm hq (φ.symm z1)) = z0
        rw [show φ.symm z1 = f1 from by rw [← h1, φ.symm_apply_apply], hps1, h0]
      have hv2 : (φ * shiftPerm (by omega : 2 ≤ q) * φ⁻¹) z1 = c := by
        change φ (shiftPerm (by omega : 2 ≤ q) (φ.symm z1)) = c
        rw [show φ.symm z1 = f1 from by rw [← h1, φ.symm_apply_apply], hsh1, h2]
      rw [haz1, hv1] at hσ1
      rw [haz1, hv2] at hσ2
      exact hcz0 (hσ2.trans hσ1.symm)
    · -- `a ∉ {z0, z1}`: pick `c ∉ {z0, z1, a}` and send `a ↦ c` vs `a ↦ something ≠ c`.
      have hcard_rem : 1 ≤ (((Finset.univ.erase z0).erase z1).erase a).card := by
        have ha_mem : a ∈ (Finset.univ.erase z0).erase z1 :=
          Finset.mem_erase.mpr ⟨haz1, Finset.mem_erase.mpr ⟨haz0, Finset.mem_univ a⟩⟩
        rw [Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase z0).erase z1).erase a).card)
      have hca : c ≠ a := (Finset.mem_erase.mp hc).1
      have hcz1 : c ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcz0 : c ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2).1
      obtain ⟨φ₁, h10, h11, h12, h13⟩ :=
        exists_perm_map4 hf01 hf02 hf03 hf12 hf13 hf23 hz01 (Ne.symm haz0) hcz0.symm (Ne.symm haz1) hcz1.symm hca.symm
      obtain ⟨φ₂, h20, h21, h22, h23⟩ :=
        exists_perm_map4 hf01 hf02 hf03 hf12 hf13 hf23 hz01 hcz0.symm (Ne.symm haz0) hcz1.symm (Ne.symm haz1) hca
      have hσ1 := hforced (φ₁ * shiftPerm (by omega : 2 ≤ q) * φ₁⁻¹) (fun i hi => by
        have hs : shiftPerm (by omega : 2 ≤ q) (φ₁.symm i) = φ₁.symm i := by
          apply φ₁.injective; change (φ₁ * shiftPerm (by omega : 2 ≤ q) * φ₁⁻¹) i = φ₁ (φ₁.symm i)
          rw [hi, φ₁.apply_symm_apply]
        exact shiftPerm_derangement (by omega : 2 ≤ q) _ hs) (by
        change φ₁ (shiftPerm (by omega : 2 ≤ q) (φ₁.symm z0)) = z1
        rw [show φ₁.symm z0 = f0 from by rw [← h10, φ₁.symm_apply_apply], hsh0, h11])
      have hσ2 := hforced (φ₂ * shiftPerm (by omega : 2 ≤ q) * φ₂⁻¹) (fun i hi => by
        have hs : shiftPerm (by omega : 2 ≤ q) (φ₂.symm i) = φ₂.symm i := by
          apply φ₂.injective; change (φ₂ * shiftPerm (by omega : 2 ≤ q) * φ₂⁻¹) i = φ₂ (φ₂.symm i)
          rw [hi, φ₂.apply_symm_apply]
        exact shiftPerm_derangement (by omega : 2 ≤ q) _ hs) (by
        change φ₂ (shiftPerm (by omega : 2 ≤ q) (φ₂.symm z0)) = z1
        rw [show φ₂.symm z0 = f0 from by rw [← h20, φ₂.symm_apply_apply], hsh0, h21])
      have hv1 : (φ₁ * shiftPerm (by omega : 2 ≤ q) * φ₁⁻¹) a = c := by
        change φ₁ (shiftPerm (by omega : 2 ≤ q) (φ₁.symm a)) = c
        rw [show φ₁.symm a = f2 from by rw [← h12, φ₁.symm_apply_apply], hsh2, h13]
      have hv2 : (φ₂ * shiftPerm (by omega : 2 ≤ q) * φ₂⁻¹) a ≠ c := by
        intro heq
        change φ₂ (shiftPerm (by omega : 2 ≤ q) (φ₂.symm a)) = c at heq
        rw [show φ₂.symm a = f3 from by rw [← h23, φ₂.symm_apply_apply], ← h22] at heq
        exact hsh3 (φ₂.injective heq)
      rw [hv1] at hσ1
      exact hv2 (hσ2.trans hσ1.symm)
  obtain ⟨σ₀, hσ₀_der, hσ₀_map⟩ := exists_derangement_sending (by omega : 2 ≤ q) hz01
  have hb_eq : b = z1 := by
    have h := hforced σ₀ hσ₀_der hσ₀_map
    rw [ha_eq, hσ₀_map] at h
    exact h.symm
  exact ⟨ha_eq, hb_eq⟩

/-- **Exact Post-`F_1`-Normalization Gauge Action & Residual Stabilizer (`2 * ((q - 2)!)^2`):**
For every `q ≥ 4` and distinct anchor indices `z0 ≠ z1 : Fin q`:
1. The gauge group `S_q^{\mathrm{fib}} × S_q^{\mathrm{coord}}` preserves `IsSymmDerangementFamily`.
2. A gauge pair `(π, τ)` preserves the anchor condition `P z0 z1 z0 = z1` across all
   `IsSymmDerangementFamily P` if and only if `(π, τ)` fixes `(z0, z1)` in both factors or
   simultaneously swaps `z0 ↔ z1` in both factors.
3. The exact cardinality of this residual stabilizer in `S_q × S_q` is `2 * ((q - 2)!)^2`. -/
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
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `gaugeAct` preserves `IsSymmDerangementFamily`.
    intro π τ P ⟨hdiag, hinv, hder⟩
    refine ⟨fun x => ?_, fun x y => ?_, fun x y hxy a ha => ?_⟩
    · simp only [gaugeAct, hdiag, mul_one, mul_inv_cancel]
    · simp only [gaugeAct]
      rw [hinv (π⁻¹ x) (π⁻¹ y), _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.inv_inv,
        _root_.mul_assoc]
    · simp only [gaugeAct] at ha
      have hne : π.symm x ≠ π.symm y := fun h => hxy (π.symm.injective h)
      have hfix : P (π.symm x) (π.symm y) (τ.symm a) = τ.symm a := by
        apply τ.injective
        change (τ * P (π⁻¹ x) (π⁻¹ y) * τ⁻¹) a = τ (τ.symm a)
        rw [ha, τ.apply_symm_apply]
      exact hder (π.symm x) (π.symm y) hne (τ.symm a) hfix
  · -- Part 2: exact stabilizer characterization for `q ≥ 4`.
    intro π τ
    constructor
    · intro hpres
      let u := π.symm z0
      let v := π.symm z1
      let a := τ.symm z0
      let b := τ.symm z1
      have huv : u ≠ v := fun h => hz01 (π.symm.injective h)
      have hab : a ≠ b := fun h => hz01 (τ.symm.injective h)
      have hcond : ∀ P : Fin q → Fin q → Equiv.Perm (Fin q),
          IsSymmDerangementFamily P → P z0 z1 z0 = z1 → P u v a = b := by
        intro P hP h01
        have h := hpres P hP h01
        apply τ.injective
        change τ (P u v a) = τ (τ.symm z1)
        rw [τ.apply_symm_apply]
        exact h
      -- First prove `(u, v) = (z0, z1) ∨ (u, v) = (z1, z0)`.
      have huv_pair : (u = z0 ∧ v = z1) ∨ (u = z1 ∧ v = z0) := by
        by_contra hnot
        have hne_fwd : ¬(u = z0 ∧ v = z1) := fun h => hnot (Or.inl h)
        have hne_rev : ¬(u = z1 ∧ v = z0) := fun h => hnot (Or.inr h)
        have hcard_c : 2 ≤ ((Finset.univ.erase a).erase b).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase a).erase b).card)
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        obtain ⟨σ₁, hσ₁_der, hσ₁_map⟩ := exists_derangement_sending (by omega : 2 ≤ q) hz01
        obtain ⟨σ₂, hσ₂_der, hσ₂_map⟩ := exists_derangement_sending (by omega : 2 ≤ q) hca.symm
        let P : Fin q → Fin q → Equiv.Perm (Fin q) := fun x y =>
          if x = y then 1
          else if x = z0 ∧ y = z1 then σ₁
          else if x = z1 ∧ y = z0 then σ₁⁻¹
          else if x = u ∧ y = v then σ₂
          else if x = v ∧ y = u then σ₂⁻¹
          else if x < y then shiftPerm (by omega : 2 ≤ q)
          else (shiftPerm (by omega : 2 ≤ q))⁻¹
        have hP_fam : IsSymmDerangementFamily P := by
          refine ⟨fun x => by simp [P], fun x y => ?_, fun x y hxy i => ?_⟩
          · by_cases hxy : x = y
            · subst hxy; simp [P]
            · have hyx : y ≠ x := Ne.symm hxy
              by_cases h1 : x = z0 ∧ y = z1
              · rcases h1 with ⟨rfl, rfl⟩
                simp [P, hz01, hz01.symm]
              · by_cases h2 : x = z1 ∧ y = z0
                · rcases h2 with ⟨rfl, rfl⟩
                  simp [P, hz01, hz01.symm]
                · by_cases h3 : x = u ∧ y = v
                  · rcases h3 with ⟨rfl, rfl⟩
                    have hv1 : ¬(v = z0 ∧ u = z1) := fun ⟨hA, hB⟩ => hne_rev ⟨hB, hA⟩
                    have hv2 : ¬(v = z1 ∧ u = z0) := fun ⟨hA, hB⟩ => hne_fwd ⟨hB, hA⟩
                    simp [P, huv, huv.symm, hne_fwd, hne_rev, hv1, hv2]
                  · by_cases h4 : x = v ∧ y = u
                    · rcases h4 with ⟨rfl, rfl⟩
                      have hv1 : ¬(v = z0 ∧ u = z1) := fun ⟨hA, hB⟩ => hne_rev ⟨hB, hA⟩
                      have hv2 : ¬(v = z1 ∧ u = z0) := fun ⟨hA, hB⟩ => hne_fwd ⟨hB, hA⟩
                      simp [P, huv, huv.symm, hne_fwd, hne_rev, hv1, hv2]
                    · have h1' : ¬(y = z0 ∧ x = z1) := fun ⟨hA, hB⟩ => h2 ⟨hB, hA⟩
                      have h2' : ¬(y = z1 ∧ x = z0) := fun ⟨hA, hB⟩ => h1 ⟨hB, hA⟩
                      have h3' : ¬(y = u ∧ x = v) := fun ⟨hA, hB⟩ => h4 ⟨hB, hA⟩
                      have h4' : ¬(y = v ∧ x = u) := fun ⟨hA, hB⟩ => h3 ⟨hB, hA⟩
                      by_cases hlt : x < y
                      · have hnlt : ¬(y < x) := not_lt_of_gt hlt
                        simp [P, hxy, hyx, h1, h2, h3, h4, h1', h2', h3', h4', hlt, hnlt]
                      · have hgt : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hyx
                        simp [P, hxy, hyx, h1, h2, h3, h4, h1', h2', h3', h4', hlt, hgt]
          · have hinv_der : ∀ τ' : Equiv.Perm (Fin q), (∀ j, τ' j ≠ j) → ∀ j, τ'⁻¹ j ≠ j :=
              fun τ' h j heq => h j ((congrArg τ' heq).symm.trans (τ'.apply_symm_apply j))
            simp only [P, hxy, ↓reduceIte]
            split_ifs
            · exact hσ₁_der i
            · exact hinv_der σ₁ hσ₁_der i
            · exact hσ₂_der i
            · exact hinv_der σ₂ hσ₂_der i
            · exact shiftPerm_derangement (by omega : 2 ≤ q) i
            · exact hinv_der _ (shiftPerm_derangement (by omega : 2 ≤ q)) i
        have hP01 : P z0 z1 z0 = z1 := by simp [P, hz01, hσ₁_map]
        have hPuv : P u v a = c := by simp [P, huv, hne_fwd, hne_rev, hσ₂_map]
        have heq := hcond P hP_fam hP01
        rw [hPuv] at heq
        exact hcb heq
      -- Helper constructing an `IsSymmDerangementFamily` with `P z0 z1 = σ`.
      have hmk : ∀ σ : Equiv.Perm (Fin q), (∀ i, σ i ≠ i) →
          ∃ P : Fin q → Fin q → Equiv.Perm (Fin q),
            IsSymmDerangementFamily P ∧ P z0 z1 = σ ∧ P z1 z0 = σ⁻¹ := by
        intro σ hσ_der
        let P : Fin q → Fin q → Equiv.Perm (Fin q) := fun x y =>
          if x = y then 1
          else if x = z0 ∧ y = z1 then σ
          else if x = z1 ∧ y = z0 then σ⁻¹
          else if x < y then shiftPerm (by omega : 2 ≤ q)
          else (shiftPerm (by omega : 2 ≤ q))⁻¹
        refine ⟨P, ⟨fun x => by simp [P], fun x y => ?_, fun x y hxy i => ?_⟩,
          by simp [P, hz01], by simp [P, hz01, hz01.symm]⟩
        · by_cases hxy : x = y
          · subst hxy; simp [P]
          · have hyx : y ≠ x := Ne.symm hxy
            by_cases h1 : x = z0 ∧ y = z1
            · rcases h1 with ⟨rfl, rfl⟩; simp [P, hz01, hz01.symm]
            · by_cases h2 : x = z1 ∧ y = z0
              · rcases h2 with ⟨rfl, rfl⟩; simp [P, hz01, hz01.symm]
              · have h1' : ¬(y = z0 ∧ x = z1) := fun ⟨hA, hB⟩ => h2 ⟨hB, hA⟩
                have h2' : ¬(y = z1 ∧ x = z0) := fun ⟨hA, hB⟩ => h1 ⟨hB, hA⟩
                by_cases hlt : x < y
                · have hnlt : ¬(y < x) := not_lt_of_gt hlt
                  simp [P, hxy, hyx, h1, h2, h1', h2', hlt, hnlt]
                · have hgt : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hyx
                  simp [P, hxy, hyx, h1, h2, h1', h2', hlt, hgt]
        · have hinv_der : ∀ τ' : Equiv.Perm (Fin q), (∀ j, τ' j ≠ j) → ∀ j, τ'⁻¹ j ≠ j :=
            fun τ' h j heq => h j ((congrArg τ' heq).symm.trans (τ'.apply_symm_apply j))
          simp only [P, hxy, ↓reduceIte]
          split_ifs
          · exact hσ_der i
          · exact hinv_der σ hσ_der i
          · exact shiftPerm_derangement (by omega : 2 ≤ q) i
          · exact hinv_der _ (shiftPerm_derangement (by omega : 2 ≤ q)) i
      rcases huv_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hforced : ∀ σ : Equiv.Perm (Fin q), (∀ i, σ i ≠ i) → σ z0 = z1 → σ a = b := by
          intro σ hder h01
          obtain ⟨P, hP, hP01, _⟩ := hmk σ hder
          have hc := hcond P hP (by rw [hP01]; exact h01)
          rwa [hu, hv, hP01] at hc
        obtain ⟨ha, hb⟩ := derangement_unique_forced_image hq hz01 hab hforced
        left
        exact ⟨(congrArg π hu).symm.trans (π.apply_symm_apply z0),
          (congrArg π hv).symm.trans (π.apply_symm_apply z1),
          (congrArg τ ha).symm.trans (τ.apply_symm_apply z0),
          (congrArg τ hb).symm.trans (τ.apply_symm_apply z1)⟩
      · have hforced : ∀ σ : Equiv.Perm (Fin q), (∀ i, σ i ≠ i) → σ z0 = z1 → σ b = a := by
          intro σ hder h01
          obtain ⟨P, hP, hP01, hP10⟩ := hmk σ hder
          have hc := hcond P hP (by rw [hP01]; exact h01)
          rw [hu, hv, hP10] at hc
          rw [← hc]; exact σ.apply_symm_apply a
        obtain ⟨hb, ha⟩ := derangement_unique_forced_image hq hz01 hab.symm hforced
        right
        exact ⟨by rw [← hv, π.apply_symm_apply], by rw [← hu, π.apply_symm_apply],
          by rw [← hb, τ.apply_symm_apply], by rw [← ha, τ.apply_symm_apply]⟩
    · rintro (⟨hπ0, hπ1, hτ0, hτ1⟩ | ⟨hπ0, hπ1, hτ0, hτ1⟩) P ⟨_, hinv, _⟩ h01
      · simp only [gaugeAct]
        have hπs0 : π.symm z0 = z0 := (congrArg π.symm hπ0).symm.trans (π.symm_apply_apply z0)
        have hπs1 : π.symm z1 = z1 := (congrArg π.symm hπ1).symm.trans (π.symm_apply_apply z1)
        have hτs0 : τ.symm z0 = z0 := (congrArg τ.symm hτ0).symm.trans (τ.symm_apply_apply z0)
        change τ (P (π.symm z0) (π.symm z1) (τ.symm z0)) = z1
        rw [hπs0, hπs1, hτs0, h01, hτ1]
      · simp only [gaugeAct]
        have hπs0 : π.symm z0 = z1 := by rw [← hπ1, π.symm_apply_apply]
        have hπs1 : π.symm z1 = z0 := by rw [← hπ0, π.symm_apply_apply]
        have hτs0 : τ.symm z0 = z1 := by rw [← hτ1, τ.symm_apply_apply]
        change τ (P (π.symm z0) (π.symm z1) (τ.symm z0)) = z1
        rw [hπs0, hπs1, hτs0, hinv z0 z1]
        have hinv1 : (P z0 z1)⁻¹ z1 = z0 :=
          (congrArg (P z0 z1).symm h01).symm.trans ((P z0 z1).symm_apply_apply z0)
        rw [hinv1, hτ0]
  · -- Part 3: exact cardinality `2 * ((q - 2)!)^2` via conjugation from `gauge_stabilizer_card`.
    let f0 : Fin q := ⟨0, by omega⟩
    let f1 : Fin q := ⟨1, by omega⟩
    have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
    obtain ⟨φ, hφ0, hφ1⟩ := exists_perm_map2 hf01 hz01
    have hcard0 := gauge_stabilizer_card (q := q) (by omega)
    rw [← hcard0]
    refine Finset.card_bij
      (fun (p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) _ => (φ⁻¹ * p.1 * φ, φ⁻¹ * p.2 * φ))
      ?_ ?_ ?_
    · intro ⟨π, τ⟩ hp
      have h := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left
        refine ⟨?_, ?_, ?_, ?_⟩
        · change φ.symm (π (φ f0)) = f0; rw [hφ0, h1, ← hφ0, φ.symm_apply_apply]
        · change φ.symm (π (φ f1)) = f1; rw [hφ1, h2, ← hφ1, φ.symm_apply_apply]
        · change φ.symm (τ (φ f0)) = f0; rw [hφ0, h3, ← hφ0, φ.symm_apply_apply]
        · change φ.symm (τ (φ f1)) = f1; rw [hφ1, h4, ← hφ1, φ.symm_apply_apply]
      · right
        refine ⟨?_, ?_, ?_, ?_⟩
        · change φ.symm (π (φ f0)) = f1; rw [hφ0, h1, ← hφ1, φ.symm_apply_apply]
        · change φ.symm (π (φ f1)) = f0; rw [hφ1, h2, ← hφ0, φ.symm_apply_apply]
        · change φ.symm (τ (φ f0)) = f1; rw [hφ0, h3, ← hφ1, φ.symm_apply_apply]
        · change φ.symm (τ (φ f1)) = f0; rw [hφ1, h4, ← hφ0, φ.symm_apply_apply]
    · rintro ⟨π₁, τ₁⟩ _ ⟨π₂, τ₂⟩ _ heq
      have h1 : φ⁻¹ * π₁ * φ = φ⁻¹ * π₂ * φ := congrArg Prod.fst heq
      have h2 : φ⁻¹ * τ₁ * φ = φ⁻¹ * τ₂ * φ := congrArg Prod.snd heq
      exact Prod.ext (mul_left_cancel (mul_right_cancel h1)) (mul_left_cancel (mul_right_cancel h2))
    · rintro ⟨π, τ⟩ hp
      have h := (Finset.mem_filter.mp hp).2
      refine ⟨(φ * π * φ⁻¹, φ * τ * φ⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · left
          refine ⟨?_, ?_, ?_, ?_⟩
          · change φ (π (φ.symm z0)) = z0; rw [← hφ0, φ.symm_apply_apply, h1, hφ0]
          · change φ (π (φ.symm z1)) = z1; rw [← hφ1, φ.symm_apply_apply, h2, hφ1]
          · change φ (τ (φ.symm z0)) = z0; rw [← hφ0, φ.symm_apply_apply, h3, hφ0]
          · change φ (τ (φ.symm z1)) = z1; rw [← hφ1, φ.symm_apply_apply, h4, hφ1]
        · right
          refine ⟨?_, ?_, ?_, ?_⟩
          · change φ (π (φ.symm z0)) = z1; rw [← hφ0, φ.symm_apply_apply, h1, hφ1]
          · change φ (π (φ.symm z1)) = z0; rw [← hφ1, φ.symm_apply_apply, h2, hφ0]
          · change φ (τ (φ.symm z0)) = z1; rw [← hφ0, φ.symm_apply_apply, h3, hφ1]
          · change φ (τ (φ.symm z1)) = z0; rw [← hφ1, φ.symm_apply_apply, h4, hφ0]
      · exact Prod.ext
          (by calc φ⁻¹ * (φ * π * φ⁻¹) * φ = (φ⁻¹ * φ) * π * (φ⁻¹ * φ) := by simp [mul_assoc]
                _ = π := by simp)
          (by calc φ⁻¹ * (φ * τ * φ⁻¹) * φ = (φ⁻¹ * φ) * τ * (φ⁻¹ * φ) := by simp [mul_assoc]
                _ = τ := by simp)

end StrengthenedUpgrades

/-! ## Section 5: Unified Palomar-Compared Theorem Surface -/

section ComparedSurface

/-- **Depth-2 Matching System Extraction from Any Diameter-2 Moore Graph:**
For every diameter-2 Moore graph `G` of degree `k` and every edge `v₀ ~ v₁`, the `k - 1`
depth-2 fibers around `v₀` admit a `Depth2MatchingSystem (k - 1)` encoding cross-fiber
adjacency. -/
theorem exists_depth2MatchingSystem_of_isMooreGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraph G k)
    (v₀ v₁ : V) (h01 : G.Adj v₀ v₁) :
    ∃ (eQ : Fin (k - 1) ≃ { u : V // u ∈ (G.neighborFinset v₀).erase v₁ })
      (eF1 : Fin (k - 1) ≃ { a : V // a ∈ (G.neighborFinset v₁).erase v₀ })
      (coord : Fin (k - 1) → Fin (k - 1) → V)
      (M : Depth2MatchingSystem (k - 1)),
      (∀ x a, G.Adj (eQ x).1 (coord x a) ∧ G.Adj (coord x a) (eF1 a).1) ∧
      (∀ x y, x ≠ y → ∀ a b, G.Adj (coord x a) (coord y b) ↔ M.P x y a = b) :=
  hG.exists_depth2MatchingSystem v₀ v₁ h01

/-- **Universal Non-Perfect Imprimitive Wreath-Product Obstruction (Existential Form):**
For every `q ≥ 3`, `r ≥ 1`, non-perfect finite group `G`, and balanced block partition
`block : Fin q → G`, no `Depth2MatchingSystem q` lies in the wreath product `S_r ≀ G`. -/
theorem no_wreath_matching_exists_of_not_isPerfect {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnp : ¬Group.IsPerfect G)
    (block : Fin q → G) (hbal : IsBalancedPartition block r) :
    ¬ ∃ M : Depth2MatchingSystem q, ∀ x y : Fin q, InWreathProduct block (M.P x y) := by
  rintro ⟨M, hw⟩
  exact no_wreath_matching_of_not_isPerfect hq hr hnp block hbal M hw

/-- **Elimination of All 28 Regular Block Groups Dividing `56` (Including All 13 Order-56 Groups):**
For every finite group `G` of order `m ∣ 56` (`m ≥ 2`) and balanced block partition of `Fin 56`,
no `Depth2MatchingSystem 56` lies in `S_{56/m} ≀ G`. -/
theorem moore57_no_wreath_exists_dvd_56 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hdvd : Fintype.card G ∣ 56) (hge : 2 ≤ Fintype.card G)
    (block : Fin 56 → G) (hbal : IsBalancedPartition block (56 / Fintype.card G)) :
    ¬ ∃ M : Depth2MatchingSystem 56, ∀ x y : Fin 56, InWreathProduct block (M.P x y) := by
  rintro ⟨M, hw⟩
  exact moore57_no_wreath_dvd_56 hdvd hge block hbal M hw

/-- **Group-Free Half-Fiber Imprimitivity No-Go (Existential Form):**
For every even `q ≥ 4` and half-size subset `B ⊆ Fin q` (`|B| = q / 2`), no
`Depth2MatchingSystem q` preserves `{B, Bᶜ}` across all cross-fiber matchings. -/
theorem no_half_fiber_bipartition_exists {q : ℕ} (hq : 4 ≤ q) (heven : Even q)
    (B : Finset (Fin q)) (hB : B.card = q / 2) :
    ¬ ∃ M : Depth2MatchingSystem q, ∀ x y : Fin q,
      (∀ a : Fin q, M.P x y a ∈ B ↔ a ∈ B) ∨ (∀ a : Fin q, M.P x y a ∈ B ↔ a ∉ B) := by
  rintro ⟨M, hp⟩
  exact no_half_fiber_bipartition hq heven B hB M hp

/-- **Per-Fiber `(28, 28)` Half-Fiber Imprimitivity No-Go on `IsMoore57 G`:**
For every vertex `v₀` of `IsMoore57 G`, no collection of `(28, 28)` bipartitions of the `57`
depth-2 fibers around `v₀` is preserved simultaneously by all cross-fiber matchings. -/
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
  rintro ⟨B, hsub, hcard, hpres⟩
  exact moore57_no_per_fiber_half_bipartition hG v₀ B hsub hcard hpres

/-- **Spectral Idempotent Algebra, `ℤ_p`-Integrality Scope, & Hoffman Coclique Rigidity on `IsMoore57 G`:**
Combines exact graph counts (`|V| = 3250, |E| = 92625`), spectral decomposition & traces
(`1, 1729, 1520`), exact `ℤ_p`-integrality scope for `p ∈ {2, 3, 5, 7, 11, 13, 19}`, the
conditional trace formula `tr(P_g E_{-8}) = -1` for any automorphism `g` with `a_0(g) = 0`
and `a_1(g) = 65` (leaving existence of such an automorphism open), and Hoffman's coclique
bound `|C| ≤ 400` with degree-`8` equality characterization. -/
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
  refine ⟨hG.card_eq, hG.card_edgeFinset, E57_add_E7_add_Em8 G,
    trace_E57 hG, trace_E7 hG, trace_Em8 hG, zpIntegral_scope_summary hG,
    fun g ha0 ha1 => moore57_p13_trace_Em8_eq_neg_one hG g ha0 (by simpa [a1, dispSet] using ha1),
    fun C hC => hoffman_coclique_bound hG hC,
    fun C hC hcard v hv => hoffman_coclique_eq_deg_eight hG hC hcard hv,
    fun C hC hdeg => hoffman_coclique_card_eq_400_of_deg_eight hG hC hdeg⟩

/-- **Neighborhood Faithfulness & Order-`7` / `49` / `343` Automorphism Obstructions on `IsMoore57 G`:**
Combines neighborhood faithfulness, order-`7` star-fixing & Brauer spectral traces,
computer-free elimination of order-`49` automorphisms (`C_49`), reduction of order-`49`
subgroups to `|Fix(E)| = 2`, and proof that `343 = 7^3 ∤ |Aut(G)|` for every `IsMoore57 G`
(no assumption on `Aut(G)`). -/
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
  refine ⟨fun h v₀ hv hN => neighborhood_faithful hG h v₀ hv hN,
    fun x hord => ?_,
    fun g => no_order_49_aut hG g,
    fun E hE => order_49_subgroup_fix_card_two hG E hE,
    fun P => no_subgroup_card_343 hG P,
    not_343_dvd_card_aut hG⟩
  obtain ⟨hm7, hstar⟩ := order7_fix_is_star hG x hord
  obtain ⟨htr8, htr7, ha1⟩ := order7_spectral_traces hG x hord
  exact ⟨hm7, hstar, htr8, htr7, ha1⟩

/-- **Odd-Order `a_1 ≤ 500` Bound & Extremal `p = 5, a_0 = 0, a_1 = 500` Equitability:**
Every odd-order automorphism of `IsMoore57 G` satisfies `a_1(g) ≤ 500`, and any order-`5`
automorphism with `a_0(g) = 0, a_1(g) = 500` forces `e(S_1, S_2) = 5000` and strict
equitability of `(S_1, S_2, R)` with quotient matrix `[[2,10,45],[10,2,45],[10,10,37]]`. -/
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
        (G.neighborFinset u ∩ R).card = 37)) :=
  ⟨fun g hodd => odd_order_a1_le_500 hG g hodd,
   fun g hord ha0 ha1 => p5_a1_500_equitability hG g hord ha0 ha1⟩

/-- **Order-`3`, Order-`5`, `C_15`, Commuting Order-`3`/`25`, & `C_65` Obstructions on `IsMoore57 G`:**
Combines order-`3` pinning (`a_0 = 10, a_1 = 0`), order-`5` trichotomy (`a_0 ∈ {0, 5, 50}`),
`C_15` fixed-point collapse `(0, 10, 0)` with `a_1(5) ≤ 500, a_1(15) ≤ 500` for every `IsMoore57 G`
(no assumption on `Aut(G)`), elimination of commuting order-`3` and order-`25` subgroups, and
elimination of `C_65`. -/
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
  refine ⟨fun y hy => order3_fix_card_10_a1_0 hG y hy,
    fun x hx => order5_fix_card_cases hG x hx,
    fun x y hx hy hc => c15_fixed_point_collapse hG x y hx hy hc,
    ?_, ?_⟩
  · rintro ⟨y, P, hy, hP, hc⟩
    exact no_commuting_order3_and_order25 hG y hy P hP hc
  · rintro ⟨x, z, hx, hz, hc⟩
    exact no_commuting_order5_and_order13 hG x z hx hz hc

/-- **Edge Subconstituent `R_{uv}` Regularity & `48 × 48` `8`-Regular Subgrid Rigidity:**
For every edge `u ~ v` in `IsMoore57 G`, `R_{uv}` has `3136` vertices and is `55`-regular,
and any `400`-coclique disjoint from `{u, v}` meets `F_u, F_v, R_{uv}` in `(8, 8, 384)` vertices
and restricts to an exact `8`-regular `48 × 48` subgrid on `(F_u \ C) × (F_v \ C)`. -/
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
      (∀ y ∈ Fv ∩ C, (G.neighborFinset y ∩ (C ∩ R)).card = 0)) :=
  ⟨fun _ _ huv => edgeSubconstituent_card_and_regular hG huv,
   fun _ _ _ huv hC hc hu hv => edge_disjoint_400_coclique_48x48_rigidity hG huv hC hc hu hv⟩

/-- **Induced Forest (`≤ 499`), Induced Bipartite (`≤ 800`, Pinned at `800`/`799`), & Coclique-Packing (`≤ 7`) Bounds:**
Unifies all three parts of the subgraph and packing rigidity theorem on `IsMoore57 G`. -/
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
      (∀ i, IsCoclique G (C i)) → (∀ i, (C i).card = 400) → t ≤ 7) :=
  ⟨fun _ h => induced_forest_card_le_499 hG h,
   fun _ _ hX hY => induced_bipartite_card_le_800 hG hX hY,
   fun _ _ hd hX hY hc => induced_bipartite_pin_800 hG hd hX hY hc,
   fun _ _ hd hX hY hle hc => induced_bipartite_pin_799 hG hd hX hY hle hc,
   fun _ C hd hc hcard => disjoint_400_cocliques_le_seven hG C hd hc hcard⟩

/-- **`400`-Coclique `343`-Intersection Gap & Order-7 Projective-Plane Boundary Rigidity:**
Any two distinct `400`-cocliques satisfy `|C₁ ∩ C₂| ≤ 343 = 7³`, and equality forces the
order-7 projective-plane incidence axioms on `(X, Y)`, strict equitability of `(S, X, Y, W)`
with quotient matrix `Q_{343}`, and a canonical bijection of `W` with the `2793` anti-flags. -/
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
  refine ⟨fun _ _ h1 h2 hc1 hc2 hne => coclique_400_inter_le_343 hG h1 h2 hc1 hc2 hne,
    fun _ _ h1 h2 hc1 hc2 hi => ?_⟩
  obtain ⟨hX, hY, hW, hprojX, hprojY⟩ := coclique_343_projective_plane_axioms hG h1 h2 hc1 hc2 hi
  obtain ⟨hS, hXr, hYr, hWr⟩ := coclique_343_equitable_quotient hG h1 h2 hc1 hc2 hi
  have hbij := coclique_343_antiflag_bijection hG h1 h2 hc1 hc2 hi
  exact ⟨hX, hY, hW, hprojX, hprojY, hS, hXr, hYr, hWr, hbij⟩

/-- **Induced `r`-Regular Profile, Exact `n_max(56) = 3192` Uniqueness, Bipartite Average Degree `≤ 8`, & Conditional `9`-Coloring Rigidity:**
Combines `|H| ≤ nPSD r` (`r ≤ 56`), exact `n_max(56) = 3192` uniquely at `Γ₂(v₀)`, bipartite
average degree `≤ 8`, `χ(Γ) ≥ 9`, and `(400^7, 225, 225)` `1`-regular `9`-coloring rigidity for
any proper `9`-coloring that already has seven color classes of size `400` (forcing the two
remaining classes to have sizes `225` and `225` with a `1`-regular perfect matching between
them). -/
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
        (∀ w ∈ C₂, (G.neighborFinset w ∩ C₁).card = 1)) :=
  ⟨fun _ _ hr hreg => induced_regular_card_le_nPSD hG hr hreg,
   fun _ hreg => ⟨induced_56_regular_card_le_3192 hG hreg, induced_56_regular_eq_3192_iff hG hreg⟩,
   fun v₀ => secondNeighborhood_is_56_regular_3192 hG v₀,
   fun _ _ hd hX hY => induced_bipartite_edges_le hG hd hX hY,
   fun _ c hp => chromatic_number_ge_nine hG c hp,
   fun c hp I hIc hI400 _ _ hj1 hj2 hjne =>
     proper_9_coloring_seven_400_full_rigidity hG c hp I hIc hI400 hj1 hj2 hjne⟩

end ComparedSurface

end MooreGraph57
