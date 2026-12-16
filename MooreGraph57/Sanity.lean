/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57

import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
# Hypothesis-Satisfiability Witnesses, Conditional Open-Problem Receipts, and Definition Tests (`MooreGraph57.Sanity`)

1. **Ordinary `∃ …, True` hypothesis-satisfiability witnesses** for every binder-bearing unconditional
   compared theorem in `Challenge.lean` (`11` theorems; the remaining `10` unconditional
   theorems are closed statements with `0` leading binders).
2. **Conditional open-problem receipts `L ↔ ¬ Moore57Nonexistence`** for all `12` compared
   theorems hypothesized on `IsMoore57 G` (each holding for any degree-`57` Moore graph, if
   one exists — equivalently, conditional on the negation of the registered open problem
   `MooreGraph57.Moore57Nonexistence`, Hoffman & Singleton 1960).
3. **Affirmative and negative kernel-checked tests** for all `45` non-exempt public
   definitions and structures appearing in `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57.Sanity

open MooreGraph57 Finset Matrix SimpleGraph

/-! ## Section 1: Ordinary Hypothesis-Satisfiability Witnesses (11 Binder-Bearing Unconditional Theorems) -/

theorem nonvac_hoffman_singleton_degree :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (d : ℕ) (_ : IsMooreGraph H d) (_ : 2 ≤ d), True :=
  ⟨Fin 5, inferInstance, Cycle5, inferInstance, 2, cycle5_isMooreGraph, le_rfl, trivial⟩

theorem nonvac_exists_depth2MatchingSystem_of_isMooreGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (k : ℕ)
      (_ : IsMooreGraph G k) (v₀ v₁ : V) (_ : G.Adj v₀ v₁), True :=
  ⟨Fin 5, inferInstance, inferInstance, Cycle5, inferInstance, 2,
    cycle5_isMooreGraph, 0, 1, by decide, trivial⟩

theorem nonvac_prime_order_brauer_trace_rank :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (σ : Equiv.Perm V) (p : ℕ) (_ : Fact p.Prime) (_ : σ ^ p = 1)
      (E : Matrix V V ℚ) (_ : E * E = E) (_ : ∀ u v, E (σ u) (σ v) = E u v)
      (D : ℕ) (_ : 0 < D) (_ : ¬ p ∣ D)
      (N : Matrix V V ℤ) (_ : ∀ u v, (D : ℚ) * E u v = (N u v : ℚ)), True := by
  refine ⟨Fin 1, inferInstance, inferInstance, 1, 2, ⟨by decide⟩, one_pow 2,
    1, Matrix.one_mul 1, fun _ _ => rfl, 1, by omega, by decide, 1, ?_, trivial⟩
  intro u v
  by_cases h : u = v <;> simp [Matrix.one_apply, h]

theorem nonvac_dispSet_two_regular :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (d : ℕ)
      (_ : IsMooreGraph G d) (g : G ≃g G) (k : ℕ)
      (_ : ∀ u ∈ dispSet G g k, (g ^ (2 * k)) u ≠ u)
      (u : V) (_ : u ∈ dispSet G g k), True := by
  refine ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, 3,
    petersen_isMooreGraph, petersenAut5, 1, ?_, 0, ?_, trivial⟩
  · intro u _
    have h2 : petersenAut5 ^ (2 * 1) = petersenAut5 * petersenAut5 := by rw [mul_one, sq]
    rw [h2]
    change petersenAut5Fun (petersenAut5Fun u) ≠ u
    revert u; decide
  · simp only [dispSet, Finset.mem_filter, Finset.mem_univ, true_and, pow_one]
    change Petersen.Adj 0 (petersenAut5Fun 0)
    decide

theorem nonvac_frobenius_all_four_disjoint :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (d : ℕ)
      (_ : IsMooreGraph G d) (x y : G ≃g G) (p r : ℕ)
      (_ : (p = 7 ∧ (r % 7 = 2 ∨ r % 7 = 4)) ∨
           (p = 13 ∧ (r % 13 = 3 ∨ r % 13 = 9)) ∨
           (p = 19 ∧ (r % 19 = 7 ∨ r % 19 = 11)) ∨
           (p = 11 ∧ (r % 11 = 3 ∨ r % 11 = 4 ∨ r % 11 = 5 ∨ r % 11 = 9)))
      (_ : x ^ p = 1) (_ : y * x * y⁻¹ = x ^ r) (k : ℕ), True :=
  ⟨Fin 5, inferInstance, inferInstance, Cycle5, inferInstance, 2,
    cycle5_isMooreGraph, 1, 1, 7, 2, Or.inl ⟨rfl, Or.inl rfl⟩,
    one_pow 7, by simp, 1, trivial⟩

theorem nonvac_edge_subconstituent_delsarte_farkas :
    ∃ (_a₂ _a₃ : ℚ), True :=
  ⟨0, 0, trivial⟩

theorem nonvac_no_wreath_matching_exists_of_not_isPerfect :
    ∃ (q r : ℕ) (_ : 3 ≤ q) (_ : 1 ≤ r)
      (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : ¬Group.IsPerfect G)
      (block : Fin q → G) (_ : IsBalancedPartition block r), True := by
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  refine ⟨4, 2, by omega, by omega, Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, not_isPerfect_of_dvd_56 (by rw [hcard]; decide) (by rw [hcard]),
    fun i : Fin 4 => Multiplicative.ofAdd (i.val : ZMod 2), ?_, trivial⟩
  intro h; revert h; decide

theorem nonvac_not_isPerfect_of_dvd_56 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (_ : Fintype.card G ∣ 56) (_ : 2 ≤ Fintype.card G), True := by
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  exact ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    by rw [hcard]; decide, by rw [hcard], trivial⟩

theorem nonvac_moore57_no_wreath_exists_dvd_56 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (_ : Fintype.card G ∣ 56) (_ : 2 ≤ Fintype.card G)
      (block : Fin 56 → G) (_ : IsBalancedPartition block (56 / Fintype.card G)), True := by
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance,
    by rw [hcard]; decide, by rw [hcard],
    fun i : Fin 56 => Multiplicative.ofAdd (i.val : ZMod 2), ?_, trivial⟩
  intro h
  rw [hcard]
  change (Finset.univ.filter fun i : Fin 56 =>
      Multiplicative.ofAdd (i.val : ZMod 2) = h).card = 28
  have hcases : h = Multiplicative.ofAdd (0 : ZMod 2) ∨ h = Multiplicative.ofAdd (1 : ZMod 2) := by
    have : ∀ x : Multiplicative (ZMod 2),
        x = Multiplicative.ofAdd (0 : ZMod 2) ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    exact this h
  rcases hcases with rfl | rfl
  · trans (Finset.univ : Finset (Fin 28)).card
    · refine Finset.card_bij (fun i _ => (⟨i.val / 2, by omega⟩ : Fin 28)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (i₁.val : ZMod 2) = 0 := Multiplicative.ofAdd.injective (Finset.mem_filter.mp hi₁).2
        have h2 : (i₂.val : ZMod 2) = 0 := Multiplicative.ofAdd.injective (Finset.mem_filter.mp hi₂).2
        have hm1 : i₁.val % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff i₁.val 2).mp h1)
        have hm2 : i₂.val % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff i₂.val 2).mp h2)
        have hv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨2 * k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · congr 1
          exact (ZMod.natCast_eq_zero_iff (2 * k.val) 2).mpr ⟨k.val, rfl⟩
        · exact Fin.ext (by dsimp only; omega)
    · simp
  · trans (Finset.univ : Finset (Fin 28)).card
    · refine Finset.card_bij (fun i _ => (⟨i.val / 2, by omega⟩ : Fin 28)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (i₁.val : ZMod 2) = 1 := Multiplicative.ofAdd.injective (Finset.mem_filter.mp hi₁).2
        have h2 : (i₂.val : ZMod 2) = 1 := Multiplicative.ofAdd.injective (Finset.mem_filter.mp hi₂).2
        have hm1 : i₁.val % 2 ≠ 0 := fun hmod => by
          have hz := (ZMod.natCast_eq_zero_iff i₁.val 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)
          rw [h1] at hz; exact one_ne_zero hz
        have hm2 : i₂.val % 2 ≠ 0 := fun hmod => by
          have hz := (ZMod.natCast_eq_zero_iff i₂.val 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)
          rw [h2] at hz; exact one_ne_zero hz
        have hv : i₁.val / 2 = i₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨2 * k.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · congr 1
          have h0 : ((2 * k.val : ℕ) : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff (2 * k.val) 2).mpr ⟨k.val, rfl⟩
          simp [Nat.cast_add, h0]
        · exact Fin.ext (by dsimp only; omega)
    · simp

theorem nonvac_no_half_fiber_bipartition_exists :
    ∃ (q : ℕ) (_ : 4 ≤ q) (_ : Even q) (B : Finset (Fin q)) (_ : B.card = q / 2), True :=
  ⟨4, le_rfl, ⟨2, rfl⟩, {(0 : Fin 4), 1}, by decide, trivial⟩

theorem nonvac_gauge_action_stabilizer_exact :
    ∃ (q : ℕ) (_ : 4 ≤ q) (z0 z1 : Fin q) (_ : z0 ≠ z1), True :=
  ⟨4, le_rfl, (0 : Fin 4), (1 : Fin 4), by decide, trivial⟩

/-! ## Section 2: Conditional Open-Problem Receipts `L ↔ ¬ Moore57Nonexistence` (12 Theorems) -/

private theorem base_moore57_iff :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence := by
  constructor
  · rintro ⟨V, hF, _, G, hD, hG, _⟩ hne
    exact hne ⟨V, hF, G, hD, hG⟩
  · intro h
    obtain ⟨W, hF, H, hD, hG⟩ := not_not.mp h
    exact ⟨W, hF, Classical.decEq W, H, hD, hG, trivial⟩

theorem cond_moore57_spectral_and_hoffman_rigidity :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_automorphism_order7_49_343 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_odd_order_and_p5_equitability :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_c15_c65_automorphism_obstructions :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_coclique_edge_subconstituent_le_398 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G)
      (u v : V) (_ : G.Adj u v) (C : Finset V)
      (_ : IsCoclique G C) (_ : C ⊆ edgeSubconstituent G u v), True) ↔
      ¬ Moore57Nonexistence := by
  constructor
  · rintro ⟨V, hF, _, G, hD, hG, _, _, _, _, _, _, _⟩ hne
    exact hne ⟨V, hF, G, hD, hG⟩
  · intro h
    obtain ⟨W, hF, H, hD, hG⟩ := not_not.mp h
    letI := hF
    letI := hD
    letI := Classical.decEq W
    obtain ⟨u⟩ := hG.nonempty
    have hpos : 0 < (H.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree, hG.regular u]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have huv : H.Adj u v := (mem_neighborFinset H u v).mp hv
    exact ⟨W, hF, inferInstance, H, hD, hG, u, v, huv, ∅,
      by simp [IsCoclique], Finset.empty_subset _, trivial⟩

theorem cond_coclique_secondNeighborhood_le_399 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G)
      (v₀ : V) (C : Finset V)
      (_ : IsCoclique G C) (_ : C ⊆ (insert v₀ (G.neighborFinset v₀))ᶜ), True) ↔
      ¬ Moore57Nonexistence := by
  constructor
  · rintro ⟨V, hF, _, G, hD, hG, _, _, _, _, _⟩ hne
    exact hne ⟨V, hF, G, hD, hG⟩
  · intro h
    obtain ⟨W, hF, H, hD, hG⟩ := not_not.mp h
    letI := hF
    letI := hD
    letI := Classical.decEq W
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨W, hF, inferInstance, H, hD, hG, v₀, ∅,
      by simp [IsCoclique], Finset.empty_subset _, trivial⟩

theorem cond_terwilliger_bordered_psd_trace_le_400 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G)
      (X : Matrix V V ℚ)
      (_ : ∀ w : V → ℚ, 0 ≤ dotProduct w (X.mulVec w))
      (_ : ∀ u v : V, G.Adj u v → X u v = 0)
      (_ : X.trace ^ 2 ≤ ∑ u : V, ∑ v : V, X u v), True) ↔
      ¬ Moore57Nonexistence := by
  constructor
  · rintro ⟨V, hF, _, G, hD, hG, _, _, _, _, _⟩ hne
    exact hne ⟨V, hF, G, hD, hG⟩
  · intro h
    obtain ⟨W, hF, H, hD, hG⟩ := not_not.mp h
    letI := hF
    letI := hD
    letI := Classical.decEq W
    exact ⟨W, hF, inferInstance, H, hD, hG, (0 : Matrix W W ℚ),
      fun _ => by simp, fun _ _ _ => rfl, by simp, trivial⟩

theorem cond_moore57_edge_disjoint_400_coclique_rigidity :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_subgraph_and_packing_bounds :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_coclique_343_rigidity :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_regular_and_coloring_rigidity :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G), True) ↔
      ¬ Moore57Nonexistence :=
  base_moore57_iff

theorem cond_moore57_no_per_fiber_half_bipartition_exists :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : IsMoore57 G)
      (_ : V), True) ↔
      ¬ Moore57Nonexistence := by
  constructor
  · rintro ⟨V, hF, _, G, hD, hG, _, _⟩ hne
    exact hne ⟨V, hF, G, hD, hG⟩
  · intro h
    obtain ⟨W, hF, H, hD, hG⟩ := not_not.mp h
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨W, hF, Classical.decEq W, H, hD, hG, v₀, trivial⟩

/-! ## Section 3: Affirmative and Negative Tests for All 45 Non-Exempt Definitions in `Challenge.lean` -/

-- 1. `IsMooreGraph`
theorem sanity_IsMooreGraph_pos : IsMooreGraph Cycle5 2 :=
  cycle5_isMooreGraph

theorem sanity_IsMooreGraph_neg : ¬ IsMooreGraph Cycle5 3 := by
  intro h
  have h3 := h.regular 0
  have h2 := cycle5_isMooreGraph.regular 0
  omega

-- 2. `IsMoore57`
theorem sanity_IsMoore57_pos :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMoore57 G ↔ IsMooreGraph G 57 :=
  fun _ _ _ _ => Iff.rfl

theorem sanity_IsMoore57_neg : ¬ IsMoore57 Cycle5 := by
  intro h
  have h57 := h.regular 0
  have h2 := cycle5_isMooreGraph.regular 0
  omega

-- 3. `edgeSubconstituent`
theorem sanity_edgeSubconstituent_pos : (edgeSubconstituent Cycle5 0 1).card = 1 := by
  decide

theorem sanity_edgeSubconstituent_neg : (0 : Fin 5) ∉ edgeSubconstituent Cycle5 0 1 := by
  decide

-- 4. `adjQ`
theorem sanity_adjQ_pos : adjQ Cycle5 0 1 = 1 := by
  have h : Cycle5.Adj 0 1 := by decide
  simp [adjQ, adjMatrix_apply, h]

theorem sanity_adjQ_neg : adjQ Cycle5 0 0 ≠ 1 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp [adjQ, adjMatrix_apply, h]

-- 5. `allOnes`
theorem sanity_allOnes_pos : allOnes (Fin 5) 0 1 = 1 := rfl

theorem sanity_allOnes_neg : allOnes (Fin 5) 0 1 ≠ 0 := by
  norm_num [allOnes_apply]

-- 6. `N7`
theorem sanity_N7_pos : N7 Cycle5 0 0 = 399 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [N7, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

theorem sanity_N7_neg : N7 Cycle5 0 0 ≠ 0 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [N7, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

-- 7. `Nm8`
theorem sanity_Nm8_pos : Nm8 Cycle5 0 0 = 456 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [Nm8, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

theorem sanity_Nm8_neg : Nm8 Cycle5 0 0 ≠ 0 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [Nm8, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

-- 8. `E57`
theorem sanity_E57_pos : E57 (Fin 5) 0 0 = 1 / 3250 := by
  simp only [E57, Matrix.smul_apply, allOnes_apply, smul_eq_mul]
  norm_num

theorem sanity_E57_neg : E57 (Fin 5) 0 0 ≠ 0 := by
  simp only [E57, Matrix.smul_apply, allOnes_apply, smul_eq_mul]
  norm_num

-- 9. `E7`
theorem sanity_E7_pos : E7 Cycle5 0 0 = 399 / 750 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [E7, N7, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

theorem sanity_E7_neg : E7 Cycle5 0 0 ≠ 0 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [E7, N7, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

-- 10. `Em8`
theorem sanity_Em8_pos : Em8 Cycle5 0 0 = 456 / 975 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [Em8, Nm8, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

theorem sanity_Em8_neg : Em8 Cycle5 0 0 ≠ 0 := by
  have h : ¬Cycle5.Adj 0 0 := Cycle5.loopless.irrefl 0
  simp only [Em8, Nm8, adjQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, adjMatrix_apply, allOnes_apply, smul_eq_mul, if_neg h]
  norm_num

-- 11. `IsZpIntegralMat`
theorem sanity_IsZpIntegralMat_pos : IsZpIntegralMat 7 (allOnes (Fin 2)) := by
  intro u w
  rw [allOnes_apply]
  norm_num

theorem sanity_IsZpIntegralMat_neg : ¬ IsZpIntegralMat 3 petersenE1 :=
  petersen_p3_counterexample.1

-- 12. `permMatrix`
theorem sanity_permMatrix_pos : permMatrix petersenAut3 0 0 = 1 := by
  have h : petersenAut3 0 = 0 := rfl
  simp [permMatrix, h]

theorem sanity_permMatrix_neg : permMatrix petersenAut3 0 1 ≠ 1 := by
  have h : petersenAut3 0 ≠ 1 := by change petersenAut3Fun 0 ≠ 1; decide
  simp [permMatrix, h]

-- 13. `edgesBetween`
theorem sanity_edgesBetween_pos : edgesBetween Cycle5 {0} {1} = 1 := by
  decide

theorem sanity_edgesBetween_neg : edgesBetween Cycle5 {0} {2} ≠ 1 := by
  decide

-- 14. `IsCoclique`
theorem sanity_IsCoclique_pos : IsCoclique Cycle5 {0, 2} := by
  unfold IsCoclique
  decide

theorem sanity_IsCoclique_neg : ¬ IsCoclique Cycle5 {0, 1} := by
  intro h
  exact h 0 (by simp) 1 (by simp) (by decide)

-- 15. `Depth2MatchingSystem`
theorem sanity_Depth2MatchingSystem_pos : Nonempty (Depth2MatchingSystem 2) := by
  obtain ⟨_, _, _, M, _, _⟩ := petersen_isMooreGraph.exists_depth2MatchingSystem 0 1 (by decide)
  exact ⟨M⟩

theorem sanity_Depth2MatchingSystem_neg : ¬ Nonempty (Depth2MatchingSystem 3) := by
  rintro ⟨M⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let a : Fin 3 := M.P 0 1 0
  let b : Fin 3 := M.P 0 2 0
  let c : Fin 3 := M.P 1 2 a
  have ha0 : a ≠ 0 := by
    intro h
    have h1 : M.P 0 1 0 = M.P 0 0 0 := by rw [M.diag 0]; exact h
    exact h01.symm ((M.row_bij 0 0).1 h1)
  have hb0 : b ≠ 0 := by
    intro h
    have h1 : M.P 0 2 0 = M.P 0 0 0 := by rw [M.diag 0]; exact h
    exact h02.symm ((M.row_bij 0 0).1 h1)
  have hab : a ≠ b := fun h => h12 ((M.row_bij 0 0).1 h)
  have hc0 : c ≠ 0 := M.two_step_ne_self h02 h01.symm h12 0
  have hcb : c ≠ b := M.two_step_ne_direct h02 h01.symm h12 0
  have hca : c ≠ a := by
    intro h
    have h1 : M.P 1 2 a = M.P 1 1 a := by rw [M.diag 1]; exact h
    exact h12.symm ((M.row_bij 1 a).1 h1)
  have hvals : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 := ⟨a.isLt, b.isLt, c.isLt⟩
  have ha0' : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
  have hb0' : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hc0' : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
  have hcb' : c.val ≠ b.val := fun h => hcb (Fin.ext h)
  have hca' : c.val ≠ a.val := fun h => hca (Fin.ext h)
  omega

-- 16. `IsBalancedPartition`
theorem sanity_IsBalancedPartition_pos :
    IsBalancedPartition (fun i : Fin 4 => Multiplicative.ofAdd (i.val : ZMod 2)) 2 := by
  intro h; revert h; decide

theorem sanity_IsBalancedPartition_neg :
    ¬ IsBalancedPartition (fun _ : Fin 4 => (1 : Multiplicative (ZMod 2))) 2 := by
  intro h
  have h1 := h (1 : Multiplicative (ZMod 2))
  rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin] at h1
  omega

-- 17. `InWreathProduct`
theorem sanity_InWreathProduct_pos :
    InWreathProduct (fun i : Fin 4 => Multiplicative.ofAdd (i.val : ZMod 2))
      (1 : Equiv.Perm (Fin 4)) :=
  ⟨1, fun _ => by simp⟩

theorem sanity_InWreathProduct_neg :
    ¬ InWreathProduct (fun i : Fin 4 => Multiplicative.ofAdd (i.val : ZMod 2))
      (Equiv.swap (0 : Fin 4) 1) := by
  rintro ⟨g, hg⟩
  have h0 := hg 0
  have h2 := hg 2
  have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have hs2 : Equiv.swap (0 : Fin 4) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rw [hs0] at h0
  rw [hs2] at h2
  have hno : ∀ x : Multiplicative (ZMod 2),
      ¬(Multiplicative.ofAdd ((1 : Fin 4).val : ZMod 2) =
          Multiplicative.ofAdd ((0 : Fin 4).val : ZMod 2) * x ∧
        Multiplicative.ofAdd ((2 : Fin 4).val : ZMod 2) =
          Multiplicative.ofAdd ((2 : Fin 4).val : ZMod 2) * x) := by decide
  exact hno g ⟨h0, h2⟩

-- 18. `nPSD`
theorem sanity_nPSD_pos : nPSD 0 = 400 := rfl

theorem sanity_nPSD_neg : nPSD 50 ≠ 2900 := by decide

-- 19. `Fix`
theorem sanity_Fix_pos : (0 : Fin 10) ∈ Fix petersenAut3 := by
  simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem sanity_Fix_neg : (1 : Fin 10) ∉ Fix petersenAut3 := by
  simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
  change petersenAut3Fun 1 ≠ 1
  decide

-- 20. `a0`
theorem sanity_a0_pos : a0 petersenAut3 = 1 :=
  petersen_p3_counterexample.2.1

theorem sanity_a0_neg : a0 petersenAut3 ≠ 0 := by
  have h : a0 petersenAut3 = 1 := petersen_p3_counterexample.2.1
  omega

-- 21. `dispSet`
theorem sanity_dispSet_pos : (0 : Fin 10) ∈ dispSet Petersen petersenAut5 1 := by
  simp only [dispSet, Finset.mem_filter, Finset.mem_univ, true_and, pow_one]
  change Petersen.Adj 0 (petersenAut5Fun 0)
  decide

theorem sanity_dispSet_neg : (0 : Fin 10) ∉ dispSet Petersen petersenAut3 1 := by
  simp only [dispSet, Finset.mem_filter, Finset.mem_univ, true_and, pow_one]
  change ¬Petersen.Adj 0 (petersenAut3Fun 0)
  decide

-- 22. `a1`
theorem sanity_a1_pos : a1 Petersen petersenAut5 = 5 := by
  simpa [a1, dispSet] using petersen_p5_counterexample.2.2.1

theorem sanity_a1_neg : a1 Petersen petersenAut3 ≠ 5 := by
  have h : a1 Petersen petersenAut3 = 0 := by
    simpa [a1, dispSet] using petersen_p3_counterexample.2.2.1
  omega

-- 23. `permMat`
theorem sanity_permMat_pos : permMat (1 : Equiv.Perm (Fin 3)) 0 0 = 1 := by
  simp [permMat]

theorem sanity_permMat_neg : permMat (1 : Equiv.Perm (Fin 3)) 0 1 ≠ 1 := by
  simp [permMat]

-- 24. `IsSymmDerangementFamily`
theorem sanity_IsSymmDerangementFamily_pos :
    IsSymmDerangementFamily (fun x y : Fin 2 =>
      if x = y then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) := by
  refine ⟨fun x => by simp, fun x y => ?_, fun x y hxy a => ?_⟩
  · by_cases h : x = y
    · subst h; simp
    · have hyx : y ≠ x := Ne.symm h
      simp only [h, hyx, ↓reduceIte]
      have hsq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by
        apply Equiv.ext
        intro i; fin_cases i
        · change Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 0) = 0
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        · change Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 1) = 1
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact eq_inv_of_mul_eq_one_left hsq
  · simp only [hxy, ↓reduceIte]
    fin_cases a
    · change Equiv.swap (0 : Fin 2) 1 0 ≠ 0
      rw [Equiv.swap_apply_left]; decide
    · change Equiv.swap (0 : Fin 2) 1 1 ≠ 1
      rw [Equiv.swap_apply_right]; decide

theorem sanity_IsSymmDerangementFamily_neg :
    ¬ IsSymmDerangementFamily (fun _ _ : Fin 2 => (1 : Equiv.Perm (Fin 2))) := by
  rintro ⟨_, _, hder⟩
  exact hder 0 1 (by decide) 0 rfl

-- 25. `gaugeAct`
theorem sanity_gaugeAct_pos :
    gaugeAct (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2)) (fun _ _ => 1) 0 1 = 1 := by
  simp [gaugeAct]

theorem sanity_gaugeAct_neg :
    gaugeAct (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2))
      (fun _ _ => Equiv.swap 0 1) 0 1 ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp only [gaugeAct, _root_.one_mul, _root_.inv_one, _root_.mul_one,
    Equiv.Perm.one_apply] at h0
  rw [Equiv.swap_apply_left] at h0
  exact absurd h0 (by decide)

-- 26. `c15SchurAdmissible`
theorem sanity_c15SchurAdmissible_pos : c15SchurAdmissible 50 5 :=
  ⟨by omega, 0, by omega, -1, 0, -4, 3,
    by omega, by omega, by omega, by omega,
    ⟨113, by omega⟩, by omega, ⟨116, by omega⟩, by omega,
    ⟨116, by omega⟩, by omega, ⟨115, by omega⟩, by omega,
    ⟨104, by omega⟩, by omega, ⟨102, by omega⟩, by omega,
    ⟨100, by omega⟩, by omega, ⟨101, by omega⟩, by omega,
    3, 0, by omega, by omega, by omega⟩

theorem sanity_c15SchurAdmissible_neg : ¬ c15SchurAdmissible 600 5 := by
  rintro ⟨hle, _⟩
  omega

-- 27. `vertexSchemeVal`
theorem sanity_vertexSchemeVal_pos : vertexSchemeVal 0 = 1 := by decide

theorem sanity_vertexSchemeVal_neg : vertexSchemeVal 1 ≠ 1 := by decide

-- 28. `vertexSchemeMult`
theorem sanity_vertexSchemeMult_pos : vertexSchemeMult 2 = 1672 := by decide

theorem sanity_vertexSchemeMult_neg : vertexSchemeMult 2 ≠ 0 := by decide

-- 29. `vertexSchemeP`
theorem sanity_vertexSchemeP_pos : vertexSchemeP 2 2 = 7 := by decide

theorem sanity_vertexSchemeP_neg : vertexSchemeP 3 2 ≠ 7 := by decide

-- 30. `vertexSchemePijk`
theorem sanity_vertexSchemePijk_pos : vertexSchemePijk 3 3 3 = 2971 := by decide

theorem sanity_vertexSchemePijk_neg : vertexSchemePijk 1 2 0 ≠ 1 := by decide

-- 31. `edgeSchemeVal`
theorem sanity_edgeSchemeVal_pos : edgeSchemeVal 2 = 2970 := by decide

theorem sanity_edgeSchemeVal_neg : edgeSchemeVal 2 ≠ 55 := by decide

-- 32. `edgeSchemeMult`
theorem sanity_edgeSchemeMult_pos : edgeSchemeMult 1 = 1617 := by decide

theorem sanity_edgeSchemeMult_neg : edgeSchemeMult 4 ≠ 1617 := by decide

-- 33. `edgeSchemeP`
theorem sanity_edgeSchemeP_pos : edgeSchemeP 4 2 = 9 := by decide

theorem sanity_edgeSchemeP_neg : edgeSchemeP 1 2 ≠ 9 := by decide

-- 34. `edgeSchemePijk`
theorem sanity_edgeSchemePijk_pos : edgeSchemePijk 2 2 2 = 2811 := by decide

theorem sanity_edgeSchemePijk_neg : edgeSchemePijk 1 1 1 ≠ 1 := by decide

-- 35. `fourCellSize`
theorem sanity_fourCellSize_pos : fourCellSize 343 0 = 343 := by decide

theorem sanity_fourCellSize_neg : fourCellSize 343 1 ≠ 343 := by decide

-- 36. `fourCellEdges`
theorem sanity_fourCellEdges_pos : fourCellEdges 343 1 2 = 456 := by decide

theorem sanity_fourCellEdges_neg : fourCellEdges 343 0 1 ≠ 456 := by decide

-- 37. `fourCellGram`
theorem sanity_fourCellGram_pos : fourCellGram 1 400 50 (-1) 0 0 = 399 := by decide

theorem sanity_fourCellGram_neg : fourCellGram 1 400 50 (-1) 0 1 ≠ 399 := by decide

-- 38. `fourCellPrincipalMinor`
theorem sanity_fourCellPrincipalMinor_pos :
    fourCellPrincipalMinor (fourCellGram 343 455 (-65) 1) (6 : Fin 15) = 0 := by decide

theorem sanity_fourCellPrincipalMinor_neg :
    fourCellPrincipalMinor (fourCellGram 344 455 (-65) 1) (6 : Fin 15) ≠ 0 := by decide

-- 39. `moore57PrimeProfile`
theorem sanity_moore57PrimeProfile_pos : moore57PrimeProfile 3 10 0 15 :=
  Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem sanity_moore57PrimeProfile_neg : ¬ moore57PrimeProfile 2 56 0 0 := by
  rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;>
    exact absurd hp (by decide)

-- 40. `fixedSubgraphCompat`
theorem sanity_fixedSubgraphCompat_pos : fixedSubgraphCompat 5 10 15 0 0 :=
  ⟨Nat.zero_le 10, Nat.zero_le 15, ⟨2, rfl⟩, ⟨3, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩

theorem sanity_fixedSubgraphCompat_neg : ¬ fixedSubgraphCompat 5 10 15 5 5 := by
  rintro ⟨_, _, _, _, _, hdeg⟩
  rcases hdeg with h0 | ⟨_, _, hpet, _, _⟩
  · exact absurd h0 (by decide)
  · rcases hpet ⟨rfl, rfl⟩ with
      ⟨h1, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, _, ⟨k, hk⟩⟩ | ⟨h10, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · clear * - hk; omega
    · exact absurd h10 (by decide)

-- 41. `cyclicSchurMultsOk`
theorem sanity_cyclicSchurMultsOk_pos : cyclicSchurMultsOk 5 3 3250 0 10 0 := by
  dsimp only [cyclicSchurMultsOk]
  exact ⟨⟨by norm_num, ⟨218, by norm_num⟩⟩, ⟨by norm_num, ⟨218, by norm_num⟩⟩,
         ⟨by norm_num, ⟨216, by norm_num⟩⟩, ⟨by norm_num, ⟨216, by norm_num⟩⟩⟩

theorem sanity_cyclicSchurMultsOk_neg : ¬ cyclicSchurMultsOk 5 3 3250 1 10 0 := by
  intro h
  dsimp only [cyclicSchurMultsOk] at h
  rcases h with ⟨_, _, _, ⟨_, ⟨k, hk⟩⟩⟩
  clear * - hk
  norm_num at hk
  omega

-- 42. `frobeniusSchurMultsOk`
theorem sanity_frobeniusSchurMultsOk_pos : frobeniusSchurMultsOk 13 3 3250 0 10 := by
  dsimp only [frobeniusSchurMultsOk]
  exact ⟨⟨by norm_num, ⟨90, by norm_num⟩⟩,
         ⟨by norm_num, ⟨80, by norm_num⟩⟩,
         ⟨by norm_num, ⟨250, by norm_num⟩⟩⟩

theorem sanity_frobeniusSchurMultsOk_neg : ¬ frobeniusSchurMultsOk 13 3 3250 1 10 := by
  intro h
  dsimp only [frobeniusSchurMultsOk] at h
  rcases h with ⟨_, _, ⟨_, ⟨k, hk⟩⟩⟩
  clear * - hk
  norm_num at hk
  omega

-- 43. `cyclicSemiprimeAdmissible`
theorem sanity_cyclicSemiprimeAdmissible_pos :
    cyclicSemiprimeAdmissible 7 5 (16, 147, 15) (50, 175, 175) (1, 42, 0) :=
  (semiprime_19_displacement_census.2.2.1 _ _ _).mpr ⟨rfl, rfl, rfl⟩

theorem sanity_cyclicSemiprimeAdmissible_neg :
    ¬ cyclicSemiprimeAdmissible 13 5 (0, 65, 0) (0, 50, 0) (0, 440, 0) := by
  intro h
  have hcases := semiprime_19_displacement_census.1 13 5 _ _ _ h
  rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

-- 44. `frobeniusSemiprimeAdmissible`
theorem sanity_frobeniusSemiprimeAdmissible_pos :
    frobeniusSemiprimeAdmissible 13 3 (0, 65, 0) (10, 0, 15) :=
  (semiprime_19_displacement_census.2.2.2.2.2.2.1 _ _).mpr ⟨rfl, rfl⟩

theorem sanity_frobeniusSemiprimeAdmissible_neg :
    ¬ frobeniusSemiprimeAdmissible 7 5 (16, 147, 15) (50, 175, 175) := by
  rintro ⟨_, ⟨k, hk⟩, _⟩
  clear * - hk
  omega

-- 45. `petersenGraph`
/-- `petersenGraph` joins `0` and `1` (outer 5-cycle edge). -/
theorem sanity_petersenGraph_pos : petersenGraph.Adj 0 1 := by decide

/-- `petersenGraph` does not join `0` and `2`. -/
theorem sanity_petersenGraph_neg : ¬ petersenGraph.Adj 0 2 := by decide

end MooreGraph57.Sanity
