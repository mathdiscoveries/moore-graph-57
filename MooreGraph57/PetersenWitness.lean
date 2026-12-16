/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57.Defs
public import MooreGraph57.Basic

import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simproc.Factors
/-!
# Named Petersen witness (`MooreGraph57.PetersenWitness`)

`petersenGraph` writes the Petersen graph as explicit adjacency lists
(byte-identical to `Challenge.lean`). It pins the witness of
`exists_petersen_p3_p5_brauer_counterexamples`: the Brauer trace-rank
failure facts are proved on the library graph `Petersen` from its public
lemmas and transferred along `petersenGraph = Petersen`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix SimpleGraph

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

/-- The `p = 3, 5` Brauer trace–rank failure facts for a graph `G` on `Fin 10`: `G` is a
degree-3 Moore graph with an order-`3` automorphism on `E_1` and an order-`5` automorphism on
`E_{-2}`, each with spectral trace `-1` (the conjunction stated in
`petersenGraph_p3_p5_brauer_counterexamples`). -/
def PetersenBrauerFacts (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : Prop :=
  IsMooreGraph G 3 ∧
    (∃ g3 : G ≃g G,
      let E1 : Matrix (Fin 10) (Fin 10) ℚ :=
        (1 / 6 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) +
          (2 : ℚ) • adjQ G - allOnes (Fin 10))
      orderOf g3 = 3 ∧ E1 * E1 = E1 ∧ ¬IsZpIntegralMat 3 E1 ∧
      a0 g3 = 1 ∧ a1 G g3 = 0 ∧ (permMatrix g3 * E1).trace = -1) ∧
    (∃ g5 : G ≃g G,
      let Em2 : Matrix (Fin 10) (Fin 10) ℚ :=
        (1 / 15 : ℚ) • ((5 : ℚ) • (1 : Matrix (Fin 10) (Fin 10) ℚ) -
          (5 : ℚ) • adjQ G + allOnes (Fin 10))
      orderOf g5 = 5 ∧ Em2 * Em2 = Em2 ∧ ¬IsZpIntegralMat 5 Em2 ∧
      a0 g5 = 0 ∧ a1 G g5 = 5 ∧ (permMatrix g5 * Em2).trace = -1)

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

/-- The library Petersen graph `Petersen` satisfies `PetersenBrauerFacts`. -/
theorem petersen_brauerFacts : PetersenBrauerFacts Petersen := by
  unfold PetersenBrauerFacts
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
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime hpow hne1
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
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime hpow hne1
  obtain ⟨h3_nz, h3_a0, h3_a1, h3_tr⟩ := petersen_p3_counterexample
  obtain ⟨h5_nz, h5_a0, h5_a1, h5_tr⟩ := petersen_p5_counterexample
  refine ⟨petersen_isMooreGraph,
    ⟨petersenAut3, hord3, hE1_sq, h3_nz, h3_a0, ?_, h3_tr⟩,
    ⟨petersenAut5, hord5, hEm2_sq, h5_nz, h5_a0, ?_, h5_tr⟩⟩
  · simpa [a1, dispSet] using h3_a1
  · simpa [a1, dispSet] using h5_a1

/-- The exposed `fromRel` adjacency lists `petersenGraph` (stated above,
byte-identical to `Challenge.lean`) describe the library graph `Petersen`. -/
theorem petersenGraph_eq_Petersen : petersenGraph = Petersen := by
  ext v w
  revert v w
  decide

/-- `PetersenBrauerFacts` holds for every graph equal to `Petersen`, whatever its
`DecidableRel` instance. -/
theorem petersenBrauerFacts_of_eq (G : SimpleGraph (Fin 10)) [hD : DecidableRel G.Adj]
    (h : G = Petersen) : PetersenBrauerFacts G := by
  subst h
  obtain rfl : hD = instDecidableRelPetersen := Subsingleton.elim _ _
  exact petersen_brauerFacts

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
  exact petersenBrauerFacts_of_eq petersenGraph petersenGraph_eq_Petersen

end MooreGraph57
