/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57.Defs

import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MooreGraph57.TableIdentitiesCore

/-!
# Association-Scheme Structure-Constant Identities (`MooreGraph57.TableIdentities`)

Bridges the zero-Mathlib pure-kernel table certifications in `MooreGraph57.TableIdentitiesCore`
to the public `Fin 4` / `Fin 5` `Finset.sum` statements for the supplied `64`-entry vertex
subconstituent table (`Γ₂(v₀)`, `|V| = 3192`) and `125`-entry edge subconstituent table
(`R_{uv}`, `|V| = 3136`).

Generated and checked by AI systems.
-/

section TableIdentitiesBridge

namespace MooreGraph57

open Finset

private theorem sum_fin4 (f : Fin 4 → ℤ) :
    (∑ h : Fin 4, f h) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have huniv : (Finset.univ : Finset (Fin 4)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext x
    simp only [Finset.mem_univ, true_iff]
    fin_cases x <;> decide
  have h0 : (⟨0, by decide⟩ : Fin 4) ∉
      ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) := by decide
  have h1 : (⟨1, by decide⟩ : Fin 4) ∉
      ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4)) := by decide
  have h23 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_pair h23]
  ring

private theorem sum_fin5 (f : Fin 5 → ℤ) :
    (∑ h : Fin 5, f h) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  have huniv : (Finset.univ : Finset (Fin 5)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
    ext x
    simp only [Finset.mem_univ, true_iff]
    fin_cases x <;> decide
  have h0 : (⟨0, by decide⟩ : Fin 5) ∉
      ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 5)) := by
    decide
  have h1 : (⟨1, by decide⟩ : Fin 5) ∉
      ({⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 5)) := by decide
  have h2 : (⟨2, by decide⟩ : Fin 5) ∉
      ({⟨3, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 5)) := by decide
  have h34 : (⟨3, by decide⟩ : Fin 5) ≠ ⟨4, by decide⟩ := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_pair h34]
  ring

private theorem vertexSchemeVal_eq (t : Fin 4) :
    vertexSchemeVal t = TableIdentitiesCore.vVal t.val := rfl

private theorem vertexSchemeMult_eq (h : Fin 4) :
    vertexSchemeMult h = TableIdentitiesCore.vMult h.val := rfl

private theorem vertexSchemeP_eq (h i : Fin 4) :
    vertexSchemeP h i = TableIdentitiesCore.vP h.val i.val := rfl

private theorem vertexSchemePijk_eq (i j t : Fin 4) :
    vertexSchemePijk i j t = TableIdentitiesCore.vPijk i.val j.val t.val := rfl

private theorem edgeSchemeVal_eq (t : Fin 5) :
    edgeSchemeVal t = TableIdentitiesCore.eVal t.val := rfl

private theorem edgeSchemeMult_eq (h : Fin 5) :
    edgeSchemeMult h = TableIdentitiesCore.eMult h.val := rfl

private theorem edgeSchemeP_eq (h i : Fin 5) :
    edgeSchemeP h i = TableIdentitiesCore.eP h.val i.val := rfl

private theorem edgeSchemePijk_eq (i j t : Fin 5) :
    edgeSchemePijk i j t = TableIdentitiesCore.ePijk i.val j.val t.val := rfl

end MooreGraph57

end TableIdentitiesBridge

@[expose] public section

namespace MooreGraph57

open Finset

/-- **Vertex-Subconstituent `64`-Entry Association-Scheme Structure-Constant Identities:**
For the supplied `3`-class association-scheme parameters (`|V| = 3192`, valencies
`vertexSchemeVal`, spectral multiplicities `vertexSchemeMult`, first eigenmatrix
`vertexSchemeP`, and `64`-entry intersection-number table `vertexSchemePijk`), certifies
unconditionally in `ℤ`:
1. valencies and multiplicities each sum to `3192`;
2. every entry `p_{ij}^t` is nonnegative and symmetric (`p_{ij}^t = p_{ji}^t`);
3. all `64` denominator-cleared structure-constant identities
   `∑_h m_h P_{hi} P_{hj} P_{ht} = 3192 · k_t · p_{ij}^t`;
4. all `64` eigenmatrix homomorphism identities `P_{hi} P_{hj} = ∑_t p_{ij}^t P_{ht}` and
   all `16` valency-sum identities `∑_t p_{ij}^t k_t = k_i k_j`.
Certifies the supplied arrays; deriving those eigenmatrices from graph incidence on a
degree-`57` Moore graph is a separate claim. -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin4]
    simp only [vertexSchemeVal_eq]
    exact TableIdentitiesCore.vertexValSum_ok
  · rw [sum_fin4]
    simp only [vertexSchemeMult_eq]
    exact TableIdentitiesCore.vertexMultSum_ok
  · intro i j t
    rw [sum_fin4]
    simp only [vertexSchemeVal_eq, vertexSchemeMult_eq, vertexSchemeP_eq, vertexSchemePijk_eq]
    exact TableIdentitiesCore.vertex_triple_identities i.val j.val t.val i.isLt j.isLt t.isLt
  · intro h i j
    rw [sum_fin4]
    simp only [vertexSchemeP_eq, vertexSchemePijk_eq]
    exact TableIdentitiesCore.vertex_hom_identities h.val i.val j.val h.isLt i.isLt j.isLt
  · intro i j
    rw [sum_fin4]
    simp only [vertexSchemeVal_eq, vertexSchemePijk_eq]
    exact TableIdentitiesCore.vertex_val_sum_identities i.val j.val i.isLt j.isLt

/-- **Edge-Subconstituent `125`-Entry Association-Scheme Structure-Constant Identities:**
For the supplied `4`-class association-scheme parameters (`|V| = 3136`, valencies
`edgeSchemeVal`, spectral multiplicities `edgeSchemeMult`, first eigenmatrix
`edgeSchemeP`, and `125`-entry intersection-number table `edgeSchemePijk`), certifies
unconditionally in `ℤ`:
1. valencies and multiplicities each sum to `3136`;
2. every entry `p_{ij}^t` is nonnegative and symmetric (`p_{ij}^t = p_{ji}^t`);
3. all `125` denominator-cleared structure-constant identities
   `∑_h m_h P_{hi} P_{hj} P_{ht} = 3136 · k_t · p_{ij}^t`;
4. all `125` eigenmatrix homomorphism identities `P_{hi} P_{hj} = ∑_t p_{ij}^t P_{ht}` and
   all `25` valency-sum identities `∑_t p_{ij}^t k_t = k_i k_j`.
Certifies the supplied arrays; deriving those eigenmatrices from graph incidence on a
degree-`57` Moore graph is a separate claim. -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin5]
    simp only [edgeSchemeVal_eq]
    exact TableIdentitiesCore.edgeValSum_ok
  · rw [sum_fin5]
    simp only [edgeSchemeMult_eq]
    exact TableIdentitiesCore.edgeMultSum_ok
  · intro i j t
    rw [sum_fin5]
    simp only [edgeSchemeVal_eq, edgeSchemeMult_eq, edgeSchemeP_eq, edgeSchemePijk_eq]
    exact TableIdentitiesCore.edge_triple_identities i.val j.val t.val i.isLt j.isLt t.isLt
  · intro h i j
    rw [sum_fin5]
    simp only [edgeSchemeP_eq, edgeSchemePijk_eq]
    exact TableIdentitiesCore.edge_hom_identities h.val i.val j.val h.isLt i.isLt j.isLt
  · intro i j
    rw [sum_fin5]
    simp only [edgeSchemeVal_eq, edgeSchemePijk_eq]
    exact TableIdentitiesCore.edge_val_sum_identities i.val j.val i.isLt j.isLt

end MooreGraph57
