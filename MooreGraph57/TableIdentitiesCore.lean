/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Zero-Mathlib Pure-Kernel Structure-Constant Table Certification (`MooreGraph57.TableIdentitiesCore`)

Certifies by ordinary Lean 4 kernel reduction (zero Mathlib imports, zero axioms) all `64`
denominator-cleared structure-constant identities, eigenmatrix homomorphism identities,
valency-sum identities, symmetry, and nonnegativity for the supplied `3`-class vertex
subconstituent table (`|V| = 3192`), and all `125` counterparts for the supplied `4`-class
edge subconstituent table (`|V| = 3136`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57.TableIdentitiesCore

/-- Check a Boolean predicate `p` on every natural number `k < n` by single-argument structural
recursion. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

/-- Constructive conjunction elimination for `Bool.and` with zero axioms. -/
theorem and_split : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

/-- Soundness of `allLt`: if `allLt p n = true`, then `p k = true` for every `k < n`. -/
theorem allLt_sound {p : Nat → Bool} :
    ∀ (n : Nat), allLt p n = true → ∀ (k : Nat), k < n → p k = true
  | 0, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | n + 1, h, k, hk =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_add_one hk) with
    | Or.inl hlt => allLt_sound n (and_split h).2 k hlt
    | Or.inr heq => heq.symm ▸ (and_split h).1

/-! ## Vertex-Subconstituent 3-Class Table (`|V| = 3192`, 64 triples) -/

def vVal (t : Nat) : Int :=
  if t = 0 then 1
  else if t = 1 then 55
  else if t = 2 then 56
  else 3080

def vMult (h : Nat) : Int :=
  if h = 0 then 1
  else if h = 1 then 56
  else if h = 2 then 1672
  else 1463

def vP (h i : Nat) : Int :=
  if h = 0 then
    if i = 0 then 1 else if i = 1 then 55 else if i = 2 then 56 else 3080
  else if h = 1 then
    if i = 0 then 1 else if i = 1 then 55 else if i = 2 then -1 else -55
  else if h = 2 then
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 7 else -7
  else
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then -8 else 8

def vPijk (i j t : Nat) : Int :=
  if i = 0 then
    if t = j then 1 else 0
  else if j = 0 then
    if t = i then 1 else 0
  else if i = 1 then
    if j = 1 then (if t = 0 then 55 else if t = 1 then 54 else 0)
    else if j = 2 then (if t = 3 then 1 else 0)
    else (if t = 2 then 55 else if t = 3 then 54 else 0)
  else if i = 2 then
    if j = 1 then (if t = 3 then 1 else 0)
    else if j = 2 then (if t = 0 then 56 else if t = 3 then 1 else 0)
    else (if t = 1 then 56 else if t = 2 then 55 else if t = 3 then 54 else 0)
  else
    if j = 1 then (if t = 2 then 55 else if t = 3 then 54 else 0)
    else if j = 2 then (if t = 1 then 56 else if t = 2 then 55 else if t = 3 then 54 else 0)
    else (if t = 0 then 3080 else if t = 1 then 3024 else if t = 2 then 2970 else 2971)

def vertexTripleOk (i j t : Nat) : Bool :=
  decide (0 ≤ vPijk i j t) &&
  (decide (vPijk i j t = vPijk j i t) &&
   decide (vMult 0 * vP 0 i * vP 0 j * vP 0 t +
           vMult 1 * vP 1 i * vP 1 j * vP 1 t +
           vMult 2 * vP 2 i * vP 2 j * vP 2 t +
           vMult 3 * vP 3 i * vP 3 j * vP 3 t =
           3192 * vVal t * vPijk i j t))

def vertexPairOk (i j : Nat) : Bool :=
  allLt (fun t => vertexTripleOk i j t) 4 &&
  (allLt (fun h =>
    decide (vP h i * vP h j =
      vPijk i j 0 * vP h 0 + vPijk i j 1 * vP h 1 +
      vPijk i j 2 * vP h 2 + vPijk i j 3 * vP h 3)) 4 &&
   decide (vPijk i j 0 * vVal 0 + vPijk i j 1 * vVal 1 +
           vPijk i j 2 * vVal 2 + vPijk i j 3 * vVal 3 =
           vVal i * vVal j))

def vertexRowOk (i : Nat) : Bool :=
  allLt (fun j => vertexPairOk i j) 4

theorem vertexValSum_ok : vVal 0 + vVal 1 + vVal 2 + vVal 3 = 3192 := by
  decide +kernel

theorem vertexMultSum_ok : vMult 0 + vMult 1 + vMult 2 + vMult 3 = 3192 := by
  decide +kernel

theorem vertexRowOk_0 : vertexRowOk 0 = true := by decide +kernel
theorem vertexRowOk_1 : vertexRowOk 1 = true := by decide +kernel
theorem vertexRowOk_2 : vertexRowOk 2 = true := by decide +kernel
theorem vertexRowOk_3 : vertexRowOk 3 = true := by decide +kernel

theorem vertexRowOk_all : ∀ i : Nat, i < 4 → vertexRowOk i = true := by
  intro i hi
  have hall : allLt vertexRowOk 4 = true := by
    change (vertexRowOk 3 && (vertexRowOk 2 && (vertexRowOk 1 && (vertexRowOk 0 && true)))) = true
    rw [vertexRowOk_0, vertexRowOk_1, vertexRowOk_2, vertexRowOk_3]
    rfl
  exact allLt_sound 4 hall i hi

theorem vertex_triple_identities (i j t : Nat) (hi : i < 4) (hj : j < 4) (ht : t < 4) :
    0 ≤ vPijk i j t ∧
    vPijk i j t = vPijk j i t ∧
    vMult 0 * vP 0 i * vP 0 j * vP 0 t +
      vMult 1 * vP 1 i * vP 1 j * vP 1 t +
      vMult 2 * vP 2 i * vP 2 j * vP 2 t +
      vMult 3 * vP 3 i * vP 3 j * vP 3 t =
      3192 * vVal t * vPijk i j t := by
  have hpair : vertexPairOk i j = true := allLt_sound 4 (vertexRowOk_all i hi) j hj
  have htriple : vertexTripleOk i j t = true := allLt_sound 4 (and_split hpair).1 t ht
  exact ⟨of_decide_eq_true (and_split htriple).1,
    of_decide_eq_true (and_split (and_split htriple).2).1,
    of_decide_eq_true (and_split (and_split htriple).2).2⟩

theorem vertex_hom_identities (h i j : Nat) (hh : h < 4) (hi : i < 4) (hj : j < 4) :
    vP h i * vP h j =
      vPijk i j 0 * vP h 0 + vPijk i j 1 * vP h 1 +
      vPijk i j 2 * vP h 2 + vPijk i j 3 * vP h 3 := by
  have hpair : vertexPairOk i j = true := allLt_sound 4 (vertexRowOk_all i hi) j hj
  exact of_decide_eq_true (allLt_sound 4 (and_split (and_split hpair).2).1 h hh)

theorem vertex_val_sum_identities (i j : Nat) (hi : i < 4) (hj : j < 4) :
    vPijk i j 0 * vVal 0 + vPijk i j 1 * vVal 1 +
      vPijk i j 2 * vVal 2 + vPijk i j 3 * vVal 3 =
      vVal i * vVal j := by
  have hpair : vertexPairOk i j = true := allLt_sound 4 (vertexRowOk_all i hi) j hj
  exact of_decide_eq_true (and_split (and_split hpair).2).2

/-! ## Edge-Subconstituent 4-Class Table (`|V| = 3136`, 125 triples) -/

def eVal (t : Nat) : Int :=
  if t = 0 then 1
  else if t = 1 then 55
  else if t = 2 then 2970
  else if t = 3 then 55
  else 55

def eMult (h : Nat) : Int :=
  if h = 0 then 1
  else if h = 1 then 1617
  else if h = 2 then 55
  else if h = 3 then 55
  else 1408

def eP (h i : Nat) : Int :=
  if h = 0 then
    if i = 0 then 1 else if i = 1 then 55 else if i = 2 then 2970 else if i = 3 then 55 else 55
  else if h = 1 then
    if i = 0 then 1 else if i = 1 then 7 else if i = 2 then -6 else if i = 3 then -1 else -1
  else if h = 2 then
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then -54 else if i = 3 then 55 else -1
  else if h = 3 then
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then -54 else if i = 3 then -1 else 55
  else
    if i = 0 then 1 else if i = 1 then -8 else if i = 2 then 9 else if i = 3 then -1 else -1

def ePijk (i j t : Nat) : Int :=
  if i = 0 then
    if t = j then 1 else 0
  else if j = 0 then
    if t = i then 1 else 0
  else if i = 1 then
    if j = 1 then (if t = 0 then 55 else if t = 2 then 1 else 0)
    else if j = 2 then (if t = 0 then 0 else if t = 2 then 52 else 54)
    else if j = 3 then (if t = 2 then 1 else if t = 4 then 1 else 0)
    else (if t = 2 then 1 else if t = 3 then 1 else 0)
  else if i = 2 then
    if j = 1 then (if t = 0 then 0 else if t = 2 then 52 else 54)
    else if j = 2 then (if t = 0 then 2970 else if t = 1 then 2808 else if t = 2 then 2811 else 2862)
    else if j = 3 then (if t = 1 then 54 else if t = 2 then 53 else if t = 4 then 54 else 0)
    else (if t = 1 then 54 else if t = 2 then 53 else if t = 3 then 54 else 0)
  else if i = 3 then
    if j = 1 then (if t = 2 then 1 else if t = 4 then 1 else 0)
    else if j = 2 then (if t = 1 then 54 else if t = 2 then 53 else if t = 4 then 54 else 0)
    else if j = 3 then (if t = 0 then 55 else if t = 3 then 54 else 0)
    else (if t = 1 then 1 else if t = 2 then 1 else 0)
  else
    if j = 1 then (if t = 2 then 1 else if t = 3 then 1 else 0)
    else if j = 2 then (if t = 1 then 54 else if t = 2 then 53 else if t = 3 then 54 else 0)
    else if j = 3 then (if t = 1 then 1 else if t = 2 then 1 else 0)
    else (if t = 0 then 55 else if t = 4 then 54 else 0)

def edgeTripleOk (i j t : Nat) : Bool :=
  decide (0 ≤ ePijk i j t) &&
  (decide (ePijk i j t = ePijk j i t) &&
   decide (eMult 0 * eP 0 i * eP 0 j * eP 0 t +
           eMult 1 * eP 1 i * eP 1 j * eP 1 t +
           eMult 2 * eP 2 i * eP 2 j * eP 2 t +
           eMult 3 * eP 3 i * eP 3 j * eP 3 t +
           eMult 4 * eP 4 i * eP 4 j * eP 4 t =
           3136 * eVal t * ePijk i j t))

def edgePairOk (i j : Nat) : Bool :=
  allLt (fun t => edgeTripleOk i j t) 5 &&
  (allLt (fun h =>
    decide (eP h i * eP h j =
      ePijk i j 0 * eP h 0 + ePijk i j 1 * eP h 1 +
      ePijk i j 2 * eP h 2 + ePijk i j 3 * eP h 3 +
      ePijk i j 4 * eP h 4)) 5 &&
   decide (ePijk i j 0 * eVal 0 + ePijk i j 1 * eVal 1 +
           ePijk i j 2 * eVal 2 + ePijk i j 3 * eVal 3 +
           ePijk i j 4 * eVal 4 =
           eVal i * eVal j))

def edgeRowOk (i : Nat) : Bool :=
  allLt (fun j => edgePairOk i j) 5

theorem edgeValSum_ok : eVal 0 + eVal 1 + eVal 2 + eVal 3 + eVal 4 = 3136 := by
  decide +kernel

theorem edgeMultSum_ok : eMult 0 + eMult 1 + eMult 2 + eMult 3 + eMult 4 = 3136 := by
  decide +kernel

theorem edgeRowOk_0 : edgeRowOk 0 = true := by decide +kernel
theorem edgeRowOk_1 : edgeRowOk 1 = true := by decide +kernel
theorem edgeRowOk_2 : edgeRowOk 2 = true := by decide +kernel
theorem edgeRowOk_3 : edgeRowOk 3 = true := by decide +kernel
theorem edgeRowOk_4 : edgeRowOk 4 = true := by decide +kernel

theorem edgeRowOk_all : ∀ i : Nat, i < 5 → edgeRowOk i = true := by
  intro i hi
  have hall : allLt edgeRowOk 5 = true := by
    change (edgeRowOk 4 && (edgeRowOk 3 && (edgeRowOk 2 && (edgeRowOk 1 && (edgeRowOk 0 && true))))) = true
    rw [edgeRowOk_0, edgeRowOk_1, edgeRowOk_2, edgeRowOk_3, edgeRowOk_4]
    rfl
  exact allLt_sound 5 hall i hi

theorem edge_triple_identities (i j t : Nat) (hi : i < 5) (hj : j < 5) (ht : t < 5) :
    0 ≤ ePijk i j t ∧
    ePijk i j t = ePijk j i t ∧
    eMult 0 * eP 0 i * eP 0 j * eP 0 t +
      eMult 1 * eP 1 i * eP 1 j * eP 1 t +
      eMult 2 * eP 2 i * eP 2 j * eP 2 t +
      eMult 3 * eP 3 i * eP 3 j * eP 3 t +
      eMult 4 * eP 4 i * eP 4 j * eP 4 t =
      3136 * eVal t * ePijk i j t := by
  have hpair : edgePairOk i j = true := allLt_sound 5 (edgeRowOk_all i hi) j hj
  have htriple : edgeTripleOk i j t = true := allLt_sound 5 (and_split hpair).1 t ht
  exact ⟨of_decide_eq_true (and_split htriple).1,
    of_decide_eq_true (and_split (and_split htriple).2).1,
    of_decide_eq_true (and_split (and_split htriple).2).2⟩

theorem edge_hom_identities (h i j : Nat) (hh : h < 5) (hi : i < 5) (hj : j < 5) :
    eP h i * eP h j =
      ePijk i j 0 * eP h 0 + ePijk i j 1 * eP h 1 +
      ePijk i j 2 * eP h 2 + ePijk i j 3 * eP h 3 +
      ePijk i j 4 * eP h 4 := by
  have hpair : edgePairOk i j = true := allLt_sound 5 (edgeRowOk_all i hi) j hj
  exact of_decide_eq_true (allLt_sound 5 (and_split (and_split hpair).2).1 h hh)

theorem edge_val_sum_identities (i j : Nat) (hi : i < 5) (hj : j < 5) :
    ePijk i j 0 * eVal 0 + ePijk i j 1 * eVal 1 +
      ePijk i j 2 * eVal 2 + ePijk i j 3 * eVal 3 +
      ePijk i j 4 * eVal 4 =
      eVal i * eVal j := by
  have hpair : edgePairOk i j = true := allLt_sound 5 (edgeRowOk_all i hi) j hj
  exact of_decide_eq_true (and_split (and_split hpair).2).2

end MooreGraph57.TableIdentitiesCore
