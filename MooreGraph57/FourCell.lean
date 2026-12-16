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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-!
# Four-Cell Rational PSD Scan (`0 ≤ t ≤ 343`, All `10,320` Principal Minors) (`MooreGraph57.FourCell`)

Pure-kernel symbolic certification of the `4`-cell compressed spectral numerator matrices
`M_7(t) = fourCellGram t 400 50 (-1)` (`750 · Hᵀ E_7 H`) and
`M_{-8}(t) = fourCellGram t 455 (-65) 1` (`975 · Hᵀ E_{-8} H`) on the partition `(S, X, Y, W)`
of sizes `(t, 400 - t, 400 - t, 2450 + t)` associated with two `400`-cocliques intersecting in
`t` vertices:

1. Cell sizes sum to `3250`, directed edge counts `fourCellEdges t` are symmetric with row sums
   `57 · fourCellSize t i`, and both compressed spectral matrices are symmetric with zero row sums.
2. All `344 × 2 × 15 = 10,320` nonempty principal minors for `t ∈ {0, …, 343}` are nonnegative.
3. Both compressed spectral matrices are rationally positive semidefinite for all `0 ≤ t ≤ 343`
   via exact sum-of-squares factorizations.
4. Sharpness above `343`: for every integer `344 ≤ t ≤ 399`, the `{0, 3}` principal minor of
   `M_{-8}(t)` is strictly negative and an explicit rational vector witnesses negativity.

Generated and checked by AI systems.
-/

section FourCellHelpers

namespace MooreGraph57

open Finset

private theorem fin4_univ_eq :
    (Finset.univ : Finset (Fin 4)) = {(0 : Fin 4), 1, 2, 3} := by
  ext x
  simp only [Finset.mem_univ, true_iff]
  fin_cases x <;> decide

private theorem sum_fin4_int (f : Fin 4 → ℤ) :
    (∑ h : Fin 4, f h) = f 0 + f 1 + f 2 + f 3 := by
  have h0 : (0 : Fin 4) ∉ ({(1 : Fin 4), 2, 3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({(2 : Fin 4), 3} : Finset (Fin 4)) := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [fin4_univ_eq, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_pair h23]
  ring

private theorem sum_fin4_rat (f : Fin 4 → ℚ) :
    (∑ h : Fin 4, f h) = f 0 + f 1 + f 2 + f 3 := by
  have h0 : (0 : Fin 4) ∉ ({(1 : Fin 4), 2, 3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({(2 : Fin 4), 3} : Finset (Fin 4)) := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [fin4_univ_eq, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_pair h23]
  ring

private theorem fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem fin4_val_0 : (0 : Fin 4).val = 0 := by decide
private theorem fin4_val_1 : (1 : Fin 4).val = 1 := by decide
private theorem fin4_val_2 : (2 : Fin 4).val = 2 := by decide
private theorem fin4_val_3 : (3 : Fin 4).val = 3 := by decide

private theorem fourCellSize_0 (t : ℤ) : fourCellSize t 0 = t := by
  unfold fourCellSize; rw [fin4_val_0, if_pos rfl]

private theorem fourCellSize_1 (t : ℤ) : fourCellSize t 1 = 400 - t := by
  unfold fourCellSize; rw [fin4_val_1, if_neg (by decide), if_pos rfl]

private theorem fourCellSize_2 (t : ℤ) : fourCellSize t 2 = 400 - t := by
  unfold fourCellSize; rw [fin4_val_2, if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem fourCellSize_3 (t : ℤ) : fourCellSize t 3 = 2450 + t := by
  unfold fourCellSize
  rw [fin4_val_3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

private theorem fourCellEdges_0_0 (t : ℤ) : fourCellEdges t 0 0 = 0 := by
  unfold fourCellEdges; rw [fin4_val_0, if_pos rfl, if_neg (by decide)]

private theorem fourCellEdges_0_1 (t : ℤ) : fourCellEdges t 0 1 = 0 := by
  unfold fourCellEdges; rw [fin4_val_0, if_pos rfl, fin4_val_1, if_neg (by decide)]

private theorem fourCellEdges_0_2 (t : ℤ) : fourCellEdges t 0 2 = 0 := by
  unfold fourCellEdges; rw [fin4_val_0, if_pos rfl, fin4_val_2, if_neg (by decide)]

private theorem fourCellEdges_0_3 (t : ℤ) : fourCellEdges t 0 3 = 57 * t := by
  unfold fourCellEdges; rw [fin4_val_0, if_pos rfl, fin4_val_3, if_pos rfl]

private theorem fourCellEdges_1_0 (t : ℤ) : fourCellEdges t 1 0 = 0 := by
  unfold fourCellEdges
  rw [fin4_val_1, if_neg (by decide), if_pos rfl, fin4_val_0, if_neg (by decide),
    if_neg (by decide)]

private theorem fourCellEdges_1_1 (t : ℤ) : fourCellEdges t 1 1 = 0 := by
  unfold fourCellEdges
  rw [fin4_val_1, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]

private theorem fourCellEdges_1_2 (t : ℤ) : fourCellEdges t 1 2 = 8 * (400 - t) := by
  unfold fourCellEdges; rw [fin4_val_1, if_neg (by decide), if_pos rfl, fin4_val_2, if_pos rfl]

private theorem fourCellEdges_1_3 (t : ℤ) : fourCellEdges t 1 3 = 49 * (400 - t) := by
  unfold fourCellEdges
  rw [fin4_val_1, if_neg (by decide), if_pos rfl, fin4_val_3, if_neg (by decide), if_pos rfl]

private theorem fourCellEdges_2_0 (t : ℤ) : fourCellEdges t 2 0 = 0 := by
  unfold fourCellEdges
  rw [fin4_val_2, if_neg (by decide), if_neg (by decide), if_pos rfl, fin4_val_0,
    if_neg (by decide), if_neg (by decide)]

private theorem fourCellEdges_2_1 (t : ℤ) : fourCellEdges t 2 1 = 8 * (400 - t) := by
  unfold fourCellEdges
  rw [fin4_val_2, if_neg (by decide), if_neg (by decide), if_pos rfl, fin4_val_1, if_pos rfl]

private theorem fourCellEdges_2_2 (t : ℤ) : fourCellEdges t 2 2 = 0 := by
  unfold fourCellEdges
  rw [fin4_val_2, if_neg (by decide), if_neg (by decide), if_pos rfl,
    if_neg (by decide), if_neg (by decide)]

private theorem fourCellEdges_2_3 (t : ℤ) : fourCellEdges t 2 3 = 49 * (400 - t) := by
  unfold fourCellEdges
  rw [fin4_val_2, if_neg (by decide), if_neg (by decide), if_pos rfl, fin4_val_3,
    if_neg (by decide), if_pos rfl]

private theorem fourCellEdges_3_0 (t : ℤ) : fourCellEdges t 3 0 = 57 * t := by
  unfold fourCellEdges
  rw [fin4_val_3, if_neg (by decide), if_neg (by decide), if_neg (by decide), fin4_val_0,
    if_pos rfl]

private theorem fourCellEdges_3_1 (t : ℤ) : fourCellEdges t 3 1 = 49 * (400 - t) := by
  unfold fourCellEdges
  rw [fin4_val_3, if_neg (by decide), if_neg (by decide), if_neg (by decide), fin4_val_1,
    if_neg (by decide), if_pos rfl]

private theorem fourCellEdges_3_2 (t : ℤ) : fourCellEdges t 3 2 = 49 * (400 - t) := by
  unfold fourCellEdges
  rw [fin4_val_3, if_neg (by decide), if_neg (by decide), if_neg (by decide), fin4_val_2,
    if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem fourCellEdges_3_3 (t : ℤ) : fourCellEdges t 3 3 = 100450 + 98 * t := by
  unfold fourCellEdges
  rw [fin4_val_3, if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  ring

private theorem fourCellEdges_symm (t : ℤ) (i j : Fin 4) :
    fourCellEdges t i j = fourCellEdges t j i := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
    simp only [fourCellEdges_0_0, fourCellEdges_0_1, fourCellEdges_0_2, fourCellEdges_0_3,
      fourCellEdges_1_0, fourCellEdges_1_1, fourCellEdges_1_2, fourCellEdges_1_3,
      fourCellEdges_2_0, fourCellEdges_2_1, fourCellEdges_2_2, fourCellEdges_2_3,
      fourCellEdges_3_0, fourCellEdges_3_1, fourCellEdges_3_2, fourCellEdges_3_3]

private theorem fourCellGram_symm (t a b c : ℤ) (i j : Fin 4) :
    fourCellGram t a b c i j = fourCellGram t a b c j i := by
  unfold fourCellGram
  rw [fourCellEdges_symm t i j]
  by_cases h : i.val = j.val
  · have hij : i = j := Fin.ext h
    subst hij
    ring
  · have h' : j.val ≠ i.val := Ne.symm h
    rw [if_neg h, if_neg h']
    ring

/-! ### Exact Polynomial Entries of `M_7(t) = fourCellGram t 400 50 (-1)` -/

private theorem m7_00 (t : ℤ) : fourCellGram t 400 50 (-1) 0 0 = t * (400 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_0, fourCellEdges_0_0]; ring

private theorem m7_01 (t : ℤ) : fourCellGram t 400 50 (-1) 0 1 = t * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_1, fourCellEdges_0_1, fin4_val_0, fin4_val_1,
    if_neg (by decide)]
  ring

private theorem m7_02 (t : ℤ) : fourCellGram t 400 50 (-1) 0 2 = t * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_2, fourCellEdges_0_2, fin4_val_0, fin4_val_2,
    if_neg (by decide)]
  ring

private theorem m7_03 (t : ℤ) : fourCellGram t 400 50 (-1) 0 3 = t * (400 - t) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_3, fourCellEdges_0_3, fin4_val_0, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem m7_10 (t : ℤ) : fourCellGram t 400 50 (-1) 1 0 = t * (t - 400) := by
  rw [fourCellGram_symm]; exact m7_01 t

private theorem m7_11 (t : ℤ) : fourCellGram t 400 50 (-1) 1 1 = t * (400 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_1, fourCellEdges_1_1]; ring

private theorem m7_12 (t : ℤ) : fourCellGram t 400 50 (-1) 1 2 = t * (400 - t) := by
  unfold fourCellGram
  rw [fourCellSize_1, fourCellSize_2, fourCellEdges_1_2, fin4_val_1, fin4_val_2,
    if_neg (by decide)]
  ring

private theorem m7_13 (t : ℤ) : fourCellGram t 400 50 (-1) 1 3 = t * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_1, fourCellSize_3, fourCellEdges_1_3, fin4_val_1, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem m7_20 (t : ℤ) : fourCellGram t 400 50 (-1) 2 0 = t * (t - 400) := by
  rw [fourCellGram_symm]; exact m7_02 t

private theorem m7_21 (t : ℤ) : fourCellGram t 400 50 (-1) 2 1 = t * (400 - t) := by
  rw [fourCellGram_symm]; exact m7_12 t

private theorem m7_22 (t : ℤ) : fourCellGram t 400 50 (-1) 2 2 = t * (400 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_2, fourCellEdges_2_2]; ring

private theorem m7_23 (t : ℤ) : fourCellGram t 400 50 (-1) 2 3 = t * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_2, fourCellSize_3, fourCellEdges_2_3, fin4_val_2, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem m7_30 (t : ℤ) : fourCellGram t 400 50 (-1) 3 0 = t * (400 - t) := by
  rw [fourCellGram_symm]; exact m7_03 t

private theorem m7_31 (t : ℤ) : fourCellGram t 400 50 (-1) 3 1 = t * (t - 400) := by
  rw [fourCellGram_symm]; exact m7_13 t

private theorem m7_32 (t : ℤ) : fourCellGram t 400 50 (-1) 3 2 = t * (t - 400) := by
  rw [fourCellGram_symm]; exact m7_23 t

private theorem m7_33 (t : ℤ) : fourCellGram t 400 50 (-1) 3 3 = t * (400 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_3, fourCellEdges_3_3]; ring

/-! ### Exact Polynomial Entries of `M_{-8}(t) = fourCellGram t 455 (-65) 1` -/

private theorem mm8_00 (t : ℤ) : fourCellGram t 455 (-65) 1 0 0 = t * (t + 455) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_0, fourCellEdges_0_0]; ring

private theorem mm8_01 (t : ℤ) : fourCellGram t 455 (-65) 1 0 1 = t * (400 - t) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_1, fourCellEdges_0_1, fin4_val_0, fin4_val_1,
    if_neg (by decide)]
  ring

private theorem mm8_02 (t : ℤ) : fourCellGram t 455 (-65) 1 0 2 = t * (400 - t) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_2, fourCellEdges_0_2, fin4_val_0, fin4_val_2,
    if_neg (by decide)]
  ring

private theorem mm8_03 (t : ℤ) : fourCellGram t 455 (-65) 1 0 3 = t * (t - 1255) := by
  unfold fourCellGram
  rw [fourCellSize_0, fourCellSize_3, fourCellEdges_0_3, fin4_val_0, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem mm8_10 (t : ℤ) : fourCellGram t 455 (-65) 1 1 0 = t * (400 - t) := by
  rw [fourCellGram_symm]; exact mm8_01 t

private theorem mm8_11 (t : ℤ) : fourCellGram t 455 (-65) 1 1 1 = (400 - t) * (855 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_1, fourCellEdges_1_1]; ring

private theorem mm8_12 (t : ℤ) : fourCellGram t 455 (-65) 1 1 2 = (t - 400) * (t + 120) := by
  unfold fourCellGram
  rw [fourCellSize_1, fourCellSize_2, fourCellEdges_1_2, fin4_val_1, fin4_val_2,
    if_neg (by decide)]
  ring

private theorem mm8_13 (t : ℤ) : fourCellGram t 455 (-65) 1 1 3 = (735 - t) * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_1, fourCellSize_3, fourCellEdges_1_3, fin4_val_1, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem mm8_20 (t : ℤ) : fourCellGram t 455 (-65) 1 2 0 = t * (400 - t) := by
  rw [fourCellGram_symm]; exact mm8_02 t

private theorem mm8_21 (t : ℤ) : fourCellGram t 455 (-65) 1 2 1 = (t - 400) * (t + 120) := by
  rw [fourCellGram_symm]; exact mm8_12 t

private theorem mm8_22 (t : ℤ) : fourCellGram t 455 (-65) 1 2 2 = (400 - t) * (855 - t) := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_2, fourCellEdges_2_2]; ring

private theorem mm8_23 (t : ℤ) : fourCellGram t 455 (-65) 1 2 3 = (735 - t) * (t - 400) := by
  unfold fourCellGram
  rw [fourCellSize_2, fourCellSize_3, fourCellEdges_2_3, fin4_val_2, fin4_val_3,
    if_neg (by decide)]
  ring

private theorem mm8_30 (t : ℤ) : fourCellGram t 455 (-65) 1 3 0 = t * (t - 1255) := by
  rw [fourCellGram_symm]; exact mm8_03 t

private theorem mm8_31 (t : ℤ) : fourCellGram t 455 (-65) 1 3 1 = (735 - t) * (t - 400) := by
  rw [fourCellGram_symm]; exact mm8_13 t

private theorem mm8_32 (t : ℤ) : fourCellGram t 455 (-65) 1 3 2 = (735 - t) * (t - 400) := by
  rw [fourCellGram_symm]; exact mm8_23 t

private theorem mm8_33 (t : ℤ) : fourCellGram t 455 (-65) 1 3 3 = t ^ 2 - 1015 * t + 588000 := by
  unfold fourCellGram; rw [if_pos rfl, fourCellSize_3, fourCellEdges_3_3]; ring

/-! ### Principal Minor Extraction Lemmas (`0..14`) -/

private theorem minor_0 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 0) :
    fourCellPrincipalMinor M k = M 0 0 := by
  unfold fourCellPrincipalMinor; rw [hk, if_pos rfl]

private theorem minor_1 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 1) :
    fourCellPrincipalMinor M k = M 1 1 := by
  unfold fourCellPrincipalMinor; rw [hk, if_neg (by decide), if_pos rfl]

private theorem minor_2 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 2) :
    fourCellPrincipalMinor M k = M 2 2 := by
  unfold fourCellPrincipalMinor; rw [hk, if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_3 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 3) :
    fourCellPrincipalMinor M k = M 3 3 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_4 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 4) :
    fourCellPrincipalMinor M k = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos rfl]

private theorem minor_5 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 5) :
    fourCellPrincipalMinor M k = M 0 0 * M 2 2 - M 0 2 * M 2 0 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

private theorem minor_6 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 6) :
    fourCellPrincipalMinor M k = M 0 0 * M 3 3 - M 0 3 * M 3 0 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_7 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 7) :
    fourCellPrincipalMinor M k = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_8 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 8) :
    fourCellPrincipalMinor M k = M 1 1 * M 3 3 - M 1 3 * M 3 1 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_9 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 9) :
    fourCellPrincipalMinor M k = M 2 2 * M 3 3 - M 2 3 * M 3 2 := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

private theorem minor_10 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 10) :
    fourCellPrincipalMinor M k =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_11 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 11) :
    fourCellPrincipalMinor M k =
      M 0 0 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) -
      M 0 1 * (M 1 0 * M 3 3 - M 1 3 * M 3 0) +
      M 0 3 * (M 1 0 * M 3 1 - M 1 1 * M 3 0) := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_12 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 12) :
    fourCellPrincipalMinor M k =
      M 0 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
      M 0 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
      M 0 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem minor_13 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 13) :
    fourCellPrincipalMinor M k =
      M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
      M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
      M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

private theorem minor_14 (M : Fin 4 → Fin 4 → ℤ) (k : Fin 15) (hk : k.val = 14) :
    fourCellPrincipalMinor M k =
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
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  unfold fourCellPrincipalMinor
  rw [hk, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]

private theorem fourCellMinor_N7_nonneg (t : ℤ) (ht0 : 0 ≤ t) (ht343 : t ≤ 343) (k : Fin 15) :
    0 ≤ fourCellPrincipalMinor (fourCellGram t 400 50 (-1)) k := by
  have hkc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨
      k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨
      k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨ k.val = 14 := by
    have := k.isLt; omega
  rcases hkc with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [minor_0 _ k hk, m7_00]; exact mul_nonneg ht0 (by omega)
  · rw [minor_1 _ k hk, m7_11]; exact mul_nonneg ht0 (by omega)
  · rw [minor_2 _ k hk, m7_22]; exact mul_nonneg ht0 (by omega)
  · rw [minor_3 _ k hk, m7_33]; exact mul_nonneg ht0 (by omega)
  · rw [minor_4 _ k hk, m7_00, m7_11, m7_01, m7_10]; exact le_of_eq (by ring)
  · rw [minor_5 _ k hk, m7_00, m7_22, m7_02, m7_20]; exact le_of_eq (by ring)
  · rw [minor_6 _ k hk, m7_00, m7_33, m7_03, m7_30]; exact le_of_eq (by ring)
  · rw [minor_7 _ k hk, m7_11, m7_22, m7_12, m7_21]; exact le_of_eq (by ring)
  · rw [minor_8 _ k hk, m7_11, m7_33, m7_13, m7_31]; exact le_of_eq (by ring)
  · rw [minor_9 _ k hk, m7_22, m7_33, m7_23, m7_32]; exact le_of_eq (by ring)
  · rw [minor_10 _ k hk, m7_00, m7_01, m7_02, m7_10, m7_11, m7_12, m7_20, m7_21, m7_22]
    exact le_of_eq (by ring)
  · rw [minor_11 _ k hk, m7_00, m7_01, m7_03, m7_10, m7_11, m7_13, m7_30, m7_31, m7_33]
    exact le_of_eq (by ring)
  · rw [minor_12 _ k hk, m7_00, m7_02, m7_03, m7_20, m7_22, m7_23, m7_30, m7_32, m7_33]
    exact le_of_eq (by ring)
  · rw [minor_13 _ k hk, m7_11, m7_12, m7_13, m7_21, m7_22, m7_23, m7_31, m7_32, m7_33]
    exact le_of_eq (by ring)
  · rw [minor_14 _ k hk, m7_00, m7_01, m7_02, m7_03, m7_10, m7_11, m7_12, m7_13,
      m7_20, m7_21, m7_22, m7_23, m7_30, m7_31, m7_32, m7_33]
    exact le_of_eq (by ring)

private theorem fourCellMinor_Nm8_nonneg (t : ℤ) (ht0 : 0 ≤ t) (ht343 : t ≤ 343) (k : Fin 15) :
    0 ≤ fourCellPrincipalMinor (fourCellGram t 455 (-65) 1) k := by
  have hkc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨
      k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨
      k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨ k.val = 14 := by
    have := k.isLt; omega
  rcases hkc with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [minor_0 _ k hk, mm8_00]
    exact mul_nonneg ht0 (by omega)
  · rw [minor_1 _ k hk, mm8_11]
    exact mul_nonneg (by omega) (by omega)
  · rw [minor_2 _ k hk, mm8_22]
    exact mul_nonneg (by omega) (by omega)
  · rw [minor_3 _ k hk, mm8_33]
    have hrhs : (0 : ℤ) ≤ (t - 508) ^ 2 + t + 329936 :=
      add_nonneg (add_nonneg (sq_nonneg _) ht0) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_4 _ k hk, mm8_00, mm8_11, mm8_01, mm8_10]
    have hrhs : (0 : ℤ) ≤ 389025 * t * (400 - t) :=
      mul_nonneg (mul_nonneg (by omega) ht0) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_5 _ k hk, mm8_00, mm8_22, mm8_02, mm8_20]
    have hrhs : (0 : ℤ) ≤ 389025 * t * (400 - t) :=
      mul_nonneg (mul_nonneg (by omega) ht0) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_6 _ k hk, mm8_00, mm8_33, mm8_03, mm8_30]
    have hrhs : (0 : ℤ) ≤ 1950 * t * (400 - t) * (343 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) ht0) (by omega)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_7 _ k hk, mm8_11, mm8_22, mm8_12, mm8_21]
    have hrhs : (0 : ℤ) ≤ 975 * (400 - t) ^ 2 * (735 - 2 * t) :=
      mul_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_8 _ k hk, mm8_11, mm8_33, mm8_13, mm8_31]
    have hrhs : (0 : ℤ) ≤ 327600 * (400 - t) * (875 - t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_9 _ k hk, mm8_22, mm8_33, mm8_23, mm8_32]
    have hrhs : (0 : ℤ) ≤ 327600 * (400 - t) * (875 - t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_10 _ k hk, mm8_00, mm8_01, mm8_02, mm8_10, mm8_11, mm8_12, mm8_20, mm8_21, mm8_22]
    have hrhs : (0 : ℤ) ≤ 950625 * t * (400 - t) ^ 2 * (343 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) ht0) (sq_nonneg _)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_11 _ k hk, mm8_00, mm8_01, mm8_03, mm8_10, mm8_11, mm8_13, mm8_30, mm8_31, mm8_33]
    have hrhs : (0 : ℤ) ≤ 950625 * t * (400 - t) ^ 2 * (343 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) ht0) (sq_nonneg _)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_12 _ k hk, mm8_00, mm8_02, mm8_03, mm8_20, mm8_22, mm8_23, mm8_30, mm8_32, mm8_33]
    have hrhs : (0 : ℤ) ≤ 950625 * t * (400 - t) ^ 2 * (343 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) ht0) (sq_nonneg _)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_13 _ k hk, mm8_11, mm8_12, mm8_13, mm8_21, mm8_22, mm8_23, mm8_31, mm8_32, mm8_33]
    have hrhs : (0 : ℤ) ≤ 950625 * t * (400 - t) ^ 2 * (343 - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) ht0) (sq_nonneg _)) (by omega)
    exact le_trans hrhs (le_of_eq (by ring))
  · rw [minor_14 _ k hk, mm8_00, mm8_01, mm8_02, mm8_03, mm8_10, mm8_11, mm8_12, mm8_13,
      mm8_20, mm8_21, mm8_22, mm8_23, mm8_30, mm8_31, mm8_32, mm8_33]
    exact le_of_eq (by ring)

private def negWitnessVec (q : ℚ) (i : Fin 4) : ℚ :=
  if i.val = 0 then 1255 - q
  else if i.val = 3 then q + 455
  else 0

private theorem negWitnessVec_0 (q : ℚ) : negWitnessVec q 0 = 1255 - q := by
  unfold negWitnessVec; rw [fin4_val_0, if_pos rfl]

private theorem negWitnessVec_1 (q : ℚ) : negWitnessVec q 1 = 0 := by
  unfold negWitnessVec; rw [fin4_val_1, if_neg (by decide), if_neg (by decide)]

private theorem negWitnessVec_2 (q : ℚ) : negWitnessVec q 2 = 0 := by
  unfold negWitnessVec; rw [fin4_val_2, if_neg (by decide), if_neg (by decide)]

private theorem negWitnessVec_3 (q : ℚ) : negWitnessVec q 3 = q + 455 := by
  unfold negWitnessVec; rw [fin4_val_3, if_neg (by decide), if_pos rfl]

end MooreGraph57

end FourCellHelpers

@[expose] public section

namespace MooreGraph57

open Finset

/-- **Four-Cell Rational PSD Scan (`0 ≤ t ≤ 343`, All `10,320` Principal Minors & Exact Quadratic Forms):**
For the `4`-cell partition `(S, X, Y, W)` of sizes `(t, 400 - t, 400 - t, 2450 + t)` and
directed edge counts `fourCellEdges t` induced by two `400`-cocliques intersecting in `t`
vertices:
1. Cell sizes sum to `3250`, `fourCellEdges t` is symmetric with row sums `57 · fourCellSize t i`,
   and both compressed `4 × 4` spectral numerator matrices `M_7(t) = fourCellGram t 400 50 (-1)`
   (`750 · Hᵀ E_7 H`) and `M_{-8}(t) = fourCellGram t 455 (-65) 1` (`975 · Hᵀ E_{-8} H`) are
   symmetric with zero row sums.
2. **All `10,320` principal minors (`344 × 2 × 15`) nonnegative on `0 ≤ t ≤ 343`:** For every
   `t : Fin 344` and every nonempty principal minor index `k : Fin 15`, both
   `fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 400 50 (-1)) k` and
   `fourCellPrincipalMinor (fourCellGram (t.val : ℤ) 455 (-65) 1) k` are nonnegative.
3. **Full rational positive semidefiniteness on `0 ≤ t ≤ 343`:** For every `t : Fin 344` and
   every `x : Fin 4 → ℚ`, both quadratic forms `xᵀ M_7(t) x` and `xᵀ M_{-8}(t) x` are nonnegative.
4. **Sharp PSD failure on `344 ≤ t ≤ 399`:** For every integer `344 ≤ t ≤ 399`, the `{0, 3}`
   principal minor (`k = 6`) of `M_{-8}(t)` is strictly negative and there exists `x : Fin 4 → ℚ`
   with `xᵀ M_{-8}(t) x < 0`.

Certifies the compressed `4`-cell spectral matrices directly; deriving those quotient entries from
graph incidence on an arbitrary `IsMoore57 G` is a separate conditional step. -/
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, fourCellEdges_symm t, ?_, fourCellGram_symm t 400 50 (-1),
      fourCellGram_symm t 455 (-65) 1, ?_, ?_⟩
    · rw [sum_fin4_int, fourCellSize_0, fourCellSize_1, fourCellSize_2, fourCellSize_3]
      ring
    · intro i
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        rw [sum_fin4_int] <;>
        simp only [fourCellSize_0, fourCellSize_1, fourCellSize_2, fourCellSize_3,
          fourCellEdges_0_0, fourCellEdges_0_1, fourCellEdges_0_2, fourCellEdges_0_3,
          fourCellEdges_1_0, fourCellEdges_1_1, fourCellEdges_1_2, fourCellEdges_1_3,
          fourCellEdges_2_0, fourCellEdges_2_1, fourCellEdges_2_2, fourCellEdges_2_3,
          fourCellEdges_3_0, fourCellEdges_3_1, fourCellEdges_3_2, fourCellEdges_3_3] <;>
        ring
    · intro i
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        rw [sum_fin4_int] <;>
        simp only [m7_00, m7_01, m7_02, m7_03, m7_10, m7_11, m7_12, m7_13,
          m7_20, m7_21, m7_22, m7_23, m7_30, m7_31, m7_32, m7_33] <;>
        ring
    · intro i
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        rw [sum_fin4_int] <;>
        simp only [mm8_00, mm8_01, mm8_02, mm8_03, mm8_10, mm8_11, mm8_12, mm8_13,
          mm8_20, mm8_21, mm8_22, mm8_23, mm8_30, mm8_31, mm8_32, mm8_33] <;>
        ring
  · intro t k
    have ht0 : (0 : ℤ) ≤ (t.val : ℤ) := by omega
    have ht343 : (t.val : ℤ) ≤ 343 := by have := t.isLt; omega
    exact ⟨fourCellMinor_N7_nonneg (t.val : ℤ) ht0 ht343 k,
      fourCellMinor_Nm8_nonneg (t.val : ℤ) ht0 ht343 k⟩
  · intro t x
    have ht_nat : t.val ≤ 343 := by have := t.isLt; omega
    have hq0 : (0 : ℚ) ≤ (t.val : ℚ) := by exact_mod_cast (show 0 ≤ t.val by omega)
    have hq343 : (t.val : ℚ) ≤ 343 := by exact_mod_cast ht_nat
    constructor
    · simp only [sum_fin4_rat, m7_00, m7_01, m7_02, m7_03, m7_10, m7_11, m7_12, m7_13,
        m7_20, m7_21, m7_22, m7_23, m7_30, m7_31, m7_32, m7_33]
      push_cast
      have hrhs : (0 : ℚ) ≤ (t.val : ℚ) * (400 - (t.val : ℚ)) *
          (x 0 - x 1 - x 2 + x 3) ^ 2 :=
        mul_nonneg (mul_nonneg hq0 (by linarith)) (sq_nonneg _)
      exact le_trans hrhs (le_of_eq (by ring))
    · suffices hmul :
          0 ≤ 2 * (735 - 2 * (t.val : ℚ)) *
            (∑ i : Fin 4, ∑ j : Fin 4,
              x i * (fourCellGram (t.val : ℤ) 455 (-65) 1 i j : ℚ) * x j) by
        have hfac : (0 : ℚ) < 2 * (735 - 2 * (t.val : ℚ)) := by linarith
        nlinarith
      simp only [sum_fin4_rat, mm8_00, mm8_01, mm8_02, mm8_03, mm8_10, mm8_11, mm8_12, mm8_13,
        mm8_20, mm8_21, mm8_22, mm8_23, mm8_30, mm8_31, mm8_32, mm8_33]
      push_cast
      have h1 : (0 : ℚ) ≤ (400 - (t.val : ℚ)) *
          ((735 - 2 * (t.val : ℚ)) * (x 1 + x 2 - 2 * x 3) +
            2 * (t.val : ℚ) * (x 0 - x 3)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : (0 : ℚ) ≤ 1950 * (t.val : ℚ) * (343 - (t.val : ℚ)) * (x 0 - x 3) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0) (by linarith)) (sq_nonneg _)
      have h3 : (0 : ℚ) ≤ 975 * (400 - (t.val : ℚ)) * (735 - 2 * (t.val : ℚ)) *
          (x 1 - x 2) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          (sq_nonneg _)
      exact le_trans (add_nonneg (add_nonneg h1 h2) h3) (le_of_eq (by ring))
  · intro t ht344 ht399
    constructor
    · rw [minor_6 _ (6 : Fin 15) (by decide), mm8_00, mm8_33, mm8_03, mm8_30]
      have hpos : (0 : ℤ) < 1950 * t * (400 - t) * (t - 343) :=
        mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have hneg : -(1950 * t * (400 - t) * (t - 343)) < 0 := by linarith
      exact lt_of_le_of_lt (le_of_eq (by ring)) hneg
    · refine ⟨negWitnessVec (t : ℚ), ?_⟩
      have hq344 : (344 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht344
      have hq399 : (t : ℚ) ≤ 399 := by exact_mod_cast ht399
      simp only [sum_fin4_rat, negWitnessVec_0, negWitnessVec_1, negWitnessVec_2,
        negWitnessVec_3, mm8_00, mm8_01, mm8_02, mm8_03, mm8_10, mm8_11, mm8_12, mm8_13,
        mm8_20, mm8_21, mm8_22, mm8_23, mm8_30, mm8_31, mm8_32, mm8_33]
      push_cast
      have hpos : (0 : ℚ) < 1950 * (400 - (t : ℚ)) * ((t : ℚ) - 343) * ((t : ℚ) + 455) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
      have hneg : -(1950 * (400 - (t : ℚ)) * ((t : ℚ) - 343) * ((t : ℚ) + 455)) < 0 := by
        linarith
      exact lt_of_le_of_lt (le_of_eq (by ring)) hneg

end MooreGraph57
