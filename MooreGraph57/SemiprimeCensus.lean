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
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import MooreGraph57.SemiprimeCert

/-!
# Complete `19`-Semiprime Automorphism Displacement Census (`MooreGraph57.SemiprimeCensus`)

Pure-kernel Lean 4 certification of the complete `19`-semiprime displacement-profile census
across all `15` cyclic semiprimes `C_{pq}` (`p > q ∈ {3, 5, 7, 11, 13, 19}`) and all `4`
non-abelian Frobenius semiprimes `F_{pq} = C_p ⋊ C_q` (`q ∣ p - 1`):

- **12 cyclic semiprimes with zero admissible profiles under the supplied predicate (`0` survivors):**
  `C_21, C_33, C_39, C_57, C_65, C_95, C_77, C_91, C_133, C_143, C_209, C_247` (and every
  `(p, q) ∉ {(5, 3), (7, 5), (11, 5)}`).
- **3 surviving cyclic semiprimes:**
  - `C_15` (`p = 5, q = 3`): exactly `24` profiles before `a_1(g) ≤ 500`, cut to `17` by
    `a_1(g) ≤ 500`.
  - `C_35` (`p = 7, q = 5`): unique profile `((16, 147, 15), (50, 175, 175), (1, 42, 0))` (`1`).
  - `C_55` (`p = 11, q = 5`): unique profile `((5, 55, 5), (5, 385, 5), (5, 55, 5))` (`1`).
- **4 non-abelian Frobenius semiprimes (`q ∣ p - 1`):**
  - `F_21` (`p = 7, q = 3`): exactly `6` profiles.
  - `F_39` (`p = 13, q = 3`): unique profile `((0, 65, 0), (10, 0, 15))` (`1`).
  - `F_55` (`p = 11, q = 5`): exactly `19` profiles.
  - `F_57` (`p = 19, q = 3`): unique profile `((1, 57, 0), (10, 0, 15))` (`1`).

Bridges the zero-Mathlib kernel certificates in `MooreGraph57.SemiprimeCert` for all finite
membership, duplicate-freedom, cardinality, and parameter-coverage tables. Zero `sorry`, zero
`native_decide`, zero `set_option maxHeartbeats` / `maxRecDepth` overrides, and standard axioms
`{propext, Classical.choice, Quot.sound}` only.

Generated and checked by AI systems.
-/

section SemiprimeCensusHelpers

namespace MooreGraph57

open Finset

/-! ### Part 0: Bridges from Zero-Mathlib `SemiprimeCert` Boolean Certificates -/

private theorem memBool_iff {α : Type} (eqb : α → α → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) (x : α) :
    ∀ l : List α, SemiprimeCert.memBool eqb x l = true ↔ x ∈ l
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | y :: ys => by
    constructor
    · intro h
      rcases SemiprimeCert.or_elim h with hxy | hys
      · rw [(heqb x y).mp hxy]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem y ((memBool_iff eqb heqb x ys).mp hys)
    · intro h
      rcases List.mem_cons.mp h with rfl | hys
      · have hxx : eqb x x = true := (heqb x x).mpr rfl
        change (eqb x x || SemiprimeCert.memBool eqb x ys) = true
        rw [hxx]; rfl
      · have hmem : SemiprimeCert.memBool eqb x ys = true :=
          (memBool_iff eqb heqb x ys).mpr hys
        change (eqb x y || SemiprimeCert.memBool eqb x ys) = true
        rw [hmem]
        cases eqb x y <;> rfl

private theorem nodup_of_nodupBool {α : Type} (eqb : α → α → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ l : List α, SemiprimeCert.nodupBool eqb l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have h' := SemiprimeCert.and_split h
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_nodupBool eqb heqb xs h'.2⟩
    intro hmem
    have htrue : SemiprimeCert.memBool eqb x xs = true :=
      (memBool_iff eqb heqb x xs).mpr hmem
    have hnot : (!(SemiprimeCert.memBool eqb x xs)) = true := h'.1
    rw [htrue] at hnot
    exact Bool.noConfusion hnot

private theorem of_allBool {α : Type} {p : α → Bool} :
    ∀ l : List α, SemiprimeCert.allBool p l = true → ∀ x ∈ l, p x = true
  | [], _, _, hx => nomatch hx
  | y :: ys, h, x, hx => by
    have h' := SemiprimeCert.and_split h
    rcases List.mem_cons.mp hx with rfl | hys
    · exact h'.1
    · exact of_allBool ys h'.2 x hys

/-! ### Part 1: Prime-Order Profile Characterizations -/

private theorem primeProfile_p_cases {p a0 a1 ef : ℕ} (h : moore57PrimeProfile p a0 a1 ef) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))

private theorem primeProfile_3_iff {a0 a1 ef : ℕ} :
    moore57PrimeProfile 3 a0 a1 ef ↔ a0 = 10 ∧ a1 = 0 ∧ ef = 15 := by
  constructor
  · rintro (⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact h
    all_goals exact absurd hp (by decide)
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

private theorem primeProfile_5_iff {a0 a1 ef : ℕ} :
    moore57PrimeProfile 5 a0 a1 ef ↔
      (a0 = 0 ∧ ef = 0 ∧ a1 ≤ 500 ∧ a1 % 75 = 50) ∨
      (a0 = 5 ∧ ef = 5 ∧ a1 ≤ 500 ∧ a1 % 75 = 10) ∨
      (a0 = 50 ∧ ef = 175 ∧ a1 ≤ 350 ∧ a1 % 75 = 25) := by
  constructor
  · rintro (⟨hp, _⟩ | ⟨_, hshape, hle, hdisj, c7, cm8, hc7, hcm8, ⟨k7, hk7⟩, ⟨km8, hkm8⟩⟩ |
      ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact absurd hp (by decide)
    · rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast at hc7
        have ha1Z : (a1 : ℤ) = 26000 - 75 * k7 := by linarith
        exact Or.inl ⟨rfl, rfl, hle, by clear * - ha1Z; omega⟩
      · push_cast at hc7
        have ha1Z : (a1 : ℤ) = 25960 - 75 * k7 := by linarith
        exact Or.inr (Or.inl ⟨rfl, rfl, hle, by clear * - ha1Z; omega⟩)
      · push_cast at hc7
        have ha1Z : (a1 : ℤ) = 25600 - 75 * k7 := by linarith
        exact Or.inr (Or.inr ⟨rfl, rfl, by clear * - hdisj; omega, by clear * - ha1Z; omega⟩)
    all_goals exact absurd hp (by decide)
  · rintro (⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩)
    · refine Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩, hle, by omega,
        5 * ((a1 / 75 : ℕ) : ℤ) - 1, -5 * ((a1 / 75 : ℕ) : ℤ), ?_, ?_,
        ⟨346 - ((a1 / 75 : ℕ) : ℤ), by omega⟩, ⟨304 + ((a1 / 75 : ℕ) : ℤ), by omega⟩⟩)
      · push_cast; omega
      · push_cast; omega
    · refine Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hle, by omega,
        5 * ((a1 / 75 : ℕ) : ℤ) - 1, 5 - 5 * ((a1 / 75 : ℕ) : ℤ), ?_, ?_,
        ⟨346 - ((a1 / 75 : ℕ) : ℤ), by omega⟩, ⟨303 + ((a1 / 75 : ℕ) : ℤ), by omega⟩⟩)
      · push_cast; omega
      · push_cast; omega
    · refine Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega,
        5 * ((a1 / 75 : ℕ) : ℤ) + 24, 25 - 5 * ((a1 / 75 : ℕ) : ℤ), ?_, ?_,
        ⟨341 - ((a1 / 75 : ℕ) : ℤ), by omega⟩, ⟨299 + ((a1 / 75 : ℕ) : ℤ), by omega⟩⟩)
      · push_cast; omega
      · push_cast; omega

private theorem primeProfile_7_bounds {a0 a1 ef : ℕ} :
    moore57PrimeProfile 7 a0 a1 ef ↔
      2 ≤ a0 ∧ a0 ≤ 37 ∧ a0 % 7 = 2 ∧ a1 = 7 * a0 + 35 ∧ ef = a0 - 1 := by
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, hge, hmod, ha1, hef, hdisj⟩ |
      ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨hge, by clear * - hge hmod ha1 hef hdisj; omega, hmod, ha1, hef⟩
    all_goals exact absurd hp (by decide)
  · rintro ⟨hge, hle, hmod, ha1, hef⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hge, hmod, ha1, hef,
      by clear * - hge hle ha1 hef; omega⟩))

private theorem primeProfile_11_iff {a0 a1 ef : ℕ} :
    moore57PrimeProfile 11 a0 a1 ef ↔ a0 = 5 ∧ a1 = 55 ∧ ef = 5 := by
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact h
    all_goals exact absurd hp (by decide)
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

private theorem primeProfile_13_iff {a0 a1 ef : ℕ} :
    moore57PrimeProfile 13 a0 a1 ef ↔ a0 = 0 ∧ a1 = 65 ∧ ef = 0 := by
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩ | ⟨hp, _⟩)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact h
    · exact absurd hp (by decide)
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))

private theorem primeProfile_19_iff {a0 a1 ef : ℕ} :
    moore57PrimeProfile 19 a0 a1 ef ↔ a0 = 1 ∧ a1 = 57 ∧ ef = 0 := by
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, h⟩)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact h
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))

/-! ### Part 2: Zero Admissible Profiles for All 12 Excluded Cyclic Semiprimes Under the Supplied Predicate -/

private theorem cyclic_elim_21 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 7 3 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨ha0x_ge, _, _, _, hefx⟩ := primeProfile_7_bounds.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨_, _, _, _, _, hdegx⟩
  rcases hcy with ⟨ha0g_le, hefg_le, ⟨k1, hk1⟩, ⟨k2, hk2⟩, hvalid, _⟩
  have h1015 : a0g = 10 ∧ efg = 15 := by
    clear * - ha0g_le hefg_le hk1 hk2 hvalid
    rcases hvalid with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact ⟨a, b⟩
    · exfalso; omega
  rcases h1015 with ⟨rfl, rfl⟩
  rcases hdegx with h0 | ⟨hacyc, _, _, _, _⟩
  · exact absurd h0 (by decide)
  · have hstar : efx + 1 = a0x := by clear * - ha0x_ge hefx; omega
    have hbad := hacyc hstar
    exact absurd hbad (by decide)

private theorem cyclic_elim_33 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 11 3 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_elim_39 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 13 3 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_elim_57 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 19 3 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_elim_65 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 13 5 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur
  dsimp only at hpx hpy hcx hcy horb
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpx
  have h5 := primeProfile_5_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  have hpg0 : a0g = 0 := by clear * - ha0g_lex; omega
  subst hpg0
  have hpy0 : a0y = 0 ∧ efy = 0 ∧ a1y ≤ 500 ∧ a1y % 75 = 50 := by
    clear * - h5 hk1
    rcases h5 with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h
    · omega
    · omega
  rcases hpy0 with ⟨rfl, rfl, hle500, hmod75⟩
  clear h5
  rcases horb with ⟨_, _, a1y_nf, _, _, ky, _, _, _, _, hnfy, _, _, ha1y, _, _, _⟩
  have hnf0 : a1y_nf = 0 := by
    clear * - hnfy
    rcases hnfy with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h5', _⟩
    · exact h0
    · omega
    · omega
  clear * - hnf0 ha1y hle500 hmod75
  omega

private theorem cyclic_elim_95 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 19 5 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
  have h5 := primeProfile_5_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, ⟨k1, hk1⟩, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k2, hk2⟩, _, _, _⟩
  clear * - h5 ha0g_lex ha0g_ley hk1 hk2
  rcases h5 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  · clear * - ha0g_lex ha0g_ley hk1 hk2; omega
  · clear * - ha0g_lex ha0g_ley hk1 hk2; omega
  · clear * - ha0g_lex ha0g_ley hk1 hk2; omega

private theorem cyclic_elim_77 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 11 7 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpx
  obtain ⟨ha0y_ge, _, _, _, hefy⟩ := primeProfile_7_bounds.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, hefg_lex, ⟨k1, hk1⟩, ⟨k2, hk2⟩, _, _⟩
  rcases hcy with ⟨ha0g_ley, hefg_ley, ⟨k3, hk3⟩, ⟨k4, hk4⟩, _, _⟩
  clear * - ha0y_ge hefy ha0g_lex hefg_lex hk1 hk2 ha0g_ley hefg_ley hk3 hk4
  omega

private theorem cyclic_elim_91 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 13 7 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpx
  obtain ⟨ha0y_ge, ha0y_le, ha0y_mod, _, _⟩ := primeProfile_7_bounds.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  clear * - ha0y_ge ha0y_le ha0y_mod ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_elim_133 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 19 7 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
  obtain ⟨ha0y_ge, ha0y_le, ha0y_mod, _, _⟩ := primeProfile_7_bounds.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, ⟨k1, hk1⟩, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k2, hk2⟩, _, _, _⟩
  clear * - ha0y_ge ha0y_le ha0y_mod ha0g_lex ha0g_ley hk1 hk2
  omega

private theorem cyclic_elim_143 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 13 11 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, _, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k1, hk1⟩, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_elim_209 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 19 11 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, ⟨k1, hk1⟩, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k2, hk2⟩, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1 hk2
  omega

private theorem cyclic_elim_247 (px py pg : ℕ × ℕ × ℕ) :
    ¬ cyclicSemiprimeAdmissible 19 13 px py pg := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rintro ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  clear hschur horb
  dsimp only at hpx hpy hcx hcy
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, ⟨k1, hk1⟩, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, _, _, _, _⟩
  clear * - ha0g_lex ha0g_ley hk1
  omega

private theorem cyclic_only_three_survive (p q : ℕ) (px py pg : ℕ × ℕ × ℕ)
    (h : cyclicSemiprimeAdmissible p q px py pg) :
    (p = 5 ∧ q = 3) ∨ (p = 7 ∧ q = 5) ∨ (p = 11 ∧ q = 5) := by
  have hqp : q < p := h.1
  have hp := primeProfile_p_cases h.2.1
  have hq := primeProfile_p_cases h.2.2.1
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exact False.elim (cyclic_elim_21 px py pg h)
    | exact False.elim (cyclic_elim_33 px py pg h)
    | exact False.elim (cyclic_elim_39 px py pg h)
    | exact False.elim (cyclic_elim_57 px py pg h)
    | exact False.elim (cyclic_elim_65 px py pg h)
    | exact False.elim (cyclic_elim_95 px py pg h)
    | exact False.elim (cyclic_elim_77 px py pg h)
    | exact False.elim (cyclic_elim_91 px py pg h)
    | exact False.elim (cyclic_elim_133 px py pg h)
    | exact False.elim (cyclic_elim_143 px py pg h)
    | exact False.elim (cyclic_elim_209 px py pg h)
    | exact False.elim (cyclic_elim_247 px py pg h)
    | (exfalso; clear * - hqp; omega)

/-! ### Part 3: Unique Pins for `C_35` and `C_55`, and Exact `24 → 17` Census for `C_15` -/

private theorem cyclic35_fwd (px py pg : ℕ × ℕ × ℕ)
    (h : cyclicSemiprimeAdmissible 7 5 px py pg) :
    px = (16, 147, 15) ∧ py = (50, 175, 175) ∧ pg = (1, 42, 0) := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rcases h with ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  dsimp only at hpx hpy hcx hcy hschur horb
  obtain ⟨ha0x_ge, ha0x_le, ha0x_mod, ha1x, hefx⟩ := primeProfile_7_bounds.mp hpx
  have h5 := primeProfile_5_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, hefg_lex, ⟨k1, hk1⟩, ⟨k1e, hk1e⟩, _, _⟩
  rcases hcy with ⟨ha0g_ley, hefg_ley, ⟨k2, hk2⟩, ⟨k2e, hk2e⟩, hvalid, hdegy⟩
  have hpy50 : a0y = 50 ∧ efy = 175 ∧ a1y ≤ 350 ∧ a1y % 75 = 25 := by
    clear * - h5 ha0x_ge hefx ha0g_lex hefg_lex hk1 hk1e ha0g_ley hefg_ley hk2 hk2e
    rcases h5 with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | h
    · clear * - ha0x_ge hefx ha0g_lex hefg_lex hk1 hk1e ha0g_ley hefg_ley hk2 hk2e; omega
    · clear * - ha0x_ge hefx ha0g_lex hefg_lex hk1 hk1e ha0g_ley hefg_ley hk2 hk2e; omega
    · exact h
  rcases hpy50 with ⟨rfl, rfl, ha1y_le, ha1y_mod⟩
  clear h5
  have hpg10 : a0g = 1 ∧ efg = 0 := by
    clear * - ha0x_le ha0g_lex hk2 hvalid hdegy
    rcases hdegy with h0 | ⟨_, _, _, hhosi, _⟩
    · omega
    · rcases hhosi ⟨rfl, rfl⟩ with
        ⟨h1, _⟩ | ⟨_, _, _, _, ⟨kd, hkd⟩⟩ | ⟨_, _, ⟨kd, hkd⟩⟩ |
        ⟨_, _, ⟨kd, hkd⟩⟩ | ⟨h50, _⟩
      · clear * - h1 hvalid
        rcases hvalid with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exfalso; omega
        · exact ⟨a, b⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      · clear * - hkd; omega
      · clear * - hkd; omega
      · clear * - hkd; omega
      · clear * - h50 ha0g_lex ha0x_le; omega
  rcases hpg10 with ⟨rfl, rfl⟩
  clear hvalid hdegy
  have hpx16 : a0x = 16 ∧ a1x = 147 ∧ efx = 15 := by
    clear * - ha0x_ge ha0x_le ha0x_mod ha1x hefx ha0g_lex hk1
    omega
  rcases hpx16 with ⟨rfl, rfl, rfl⟩
  rcases horb with
    ⟨a1x_nf, _, a1y_nf, _, kx, ky, kg, _, freeOrbs,
     hnfx, hnfy, hfree, hdx, hdy, hdg, _, hcap⟩
  have hnfx7 : a1x_nf = 7 := by
    clear * - hnfx
    rcases hnfx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, h7, _⟩
    · omega
    · omega
    · exact h7
  have hnfy0 : a1y_nf = 0 := by
    clear * - hnfy
    rcases hnfy with ⟨h1, _⟩ | ⟨_, _, h0, _⟩ | ⟨h5', _⟩
    · omega
    · exact h0
    · omega
  have ha1y175 : a1y = 175 := by
    clear * - ha1y_le ha1y_mod hnfy0 hdy
    omega
  subst ha1y175
  have hkg_le : kg ≤ 5 := by
    clear * - hnfx7 hnfy0 hfree hdx hdy hcap
    norm_num at hcap
    omega
  rcases hschur with ⟨c7x, _, c7y, _, c7g, _, hc7x, _, hc7y, _, hc7g, _, _, _, hV7, _⟩
  dsimp only [cyclicSchurMultsOk] at hV7
  rcases hV7 with ⟨_, _, _, ⟨_, ⟨q3, hq3⟩⟩⟩
  clear * - hnfx7 hnfy0 hdg hkg_le hc7x hc7y hc7g hq3
  push_cast at hc7x hc7y hc7g hq3
  have hq3' : 1729 - c7x - c7y + c7g = 35 * q3 := by linarith
  have ha1g42 : a1g = 42 := by omega
  subst ha1g42
  exact ⟨rfl, rfl, rfl⟩

private theorem cyclic35_bwd :
    cyclicSemiprimeAdmissible 7 5 (16, 147, 15) (50, 175, 175) (1, 42, 0) := by
  unfold cyclicSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact primeProfile_7_bounds.mpr ⟨by omega, by omega, by omega, rfl, rfl⟩
  · exact primeProfile_5_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩))
  · refine ⟨by omega, by omega, ⟨3, by omega⟩, ⟨3, by omega⟩,
      Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inr ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega,
        fun _ => Or.inl ⟨rfl, ⟨3, by omega⟩⟩⟩⟩
  · refine ⟨by omega, by omega, ⟨7, by omega⟩, ⟨25, by omega⟩,
      Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inr ⟨fun h => by omega, fun h => by omega, fun h => by omega,
        fun _ => Or.inl ⟨rfl, ⟨1, by omega⟩⟩, fun h => by omega⟩⟩
  · refine ⟨14, 1, 34, 15, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨102, by norm_num⟩⟩, ⟨by norm_num, ⟨98, by norm_num⟩⟩,
             ⟨by norm_num, ⟨94, by norm_num⟩⟩, ⟨by norm_num, ⟨91, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨2669, by norm_num⟩⟩, ⟨by norm_num, ⟨2666, by norm_num⟩⟩,
             ⟨by norm_num, ⟨2644, by norm_num⟩⟩, ⟨by norm_num, ⟨2641, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨55, by norm_num⟩⟩, ⟨by norm_num, ⟨53, by norm_num⟩⟩,
             ⟨by norm_num, ⟨51, by norm_num⟩⟩, ⟨by norm_num, ⟨48, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨46, by norm_num⟩⟩, ⟨by norm_num, ⟨45, by norm_num⟩⟩,
             ⟨by norm_num, ⟨43, by norm_num⟩⟩, ⟨by norm_num, ⟨43, by norm_num⟩⟩⟩
  · exact ⟨7, 7, 0, 0, 4, 5, 1, 1, 91,
      Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
      by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cyclic35_iff (px py pg : ℕ × ℕ × ℕ) :
    cyclicSemiprimeAdmissible 7 5 px py pg ↔
      (px = (16, 147, 15) ∧ py = (50, 175, 175) ∧ pg = (1, 42, 0)) :=
  ⟨cyclic35_fwd px py pg, by rintro ⟨rfl, rfl, rfl⟩; exact cyclic35_bwd⟩

private theorem cyclic55_fwd (px py pg : ℕ × ℕ × ℕ)
    (h : cyclicSemiprimeAdmissible 11 5 px py pg) :
    px = (5, 55, 5) ∧ py = (5, 385, 5) ∧ pg = (5, 55, 5) := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rcases h with ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  dsimp only at hpx hpy hcx hcy hschur horb
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpx
  have h5 := primeProfile_5_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, hefg_lex, ⟨k1, hk1⟩, ⟨k2, hk2⟩, hvalid, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k3, hk3⟩, _, _, _⟩
  have hpg_cases : (a0g = 0 ∧ efg = 0) ∨ (a0g = 5 ∧ efg = 5) := by
    clear * - ha0g_lex hefg_lex hk1 hk2 hvalid
    rcases hvalid with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr ⟨a, b⟩
    · exfalso; omega
    · exfalso; omega
  rcases hpg_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hpy0 : a0y = 0 := by
      clear * - h5 hk3
      rcases h5 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · omega
      · omega
    subst hpy0
    rcases horb with
      ⟨a1x_nf, a1x2_nf, a1y_nf, a1y2_nf, _, _, kg, kg2, _,
       hnfx, hnfy, _, _, _, hdg, hdg2, _⟩
    have hnfx0 : a1x_nf = 0 ∧ a1x2_nf = 0 := by
      clear * - hnfx
      rcases hnfx with ⟨_, h1, h2⟩ | ⟨h10, _⟩ | ⟨h50, _⟩
      · exact ⟨h1, h2⟩
      · omega
      · omega
    have hnfy5 : (a1y_nf = 5 ∧ a1y2_nf = 0) ∨ (a1y_nf = 0 ∧ a1y2_nf = 5) := by
      clear * - hnfy
      rcases hnfy with ⟨h1, _⟩ | ⟨hstar, _⟩ | ⟨_, _, _, _, hgal⟩
      · omega
      · omega
      · exact hgal
    exfalso
    clear * - hnfx0 hnfy5 hdg hdg2
    rcases hnfy5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hpy5 : a0y = 5 ∧ efy = 5 ∧ a1y ≤ 500 ∧ a1y % 75 = 10 := by
      clear * - h5 ha0g_ley hk3
      rcases h5 with ⟨h1, _⟩ | h | ⟨h1, _⟩
      · omega
      · exact h
      · omega
    rcases hpy5 with ⟨rfl, rfl, ha1y_le, ha1y_mod⟩
    clear h5
    rcases horb with
      ⟨a1x_nf, _, a1y_nf, _, kx, ky, kg, _, freeOrbs,
       hnfx, hnfy, hfree, hdx, hdy, hdg, _, hcap⟩
    have hnfx0 : a1x_nf = 0 := by
      clear * - hnfx
      rcases hnfx with ⟨_, h0, _⟩ | ⟨h10, _⟩ | ⟨h50, _⟩
      · exact h0
      · omega
      · omega
    have hnfy0 : a1y_nf = 0 := by
      clear * - hnfy
      rcases hnfy with ⟨_, h0, _⟩ | ⟨hstar, _⟩ | ⟨_, _, h0', _⟩
      · exact h0
      · omega
      · omega
    have ha1y385 : a1y = 385 := by
      clear * - ha1y_le ha1y_mod hnfy0 hdy
      omega
    subst ha1y385
    have hkg_le : kg ≤ 2 := by
      clear * - hnfx0 hnfy0 hfree hdx hdy hcap
      norm_num at hcap
      omega
    rcases hschur with ⟨_, _, _, _, c7g, _, _, _, _, _, hc7g, _, _, _, _, _⟩
    clear * - hnfx0 hnfy0 hdg hkg_le hc7g
    push_cast at hc7g
    have ha1g55 : a1g = 55 := by omega
    subst ha1g55
    exact ⟨rfl, rfl, rfl⟩

private theorem cyclic55_bwd :
    cyclicSemiprimeAdmissible 11 5 (5, 55, 5) (5, 385, 5) (5, 55, 5) := by
  unfold cyclicSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact primeProfile_11_iff.mpr ⟨rfl, rfl, rfl⟩
  · exact primeProfile_5_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩))
  · refine ⟨by omega, by omega, ⟨0, by omega⟩, ⟨0, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr ⟨fun h => by omega, fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩),
        fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
  · refine ⟨by omega, by omega, ⟨0, by omega⟩, ⟨0, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr ⟨fun h => by omega, fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩),
        fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
  · refine ⟨2, 2, 24, -20, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨64, by norm_num⟩⟩, ⟨by norm_num, ⟨59, by norm_num⟩⟩,
             ⟨by norm_num, ⟨59, by norm_num⟩⟩, ⟨by norm_num, ⟨59, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨1689, by norm_num⟩⟩, ⟨by norm_num, ⟨1684, by norm_num⟩⟩,
             ⟨by norm_num, ⟨1684, by norm_num⟩⟩, ⟨by norm_num, ⟨1684, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨35, by norm_num⟩⟩, ⟨by norm_num, ⟨33, by norm_num⟩⟩,
             ⟨by norm_num, ⟨31, by norm_num⟩⟩, ⟨by norm_num, ⟨31, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨28, by norm_num⟩⟩, ⟨by norm_num, ⟨26, by norm_num⟩⟩,
             ⟨by norm_num, ⟨28, by norm_num⟩⟩, ⟨by norm_num, ⟨28, by norm_num⟩⟩⟩
  · exact ⟨0, 0, 0, 0, 1, 7, 1, 1, 59,
      Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
      by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cyclic55_iff (px py pg : ℕ × ℕ × ℕ) :
    cyclicSemiprimeAdmissible 11 5 px py pg ↔
      (px = (5, 55, 5) ∧ py = (5, 385, 5) ∧ pg = (5, 55, 5)) :=
  ⟨cyclic55_fwd px py pg, by rintro ⟨rfl, rfl, rfl⟩; exact cyclic55_bwd⟩

private theorem cyclic15_of_params {tx kg : ℕ} (htx : tx ≤ 6)
    (hbd : 2 * kg + 5 * tx ≤ 105) {q : ℤ} (hq : (kg : ℤ) = 5 * (tx : ℤ) + 15 * q) :
    cyclicSemiprimeAdmissible 5 3 (0, 50 + 75 * tx, 0) (10, 0, 15) (0, 5 + 15 * kg, 0) := by
  unfold cyclicSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact primeProfile_5_iff.mpr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
  · exact primeProfile_3_iff.mpr ⟨rfl, rfl, rfl⟩
  · exact ⟨by omega, by omega, ⟨0, by omega⟩, ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · exact ⟨by omega, by omega, ⟨2, by omega⟩, ⟨3, by omega⟩, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · refine ⟨5 * (tx : ℤ) - 1, -5 * (tx : ℤ), 1, 8, (kg : ℤ) - 4, 3 - (kg : ℤ),
      ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · push_cast; omega
    · push_cast; omega
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨218, by norm_num⟩⟩, ⟨by norm_num, ⟨218, by norm_num⟩⟩,
             ⟨by norm_num, ⟨216, by norm_num⟩⟩, ⟨by norm_num, ⟨216, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨6177, by norm_num⟩⟩, ⟨by norm_num, ⟨6177, by norm_num⟩⟩,
             ⟨by norm_num, ⟨6174, by norm_num⟩⟩, ⟨by norm_num, ⟨6174, by norm_num⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨113 + 4 * (tx : ℤ) + 8 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨116 - (tx : ℤ) - 2 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨116 - 4 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by ring_nf; omega, ⟨115 + q, by push_cast; ring_nf; omega⟩⟩⟩
    · dsimp only [cyclicSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨104 - 4 * (tx : ℤ) - 8 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨102 + (tx : ℤ) + 2 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨100 + 4 * q, by push_cast; ring_nf; omega⟩⟩,
              ⟨by ring_nf; omega, ⟨101 - q, by push_cast; ring_nf; omega⟩⟩⟩
  · exact ⟨5, 5, 0, 0, 3 + 5 * tx, 0, kg, kg, 216,
      Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Or.inl ⟨rfl, rfl, rfl⟩,
      by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cyclic15_fwd (px py pg : ℕ × ℕ × ℕ)
    (h : cyclicSemiprimeAdmissible 5 3 px py pg) :
    (px, py, pg) ∈ SemiprimeCert.c15Triples24 := by
  rcases px with ⟨a0x, a1x, efx⟩
  rcases py with ⟨a0y, a1y, efy⟩
  rcases pg with ⟨a0g, a1g, efg⟩
  rcases h with ⟨_, hpx, hpy, hcx, hcy, hschur, horb⟩
  dsimp only at hpx hpy hcx hcy hschur horb
  have h5 := primeProfile_5_iff.mp hpx
  obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
  clear hpx hpy
  rcases hcx with ⟨ha0g_lex, _, ⟨k1, hk1⟩, _, _, _⟩
  rcases hcy with ⟨ha0g_ley, _, ⟨k2, hk2⟩, _, hvalid, hdegy⟩
  have hpg0 : a0g = 0 ∧ efg = 0 := by
    clear * - h5 ha0g_lex hk1 ha0g_ley hk2 hvalid hdegy
    rcases hdegy with h0 | ⟨_, _, hpet, _, _⟩
    · clear * - h0 hvalid
      rcases hvalid with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a, b⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · rcases hpet ⟨rfl, rfl⟩ with
        ⟨_, ⟨kd, hkd⟩⟩ | ⟨_, _, _, _, ⟨kd, hkd⟩⟩ | ⟨_, _, ⟨kd, hkd⟩⟩ | ⟨h10, _⟩
      · clear * - hkd; omega
      · clear * - hkd; omega
      · clear * - hkd; omega
      · clear * - h5 h10 ha0g_lex hk1
        rcases h5 with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
        · clear * - h1 h10 ha0g_lex hk1; omega
        · clear * - h1 h10 ha0g_lex hk1; omega
        · clear * - h1 h10 ha0g_lex hk1; omega
  rcases hpg0 with ⟨rfl, rfl⟩
  clear hvalid hdegy
  have hpx0 : a0x = 0 ∧ efx = 0 ∧ a1x ≤ 500 ∧ a1x % 75 = 50 := by
    clear * - h5 hk1
    rcases h5 with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h
    · omega
    · omega
  rcases hpx0 with ⟨rfl, rfl, hle500, hmod75⟩
  clear h5
  rcases horb with
    ⟨a1x_nf, _, a1y_nf, _, kx, ky, kg, _, freeOrbs,
     hnfx, hnfy, hfree, hdx, hdy, hdg, _, hcap⟩
  have hnfx5 : a1x_nf = 5 := by
    clear * - hnfx
    rcases hnfx with ⟨h1, _⟩ | ⟨_, _, _, _, h5', _⟩ | ⟨h50, _⟩
    · omega
    · exact h5'
    · omega
  have hnfy0 : a1y_nf = 0 := by
    clear * - hnfy
    rcases hnfy with ⟨_, h0, _⟩ | ⟨hstar, _⟩ | ⟨h5', _⟩
    · exact h0
    · omega
    · omega
  rcases hschur with ⟨c7x, _, c7y, _, c7g, _, hc7x, _, hc7y, _, hc7g, _, _, _, hV7, _⟩
  dsimp only [cyclicSchurMultsOk] at hV7
  rcases hV7 with ⟨_, _, _, ⟨_, ⟨q3, hq3⟩⟩⟩
  clear * - hle500 hmod75 hnfx5 hnfy0 hfree hdx hdy hdg hcap hc7x hc7y hc7g hq3
  norm_num at hcap
  push_cast at hc7x hc7y hc7g hq3
  have hq3' : 1729 - c7x - c7y + c7g = 15 * q3 := by linarith
  obtain ⟨tx, ha1x_eq⟩ : ∃ tx : ℕ, a1x = 50 + 75 * tx := ⟨(a1x - 50) / 75, by omega⟩
  have ha1g_eq : a1g = 5 + 15 * kg := by omega
  have htx_lt : tx < 7 := by omega
  have hbd : 2 * kg + 5 * tx ≤ 105 := by omega
  have hkg_lt : kg < 53 := by omega
  have hmod : kg % 15 = (5 * tx) % 15 := by omega
  rw [ha1x_eq, ha1g_eq]
  exact (memBool_iff SemiprimeCert.c15EntryEq SemiprimeCert.c15EntryEq_eq_true_iff _ _).mp
    (SemiprimeCert.c15ParamOk_sound tx kg htx_lt hkg_lt hbd hmod)

private theorem cyclic15_bwd (t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (hmemL : t ∈ SemiprimeCert.c15Triples24) :
    cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 := by
  have hok := SemiprimeCert.c15EntryParamsOk_sound
    (of_allBool _ SemiprimeCert.c15Triples24_params_ok t hmemL)
  rcases t with ⟨⟨a0x, a1x, efx⟩, ⟨a0y, a1y, efy⟩, ⟨a0g, a1g, efg⟩⟩
  dsimp only at hok ⊢
  obtain ⟨ha0x, hefx, hpy, ha0g, hefg, h50, h500, hmod75, h5, hmod15, hbd, hmod⟩ := hok
  subst ha0x; subst hefx; subst ha0g; subst hefg
  have ha1x_eq : a1x = 50 + 75 * ((a1x - 50) / 75) := by clear * - h50 hmod75; omega
  have ha1g_eq : a1g = 5 + 15 * ((a1g - 5) / 15) := by clear * - h5 hmod15; omega
  let q : ℤ := ((((a1g - 5) / 15 : ℕ) : ℤ) - 5 * (((a1x - 50) / 75 : ℕ) : ℤ)) / 15
  have hq : (((a1g - 5) / 15 : ℕ) : ℤ) = 5 * (((a1x - 50) / 75 : ℕ) : ℤ) + 15 * q := by
    dsimp only [q]
    clear * - hmod
    omega
  rw [hpy, ha1x_eq, ha1g_eq]
  exact cyclic15_of_params (by clear * - h50 h500; omega) hbd hq

private theorem cyclic15_census :
    ∃ (S15_24 S15_17 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))),
      S15_24.card = 24 ∧
      S15_17.card = 17 ∧
      (∀ t, cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 ↔ t ∈ S15_24) ∧
      (∀ t, (cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 ∧ t.2.2.2.1 ≤ 500) ↔ t ∈ S15_17) := by
  have hnd24 : SemiprimeCert.c15Triples24.Nodup :=
    nodup_of_nodupBool SemiprimeCert.c15EntryEq SemiprimeCert.c15EntryEq_eq_true_iff _
      SemiprimeCert.c15Triples24_nodup_ok
  have hnd17 : SemiprimeCert.c15Triples17.Nodup :=
    nodup_of_nodupBool SemiprimeCert.c15EntryEq SemiprimeCert.c15EntryEq_eq_true_iff _
      SemiprimeCert.c15Triples17_nodup_ok
  let S24 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ⟨(SemiprimeCert.c15Triples24 : Multiset _), Multiset.coe_nodup.mpr hnd24⟩
  let S17 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ⟨(SemiprimeCert.c15Triples17 : Multiset _), Multiset.coe_nodup.mpr hnd17⟩
  have hcard24 : S24.card = 24 := by
    simp only [S24, Finset.card_mk]
    exact SemiprimeCert.c15Triples24_length
  have hcard17 : S17.card = 17 := by
    simp only [S17, Finset.card_mk]
    exact SemiprimeCert.c15Triples17_length
  have h17_mem : ∀ t ∈ SemiprimeCert.c15Triples24,
      (t ∈ SemiprimeCert.c15Triples17 ↔ t.2.2.2.1 ≤ 500) := by
    intro t ht
    have hdec := of_decide_eq_true
      (of_allBool SemiprimeCert.c15Triples24 SemiprimeCert.c15Triples17_iff_le500_ok t ht)
    exact (memBool_iff SemiprimeCert.c15EntryEq SemiprimeCert.c15EntryEq_eq_true_iff
        t SemiprimeCert.c15Triples17).symm.trans (SemiprimeCert.bool_eq_decide_iff hdec)
  have h17_sub : ∀ t ∈ SemiprimeCert.c15Triples17, t ∈ SemiprimeCert.c15Triples24 := by
    intro t ht
    exact (memBool_iff SemiprimeCert.c15EntryEq SemiprimeCert.c15EntryEq_eq_true_iff
        t SemiprimeCert.c15Triples24).mp
      (of_allBool SemiprimeCert.c15Triples17 SemiprimeCert.c15Triples17_sub_ok t ht)
  have h24_iff : ∀ t, cyclicSemiprimeAdmissible 5 3 t.1 t.2.1 t.2.2 ↔ t ∈ S24 := by
    intro t
    simp only [S24, Finset.mem_mk, Multiset.mem_coe]
    exact ⟨fun h => cyclic15_fwd t.1 t.2.1 t.2.2 h, fun h => cyclic15_bwd t h⟩
  refine ⟨S24, S17, hcard24, hcard17, h24_iff, fun t => ?_⟩
  rw [h24_iff t]
  simp only [S24, S17, Finset.mem_mk, Multiset.mem_coe]
  exact ⟨fun ⟨h24, hle⟩ => (h17_mem t h24).mpr hle,
    fun h17 => ⟨h17_sub t h17, (h17_mem t (h17_sub t h17)).mp h17⟩⟩

/-! ### Part 4: Complete Census of All 4 Non-Abelian Frobenius Semiprimes (`F_21, F_39, F_55, F_57`) -/

private theorem frobenius_only_four_pairs (p q : ℕ) (px py : ℕ × ℕ × ℕ)
    (h : frobeniusSemiprimeAdmissible p q px py) :
    (p = 7 ∧ q = 3) ∨ (p = 13 ∧ q = 3) ∨ (p = 11 ∧ q = 5) ∨ (p = 19 ∧ q = 3) := by
  obtain ⟨hqp, ⟨k, hk⟩, hpx, hpy, _⟩ := h
  have hp := primeProfile_p_cases hpx
  have hq := primeProfile_p_cases hpy
  clear hpx hpy
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | (exfalso; clear * - hqp hk; omega)

private theorem frobenius21_of_param {t : ℕ} (ht : t ≤ 5) :
    frobeniusSemiprimeAdmissible 7 3 (2 + 7 * t, 49 + 49 * t, 1 + 7 * t) (10, 0, 15) := by
  unfold frobeniusSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · exact primeProfile_7_bounds.mpr ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact primeProfile_3_iff.mpr ⟨rfl, rfl, rfl⟩
  · refine ⟨7 * (t : ℤ), 1, 1, 8, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨162 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨152 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨464 - (t : ℤ), by push_cast; ring⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨4421 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨4406 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨13232 - (t : ℤ), by push_cast; ring⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨83 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨82 + 2 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨247 - (t : ℤ), by push_cast; ring⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨78, by norm_num⟩⟩,
             ⟨by norm_num, ⟨70, by norm_num⟩⟩,
             ⟨by norm_num, ⟨217, by norm_num⟩⟩⟩

private theorem frobenius21_census :
    ∃ SF21 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      SF21.card = 6 ∧
      (∀ t, frobeniusSemiprimeAdmissible 7 3 t.1 t.2 ↔ t ∈ SF21) := by
  have hnd : SemiprimeCert.f21List.Nodup :=
    nodup_of_nodupBool SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _
      SemiprimeCert.f21List_nodup_ok
  let SF21 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ⟨(SemiprimeCert.f21List : Multiset _), Multiset.coe_nodup.mpr hnd⟩
  have hcard : SF21.card = 6 := by
    simp only [SF21, Finset.card_mk]
    exact SemiprimeCert.f21List_length
  refine ⟨SF21, hcard, ?_⟩
  rintro ⟨⟨a0x, a1x, efx⟩, ⟨a0y, a1y, efy⟩⟩
  simp only [SF21, Finset.mem_mk, Multiset.mem_coe]
  constructor
  · rintro ⟨_, _, hpx, hpy, _⟩
    dsimp only at hpx hpy
    obtain ⟨hge, hle, hmod, ha1x, hefx⟩ := primeProfile_7_bounds.mp hpx
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
    clear hpx hpy
    obtain ⟨t, ht_lt, h1, h2, h3⟩ :
        ∃ t : ℕ, t < 6 ∧ a0x = 2 + 7 * t ∧ a1x = 49 + 49 * t ∧ efx = 1 + 7 * t :=
      ⟨(a0x - 2) / 7, by clear * - hge hle hmod; omega,
        by clear * - hge hle hmod; omega,
        by clear * - hge hle hmod ha1x; omega,
        by clear * - hge hle hmod hefx; omega⟩
    rw [h1, h2, h3]
    exact (memBool_iff SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _ _).mp
      (SemiprimeCert.allLt_sound 6 SemiprimeCert.f21Param_all t ht_lt)
  · intro hmemL
    have hok := SemiprimeCert.f21EntryParamsOk_sound
      (of_allBool SemiprimeCert.f21List SemiprimeCert.f21List_params_ok _ hmemL)
    dsimp only at hok ⊢
    obtain ⟨hpy, h2, h37, hmod, ha1x, hefx⟩ := hok
    obtain ⟨t, ht_le, h1, h2', h3⟩ :
        ∃ t : ℕ, t ≤ 5 ∧ a0x = 2 + 7 * t ∧ a1x = 49 + 49 * t ∧ efx = 1 + 7 * t :=
      ⟨(a0x - 2) / 7, by clear * - h2 h37 hmod; omega,
        by clear * - h2 h37 hmod; omega,
        by clear * - h2 h37 hmod ha1x; omega,
        by clear * - h2 h37 hmod hefx; omega⟩
    rw [hpy, h1, h2', h3]
    exact frobenius21_of_param ht_le

private theorem frobenius39_iff (px py : ℕ × ℕ × ℕ) :
    frobeniusSemiprimeAdmissible 13 3 px py ↔
      (px = (0, 65, 0) ∧ py = (10, 0, 15)) := by
  constructor
  · rcases px with ⟨a0x, a1x, efx⟩
    rcases py with ⟨a0y, a1y, efy⟩
    rintro ⟨_, _, hpx, hpy, _⟩
    dsimp only at hpx hpy
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_13_iff.mp hpx
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    unfold frobeniusSemiprimeAdmissible
    dsimp only
    refine ⟨by omega, ⟨4, by omega⟩, ?_, ?_, ?_⟩
    · exact primeProfile_13_iff.mpr ⟨rfl, rfl, rfl⟩
    · exact primeProfile_3_iff.mpr ⟨rfl, rfl, rfl⟩
    · refine ⟨0, -1, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num,
        ?_, ?_, ?_, ?_⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨90, by norm_num⟩⟩,
               ⟨by norm_num, ⟨80, by norm_num⟩⟩,
               ⟨by norm_num, ⟨250, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨2385, by norm_num⟩⟩,
               ⟨by norm_num, ⟨2370, by norm_num⟩⟩,
               ⟨by norm_num, ⟨7125, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨45, by norm_num⟩⟩,
               ⟨by norm_num, ⟨44, by norm_num⟩⟩,
               ⟨by norm_num, ⟨133, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨44, by norm_num⟩⟩,
               ⟨by norm_num, ⟨36, by norm_num⟩⟩,
               ⟨by norm_num, ⟨117, by norm_num⟩⟩⟩

private theorem frobenius55_of_branch0 {t : ℕ} (ht : t ≤ 6) :
    frobeniusSemiprimeAdmissible 11 5 (5, 55, 5) (0, 50 + 75 * t, 0) := by
  unfold frobeniusSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · exact primeProfile_11_iff.mpr ⟨rfl, rfl, rfl⟩
  · exact primeProfile_5_iff.mpr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
  · refine ⟨2, 2, 5 * (t : ℤ) - 1, -5 * (t : ℤ), by norm_num, by norm_num, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨60, by norm_num⟩⟩,
             ⟨by norm_num, ⟨60, by norm_num⟩⟩,
             ⟨by norm_num, ⟨295, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨1685, by norm_num⟩⟩,
             ⟨by norm_num, ⟨1685, by norm_num⟩⟩,
             ⟨by norm_num, ⟨8420, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨31 + 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨32 - (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨157, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨28 - 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨28 + (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨138, by norm_num⟩⟩⟩

private theorem frobenius55_of_branch5 {t : ℕ} (ht : t ≤ 6) :
    frobeniusSemiprimeAdmissible 11 5 (5, 55, 5) (5, 10 + 75 * t, 5) := by
  unfold frobeniusSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · exact primeProfile_11_iff.mpr ⟨rfl, rfl, rfl⟩
  · exact primeProfile_5_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩))
  · refine ⟨2, 2, 5 * (t : ℤ) - 1, 5 - 5 * (t : ℤ), by norm_num, by norm_num, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨64, by norm_num⟩⟩,
             ⟨by norm_num, ⟨59, by norm_num⟩⟩,
             ⟨by norm_num, ⟨295, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨1689, by norm_num⟩⟩,
             ⟨by norm_num, ⟨1684, by norm_num⟩⟩,
             ⟨by norm_num, ⟨8420, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨31 + 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨32 - (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨157, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨32 - 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨27 + (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨138, by norm_num⟩⟩⟩

private theorem frobenius55_of_branch50 {t : ℕ} (ht : t ≤ 4) :
    frobeniusSemiprimeAdmissible 11 5 (5, 55, 5) (50, 25 + 75 * t, 175) := by
  unfold frobeniusSemiprimeAdmissible
  dsimp only
  refine ⟨by omega, ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · exact primeProfile_11_iff.mpr ⟨rfl, rfl, rfl⟩
  · exact primeProfile_5_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩))
  · refine ⟨2, 2, 5 * (t : ℤ) + 24, 25 - 5 * (t : ℤ), by norm_num, by norm_num, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨100, by norm_num⟩⟩,
             ⟨by norm_num, ⟨50, by norm_num⟩⟩,
             ⟨by norm_num, ⟨295, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      exact ⟨⟨by norm_num, ⟨1825, by norm_num⟩⟩,
             ⟨by norm_num, ⟨1650, by norm_num⟩⟩,
             ⟨by norm_num, ⟨8420, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨51 + 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨27 - (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨157, by norm_num⟩⟩⟩
    · dsimp only [frobeniusSchurMultsOk]
      refine ⟨⟨by push_cast; ring_nf; omega, ⟨48 - 4 * (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by push_cast; ring_nf; omega, ⟨23 + (t : ℤ), by push_cast; ring⟩⟩,
              ⟨by norm_num, ⟨138, by norm_num⟩⟩⟩

private theorem frobenius55_census :
    ∃ SF55 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      SF55.card = 19 ∧
      (∀ t, frobeniusSemiprimeAdmissible 11 5 t.1 t.2 ↔ t ∈ SF55) := by
  have hnd : SemiprimeCert.f55List.Nodup :=
    nodup_of_nodupBool SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _
      SemiprimeCert.f55List_nodup_ok
  let SF55 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ⟨(SemiprimeCert.f55List : Multiset _), Multiset.coe_nodup.mpr hnd⟩
  have hcard : SF55.card = 19 := by
    simp only [SF55, Finset.card_mk]
    exact SemiprimeCert.f55List_length
  refine ⟨SF55, hcard, ?_⟩
  rintro ⟨⟨a0x, a1x, efx⟩, ⟨a0y, a1y, efy⟩⟩
  simp only [SF55, Finset.mem_mk, Multiset.mem_coe]
  constructor
  · rintro ⟨_, _, hpx, hpy, _⟩
    dsimp only at hpx hpy
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_11_iff.mp hpx
    have h5 := primeProfile_5_iff.mp hpy
    clear hpx hpy
    rcases h5 with ⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩
    · obtain ⟨t, ht, h1⟩ : ∃ t : ℕ, t < 7 ∧ a1y = 50 + 75 * t :=
        ⟨a1y / 75, by clear * - hle hmod; omega, by clear * - hle hmod; omega⟩
      rw [h1]
      exact (memBool_iff SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _ _).mp
        (SemiprimeCert.allLt_sound 7 SemiprimeCert.f55Branch0_all t ht)
    · obtain ⟨t, ht, h1⟩ : ∃ t : ℕ, t < 7 ∧ a1y = 10 + 75 * t :=
        ⟨a1y / 75, by clear * - hle hmod; omega, by clear * - hle hmod; omega⟩
      rw [h1]
      exact (memBool_iff SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _ _).mp
        (SemiprimeCert.allLt_sound 7 SemiprimeCert.f55Branch5_all t ht)
    · obtain ⟨t, ht, h1⟩ : ∃ t : ℕ, t < 5 ∧ a1y = 25 + 75 * t :=
        ⟨a1y / 75, by clear * - hle hmod; omega, by clear * - hle hmod; omega⟩
      rw [h1]
      exact (memBool_iff SemiprimeCert.frobEntryEq SemiprimeCert.frobEntryEq_eq_true_iff _ _).mp
        (SemiprimeCert.allLt_sound 5 SemiprimeCert.f55Branch50_all t ht)
  · intro hmemL
    have hok := SemiprimeCert.f55EntryParamsOk_sound
      (of_allBool SemiprimeCert.f55List SemiprimeCert.f55List_params_ok _ hmemL)
    dsimp only at hok ⊢
    obtain ⟨hpx, h5⟩ := hok
    rw [hpx]
    rcases h5 with ⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩ | ⟨rfl, rfl, hle, hmod⟩
    · have h1 : a1y = 50 + 75 * (a1y / 75) := by clear * - hle hmod; omega
      rw [h1]
      exact frobenius55_of_branch0 (by clear * - hle hmod; omega)
    · have h1 : a1y = 10 + 75 * (a1y / 75) := by clear * - hle hmod; omega
      rw [h1]
      exact frobenius55_of_branch5 (by clear * - hle hmod; omega)
    · have h1 : a1y = 25 + 75 * (a1y / 75) := by clear * - hle hmod; omega
      rw [h1]
      exact frobenius55_of_branch50 (by clear * - hle hmod; omega)

private theorem frobenius57_iff (px py : ℕ × ℕ × ℕ) :
    frobeniusSemiprimeAdmissible 19 3 px py ↔
      (px = (1, 57, 0) ∧ py = (10, 0, 15)) := by
  constructor
  · rcases px with ⟨a0x, a1x, efx⟩
    rcases py with ⟨a0y, a1y, efy⟩
    rintro ⟨_, _, hpx, hpy, _⟩
    dsimp only at hpx hpy
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_19_iff.mp hpx
    obtain ⟨rfl, rfl, rfl⟩ := primeProfile_3_iff.mp hpy
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    unfold frobeniusSemiprimeAdmissible
    dsimp only
    refine ⟨by omega, ⟨6, by omega⟩, ?_, ?_, ?_⟩
    · exact primeProfile_19_iff.mpr ⟨rfl, rfl, rfl⟩
    · exact primeProfile_3_iff.mpr ⟨rfl, rfl, rfl⟩
    · refine ⟨0, 0, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num,
        ?_, ?_, ?_, ?_⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨64, by norm_num⟩⟩,
               ⟨by norm_num, ⟨54, by norm_num⟩⟩,
               ⟨by norm_num, ⟨171, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨1635, by norm_num⟩⟩,
               ⟨by norm_num, ⟨1620, by norm_num⟩⟩,
               ⟨by norm_num, ⟨4875, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨31, by norm_num⟩⟩,
               ⟨by norm_num, ⟨30, by norm_num⟩⟩,
               ⟨by norm_num, ⟨91, by norm_num⟩⟩⟩
      · dsimp only [frobeniusSchurMultsOk]
        exact ⟨⟨by norm_num, ⟨32, by norm_num⟩⟩,
               ⟨by norm_num, ⟨24, by norm_num⟩⟩,
               ⟨by norm_num, ⟨80, by norm_num⟩⟩⟩

end MooreGraph57

end SemiprimeCensusHelpers

@[expose] public section

namespace MooreGraph57

open Finset

/-- **Complete `19`-Semiprime Arithmetic Predicate Census (`15` Cyclic `C_{pq}` & `4`
Non-Abelian Frobenius `F_{pq}` over `{3, 5, 7, 11, 13, 19}`):**
Certifies unconditionally in pure-kernel Lean 4 all solutions to the supplied arithmetic
predicates `cyclicSemiprimeAdmissible` and `frobeniusSemiprimeAdmissible` (encoding
post-Ishida prime profiles, geodesically closed fixed-subgraph compatibility, Ramanujan-sum /
Frobenius Schur character-integrality, Galois invariance, and abelian orbit-disjointness)
across all `19` parameter pairs, plus the additional `a_1(g) ≤ 500` filter applied to the
`24`-entry `C_15` list to obtain the `17`-entry `C_15` list (note: `a_1(g) ≤ 500` is NOT
encoded inside `cyclicSemiprimeAdmissible` itself; the unfiltered `24`-entry `C_15` list
includes profiles with `a_1(g) > 500`, such as `a_1(g) = 755`):
1. **All `15` cyclic parameter pairs `(p, q)` (`p > q ∈ {3, 5, 7, 11, 13, 19}`):**
   - All `12` pairs `(7, 3), (11, 3), (13, 3), (19, 3), (13, 5), (19, 5), (11, 7), (13, 7),
     (19, 7), (13, 11), (19, 11), (19, 13)` (corresponding to `C_21, C_33, C_39, C_57, C_65,
     C_95, C_77, C_91, C_133, C_143, C_209, C_247`) — and indeed every `(p, q) ∉ {(5, 3), (7, 5),
     (11, 5)}` — admit `0` profiles satisfying `cyclicSemiprimeAdmissible`.
   - `(5, 3)` (`C_15`) admits exactly `24` profiles satisfying `cyclicSemiprimeAdmissible` and
     exactly `17` after enforcing `a_1(g) ≤ 500`.
   - `(7, 5)` (`C_35`) collapses to the unique profile satisfying `cyclicSemiprimeAdmissible`:
     `px = (16, 147, 15), py = (50, 175, 175), pg = (1, 42, 0)` (count `1`, `42 ≤ 500`).
   - `(11, 5)` (`C_55`) collapses to the unique profile satisfying `cyclicSemiprimeAdmissible`:
     `px = (5, 55, 5), py = (5, 385, 5), pg = (5, 55, 5)` (count `1`, `55 ≤ 500`).
2. **All `4` non-abelian Frobenius parameter pairs (`q ∣ p - 1`):**
   - Only `(p, q) ∈ {(7, 3), (13, 3), (11, 5), (19, 3)}` (`F_21, F_39, F_55, F_57`) admit any
     profile satisfying `frobeniusSemiprimeAdmissible`.
   - `(7, 3)` (`F_21`) admits exactly `6` admissible profiles.
   - `(13, 3)` (`F_39`) collapses to the unique admissible profile
     `px = (0, 65, 0), py = (10, 0, 15)` (count `1`).
   - `(11, 5)` (`F_55`) admits exactly `19` admissible profiles.
   - `(19, 3)` (`F_57`) collapses to the unique admissible profile
     `px = (1, 57, 0), py = (10, 0, 15)` (count `1`).

This theorem enumerates solutions to the supplied arithmetic predicates unconditionally;
graph-level theorems on `IsMoore57 G` separately prove the `C_65` exclusion
(`no_commuting_order5_and_order13`), commuting `C_3 × P_25` exclusion
(`no_commuting_order3_and_order25`), and `C_15` fixed-point counts and displacement ceilings
(`c15_fixed_point_collapse`), while `c15_e7_cut_24_to_17` is an unconditional arithmetic filter
cutting the `24` supplied `c15SchurAdmissible` candidates to `17` via `a_1(15) ≤ 500` (without
a formalized bridge proving that automorphisms of `IsMoore57 G` satisfy `c15SchurAdmissible`).
Deriving the `p ∈ {11, 13, 19}` Ishida prime profiles and general `C_{pq}`/`F_{pq}`
character-orthogonality identities from graph incidence on an arbitrary `IsMoore57 G` remains
outside this Lean formalization. -/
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
        (px = (1, 57, 0) ∧ py = (10, 0, 15))) :=
  ⟨cyclic_only_three_survive, cyclic15_census, cyclic35_iff, cyclic55_iff,
   frobenius_only_four_pairs, frobenius21_census, frobenius39_iff, frobenius55_census,
   frobenius57_iff⟩

end MooreGraph57
