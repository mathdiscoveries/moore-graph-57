/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

/-!
# Zero-Mathlib Pure-Kernel Semiprime Census Certificates (`MooreGraph57.SemiprimeCert`)

Certifies by ordinary Lean 4 kernel reduction (zero Mathlib imports, zero axioms) the finite
membership, nodup, cardinality, filter, and parameter-coverage tables used by
`MooreGraph57.SemiprimeCensus` for `C_15` (`24 → 17`), `F_21` (`6`), and `F_55` (`19`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57.SemiprimeCert

/-- Check a Boolean predicate `p` on every natural number `k < n` by structural recursion. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

/-- Constructive conjunction elimination for `Bool.and` with zero axioms. -/
theorem and_split : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

/-- Constructive disjunction elimination for `Bool.or` with zero axioms. -/
theorem or_elim : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => Bool.noConfusion h

/-- Soundness of `allLt`: if `allLt p n = true`, then `p k = true` for every `k < n`. -/
theorem allLt_sound {p : Nat → Bool} :
    ∀ (n : Nat), allLt p n = true → ∀ (k : Nat), k < n → p k = true
  | 0, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | n + 1, h, k, hk =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_add_one hk) with
    | Or.inl hlt => allLt_sound n (and_split h).2 k hlt
    | Or.inr heq => heq.symm ▸ (and_split h).1

/-- Boolean equality on displacement profiles `(a0, a1, ef)`. -/
def profile3Eq (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 = b.1) && (decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2))

/-- Boolean equality on `C_15` triples `(px, py, pg)`. -/
def c15EntryEq (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  profile3Eq a.1 b.1 && (profile3Eq a.2.1 b.2.1 && profile3Eq a.2.2 b.2.2)

/-- Boolean equality on Frobenius pairs `(px, py)`. -/
def frobEntryEq (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  profile3Eq a.1 b.1 && profile3Eq a.2 b.2

/-- Structural Boolean membership check against an explicit equality comparator. -/
def memBool {α : Type} (eqb : α → α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys => eqb x y || memBool eqb x ys

/-- Structural Boolean duplicate-freedom check against an explicit equality comparator. -/
def nodupBool {α : Type} (eqb : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => !(memBool eqb x xs) && nodupBool eqb xs

/-- Structural Boolean universal check over a list. -/
def allBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBool p xs

/-- Soundness of `b = decide p`: translates Boolean equality into a `Prop` equivalence. -/
theorem bool_eq_decide_iff {b : Bool} {p : Prop} [Decidable p] (h : b = decide p) :
    b = true ↔ p :=
  ⟨fun hb => of_decide_eq_true (h.symm.trans hb), fun hp => h.trans (decide_eq_true hp)⟩

theorem profile3Eq_eq_true_iff (a b : Nat × Nat × Nat) :
    profile3Eq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | mk a1 a23 =>
      cases a23 with
      | mk a2 a3 =>
        cases b with
        | mk b1 b23 =>
          cases b23 with
          | mk b2 b3 =>
            have h1 := and_split h
            have h2 := and_split h1.2
            have e1 : a1 = b1 := of_decide_eq_true h1.1
            have e2 : a2 = b2 := of_decide_eq_true h2.1
            have e3 : a3 = b3 := of_decide_eq_true h2.2
            subst e1; subst e2; subst e3; rfl
  · intro h
    subst h
    cases a with
    | mk a1 a23 =>
      cases a23 with
      | mk a2 a3 =>
        change (decide (a1 = a1) && (decide (a2 = a2) && decide (a3 = a3))) = true
        rw [decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl]
        rfl

theorem c15EntryEq_eq_true_iff
    (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) :
    c15EntryEq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | mk a1 a23 =>
      cases a23 with
      | mk a2 a3 =>
        cases b with
        | mk b1 b23 =>
          cases b23 with
          | mk b2 b3 =>
            have h1 := and_split h
            have h2 := and_split h1.2
            have e1 : a1 = b1 := (profile3Eq_eq_true_iff a1 b1).mp h1.1
            have e2 : a2 = b2 := (profile3Eq_eq_true_iff a2 b2).mp h2.1
            have e3 : a3 = b3 := (profile3Eq_eq_true_iff a3 b3).mp h2.2
            subst e1; subst e2; subst e3; rfl
  · intro h
    subst h
    cases a with
    | mk a1 a23 =>
      cases a23 with
      | mk a2 a3 =>
        change (profile3Eq a1 a1 && (profile3Eq a2 a2 && profile3Eq a3 a3)) = true
        rw [(profile3Eq_eq_true_iff a1 a1).mpr rfl,
            (profile3Eq_eq_true_iff a2 a2).mpr rfl,
            (profile3Eq_eq_true_iff a3 a3).mpr rfl]
        rfl

theorem frobEntryEq_eq_true_iff
    (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat)) :
    frobEntryEq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        have h1 := and_split h
        have e1 : a1 = b1 := (profile3Eq_eq_true_iff a1 b1).mp h1.1
        have e2 : a2 = b2 := (profile3Eq_eq_true_iff a2 b2).mp h1.2
        subst e1; subst e2; rfl
  · intro h
    subst h
    cases a with
    | mk a1 a2 =>
      change (profile3Eq a1 a1 && profile3Eq a2 a2) = true
      rw [(profile3Eq_eq_true_iff a1 a1).mpr rfl,
          (profile3Eq_eq_true_iff a2 a2).mpr rfl]
      rfl

/-! ## `C_15` (`24 → 17`) Finite List Certificates -/

def c15Triples24 : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((0, 50, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 50, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 50, 0), (10, 0, 15), (0, 455, 0)),
  ((0, 50, 0), (10, 0, 15), (0, 680, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 80, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 305, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 530, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 755, 0)),
  ((0, 200, 0), (10, 0, 15), (0, 155, 0)),
  ((0, 200, 0), (10, 0, 15), (0, 380, 0)),
  ((0, 200, 0), (10, 0, 15), (0, 605, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 455, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 680, 0)),
  ((0, 350, 0), (10, 0, 15), (0, 80, 0)),
  ((0, 350, 0), (10, 0, 15), (0, 305, 0)),
  ((0, 350, 0), (10, 0, 15), (0, 530, 0)),
  ((0, 425, 0), (10, 0, 15), (0, 155, 0)),
  ((0, 425, 0), (10, 0, 15), (0, 380, 0)),
  ((0, 425, 0), (10, 0, 15), (0, 605, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 455, 0))
]

def c15Triples17 : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((0, 50, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 50, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 50, 0), (10, 0, 15), (0, 455, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 80, 0)),
  ((0, 125, 0), (10, 0, 15), (0, 305, 0)),
  ((0, 200, 0), (10, 0, 15), (0, 155, 0)),
  ((0, 200, 0), (10, 0, 15), (0, 380, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 275, 0), (10, 0, 15), (0, 455, 0)),
  ((0, 350, 0), (10, 0, 15), (0, 80, 0)),
  ((0, 350, 0), (10, 0, 15), (0, 305, 0)),
  ((0, 425, 0), (10, 0, 15), (0, 155, 0)),
  ((0, 425, 0), (10, 0, 15), (0, 380, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 5, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 230, 0)),
  ((0, 500, 0), (10, 0, 15), (0, 455, 0))
]

theorem c15Triples24_length : c15Triples24.length = 24 := rfl
theorem c15Triples17_length : c15Triples17.length = 17 := rfl

theorem c15Triples24_nodup_ok : nodupBool c15EntryEq c15Triples24 = true := by decide +kernel
theorem c15Triples17_nodup_ok : nodupBool c15EntryEq c15Triples17 = true := by decide +kernel

theorem c15Triples17_iff_le500_ok :
    allBool (fun t => decide (memBool c15EntryEq t c15Triples17 = decide (t.2.2.2.1 ≤ 500)))
      c15Triples24 = true := by
  decide +kernel

theorem c15Triples17_sub_ok :
    allBool (fun t => memBool c15EntryEq t c15Triples24) c15Triples17 = true := by
  decide +kernel

def c15EntryParamsOk (t : (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  decide (t.1.1 = 0) &&
  (decide (t.1.2.2 = 0) &&
   (profile3Eq t.2.1 (10, 0, 15) &&
    (decide (t.2.2.1 = 0) &&
     (decide (t.2.2.2.2 = 0) &&
      (decide (50 ≤ t.1.2.1) &&
       (decide (t.1.2.1 ≤ 500) &&
        (decide ((t.1.2.1 - 50) % 75 = 0) &&
         (decide (5 ≤ t.2.2.2.1) &&
          (decide ((t.2.2.2.1 - 5) % 15 = 0) &&
           (decide (2 * ((t.2.2.2.1 - 5) / 15) + 5 * ((t.1.2.1 - 50) / 75) ≤ 105) &&
            decide (((t.2.2.2.1 - 5) / 15) % 15 = (5 * ((t.1.2.1 - 50) / 75)) % 15)))))))))))

theorem c15Triples24_params_ok : allBool c15EntryParamsOk c15Triples24 = true := by decide +kernel

theorem c15EntryParamsOk_sound
    {t : (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)}
    (h : c15EntryParamsOk t = true) :
    t.1.1 = 0 ∧ t.1.2.2 = 0 ∧ t.2.1 = (10, 0, 15) ∧ t.2.2.1 = 0 ∧ t.2.2.2.2 = 0 ∧
    50 ≤ t.1.2.1 ∧ t.1.2.1 ≤ 500 ∧ (t.1.2.1 - 50) % 75 = 0 ∧
    5 ≤ t.2.2.2.1 ∧ (t.2.2.2.1 - 5) % 15 = 0 ∧
    2 * ((t.2.2.2.1 - 5) / 15) + 5 * ((t.1.2.1 - 50) / 75) ≤ 105 ∧
    ((t.2.2.2.1 - 5) / 15) % 15 = (5 * ((t.1.2.1 - 50) / 75)) % 15 := by
  have h1 := and_split h
  have h2 := and_split h1.2
  have h3 := and_split h2.2
  have h4 := and_split h3.2
  have h5 := and_split h4.2
  have h6 := and_split h5.2
  have h7 := and_split h6.2
  have h8 := and_split h7.2
  have h9 := and_split h8.2
  have h10 := and_split h9.2
  have h11 := and_split h10.2
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h2.1,
    (profile3Eq_eq_true_iff _ _).mp h3.1, of_decide_eq_true h4.1, of_decide_eq_true h5.1,
    of_decide_eq_true h6.1, of_decide_eq_true h7.1, of_decide_eq_true h8.1,
    of_decide_eq_true h9.1, of_decide_eq_true h10.1, of_decide_eq_true h11.1,
    of_decide_eq_true h11.2⟩

def c15ParamOk (tx kg : Nat) : Bool :=
  if 2 * kg + 5 * tx ≤ 105 then
    if kg % 15 = (5 * tx) % 15 then
      memBool c15EntryEq ((0, 50 + 75 * tx, 0), (10, 0, 15), (0, 5 + 15 * kg, 0)) c15Triples24
    else
      true
  else
    true

def c15RowOk (tx : Nat) : Bool :=
  allLt (fun kg => c15ParamOk tx kg) 53

theorem c15RowOk_0 : c15RowOk 0 = true := by decide +kernel
theorem c15RowOk_1 : c15RowOk 1 = true := by decide +kernel
theorem c15RowOk_2 : c15RowOk 2 = true := by decide +kernel
theorem c15RowOk_3 : c15RowOk 3 = true := by decide +kernel
theorem c15RowOk_4 : c15RowOk 4 = true := by decide +kernel
theorem c15RowOk_5 : c15RowOk 5 = true := by decide +kernel
theorem c15RowOk_6 : c15RowOk 6 = true := by decide +kernel

theorem c15ParamOk_sound (tx kg : Nat) (htx : tx < 7) (hkg : kg < 53)
    (hbd : 2 * kg + 5 * tx ≤ 105) (hmod : kg % 15 = (5 * tx) % 15) :
    memBool c15EntryEq ((0, 50 + 75 * tx, 0), (10, 0, 15), (0, 5 + 15 * kg, 0))
      c15Triples24 = true := by
  have hall : allLt c15RowOk 7 = true := by
    change (c15RowOk 6 && (c15RowOk 5 && (c15RowOk 4 && (c15RowOk 3 &&
      (c15RowOk 2 && (c15RowOk 1 && (c15RowOk 0 && true))))))) = true
    rw [c15RowOk_0, c15RowOk_1, c15RowOk_2, c15RowOk_3, c15RowOk_4, c15RowOk_5, c15RowOk_6]
    rfl
  have hrow : c15RowOk tx = true := allLt_sound 7 hall tx htx
  have hok : c15ParamOk tx kg = true := allLt_sound 53 hrow kg hkg
  unfold c15ParamOk at hok
  rw [if_pos hbd, if_pos hmod] at hok
  exact hok

/-! ## `F_21` (`6`) and `F_55` (`19`) Finite List Certificates -/

def f21List : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((2, 49, 1), (10, 0, 15)),
  ((9, 98, 8), (10, 0, 15)),
  ((16, 147, 15), (10, 0, 15)),
  ((23, 196, 22), (10, 0, 15)),
  ((30, 245, 29), (10, 0, 15)),
  ((37, 294, 36), (10, 0, 15))
]

theorem f21List_length : f21List.length = 6 := rfl
theorem f21List_nodup_ok : nodupBool frobEntryEq f21List = true := by decide +kernel

def f21EntryParamsOk (t : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  profile3Eq t.2 (10, 0, 15) &&
  (decide (2 ≤ t.1.1) &&
   (decide (t.1.1 ≤ 37) &&
    (decide ((t.1.1 - 2) % 7 = 0) &&
     (decide (t.1.2.1 = 7 * t.1.1 + 35) &&
      decide (t.1.2.2 = t.1.1 - 1)))))

theorem f21List_params_ok : allBool f21EntryParamsOk f21List = true := by decide +kernel

theorem f21EntryParamsOk_sound {t : (Nat × Nat × Nat) × (Nat × Nat × Nat)}
    (h : f21EntryParamsOk t = true) :
    t.2 = (10, 0, 15) ∧ 2 ≤ t.1.1 ∧ t.1.1 ≤ 37 ∧ (t.1.1 - 2) % 7 = 0 ∧
    t.1.2.1 = 7 * t.1.1 + 35 ∧ t.1.2.2 = t.1.1 - 1 := by
  have h1 := and_split h
  have h2 := and_split h1.2
  have h3 := and_split h2.2
  have h4 := and_split h3.2
  have h5 := and_split h4.2
  exact ⟨(profile3Eq_eq_true_iff _ _).mp h1.1, of_decide_eq_true h2.1,
    of_decide_eq_true h3.1, of_decide_eq_true h4.1, of_decide_eq_true h5.1,
    of_decide_eq_true h5.2⟩

theorem f21Param_all :
    allLt (fun t => memBool frobEntryEq ((2 + 7 * t, 49 + 49 * t, 1 + 7 * t), (10, 0, 15))
      f21List) 6 = true := by
  decide +kernel

def f55List : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((5, 55, 5), (0, 50, 0)),
  ((5, 55, 5), (0, 125, 0)),
  ((5, 55, 5), (0, 200, 0)),
  ((5, 55, 5), (0, 275, 0)),
  ((5, 55, 5), (0, 350, 0)),
  ((5, 55, 5), (0, 425, 0)),
  ((5, 55, 5), (0, 500, 0)),
  ((5, 55, 5), (5, 10, 5)),
  ((5, 55, 5), (5, 85, 5)),
  ((5, 55, 5), (5, 160, 5)),
  ((5, 55, 5), (5, 235, 5)),
  ((5, 55, 5), (5, 310, 5)),
  ((5, 55, 5), (5, 385, 5)),
  ((5, 55, 5), (5, 460, 5)),
  ((5, 55, 5), (50, 25, 175)),
  ((5, 55, 5), (50, 100, 175)),
  ((5, 55, 5), (50, 175, 175)),
  ((5, 55, 5), (50, 250, 175)),
  ((5, 55, 5), (50, 325, 175))
]

theorem f55List_length : f55List.length = 19 := rfl
theorem f55List_nodup_ok : nodupBool frobEntryEq f55List = true := by decide +kernel

def f55EntryParamsOk (t : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  profile3Eq t.1 (5, 55, 5) &&
  ((decide (t.2.1 = 0) && (decide (t.2.2.2 = 0) &&
      (decide (t.2.2.1 ≤ 500) && decide (t.2.2.1 % 75 = 50)))) ||
   ((decide (t.2.1 = 5) && (decide (t.2.2.2 = 5) &&
      (decide (t.2.2.1 ≤ 500) && decide (t.2.2.1 % 75 = 10)))) ||
    (decide (t.2.1 = 50) && (decide (t.2.2.2 = 175) &&
      (decide (t.2.2.1 ≤ 350) && decide (t.2.2.1 % 75 = 25))))))

theorem f55List_params_ok : allBool f55EntryParamsOk f55List = true := by decide +kernel

theorem f55EntryParamsOk_sound {t : (Nat × Nat × Nat) × (Nat × Nat × Nat)}
    (h : f55EntryParamsOk t = true) :
    t.1 = (5, 55, 5) ∧
    ((t.2.1 = 0 ∧ t.2.2.2 = 0 ∧ t.2.2.1 ≤ 500 ∧ t.2.2.1 % 75 = 50) ∨
     (t.2.1 = 5 ∧ t.2.2.2 = 5 ∧ t.2.2.1 ≤ 500 ∧ t.2.2.1 % 75 = 10) ∨
     (t.2.1 = 50 ∧ t.2.2.2 = 175 ∧ t.2.2.1 ≤ 350 ∧ t.2.2.1 % 75 = 25)) := by
  have h1 := and_split h
  refine ⟨(profile3Eq_eq_true_iff _ _).mp h1.1, ?_⟩
  cases or_elim h1.2 with
  | inl hb0 =>
    have a1 := and_split hb0
    have a2 := and_split a1.2
    have a3 := and_split a2.2
    exact Or.inl ⟨of_decide_eq_true a1.1, of_decide_eq_true a2.1,
      of_decide_eq_true a3.1, of_decide_eq_true a3.2⟩
  | inr hrest =>
    cases or_elim hrest with
    | inl hb5 =>
      have a1 := and_split hb5
      have a2 := and_split a1.2
      have a3 := and_split a2.2
      exact Or.inr (Or.inl ⟨of_decide_eq_true a1.1, of_decide_eq_true a2.1,
        of_decide_eq_true a3.1, of_decide_eq_true a3.2⟩)
    | inr hb50 =>
      have a1 := and_split hb50
      have a2 := and_split a1.2
      have a3 := and_split a2.2
      exact Or.inr (Or.inr ⟨of_decide_eq_true a1.1, of_decide_eq_true a2.1,
        of_decide_eq_true a3.1, of_decide_eq_true a3.2⟩)

theorem f55Branch0_all :
    allLt (fun t => memBool frobEntryEq ((5, 55, 5), (0, 50 + 75 * t, 0)) f55List) 7 = true := by
  decide +kernel

theorem f55Branch5_all :
    allLt (fun t => memBool frobEntryEq ((5, 55, 5), (5, 10 + 75 * t, 5)) f55List) 7 = true := by
  decide +kernel

theorem f55Branch50_all :
    allLt (fun t => memBool frobEntryEq ((5, 55, 5), (50, 25 + 75 * t, 175)) f55List) 5 = true := by
  decide +kernel

end MooreGraph57.SemiprimeCert
