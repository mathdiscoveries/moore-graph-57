/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import MooreGraph57.Defs
public import MooreGraph57.Basic

import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
/-!
# Universal Imprimitive Wreath-Product Obstruction & Half-Fiber Imprimitivity No-Go (`MooreGraph57.WreathImprimitivity`)

Pure-kernel Lean 4 formalization of imprimitive wreath-product, regular block-group,
half-fiber bipartition, and gauge-stabilizer theorems for depth-2 matching systems:

1. **Normalized Depth-2 Matching Systems (`Depth2MatchingSystem q`):**
   - Formalizes `P : Fin q → Fin q → Equiv.Perm (Fin q)` with `P x x = 1`, `P y x = (P x y)⁻¹`,
     row Latinity (`y ↦ P x y a` bijective), and the two-step girth-5 / diameter-2 bijection
     `{P y z (P x y a) | y ∈ univ \ {x, z}} = univ \ {a, P x z a}`.
   - Proves `IsMooreGraph.exists_depth2MatchingSystem` directly from `IsMooreGraph G k`
     (`k ≥ 2`, `q = k - 1`) via `P_{1, j} = I_q` coordinates on the depth-2 fibers `F_2..F_k`.
2. **Universal Imprimitive Wreath-Product Obstruction:**
   - `no_wreath_matching_of_surj_comm` and `no_wreath_matching_of_not_isPerfect`: for every
     `q ≥ 3`, every balanced `m`-block partition `block : Fin q → G` (`m = |G| ≥ 2`, `r = q/m ≥ 1`),
     and every finite non-perfect group `G` (`¬ Group.IsPerfect G`), **no** `Depth2MatchingSystem q`
     lies in the imprimitive wreath product `S_r ≀ G ≤ S_q`.
   - Specializes to `r = 1` (`no_regular_matching_of_not_isPerfect`) and
     directly to `IsMooreGraph G k` (`k ≥ 4`).
3. **Unconditional Elimination of All `28` Regular Block Groups Dividing `56`:**
   - Proves via pure Sylow theory (`not_isPerfect_of_dvd_56`) that **every** finite group `G`
     of order `m ∈ {2, 4, 7, 8, 14, 28, 56}` (covering all `1 + 2 + 1 + 5 + 2 + 4 + 13 = 28`
     isomorphism types, including all `13` groups of order `56`) is non-perfect, hence
     unconditionally eliminated (`moore57_no_wreath_dvd_56`, `moore57_no_regular_order_56`).
4. **Group-Free Half-Fiber Imprimitivity No-Go:**
   - `no_half_fiber_bipartition` (`m = 2, r = q/2`, even `q ≥ 4`) and
     `moore57_no_per_fiber_half_bipartition`: no arbitrary per-fiber `(28, 28)` bipartitions
     across all `57` depth-2 fibers `F_1..F_57` of `Γ` are preserved simultaneously by all
     cross-fiber matchings.
5. **Non-Regular `S_3` Sign-Ambiguity Witness & Residual Gauge Stabilizer:**
   - Explicit `S_3` witness (`nonregular_S3_sign_ambiguity`) and exact stabilizer cardinality
     `2 * ((q - 2)!)^2` (`gauge_stabilizer_card`).
-/

@[expose] public section

namespace MooreGraph57

open Finset SimpleGraph

/-! ## Section 1: Normalized Depth-2 Matching Systems & Extraction from `IsMooreGraph` -/

section MatchingSystem

theorem Depth2MatchingSystem.off_diag_ne_self {q : ℕ} (M : Depth2MatchingSystem q)
    {x z : Fin q} (hxz : x ≠ z) (a : Fin q) : M.P x z a ≠ a := by
  intro heq
  have hinj := (M.row_bij x a).1
  have h1 : M.P x x a = a := by rw [M.diag x]; rfl
  exact hxz (hinj (h1.trans heq.symm))

/-- The two-step map `y ↦ P y z (P x y a)` bijects `univ \ {x, z}` onto `univ \ {a, P x z a}`. -/
theorem Depth2MatchingSystem.two_step_image {q : ℕ} (M : Depth2MatchingSystem q)
    {x z : Fin q} (hxz : x ≠ z) (a : Fin q) :
    ((Finset.univ.erase x).erase z).image (fun y => M.P y z (M.P x y a)) =
      (Finset.univ.erase a).erase (M.P x z a) := by
  have hsub : ((Finset.univ.erase x).erase z).image (fun y => M.P y z (M.P x y a)) ⊆
      (Finset.univ.erase a).erase (M.P x z a) := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
    have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨M.two_step_ne_direct hxz hyx hyz a, M.two_step_ne_self hxz hyx hyz a, Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun y => M.P y z (M.P x y a)) ↑((Finset.univ.erase x).erase z) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 := Finset.mem_erase.mp hy₁
    have h1' := Finset.mem_erase.mp h1.2
    have h2 := Finset.mem_erase.mp hy₂
    have h2' := Finset.mem_erase.mp h2.2
    exact M.two_step_inj hxz a h1'.1 h1.1 h2'.1 h2.1 heq
  have hcard_lhs : (((Finset.univ.erase x).erase z).image (fun y => M.P y z (M.P x y a))).card =
      q - 2 := by
    rw [Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_rhs : ((Finset.univ.erase a).erase (M.P x z a)).card = q - 2 := by
    have hne : M.P x z a ≠ a := M.off_diag_ne_self hxz a
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Extraction of a normalized depth-2 matching system directly from any diameter-2 Moore graph
`IsMooreGraph G k` (`k ≥ 2`, `q = k - 1`) rooted at an oriented edge `(v₀, v₁)`. -/
theorem IsMooreGraph.exists_depth2MatchingSystem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraph G k)
    (v₀ v₁ : V) (h01 : G.Adj v₀ v₁) :
    ∃ (eQ : Fin (k - 1) ≃ { u : V // u ∈ (G.neighborFinset v₀).erase v₁ })
      (eF1 : Fin (k - 1) ≃ { a : V // a ∈ (G.neighborFinset v₁).erase v₀ })
      (coord : Fin (k - 1) → Fin (k - 1) → V)
      (M : Depth2MatchingSystem (k - 1)),
      (∀ x a, G.Adj (eQ x).1 (coord x a) ∧ G.Adj (coord x a) (eF1 a).1) ∧
      (∀ x y, x ≠ y → ∀ a b, G.Adj (coord x a) (coord y b) ↔ M.P x y a = b) := by
  let q := k - 1
  have hcardQ : Fintype.card { u : V // u ∈ (G.neighborFinset v₀).erase v₁ } = q := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ((mem_neighborFinset G v₀ v₁).mpr h01),
      card_neighborFinset_eq_degree, hG.regular v₀]
  have hcardF1 : Fintype.card { a : V // a ∈ (G.neighborFinset v₁).erase v₀ } = q := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ((mem_neighborFinset G v₁ v₀).mpr h01.symm),
      card_neighborFinset_eq_degree, hG.regular v₁]
  let eQ : Fin q ≃ { u : V // u ∈ (G.neighborFinset v₀).erase v₁ } :=
    (Fintype.equivFinOfCardEq hcardQ).symm
  let eF1 : Fin q ≃ { a : V // a ∈ (G.neighborFinset v₁).erase v₀ } :=
    (Fintype.equivFinOfCardEq hcardF1).symm
  have heQ_adj : ∀ x : Fin q, G.Adj v₀ (eQ x).1 := fun x =>
    (mem_neighborFinset G v₀ (eQ x).1).mp (Finset.mem_erase.mp (eQ x).2).2
  have heQ_ne : ∀ x : Fin q, (eQ x).1 ≠ v₁ := fun x =>
    (Finset.mem_erase.mp (eQ x).2).1
  have heF1_adj : ∀ a : Fin q, G.Adj v₁ (eF1 a).1 := fun a =>
    (mem_neighborFinset G v₁ (eF1 a).1).mp (Finset.mem_erase.mp (eF1 a).2).2
  have heF1_ne : ∀ a : Fin q, (eF1 a).1 ≠ v₀ := fun a =>
    (Finset.mem_erase.mp (eF1 a).2).1
  -- For every `x, a : Fin q`, `eQ x` and `eF1 a` are distinct and non-adjacent, hence share a
  -- unique common neighbor `coord x a`.
  have hcoord_ex : ∀ x a : Fin q, ∃! w : V, G.Adj (eQ x).1 w ∧ G.Adj w (eF1 a).1 := by
    intro x a
    have hne : (eQ x).1 ≠ (eF1 a).1 := by
      intro heq
      exact hG.triangle_free h01 (heF1_adj a) (heq ▸ heQ_adj x)
    have hna : ¬G.Adj (eQ x).1 (eF1 a).1 := fun hadj =>
      hG.c4_free (heF1_ne a).symm (heQ_ne x) (heQ_adj x) hadj (heF1_adj a).symm h01.symm
    exact hG.existsUnique_commonNeighbor hne hna
  let coord : Fin q → Fin q → V := fun x a => (hcoord_ex x a).choose
  have hcoord_adjQ : ∀ x a, G.Adj (eQ x).1 (coord x a) := fun x a => (hcoord_ex x a).choose_spec.1.1
  have hcoord_adjF1 : ∀ x a, G.Adj (coord x a) (eF1 a).1 := fun x a => (hcoord_ex x a).choose_spec.1.2
  have hcoord_ne_v0 : ∀ x a, coord x a ≠ v₀ := fun x a h => by
    have h1 := hcoord_adjF1 x a
    rw [h] at h1
    exact hG.triangle_free h01 (heF1_adj a) h1
  have hcoord_ne_eQ : ∀ x y a, coord x a ≠ (eQ y).1 := by
    intro x y a h
    have hadj := hcoord_adjQ x a
    rw [h] at hadj
    exact hG.triangle_free (heQ_adj x) hadj (heQ_adj y)
  have hcoord_ne_F1 : ∀ x a b, coord x a ≠ (eF1 b).1 := by
    intro x a b h
    have hadj := hcoord_adjQ x a
    rw [h] at hadj
    exact hG.c4_free (heF1_ne b).symm (heQ_ne x) (heQ_adj x) hadj (heF1_adj b).symm h01.symm
  -- Injectivity of `coord` on `Fin q × Fin q`.
  have hcoord_inj : ∀ x₁ a₁ x₂ a₂, coord x₁ a₁ = coord x₂ a₂ → x₁ = x₂ ∧ a₁ = a₂ := by
    intro x₁ a₁ x₂ a₂ heq
    have hx : x₁ = x₂ := by
      by_contra hne
      have hneQ : (eQ x₁).1 ≠ (eQ x₂).1 := fun h => hne (eQ.injective (Subtype.ext h))
      exact hG.c4_free (hcoord_ne_v0 x₁ a₁).symm hneQ (heQ_adj x₁) (hcoord_adjQ x₁ a₁)
        (heq ▸ (hcoord_adjQ x₂ a₂).symm) (heQ_adj x₂).symm
    subst hx
    have ha : a₁ = a₂ := by
      by_contra hne
      have hneF : (eF1 a₁).1 ≠ (eF1 a₂).1 := fun h => hne (eF1.injective (Subtype.ext h))
      have hne1 : coord x₁ a₁ ≠ v₁ := fun h => by
        have h1 := hcoord_adjQ x₁ a₁
        rw [h] at h1
        exact hG.triangle_free (heQ_adj x₁) h1 h01
      exact hG.c4_free hne1 hneF (hcoord_adjF1 x₁ a₁) (heF1_adj a₁).symm (heF1_adj a₂)
        (heq ▸ (hcoord_adjF1 x₁ a₂).symm)
    exact ⟨rfl, ha⟩
  -- For fixed `x`, `a ↦ coord x a` surjects onto `(G.neighborFinset (eQ x).1).erase v₀`.
  have hcoord_surj_fiber : ∀ x w, G.Adj (eQ x).1 w → w ≠ v₀ → ∃ a : Fin q, coord x a = w := by
    intro x w hxw hw0
    let Fx : Finset V := (G.neighborFinset (eQ x).1).erase v₀
    have hcard_Fx : Fx.card = q := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G (eQ x).1 v₀).mpr (heQ_adj x).symm),
        card_neighborFinset_eq_degree, hG.regular (eQ x).1]
    have himg_sub : Finset.univ.image (coord x) ⊆ Fx := by
      intro u hu
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_erase.mpr ⟨hcoord_ne_v0 x a, (mem_neighborFinset G (eQ x).1 _).mpr (hcoord_adjQ x a)⟩
    have himg_card : (Finset.univ.image (coord x)).card = q := by
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => (hcoord_inj x a₁ x a₂ h).2),
        Finset.card_univ, Fintype.card_fin]
    have heq_Fx : Finset.univ.image (coord x) = Fx :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hw_mem : w ∈ Finset.univ.image (coord x) :=
      heq_Fx.symm ▸ Finset.mem_erase.mpr ⟨hw0, (mem_neighborFinset G (eQ x).1 w).mpr hxw⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw_mem
    exact ⟨a, ha⟩
  -- For `x ≠ y` and `a : Fin q`, `coord x a` has a unique neighbor `coord y b` in fiber `y`.
  have hmatch_ex : ∀ x y : Fin q, x ≠ y → ∀ a : Fin q, ∃! b : Fin q, G.Adj (coord x a) (coord y b) := by
    intro x y hxy a
    have hne : coord x a ≠ (eQ y).1 := hcoord_ne_eQ x y a
    have hna : ¬G.Adj (coord x a) (eQ y).1 := fun hadj =>
      hG.c4_free (hcoord_ne_v0 x a).symm (fun h => hxy (eQ.injective (Subtype.ext h)))
        (heQ_adj x) (hcoord_adjQ x a) hadj (heQ_adj y).symm
    obtain ⟨w, ⟨hcw, hwy⟩, hw_uniq⟩ := hG.existsUnique_commonNeighbor hne hna
    have hw0 : w ≠ v₀ := fun h =>
      hG.triangle_free (heQ_adj x) (hcoord_adjQ x a) (h ▸ hcw.symm)
    obtain ⟨b, rfl⟩ := hcoord_surj_fiber y w hwy.symm hw0
    refine ⟨b, hcw, ?_⟩
    intro b' hb'
    have hEq : coord y b' = coord y b := hw_uniq (coord y b') ⟨hb', (hcoord_adjQ y b').symm⟩
    exact (hcoord_inj y b' y b hEq).2
  -- Define `Pfun x y : Fin q → Fin q`.
  let Pfun : Fin q → Fin q → Fin q → Fin q := fun x y a =>
    if h : x = y then a else (hmatch_ex x y h a).choose
  have hPfun_adj : ∀ {x y : Fin q} (hxy : x ≠ y) (a : Fin q),
      G.Adj (coord x a) (coord y (Pfun x y a)) := by
    intro x y hxy a
    simp only [Pfun, hxy, ↓reduceDIte]
    exact (hmatch_ex x y hxy a).choose_spec.1
  have hPfun_iff : ∀ {x y : Fin q} (hxy : x ≠ y) (a b : Fin q),
      G.Adj (coord x a) (coord y b) ↔ Pfun x y a = b := by
    intro x y hxy a b
    constructor
    · intro hadj
      simp only [Pfun, hxy, ↓reduceDIte]
      exact ((hmatch_ex x y hxy a).choose_spec.2 b hadj).symm
    · rintro rfl
      exact hPfun_adj hxy a
  have hPfun_inv : ∀ x y a, Pfun y x (Pfun x y a) = a := by
    intro x y a
    by_cases hxy : x = y
    · subst hxy; simp [Pfun]
    · exact (hPfun_iff (Ne.symm hxy) (Pfun x y a) a).mp (hPfun_adj hxy a).symm
  let P : Fin q → Fin q → Equiv.Perm (Fin q) := fun x y =>
    ⟨Pfun x y, Pfun y x, hPfun_inv x y, hPfun_inv y x⟩
  let hM : Depth2MatchingSystem q := {
    P := P
    diag := fun x => by ext a; simp [P, Pfun]
    inv := fun x y => by ext a; rfl
    row_bij := fun x a => by
      rw [Finite.injective_iff_bijective.symm]
      intro y₁ y₂ heq
      by_contra hne
      by_cases h1 : x = y₁
      · subst h1
        have h2 : x ≠ y₂ := hne
        have hEq : Pfun x y₂ a = a := by simpa [P, Pfun] using heq.symm
        have hadj : G.Adj (coord x a) (coord y₂ a) := (hPfun_iff h2 a a).mpr hEq
        exact hG.triangle_free (hcoord_adjF1 x a) (hcoord_adjF1 y₂ a).symm hadj
      · by_cases h2 : x = y₂
        · subst h2
          have hEq : Pfun x y₁ a = a := by simpa [P, Pfun] using heq
          have hadj : G.Adj (coord x a) (coord y₁ a) := (hPfun_iff h1 a a).mpr hEq
          exact hG.triangle_free (hcoord_adjF1 x a) (hcoord_adjF1 y₁ a).symm hadj
        · set b := Pfun x y₁ a
          have hb2 : Pfun x y₂ a = b := heq.symm
          have hadj1 : G.Adj (coord x a) (coord y₁ b) := hPfun_adj h1 a
          have hadj2 : G.Adj (coord x a) (coord y₂ b) := (hPfun_iff h2 a b).mpr hb2
          have hne_yb : coord y₁ b ≠ coord y₂ b := fun h => hne (hcoord_inj y₁ b y₂ b h).1
          exact hG.c4_free (hcoord_ne_F1 x a b) hne_yb hadj1 (hcoord_adjF1 y₁ b)
            (hcoord_adjF1 y₂ b).symm hadj2.symm
    two_step_ne_self := fun {x y z} hxz hyx hyz a heq => by
      have hadj1 : G.Adj (coord x a) (coord y (Pfun x y a)) := hPfun_adj (Ne.symm hyx) a
      have hadj2 : G.Adj (coord y (Pfun x y a)) (coord z a) :=
        (hPfun_iff hyz (Pfun x y a) a).mpr heq
      have hne_xz : coord x a ≠ coord z a := fun h => hxz (hcoord_inj x a z a h).1
      have hne_mid : coord y (Pfun x y a) ≠ (eF1 a).1 := hcoord_ne_F1 y (Pfun x y a) a
      exact hG.c4_free hne_xz hne_mid hadj1 hadj2 (hcoord_adjF1 z a) (hcoord_adjF1 x a).symm
    two_step_ne_direct := fun {x y z} hxz hyx hyz a heq => by
      have hadj1 : G.Adj (coord x a) (coord y (Pfun x y a)) := hPfun_adj (Ne.symm hyx) a
      have hadj2 : G.Adj (coord y (Pfun x y a)) (coord z (Pfun x z a)) :=
        (hPfun_iff hyz (Pfun x y a) (Pfun x z a)).mpr heq
      have hadj3 : G.Adj (coord x a) (coord z (Pfun x z a)) := hPfun_adj hxz a
      exact hG.triangle_free hadj1 hadj2 hadj3
    two_step_inj := fun {x z} hxz a {y₁ y₂} hy1x hy1z hy2x hy2z heq => by
      by_contra hne
      set c := Pfun y₁ z (Pfun x y₁ a)
      have hc2 : Pfun y₂ z (Pfun x y₂ a) = c := heq.symm
      have h1a : G.Adj (coord x a) (coord y₁ (Pfun x y₁ a)) := hPfun_adj (Ne.symm hy1x) a
      have h1b : G.Adj (coord y₁ (Pfun x y₁ a)) (coord z c) := hPfun_adj hy1z (Pfun x y₁ a)
      have h2a : G.Adj (coord x a) (coord y₂ (Pfun x y₂ a)) := hPfun_adj (Ne.symm hy2x) a
      have h2b : G.Adj (coord y₂ (Pfun x y₂ a)) (coord z c) :=
        (hPfun_iff hy2z (Pfun x y₂ a) c).mpr hc2
      have hne_xz : coord x a ≠ coord z c := fun h => hxz (hcoord_inj x a z c h).1
      have hne_mid : coord y₁ (Pfun x y₁ a) ≠ coord y₂ (Pfun x y₂ a) := fun h =>
        hne (hcoord_inj y₁ _ y₂ _ h).1
      exact hG.c4_free hne_xz hne_mid h1a h1b h2b.symm h2a.symm
  }
  exact ⟨eQ, eF1, coord, hM, fun x a => ⟨hcoord_adjQ x a, hcoord_adjF1 x a⟩,
    fun x y hxy a b => by simpa [hM, P] using hPfun_iff hxy a b⟩

end MatchingSystem

/-! ## Section 2: Universal Imprimitive Wreath-Product Obstruction -/

section WreathObstruction

/-- **Core Abelian-Projection Obstruction:**
For every `q ≥ 3`, every finite group `G` admitting a surjective homomorphism `π : G →* A`
onto a nontrivial finite abelian group `A` (`|A| ≥ 2`), and every balanced `|G|`-block
partition `block : Fin q → G` of block size `r ≥ 1`, **no** `Depth2MatchingSystem q` has
all matchings inside `S_r ≀ G`. -/
theorem no_wreath_matching_of_surj_comm {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) (π : G →* A) (hsurj : Function.Surjective π)
    (block : Fin q → G) (hbal : IsBalancedPartition block r)
    (M : Depth2MatchingSystem q)
    (hwreath : ∀ x y : Fin q, InWreathProduct block (M.P x y)) :
    False := by
  -- Pick a base coordinate `a₀` in the identity block `block a₀ = 1`.
  have ha₀_ex : (Finset.univ.filter (fun a : Fin q => block a = (1 : G))).Nonempty := by
    rw [← Finset.card_pos, hbal 1]; omega
  obtain ⟨a₀, ha₀_mem⟩ := ha₀_ex
  have ha₀ : block a₀ = 1 := (Finset.mem_filter.mp ha₀_mem).2
  -- Extract the unique block translation `g x y ∈ G` for each matching `M.P x y`.
  let g : Fin q → Fin q → G := fun x y => (hwreath x y).choose
  have hg_spec : ∀ x y a, block (M.P x y a) = block a * g x y := fun x y => (hwreath x y).choose_spec
  have hg_diag : ∀ x, g x x = 1 := by
    intro x
    have h := hg_spec x x a₀
    rw [M.diag x, Equiv.Perm.one_apply, ha₀, one_mul] at h
    exact h.symm
  have hg_inv : ∀ x y, g y x = (g x y)⁻¹ := by
    intro x y
    have h1 := hg_spec y x (M.P x y a₀)
    have h2 : M.P y x (M.P x y a₀) = a₀ := by rw [M.inv x y]; exact (M.P x y).symm_apply_apply a₀
    rw [h2, hg_spec x y a₀, ha₀, one_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  let gb : Fin q → Fin q → A := fun x y => π (g x y)
  have hgb_diag : ∀ x, gb x x = 1 := fun x => by simp [gb, hg_diag]
  have hgb_inv : ∀ x y, gb y x = (gb x y)⁻¹ := fun x y => by
    change π (g y x) = (π (g x y))⁻¹
    rw [hg_inv, map_inv]
  -- Every fiber of `π : G →* A` has identical cardinality `k_π := |ker π| ≥ 1`.
  have hker_pos : 1 ≤ (Finset.univ.filter (fun h : G => π h = 1)).card := by
    rw [Finset.one_le_card]
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, map_one π⟩⟩
  let kπ : ℕ := (Finset.univ.filter (fun h : G => π h = 1)).card
  have hpi_fiber : ∀ c : A, (Finset.univ.filter (fun h : G => π h = c)).card = kπ := by
    intro c
    obtain ⟨h₀, rfl⟩ := hsurj c
    refine Finset.card_bij (fun h _ => h₀⁻¹ * h) ?_ ?_ ?_
    · intro h hh
      have hph : π h = π h₀ := (Finset.mem_filter.mp hh).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hph, inv_mul_cancel]⟩
    · intro h₁ _ h₂ _ heq
      exact mul_left_cancel heq
    · intro h hh
      have hph : π h = 1 := (Finset.mem_filter.mp hh).2
      refine ⟨h₀ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hph, mul_one]⟩,
        by simp⟩
  -- For every `c : A`, `π ∘ block` hits `c` exactly `r * kπ` times on `Fin q`.
  have hblock_fiber : ∀ c : A, (Finset.univ.filter (fun b : Fin q => π (block b) = c)).card =
      r * kπ := by
    intro c
    have hbiU : Finset.univ.filter (fun b : Fin q => π (block b) = c) =
        (Finset.univ.filter (fun h : G => π h = c)).biUnion
          (fun h => Finset.univ.filter (fun b : Fin q => block b = h)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨block b, h, rfl⟩, fun ⟨_, hh, hb⟩ => hb ▸ hh⟩
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.univ.filter (fun h : G => π h = c))
        (fun h => Finset.univ.filter (fun b : Fin q => block b = h)) := by
      intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact hne ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)
    rw [hbiU, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (fun h _ => hbal h), Finset.sum_const, smul_eq_mul, hpi_fiber c,
      mul_comm]
  -- For every row `x` and `c : A`, `y ↦ gb x y` hits `c` exactly `r * kπ` times.
  have hrow_fiber : ∀ x : Fin q, ∀ c : A,
      (Finset.univ.filter (fun y : Fin q => gb x y = c)).card = r * kπ := by
    intro x c
    have hbij := M.row_bij x a₀
    let e := Equiv.ofBijective (fun y : Fin q => M.P x y a₀) hbij
    have hcard_eq : (Finset.univ.filter (fun y : Fin q => gb x y = c)).card =
        (Finset.univ.filter (fun b : Fin q => π (block b) = c)).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        have hgy : gb x y = c := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change π (block (M.P x y a₀)) = c
        rw [hg_spec x y a₀, ha₀, one_mul]
        exact hgy
      · intro y₁ _ y₂ _ heq
        exact e.injective heq
      · intro b hb
        refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
        have hpb : π (block b) = c := (Finset.mem_filter.mp hb).2
        have hspec : block (M.P x (e.symm b) a₀) = g x (e.symm b) := by
          rw [hg_spec x (e.symm b) a₀, ha₀, one_mul]
        have heval : M.P x (e.symm b) a₀ = b := e.apply_symm_apply b
        rw [heval] at hspec
        simpa [gb, ← hspec] using hpb
    rw [hcard_eq, hblock_fiber c]
  -- Define total product `T = ∏ b : Fin q, π (block b) ∈ A`, equal to every row product `∏ y, gb x y`.
  let T : A := ∏ b : Fin q, π (block b)
  have hrow_prod : ∀ x : Fin q, (∏ y : Fin q, gb x y) = T := by
    intro x
    let e := Equiv.ofBijective (fun y : Fin q => M.P x y a₀) (M.row_bij x a₀)
    have hterm : ∀ y : Fin q, gb x y = π (block (e y)) := fun y => by
      change π (g x y) = π (block (M.P x y a₀))
      rw [hg_spec x y a₀, ha₀, one_mul]
    simp_rw [hterm]
    exact Fintype.prod_equiv e (fun y => π (block (e y))) (fun b => π (block b)) (fun _ => rfl)
  -- Key product identity: for every `x ≠ z`, `gb x z = T⁻¹`!
  have hoff_const : ∀ {x z : Fin q}, x ≠ z → gb x z = T⁻¹ := by
    intro x z hxz
    let S_y : Finset (Fin q) := (Finset.univ.erase x).erase z
    let S_b : Finset (Fin q) := (Finset.univ.erase a₀).erase (M.P x z a₀)
    -- Product of `π (block (M.P y z (M.P x y a₀)))` over `S_y` equals product over `S_b`.
    have himg := M.two_step_image hxz a₀
    have hinj_y : Set.InjOn (fun y => M.P y z (M.P x y a₀)) ↑S_y := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := Finset.mem_erase.mp hy₁
      have h1' := Finset.mem_erase.mp h1.2
      have h2 := Finset.mem_erase.mp hy₂
      have h2' := Finset.mem_erase.mp h2.2
      exact M.two_step_inj hxz a₀ h1'.1 h1.1 h2'.1 h2.1 heq
    have hprod_eq :
        ∏ y ∈ S_y, π (block (M.P y z (M.P x y a₀))) = ∏ b ∈ S_b, π (block b) := by
      dsimp only [S_y, S_b]
      rw [← himg, Finset.prod_image hinj_y]
    -- Compute LHS: `∏ y ∈ S_y, (gb x y * gb y z) = (gb x z)⁻¹ * (gb x z)⁻¹`.
    have hlhs : ∏ y ∈ S_y, π (block (M.P y z (M.P x y a₀))) = (gb x z)⁻¹ * (gb x z)⁻¹ := by
      have hterm : ∀ y ∈ S_y, π (block (M.P y z (M.P x y a₀))) = gb x y * (gb z y)⁻¹ := by
        intro y _
        rw [hg_spec y z (M.P x y a₀), hg_spec x y a₀, ha₀, one_mul, map_mul, ← hgb_inv z y]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have hpx : (∏ y ∈ S_y, gb x y) * gb x z = T := by
        have hz_mem : z ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩
        have h1 : (∏ y ∈ S_y, gb x y) * gb x z = ∏ y ∈ Finset.univ.erase x, gb x y := by
          rw [mul_comm, ← Finset.mul_prod_erase _ _ hz_mem]
        rw [h1]
        have h2 : gb x x * ∏ y ∈ Finset.univ.erase x, gb x y = ∏ y : Fin q, gb x y :=
          Finset.mul_prod_erase _ _ (Finset.mem_univ x)
        rw [hgb_diag x, one_mul, hrow_prod x] at h2
        exact h2
      have hpz : (∏ y ∈ S_y, gb z y) * gb z x = T := by
        have hSy_eq : S_y = (Finset.univ.erase z).erase x := Finset.erase_right_comm
        rw [hSy_eq]
        have hx_mem : x ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩
        have h1 : (∏ y ∈ (Finset.univ.erase z).erase x, gb z y) * gb z x =
            ∏ y ∈ Finset.univ.erase z, gb z y := by
          rw [mul_comm, ← Finset.mul_prod_erase _ _ hx_mem]
        rw [h1]
        have h2 : gb z z * ∏ y ∈ Finset.univ.erase z, gb z y = ∏ y : Fin q, gb z y :=
          Finset.mul_prod_erase _ _ (Finset.mem_univ z)
        rw [hgb_diag z, one_mul, hrow_prod z] at h2
        exact h2
      have hpx' : ∏ y ∈ S_y, gb x y = T * (gb x z)⁻¹ := eq_mul_inv_of_mul_eq hpx
      have hpz' : ∏ y ∈ S_y, gb z y = T * (gb z x)⁻¹ := eq_mul_inv_of_mul_eq hpz
      rw [hpx', hpz', hgb_inv x z, inv_inv, mul_inv, mul_comm T (gb x z)⁻¹, mul_assoc,
        ← mul_assoc T T⁻¹, mul_inv_cancel, one_mul]
    -- Compute RHS: `∏ b ∈ S_b, π (block b) = T * (gb x z)⁻¹`.
    have hrhs : ∏ b ∈ S_b, π (block b) = T * (gb x z)⁻¹ := by
      have hne_b : M.P x z a₀ ≠ a₀ := M.off_diag_ne_self hxz a₀
      have hb_mem : M.P x z a₀ ∈ Finset.univ.erase a₀ :=
        Finset.mem_erase.mpr ⟨hne_b, Finset.mem_univ _⟩
      have h1 : (∏ b ∈ S_b, π (block b)) * π (block (M.P x z a₀)) =
          ∏ b ∈ Finset.univ.erase a₀, π (block b) := by
        rw [mul_comm, ← Finset.mul_prod_erase _ _ hb_mem]
      have h2 : π (block a₀) * ∏ b ∈ Finset.univ.erase a₀, π (block b) =
          ∏ b : Fin q, π (block b) :=
        Finset.mul_prod_erase Finset.univ (fun b => π (block b)) (Finset.mem_univ a₀)
      rw [ha₀, map_one, one_mul] at h2
      change (∏ b ∈ Finset.univ.erase a₀, π (block b)) = T at h2
      rw [h2, hg_spec x z a₀, ha₀, one_mul] at h1
      exact eq_mul_inv_of_mul_eq h1
    rw [hlhs, hrhs] at hprod_eq
    have hcancel : (gb x z)⁻¹ = T := mul_right_cancel hprod_eq
    exact inv_eq_iff_eq_inv.mp hcancel
  -- Final counting contradiction on row `x₀ = ⟨0, _⟩`.
  let x₀ : Fin q := ⟨0, by omega⟩
  have hk_pos : 1 ≤ r * kπ := Nat.mul_pos hr hker_pos
  by_cases hT : T⁻¹ = 1
  · -- Every entry in row `x₀` equals `1`, contradicting `|A| ≥ 2` and uniform multiplicity `r * kπ ≥ 1`.
    have hex_ne : ∃ c : A, c ≠ 1 := by
      have hne : (Finset.univ.erase (1 : A)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
        omega
      obtain ⟨c, hc⟩ := hne
      exact ⟨c, (Finset.mem_erase.mp hc).1⟩
    obtain ⟨c, hc⟩ := hex_ne
    have hempty : Finset.univ.filter (fun y : Fin q => gb x₀ y = c) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hgy : gb x₀ y = c := (Finset.mem_filter.mp hy).2
      by_cases hyx : x₀ = y
      · subst hyx; rw [hgb_diag] at hgy; exact hc hgy.symm
      · rw [hoff_const hyx, hT] at hgy; exact hc hgy.symm
    have hcard := hrow_fiber x₀ c
    rw [hempty, Finset.card_empty] at hcard
    omega
  · -- `1` occurs only at `y = x₀` (`count = 1`), while `T⁻¹` occurs at all `y ≠ x₀` (`count = q - 1`).
    have hfilt1 : Finset.univ.filter (fun y : Fin q => gb x₀ y = 1) = {x₀} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hgy
        by_contra hne
        rw [hoff_const (Ne.symm hne)] at hgy
        exact hT hgy
      · rintro rfl; exact hgb_diag x₀
    have hfiltT : Finset.univ.filter (fun y : Fin q => gb x₀ y = T⁻¹) = Finset.univ.erase x₀ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hgy hyx
        subst hyx; rw [hgb_diag] at hgy; exact hT hgy.symm
      · intro hyx; exact hoff_const (Ne.symm hyx)
    have hc1 := hrow_fiber x₀ 1
    rw [hfilt1, Finset.card_singleton] at hc1
    have hcT := hrow_fiber x₀ T⁻¹
    rw [hfiltT, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Fintype.card_fin] at hcT
    omega

/-- Any finite non-perfect group `G` (`¬ Group.IsPerfect G`) admits a surjective homomorphism
onto a nontrivial finite abelian group (namely `Abelianization G`). -/
theorem exists_surj_nontrivial_comm_of_not_isPerfect {G : Type*} [Group G] [Fintype G]
    [Fintype (Abelianization G)] (hnp : ¬Group.IsPerfect G) :
    2 ≤ Fintype.card (Abelianization G) := by
  classical
  have hne : commutator G ≠ ⊤ := by
    rwa [Group.isPerfect_def] at hnp
  have hex : ∃ g : G, g ∉ commutator G := by
    by_contra hall
    push Not at hall
    apply hne
    ext g
    simp [hall g]
  obtain ⟨g, hg⟩ := hex
  have hof_ne : Abelianization.of g ≠ 1 := by
    intro h1
    have hmem : g ∈ (Abelianization.of (G := G)).ker := h1
    rw [Abelianization.ker_of] at hmem
    exact hg hmem
  have hsub : ({1, Abelianization.of g} : Finset (Abelianization G)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hof_ne.symm, Finset.card_univ] at hle
  exact hle

/-- **Universal Imprimitive Wreath-Product Obstruction for Non-Perfect
Groups:** For every `q ≥ 3`, every finite non-perfect group `G`, and every balanced
`|G|`-block partition `block : Fin q → G` of block size `r ≥ 1`, **no** `Depth2MatchingSystem q`
lies inside `S_r ≀ G`. -/
theorem no_wreath_matching_of_not_isPerfect {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnp : ¬Group.IsPerfect G)
    (block : Fin q → G) (hbal : IsBalancedPartition block r)
    (M : Depth2MatchingSystem q)
    (hwreath : ∀ x y : Fin q, InWreathProduct block (M.P x y)) :
    False := by
  classical
  have hsurj : Function.Surjective (Abelianization.of (G := G)) := fun x =>
    Quot.inductionOn x fun g => ⟨g, rfl⟩
  exact no_wreath_matching_of_surj_comm hq hr
    (exists_surj_nontrivial_comm_of_not_isPerfect hnp)
    Abelianization.of hsurj block hbal M hwreath

/-- **Universal Non-Perfect Regular-Group Obstruction:**
For every `q ≥ 3` and every finite non-perfect group `G` of order `q` (via `e : Fin q ≃ G`),
**no** `Depth2MatchingSystem q` lies in the right-regular representation of `G`. -/
theorem no_regular_matching_of_not_isPerfect {q : ℕ} (hq : 3 ≤ q)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnp : ¬Group.IsPerfect G) (e : Fin q ≃ G)
    (M : Depth2MatchingSystem q)
    (hreg : ∀ x y : Fin q, ∃ g : G, ∀ a : Fin q, e (M.P x y a) = e a * g) :
    False := by
  have hbal : IsBalancedPartition (fun a => e a) 1 := by
    intro h
    have hfilt : Finset.univ.filter (fun a : Fin q => e a = h) = {e.symm h} := by
      ext a
      simp [Equiv.eq_symm_apply]
    rw [hfilt, Finset.card_singleton]
  exact no_wreath_matching_of_not_isPerfect hq (by omega) hnp (fun a => e a) hbal M hreg

end WreathObstruction

/-! ## Section 3: Non-Perfection of All Groups of Order Dividing `56` & Corollaries 3.2 / 4.2–4.3 -/

section Order56Elimination

/-- Any nontrivial solvable finite group is non-perfect (`commutator G ≠ ⊤`). -/
theorem not_isPerfect_of_isSolvable {G : Type*} [Group G] [Nontrivial G] [Group.IsSolvable G] :
    ¬Group.IsPerfect G := by
  intro hperf
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have htop : derivedSeries G n = ⊤ := @Group.IsPerfect.derivedSeries_eq_top G _ hperf n
  rw [hn] at htop
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmem : g ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top g
  exact hg (Subgroup.mem_bot.mp hmem)

/-- Every finite group of prime-power order `p^e` (`p` prime, `e ≥ 1`) is non-perfect. -/
theorem not_isPerfect_of_prime_pow {G : Type*} [Group G] [Fintype G]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hcard : Fintype.card G = p ^ e) :
    ¬Group.IsPerfect G := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (by simpa [Nat.card_eq_fintype_card] using hcard)
  have : Group.IsNilpotent G := hpg.isNilpotent
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact one_lt_pow₀ hp.one_lt (by omega))
  exact not_isPerfect_of_isSolvable

/-- If `G` has a normal subgroup `N` such that `G ⧸ N` is non-perfect, then `G` is non-perfect. -/
theorem not_isPerfect_of_quotient_not_isPerfect {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hq : ¬Group.IsPerfect (G ⧸ N)) :
    ¬Group.IsPerfect G := by
  intro hperf
  apply hq
  rw [Group.isPerfect_def] at hperf ⊢
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hle : Subgroup.map (QuotientGroup.mk' N) (commutator G) ≤ commutator (G ⧸ N) := by
    rw [Subgroup.map_le_iff_le_comap]
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change (QuotientGroup.mk' N) (a * b * a⁻¹ * b⁻¹) ∈ commutator (G ⧸ N)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [hperf, Subgroup.map_top_of_surjective _ hsurj] at hle
  exact top_le_iff.mp hle

private theorem factorization_14_7 : (14 : ℕ).factorization 7 = 1 := by
  have h : (14 : ℕ) = 2 * 7 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 7),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 2)]

private theorem factorization_28_7 : (28 : ℕ).factorization 7 = 1 := by
  have h : (28 : ℕ) = 2 ^ 2 * 7 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 7),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 2)]
  simp

private theorem factorization_56_7 : (56 : ℕ).factorization 7 = 1 := by
  have h : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 7),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 2)]
  simp

private theorem factorization_56_2 : (56 : ℕ).factorization 2 = 3 := by
  have h : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7)]
  simp

/-- Every finite group of order `14 = 2 * 7` is non-perfect (unique normal Sylow `7`-subgroup,
quotient of order `2`). -/
theorem not_isPerfect_of_card_14 {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 14) :
    ¬Group.IsPerfect G := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hP0 : Nat.card (default : Sylow 7 G).toSubgroup = 7 := by
    have hcardP := Sylow.card_eq_multiplicity (default : Sylow 7 G)
    rw [Nat.card_eq_fintype_card (α := G), hcard, factorization_14_7, pow_one] at hcardP
    exact hcardP
  have hdvd : Nat.card (Sylow 7 G) ∣ 2 := by
    have h := Sylow.card_dvd_index (default : Sylow 7 G)
    have hlag := Subgroup.card_mul_index (default : Sylow 7 G).toSubgroup
    rw [Nat.card_eq_fintype_card (α := G), hcard, hP0] at hlag
    have hind : (default : Sylow 7 G).toSubgroup.index = 2 := by omega
    rwa [hind] at h
  have h1 : Nat.card (Sylow 7 G) = 1 := by
    have hle : Nat.card (Sylow 7 G) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    rw [Nat.ModEq] at hmod
    omega
  have : Subsingleton (Sylow 7 G) := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  let P : Sylow 7 G := default
  have : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have hQ_card : Fintype.card (G ⧸ P.toSubgroup) = 2 := by
    have hlag := Subgroup.card_mul_index P.toSubgroup
    rw [Nat.card_eq_fintype_card (α := G), hcard, hP0] at hlag
    have hind : P.toSubgroup.index = 2 := by omega
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hind]
  exact not_isPerfect_of_quotient_not_isPerfect P.toSubgroup
    (not_isPerfect_of_prime_pow (p := 2) (e := 1) Nat.prime_two le_rfl (by simpa using hQ_card))

/-- Every finite group of order `28 = 4 * 7` is non-perfect (unique normal Sylow `7`-subgroup,
quotient of order `4 = 2^2`). -/
theorem not_isPerfect_of_card_28 {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 28) :
    ¬Group.IsPerfect G := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hP0 : Nat.card (default : Sylow 7 G).toSubgroup = 7 := by
    have hcardP := Sylow.card_eq_multiplicity (default : Sylow 7 G)
    rw [Nat.card_eq_fintype_card (α := G), hcard, factorization_28_7, pow_one] at hcardP
    exact hcardP
  have hdvd : Nat.card (Sylow 7 G) ∣ 4 := by
    have h := Sylow.card_dvd_index (default : Sylow 7 G)
    have hlag := Subgroup.card_mul_index (default : Sylow 7 G).toSubgroup
    rw [Nat.card_eq_fintype_card (α := G), hcard, hP0] at hlag
    have hind : (default : Sylow 7 G).toSubgroup.index = 4 := by omega
    rwa [hind] at h
  have h1 : Nat.card (Sylow 7 G) = 1 := by
    have hle : Nat.card (Sylow 7 G) ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    rw [Nat.ModEq] at hmod
    omega
  have : Subsingleton (Sylow 7 G) := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  let P : Sylow 7 G := default
  have : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have hQ_card : Fintype.card (G ⧸ P.toSubgroup) = 4 := by
    have hlag := Subgroup.card_mul_index P.toSubgroup
    rw [Nat.card_eq_fintype_card (α := G), hcard, hP0] at hlag
    have hind : P.toSubgroup.index = 4 := by omega
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hind]
  exact not_isPerfect_of_quotient_not_isPerfect P.toSubgroup
    (not_isPerfect_of_prime_pow (p := 2) (e := 2) Nat.prime_two (by omega) (by simpa using hQ_card))

/-- Every finite group of order `56 = 8 * 7` is non-perfect (Sylow element counting forces
either `n_7 = 1` with quotient order `8 = 2^3` or `n_2 = 1` with quotient order `7`).
Unconditionally covers all `13` isomorphism types of groups of order `56`. -/
theorem not_isPerfect_of_card_56 {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 56) :
    ¬Group.IsPerfect G := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP7_card : ∀ P : Sylow 7 G, Nat.card P.toSubgroup = 7 := fun P => by
    have h := Sylow.card_eq_multiplicity P
    rw [Nat.card_eq_fintype_card (α := G), hcard, factorization_56_7, pow_one] at h
    exact h
  have hP2_card : ∀ Q : Sylow 2 G, Nat.card Q.toSubgroup = 8 := fun Q => by
    have h := Sylow.card_eq_multiplicity Q
    rw [Nat.card_eq_fintype_card (α := G), hcard, factorization_56_2] at h
    exact h
  have hmod7 : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hdvd7 : Nat.card (Sylow 7 G) ∣ 8 := by
    have h := Sylow.card_dvd_index (default : Sylow 7 G)
    have hlag := Subgroup.card_mul_index (default : Sylow 7 G).toSubgroup
    rw [Nat.card_eq_fintype_card (α := G), hcard, hP7_card default] at hlag
    have hind : (default : Sylow 7 G).toSubgroup.index = 8 := by omega
    rwa [hind] at h
  have hn7_cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    have hle : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by omega) hdvd7
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    rw [Nat.ModEq] at hmod7
    omega
  rcases hn7_cases with hn7_1 | hn7_8
  · -- Case 1: unique normal Sylow 7-subgroup `P`, quotient of order `8 = 2^3`.
    have : Subsingleton (Sylow 7 G) := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    let P : Sylow 7 G := default
    have : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
    have hQ_card : Fintype.card (G ⧸ P.toSubgroup) = 8 := by
      have hlag := Subgroup.card_mul_index P.toSubgroup
      rw [Nat.card_eq_fintype_card (α := G), hcard, hP7_card P] at hlag
      have hind : P.toSubgroup.index = 8 := by omega
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hind]
    exact not_isPerfect_of_quotient_not_isPerfect P.toSubgroup
      (not_isPerfect_of_prime_pow (p := 2) (e := 3) Nat.prime_two (by omega)
        (by simpa using hQ_card))
  · -- Case 2: `n_7 = 8` distinct Sylow 7-subgroups contribute `8 * 6 = 48` elements of order `7`,
    -- leaving only `8` non-order-7 elements, so `n_2 = 1` (unique normal Sylow 2-subgroup `Q`).
    have hsub2 : Subsingleton (Sylow 2 G) := by
      refine ⟨fun Q₁ Q₂ => ?_⟩
      by_contra hneQ
      let S7 : Sylow 7 G → Finset G := fun P =>
        (Finset.univ.filter (fun g : G => g ∈ P.toSubgroup)).erase 1
      have hS7_card : ∀ P : Sylow 7 G, (S7 P).card = 6 := by
        intro P
        have h1 : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ P.toSubgroup) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.toSubgroup.one_mem⟩
        rw [Finset.card_erase_of_mem h1]
        have hf : (Finset.univ.filter (fun g : G => g ∈ P.toSubgroup)).card = 7 := by
          have := hP7_card P
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
          exact this
        omega
      have hS7_disj : Pairwise fun P₁ P₂ : Sylow 7 G => Disjoint (S7 P₁) (S7 P₂) := by
        intro P₁ P₂ hne
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have hgne : g ≠ 1 := (Finset.mem_erase.mp hg1).1
        have hm1 : g ∈ P₁.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg1).2).2
        have hm2 : g ∈ P₂.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg2).2).2
        have hdvd_inf : Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) ∣ 7 := by
          have hd := Subgroup.card_dvd_of_le (inf_le_left : (P₁.toSubgroup ⊓ P₂.toSubgroup) ≤ P₁.toSubgroup)
          rwa [hP7_card P₁] at hd
        have hgt1 : 1 < Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) := by
          rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
          exact ⟨⟨1, one_mem _⟩, ⟨g, hm1, hm2⟩, fun h => hgne (congrArg Subtype.val h).symm⟩
        have hinf_eq : Nat.card (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) = 7 := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd_inf with h1 | h7
          · omega
          · exact h7
        have hle1 : P₁.toSubgroup ≤ P₂.toSubgroup := by
          have heq1 : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) = P₁.toSubgroup :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hinf_eq, hP7_card P₁])
          exact heq1 ▸ inf_le_right
        have heq12 : P₁.toSubgroup = P₂.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hle1 (by rw [hP7_card P₁, hP7_card P₂])
        exact hne (Sylow.ext heq12)
      let U7 : Finset G := Finset.univ.biUnion S7
      have hU7_card : U7.card = 48 := by
        rw [Finset.card_biUnion (fun P₁ _ P₂ _ hne => hS7_disj hne),
          Finset.sum_congr rfl (fun P _ => hS7_card P), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, ← Nat.card_eq_fintype_card, hn7_8]
      let SQ1 : Finset G := Finset.univ.filter (fun g : G => g ∈ Q₁.toSubgroup)
      let SQ2 : Finset G := Finset.univ.filter (fun g : G => g ∈ Q₂.toSubgroup)
      have hSQ1_card : SQ1.card = 8 := by
        have := hP2_card Q₁
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      have hSQ2_card : SQ2.card = 8 := by
        have := hP2_card Q₂
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      have hdisj_Q : Disjoint U7 (SQ1 ∪ SQ2) := by
        rw [Finset.disjoint_left]
        intro g hgU hgQ
        obtain ⟨P, _, hgP⟩ := Finset.mem_biUnion.mp hgU
        have hgne : g ≠ 1 := (Finset.mem_erase.mp hgP).1
        have hmP : g ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hgP).2).2
        have hord7 : orderOf g ∣ 7 := by
          have := Subgroup.orderOf_dvd_natCard P.toSubgroup hmP
          rwa [hP7_card P] at this
        have hord8 : orderOf g ∣ 8 := by
          rcases Finset.mem_union.mp hgQ with hq1 | hq2
          · have := Subgroup.orderOf_dvd_natCard Q₁.toSubgroup (Finset.mem_filter.mp hq1).2
            rwa [hP2_card Q₁] at this
          · have := Subgroup.orderOf_dvd_natCard Q₂.toSubgroup (Finset.mem_filter.mp hq2).2
            rwa [hP2_card Q₂] at this
        have hgcd : orderOf g ∣ Nat.gcd 7 8 := Nat.dvd_gcd hord7 hord8
        have hord1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using hgcd)
        exact hgne (orderOf_eq_one_iff.mp hord1)
      have hQ_gt8 : 9 ≤ (SQ1 ∪ SQ2).card := by
        have hneq_set : SQ1 ≠ SQ2 := by
          intro heq
          apply hneQ
          apply Sylow.ext
          ext x
          have hx := Finset.ext_iff.mp heq x
          simpa [SQ1, SQ2] using hx
        have hnot_sub : ¬SQ2 ⊆ SQ1 := fun hsub =>
          hneq_set (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot_sub
        have hsub : insert x SQ1 ⊆ SQ1 ∪ SQ2 := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact Finset.mem_union_right SQ1 hx2
          · exact Finset.mem_union_left SQ2 hy1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hx1, hSQ1_card] at hle
        exact hle
      have htot := Finset.card_le_univ (U7 ∪ (SQ1 ∪ SQ2))
      rw [Finset.card_union_of_disjoint hdisj_Q, hU7_card, hcard] at htot
      omega
    let Q : Sylow 2 G := default
    have : Q.toSubgroup.Normal := Sylow.normal_of_subsingleton Q
    have hQ_card : Fintype.card (G ⧸ Q.toSubgroup) = 7 := by
      have hlag := Subgroup.card_mul_index Q.toSubgroup
      rw [Nat.card_eq_fintype_card (α := G), hcard, hP2_card Q] at hlag
      have hind : Q.toSubgroup.index = 7 := by omega
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hind]
    exact not_isPerfect_of_quotient_not_isPerfect Q.toSubgroup
      (not_isPerfect_of_prime_pow (p := 7) (e := 1) (by decide) le_rfl (by simpa using hQ_card))

/-- **Universal Non-Perfection of Every Group Dividing `56` (`m ∈ {2, 4, 7, 8, 14, 28, 56}`):**
Covers all `1 + 2 + 1 + 5 + 2 + 4 + 13 = 28` isomorphism types unconditionally. -/
theorem not_isPerfect_of_dvd_56 {G : Type*} [Group G] [Fintype G]
    (hdvd : Fintype.card G ∣ 56) (hge : 2 ≤ Fintype.card G) :
    ¬Group.IsPerfect G := by
  have hcases : Fintype.card G = 2 ∨ Fintype.card G = 4 ∨ Fintype.card G = 7 ∨
      Fintype.card G = 8 ∨ Fintype.card G = 14 ∨ Fintype.card G = 28 ∨
      Fintype.card G = 56 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk_le : k ≤ 28 := by nlinarith
    interval_cases k <;> omega
  rcases hcases with h2 | h4 | h7 | h8 | h14 | h28 | h56
  · exact not_isPerfect_of_prime_pow (p := 2) (e := 1) Nat.prime_two le_rfl (by simpa using h2)
  · exact not_isPerfect_of_prime_pow (p := 2) (e := 2) Nat.prime_two (by omega) (by simpa using h4)
  · exact not_isPerfect_of_prime_pow (p := 7) (e := 1) (by decide) le_rfl (by simpa using h7)
  · exact not_isPerfect_of_prime_pow (p := 2) (e := 3) Nat.prime_two (by omega) (by simpa using h8)
  · exact not_isPerfect_of_card_14 h14
  · exact not_isPerfect_of_card_28 h28
  · exact not_isPerfect_of_card_56 h56

/-- **Elimination of All `28` Regular Block Wreath Products `S_r ≀ G`
Dividing `56`:** For every finite group `G` of order `m ∈ {2, 4, 7, 8, 14, 28, 56}` and every
balanced partition `block : Fin 56 → G` of block size `r = 56 / m`, no `Depth2MatchingSystem 56`
lies inside `S_r ≀ G`. -/
theorem moore57_no_wreath_dvd_56 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hdvd : Fintype.card G ∣ 56) (hge : 2 ≤ Fintype.card G)
    (block : Fin 56 → G) (hbal : IsBalancedPartition block (56 / Fintype.card G))
    (M : Depth2MatchingSystem 56)
    (hwreath : ∀ x y : Fin 56, InWreathProduct block (M.P x y)) :
    False := by
  have hr : 1 ≤ 56 / Fintype.card G := by
    have hle : Fintype.card G ≤ 56 := Nat.le_of_dvd (by omega) hdvd
    exact Nat.div_pos hle (by omega)
  exact no_wreath_matching_of_not_isPerfect (by omega) hr
    (not_isPerfect_of_dvd_56 hdvd hge) block hbal M hwreath

/-- **Unconditional Elimination of All `13` Regular Groups of Order `56`:**
No `Depth2MatchingSystem 56` lies in the regular representation of ANY finite group of order `56`. -/
theorem moore57_no_regular_order_56 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 56) (e : Fin 56 ≃ G)
    (M : Depth2MatchingSystem 56)
    (hreg : ∀ x y : Fin 56, ∃ g : G, ∀ a : Fin 56, e (M.P x y a) = e a * g) :
    False :=
  no_regular_matching_of_not_isPerfect (by omega) (not_isPerfect_of_card_56 hcard) e M hreg

/-- **Group-Free Half-Fiber Imprimitivity Impossibility for Even `q ≥ 4`:**
No `(q/2, q/2)` bipartition `B : Finset (Fin q)` is preserved (either fixed or swapped with `Bᶜ`)
by all cross-fiber matchings of any `Depth2MatchingSystem q`. -/
theorem no_half_fiber_bipartition {q : ℕ} (hq : 4 ≤ q) (heven : Even q)
    (B : Finset (Fin q)) (hB : B.card = q / 2)
    (M : Depth2MatchingSystem q)
    (hpres : ∀ x y : Fin q,
      (∀ a : Fin q, M.P x y a ∈ B ↔ a ∈ B) ∨ (∀ a : Fin q, M.P x y a ∈ B ↔ a ∉ B)) :
    False := by
  -- Encode the bipartition as `block : Fin q → Multiplicative (ZMod 2)`.
  let block : Fin q → Multiplicative (ZMod 2) := fun a =>
    Multiplicative.ofAdd (if a ∈ B then (0 : ZMod 2) else 1)
  have hbal : IsBalancedPartition block (q / 2) := by
    intro h
    obtain ⟨m, rfl⟩ := heven
    have hcases : h = Multiplicative.ofAdd (0 : ZMod 2) ∨ h = Multiplicative.ofAdd (1 : ZMod 2) := by
      have : ∀ x : Multiplicative (ZMod 2),
          x = Multiplicative.ofAdd (0 : ZMod 2) ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by decide
      exact this h
    rcases hcases with rfl | rfl
    · have hf : Finset.univ.filter (fun a : Fin (m + m) => block a = Multiplicative.ofAdd (0 : ZMod 2)) = B := by
        ext a; simp [block]
      rw [hf, hB]
    · have hf : Finset.univ.filter (fun a : Fin (m + m) => block a = Multiplicative.ofAdd (1 : ZMod 2)) = Bᶜ := by
        ext a; simp [block]
      rw [hf, Finset.card_compl, Fintype.card_fin, hB]; omega
  have hwreath : ∀ x y : Fin q, InWreathProduct block (M.P x y) := by
    intro x y
    rcases hpres x y with hfix | hswap
    · refine ⟨1, fun a => ?_⟩
      simp only [mul_one, block, hfix a]
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), fun a => ?_⟩
      simp only [block, hswap a]
      by_cases ha : a ∈ B
      · simp [ha]
      · simp only [ha, not_false_eq_true, ↓reduceIte, ← ofAdd_add]
        decide
  have hnp : ¬Group.IsPerfect (Multiplicative (ZMod 2)) :=
    not_isPerfect_of_prime_pow (p := 2) (e := 1) Nat.prime_two le_rfl (by decide)
  exact no_wreath_matching_of_not_isPerfect (by omega) (by omega) hnp block hbal M hwreath

/-- **Direct Per-Fiber Half-Bipartition No-Go on `IsMoore57 G`:**
In any degree-57 Moore graph `G` rooted at `v₀`, there do NOT exist per-fiber `(28, 28)`
bipartitions `B_u ⊆ F_u = (G.neighborFinset u).erase v₀` across all `57` neighbors
`u ∈ G.neighborFinset v₀` that are preserved (fixed or swapped) by every cross-fiber adjacency
matching between `F_u` and `F_w`. -/
theorem moore57_no_per_fiber_half_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (v₀ : V)
    (B : { u : V // u ∈ G.neighborFinset v₀ } → Finset V)
    (hB_sub : ∀ u, B u ⊆ (G.neighborFinset u.1).erase v₀)
    (hB_card : ∀ u, (B u).card = 28)
    (hpres : ∀ u w : { u : V // u ∈ G.neighborFinset v₀ }, u ≠ w →
      (∀ x ∈ (G.neighborFinset u.1).erase v₀, ∀ y ∈ (G.neighborFinset w.1).erase v₀,
        G.Adj x y → (x ∈ B u ↔ y ∈ B w)) ∨
      (∀ x ∈ (G.neighborFinset u.1).erase v₀, ∀ y ∈ (G.neighborFinset w.1).erase v₀,
        G.Adj x y → (x ∈ B u ↔ y ∉ B w))) :
    False := by
  -- Pick a reference neighbor `v₁ ∈ G.neighborFinset v₀`.
  have hN1_ne : (G.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, hG.regular v₀]; omega
  obtain ⟨v₁, hv₁⟩ := hN1_ne
  have h01 : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp hv₁
  obtain ⟨eQ, eF1, coord, M, hcoord_adj, hP_iff⟩ :=
    IsMooreGraph.exists_depth2MatchingSystem hG v₀ v₁ h01
  -- Lift `B` on `F₁` to a `28`-element subset `B₀ ⊆ Fin 56`.
  let u1 : { u : V // u ∈ G.neighborFinset v₀ } := ⟨v₁, hv₁⟩
  let B₀ : Finset (Fin 56) := Finset.univ.filter (fun a : Fin 56 => (eF1 a).1 ∈ B u1)
  have hB₀_card : B₀.card = 28 := by
    have hbij : B₀.card = (B u1).card := by
      refine Finset.card_bij (fun a _ => (eF1 a).1) ?_ ?_ ?_
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ heq; exact eF1.injective (Subtype.ext heq)
      · intro z hz
        have hzF1 : z ∈ (G.neighborFinset v₁).erase v₀ := hB_sub u1 hz
        refine ⟨eF1.symm ⟨z, hzF1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hz
        · simp
    rw [hbij, hB_card u1]
  -- Helper: membership of `coord x a` in `F_{eQ x}` and `eQ x` in `N(v₀)`.
  let uQ : Fin 56 → { u : V // u ∈ G.neighborFinset v₀ } := fun x =>
    ⟨(eQ x).1, (Finset.mem_erase.mp (eQ x).2).2⟩
  have hcoord_in_F : ∀ x a, coord x a ∈ (G.neighborFinset (uQ x).1).erase v₀ := by
    intro x a
    refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset G _ _).mpr (hcoord_adj x a).1⟩
    intro h0
    have heF1_adj : G.Adj v₁ (eF1 a).1 :=
      (mem_neighborFinset G v₁ _).mp (Finset.mem_erase.mp (eF1 a).2).2
    exact hG.triangle_free h01 heF1_adj (h0 ▸ (hcoord_adj x a).2)
  have huQ_ne_u1 : ∀ x : Fin 56, uQ x ≠ u1 := fun x h =>
    (Finset.mem_erase.mp (eQ x).2).1 (congrArg Subtype.val h)
  -- For each `x : Fin 56`, transport `B u1` along the normalized `P_{1, x} = I` edges `(eF1 a, coord x a)`:
  -- either `∀ a, coord x a ∈ B (uQ x) ↔ a ∈ B₀` OR `∀ a, coord x a ∈ B (uQ x) ↔ a ∉ B₀`.
  have halign : ∀ x : Fin 56,
      (∀ a : Fin 56, coord x a ∈ B (uQ x) ↔ a ∈ B₀) ∨
      (∀ a : Fin 56, coord x a ∈ B (uQ x) ↔ a ∉ B₀) := by
    intro x
    rcases hpres (uQ x) u1 (huQ_ne_u1 x) with hfix | hswap
    · left; intro a
      simpa [B₀] using hfix (coord x a) (hcoord_in_F x a) (eF1 a).1 (eF1 a).2 (hcoord_adj x a).2
    · right; intro a
      simpa [B₀] using hswap (coord x a) (hcoord_in_F x a) (eF1 a).1 (eF1 a).2 (hcoord_adj x a).2
  -- Therefore every `M.P x y` either fixes or swaps `B₀`.
  have hpres₀ : ∀ x y : Fin 56,
      (∀ a : Fin 56, M.P x y a ∈ B₀ ↔ a ∈ B₀) ∨ (∀ a : Fin 56, M.P x y a ∈ B₀ ↔ a ∉ B₀) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; left; intro a; simp [M.diag]
    · have huQ_ne : uQ x ≠ uQ y := fun h => by
        have hval : (eQ x).1 = (eQ y).1 := congrArg (fun z : { u : V // u ∈ G.neighborFinset v₀ } => z.1) h
        exact hxy (eQ.injective (Subtype.ext hval))
      have hadj_P : ∀ a, G.Adj (coord x a) (coord y (M.P x y a)) := fun a =>
        (hP_iff x y hxy a (M.P x y a)).mpr rfl
      rcases halign x with hx | hx <;> rcases halign y with hy | hy <;>
        rcases hpres (uQ x) (uQ y) huQ_ne with hxy_p | hxy_p
      · left; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; exact h.symm
      · right; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · right; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · left; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · right; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · left; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · left; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
      · right; intro a
        have h := hxy_p (coord x a) (hcoord_in_F x a) (coord y (M.P x y a))
          (hcoord_in_F y (M.P x y a)) (hadj_P a)
        rw [hx a, hy (M.P x y a)] at h; tauto
  exact no_half_fiber_bipartition (by omega) ⟨28, rfl⟩ B₀ hB₀_card M hpres₀

end Order56Elimination

/-! ## Section 4: Non-Regular `S_3` Sign-Ambiguity Witness & Residual Gauge Stabilizer -/

section SharpnessAndGauge

/-- **Non-Regular `S_3` Sign-Ambiguity Witness:**
On `Fin 3`, both the odd transposition `(0 1)` (`sign = -1`) and the even 3-cycle `(0 1 2)`
(`sign = +1`) send `0 ↦ 1`, so in the natural action of `S_3` the image of `0` need not
determine the sign; the regular-quotient projection argument does not automatically extend
to arbitrary transitive actions (destination determines the abelianization coset iff the
point stabilizer lies in `[H, H]`). -/
theorem nonregular_S3_sign_ambiguity :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin 3),
      σ₁ 0 = 1 ∧ σ₂ 0 = 1 ∧
      Equiv.Perm.sign σ₁ = -1 ∧ Equiv.Perm.sign σ₂ = 1 := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  · rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    rfl

/-- **Explicit Anchor-Fixing / Simultaneous-Swap Gauge Subgroup Order `2 * ((q - 2)!)^2`:**
In `S_q^{\mathrm{fib}} × S_q^{\mathrm{coord}}` (`q ≥ 2`), the explicit subgroup of gauge pairs
`(π, τ)` that either fix both `(0, 1)` in fibers and coordinates or simultaneously swap
`0 ↔ 1` in both has exact cardinality `2 * ((q - 2)!)^2`. (For `q ≥ 4`,
`gauge_action_stabilizer_exact` identifies this subgroup with the full universal anchor
stabilizer; at `q = 2` the full anchor stabilizer has order `4` while this subgroup has
order `2`.) -/
theorem gauge_stabilizer_card {q : ℕ} (hq : 2 ≤ q) :
    let z0 : Fin q := ⟨0, by omega⟩
    let z1 : Fin q := ⟨1, by omega⟩
    (Finset.univ.filter fun p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) =>
      (p.1 z0 = z0 ∧ p.1 z1 = z1 ∧ p.2 z0 = z0 ∧ p.2 z1 = z1) ∨
      (p.1 z0 = z1 ∧ p.1 z1 = z0 ∧ p.2 z0 = z1 ∧ p.2 z1 = z0)).card =
      2 * ((q - 2).factorial) ^ 2 := by
  intro z0 z1
  have hz01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  let Fix01 : Finset (Equiv.Perm (Fin q)) :=
    Finset.univ.filter (fun σ => σ z0 = z0 ∧ σ z1 = z1)
  let Swap01 : Finset (Equiv.Perm (Fin q)) :=
    Finset.univ.filter (fun σ => σ z0 = z1 ∧ σ z1 = z0)
  -- `Fix01` bijects with `Equiv.Perm { i : Fin q // i ≠ z0 ∧ i ≠ z1 }`, of size `(q - 2)!`.
  let R := { i : Fin q // i ≠ z0 ∧ i ≠ z1 }
  have hR_card : Fintype.card R = q - 2 := by
    have hset : (Finset.univ.filter (fun i : Fin q => i ≠ z0 ∧ i ≠ z1)) =
        (Finset.univ.erase z0).erase z1 := by
      ext i; simp [and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
    omega
  have hFix01_card : Fix01.card = (q - 2).factorial := by
    rw [← hR_card, ← Fintype.card_perm]
    refine Finset.card_bij
      (fun (σ : Equiv.Perm (Fin q)) (hσ : σ ∈ Fix01) =>
        ({ toFun := fun x => ⟨σ x.1, by
            have h := (Finset.mem_filter.mp hσ).2
            exact ⟨fun h0 => x.2.1 (σ.injective (h0.trans h.1.symm)),
              fun h1 => x.2.2 (σ.injective (h1.trans h.2.symm))⟩⟩
           invFun := fun x => ⟨σ.symm x.1, by
            have h := (Finset.mem_filter.mp hσ).2
            exact ⟨fun h0 => x.2.1 (by rw [← σ.apply_symm_apply x.1, h0, h.1]),
              fun h1 => x.2.2 (by rw [← σ.apply_symm_apply x.1, h1, h.2])⟩⟩
           left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
           right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) } : Equiv.Perm R))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      ext i
      have h1 := (Finset.mem_filter.mp hσ₁).2
      have h2 := (Finset.mem_filter.mp hσ₂).2
      by_cases hi0 : i = z0
      · subst hi0; rw [h1.1, h2.1]
      · by_cases hi1 : i = z1
        · subst hi1; rw [h1.2, h2.2]
        · have h := congrArg Subtype.val (Equiv.Perm.congr_fun heq ⟨i, hi0, hi1⟩)
          exact congrArg Fin.val h
    · intro τ _
      let σ : Equiv.Perm (Fin q) := {
        toFun := fun i =>
          if h0 : i = z0 then z0
          else if h1 : i = z1 then z1
          else (τ ⟨i, h0, h1⟩).1
        invFun := fun i =>
          if h0 : i = z0 then z0
          else if h1 : i = z1 then z1
          else (τ.symm ⟨i, h0, h1⟩).1
        left_inv := fun i => by
          by_cases h0 : i = z0
          · simp [h0]
          · by_cases h1 : i = z1
            · simp [h1, hz01.symm]
            · have hτ := (τ ⟨i, h0, h1⟩).2
              simp [h0, h1, hτ.1, hτ.2]
        right_inv := fun i => by
          by_cases h0 : i = z0
          · simp [h0]
          · by_cases h1 : i = z1
            · simp [h1, hz01.symm]
            · have hτ := (τ.symm ⟨i, h0, h1⟩).2
              simp [h0, h1, hτ.1, hτ.2]
      }
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σ], by simp [σ, hz01.symm]⟩, ?_⟩
      ext x
      simp [σ, x.2.1, x.2.2]
  -- `Swap01` bijects with `Fix01` via left-multiplication by `Equiv.swap z0 z1`.
  have hSwap01_card : Swap01.card = (q - 2).factorial := by
    rw [← hFix01_card]
    refine Finset.card_bij (fun σ _ => Equiv.swap z0 z1 * σ) ?_ ?_ ?_
    · intro σ hσ
      have h := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, h.1]
      · simp [Equiv.Perm.mul_apply, h.2]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      have h := (Finset.mem_filter.mp hσ).2
      refine ⟨Equiv.swap z0 z1 * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      · simp [Equiv.Perm.mul_apply, h.1]
      · simp [Equiv.Perm.mul_apply, h.2]
  have hpart : Finset.univ.filter (fun p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) =>
        (p.1 z0 = z0 ∧ p.1 z1 = z1 ∧ p.2 z0 = z0 ∧ p.2 z1 = z1) ∨
        (p.1 z0 = z1 ∧ p.1 z1 = z0 ∧ p.2 z0 = z1 ∧ p.2 z1 = z0)) =
      (Fix01 ×ˢ Fix01) ∪ (Swap01 ×ˢ Swap01) := by
    ext ⟨π, τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Fix01, Swap01]
    tauto
  have hdisj : Disjoint (Fix01 ×ˢ Fix01) (Swap01 ×ˢ Swap01) := by
    rw [Finset.disjoint_left]
    rintro ⟨π, τ⟩ h1 h2
    have h1a := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
    have h2a := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
    exact hz01 (h1a.symm.trans h2a)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    hFix01_card, hSwap01_card]
  ring

end SharpnessAndGauge

end MooreGraph57
