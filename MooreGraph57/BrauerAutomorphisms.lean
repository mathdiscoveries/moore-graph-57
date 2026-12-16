/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import MooreGraph57.Defs
public import MooreGraph57.Basic
public import MooreGraph57.SubgraphRigidity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lift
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
# Automorphism Spectral Traces, Prime-Order Brauer Trace–Rank, $p = 5$ Equitability, & $343 \nmid |\operatorname{Aut}(\Gamma)|$ (`MooreGraph57.BrauerAutomorphisms`)

Pure-kernel Lean 4 formalization of automorphism, Brauer trace–rank, and Frobenius
obstruction theorems for any diameter-2 Moore graph of degree `57` (`IsMoore57 G`):

1. **Automorphism Spectral Traces & Cyclotomic Linear Algebra over `ℚ` (Zero-`ℂ`):**
   - Defines fixed-point sets `Fix g`, displacement sets `dispSet G g k`, and counts `a0 g`, `a1 G g`.
   - Proves exact spectral trace equations `tr(P_g E_{57}) = 1`,
     `15 tr(P_g E_7) = 8 a_0(g) + a_1(g) - 65`, and `15 tr(P_g E_{-8}) = 7 a_0(g) - a_1(g) + 50`.
   - Proves unconditionally via cyclotomic splitting over `ℚ` (`AdjoinRoot`, `cyclotomic.irreducible_rat`)
     that `tr(P_g E_7) ∈ ℤ`, `tr(P_g E_{-8}) ∈ ℤ`, Galois invariance `a_1(g^r) = a_1(g)` for prime-order
     `g` and `¬ p ∣ r`, and `49 ∣ (1729 - tr(P_{g^7} E_7))` whenever `g ^ 49 = 1`.
2. **Self-Contained Pure-`ℤ` Lattice Proof of Prime-Order Brauer Trace–Rank (Ishida / this formalization):**
   - Proves unconditionally without `ℤ_p` or Krull–Schmidt that for any prime-order permutation
     `σ` (`σ ^ p = 1`) commuting with a rational idempotent `E` whose denominator `D` satisfies
     `¬ p ∣ D` (`D • E = N ∈ M_V(ℤ)`),
     `tr(P_σ E) = rank_{𝔽_p}(N[Fix(σ)] mod p)`.
3. **Hoffman–Singleton / Higman Fixed-Subgraph Classification & Neighborhood Faithfulness:**
   - Proves the complete Hoffman–Singleton degree theorem (`d ∈ {2, 3, 7, 57}` for any Moore graph
     of degree `d ≥ 2`) and deduces that every nonempty geodesically closed subset of `Γ` is
     `K_1`, a star `K_{1, m}` (`1 ≤ m ≤ 57`), or a Moore graph of order `5, 10, 50, 3250`.
   - Proves **Neighborhood Faithfulness:** no non-identity automorphism fixes
     `{v₀} ∪ N(v₀)` pointwise.
4. **Order-7 / $C_{49}$ / $C_7 \times C_7$ / $343 = 7^3 \nmid |\operatorname{Aut}(\Gamma)|$ Obstructions:**
   - For every order-`7` automorphism `x`, proves `Fix(x) ≅ K_{1, m}` (`m ≡ 1 [MOD 7]`),
     `rank_{𝔽_7}(N_{-8}[K_{1, m}] mod 7) = 1`, `rank_{𝔽_7}(N_7[K_{1, m}] mod 7) = a_0(x) - 2`,
     `tr(P_x E_{-8}) = 1`, `tr(P_x E_7) = a_0(x) - 2`, and `a_1(x) = 7 a_0(x) + 35`.
   - Proves **computer-free elimination of `C_{49}`** (`no_order_49_aut`),
     **reduction of order-`49` subgroups to `|Fix(E)| = 2`** (`order_49_subgroup_fix_card_two`),
     and **`343 = 7^3 ∤ |Aut(Γ)|` for every `IsMoore57 G` (no assumption on `Aut(G)`)** (`no_subgroup_card_343`, `not_343_dvd_card_aut`).
5. **$C_4$-Isolation, Odd-Order `a_1 ≤ 500`, & `p = 5, a_0 = 0, a_1 = 500` Equitability:**
   - Proves `dispSet G g k` strictly `2`-regular whenever `g ^ (2 * k)` fixes no vertex of it,
     `a_1(g) ≤ 500` for every odd-order automorphism `g`, and at `orderOf g = 5, a_0 = 0, a_1 = 500`,
     pins `|S_1| = |S_2| = 500`, `e(S_1, S_2) = 5000`, and exact equitable quotient matrix
     `[[2, 10, 45], [10, 2, 45], [10, 10, 37]]`.
6. **Frobenius `F_{pq}` Displacement-Fixed Disjointness:**
   - Proves `Disjoint (Fix y) (dispSet G x k)` unconditionally for all four non-abelian Frobenius
     semiprimes `F_{21}, F_{39}, F_{55}, F_{57}`.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix Polynomial SimpleGraph

/-! ## Section 1: Automorphisms, Fixed Sets, Displacement Sets, & Exact Spectral Traces -/

section AutBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

instance instFiniteIso {G : SimpleGraph V} : Finite (G ≃g G) :=
  Finite.of_injective (fun g : G ≃g G => (g : V → V)) fun _ _ h => by
    ext x; exact congrFun h x

omit [Fintype V] [DecidableEq V] in
theorem iso_pow_toEquiv {G : SimpleGraph V} (g : G ≃g G) (k : ℕ) :
    (g ^ k).toEquiv = g.toEquiv ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    change (g ^ k).toEquiv (g.toEquiv x) = (g.toEquiv ^ k) (g.toEquiv x)
    rw [ih]

omit [Fintype V] in
theorem permMatrix_eq_permMat {G : SimpleGraph V} (g : G ≃g G) :
    permMatrix g = permMat g.toEquiv := rfl

omit [Fintype V] in
theorem permMat_one : permMat (1 : Equiv.Perm V) = 1 := by
  ext u v
  simp only [permMat, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : u = v <;> simp [h]

omit [Fintype V] in
theorem permMatrix_one {G : SimpleGraph V} : permMatrix (1 : G ≃g G) = 1 :=
  permMat_one

theorem permMat_mul (σ τ : Equiv.Perm V) : permMat (σ * τ) = permMat τ * permMat σ := by
  ext u v
  simp only [permMat, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ u)]
  · simp only [↓reduceIte, one_mul]
    by_cases h : σ (τ u) = v <;> simp [h]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_pow (σ : Equiv.Perm V) (k : ℕ) : permMat (σ ^ k) = (permMat σ) ^ k := by
  induction k with
  | zero => simp [permMat_one]
  | succ k ih =>
    rw [pow_succ, permMat_mul, ih, pow_succ']

theorem permMatrix_pow {G : SimpleGraph V} (g : G ≃g G) (k : ℕ) :
    permMatrix (g ^ k) = (permMatrix g) ^ k := by
  rw [permMatrix_eq_permMat, iso_pow_toEquiv, permMat_pow, ← permMatrix_eq_permMat]

theorem permMatrix_comm_adjQ {G : SimpleGraph V} [DecidableRel G.Adj] (g : G ≃g G) :
    permMatrix g * adjQ G = adjQ G * permMatrix g := by
  ext u v
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, adjQ, adjMatrix_apply]
  have h1 : (∑ x : V, (if g u = x then (1 : ℚ) else 0) * (if G.Adj x v then 1 else 0)) =
      if G.Adj (g u) v then 1 else 0 := by
    rw [Finset.sum_eq_single (g u)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ x : V, (if G.Adj u x then (1 : ℚ) else 0) * (if g x = v then 1 else 0)) =
      if G.Adj u (g.symm v) then 1 else 0 := by
    rw [Finset.sum_eq_single (g.symm v)]
    · simp
    · intro x _ hne
      have hgx : g x ≠ v := fun h => hne (by rw [← h, g.symm_apply_apply])
      simp [hgx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  have hadj : G.Adj (g u) v ↔ G.Adj u (g.symm v) := by
    rw [← g.map_rel_iff (a := u) (b := g.symm v), g.apply_symm_apply]
  simp [hadj]

theorem permMatrix_comm_allOnes {G : SimpleGraph V} (g : G ≃g G) :
    permMatrix g * allOnes V = allOnes V * permMatrix g := by
  ext u v
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, allOnes_apply, mul_one, one_mul]
  rw [Finset.sum_eq_single (g u) (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (g.symm v)
    (fun x _ hx => by
      have hgx : g x ≠ v := fun h => hx (by rw [← h, g.symm_apply_apply])
      simp [hgx])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem permMatrix_comm_E57 {G : SimpleGraph V} (g : G ≃g G) :
    permMatrix g * E57 V = E57 V * permMatrix g := by
  simp [E57, permMatrix_comm_allOnes]

theorem permMatrix_comm_E7 {G : SimpleGraph V} [DecidableRel G.Adj] (g : G ≃g G) :
    permMatrix g * E7 G = E7 G * permMatrix g := by
  simp only [E7, N7, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    permMatrix_comm_adjQ, permMatrix_comm_allOnes]

theorem permMatrix_comm_Em8 {G : SimpleGraph V} [DecidableRel G.Adj] (g : G ≃g G) :
    permMatrix g * Em8 G = Em8 G * permMatrix g := by
  simp only [Em8, Nm8, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    permMatrix_comm_adjQ, permMatrix_comm_allOnes]

private theorem trace_perm_comb {G : SimpleGraph V} [DecidableRel G.Adj] (g : G ≃g G) (a b c : ℚ) :
    (permMatrix g * (a • (1 : Matrix V V ℚ) + b • adjQ G + c • allOnes V)).trace =
      a * (a0 g : ℚ) + b * (a1 G g : ℚ) + c * (Fintype.card V : ℚ) := by
  rw [trace_permMatrix_mul]
  have h1 : (∑ u : V, (1 : Matrix V V ℚ) (g u) u) = (a0 g : ℚ) := by
    have : (∑ u : V, if g u = u then (1 : ℚ) else 0) = (a0 g : ℚ) := by
      rw [← Finset.sum_filter]; simp [a0, Fix]
    simp [Matrix.one_apply, this]
  have hA : (∑ u : V, adjQ G (g u) u) = (a1 G g : ℚ) := by
    have : (∑ u : V, if G.Adj u (g u) then (1 : ℚ) else 0) = (a1 G g : ℚ) := by
      rw [← Finset.sum_filter]; simp [a1, dispSet]
    have hsym : ∀ u : V, adjQ G (g u) u = if G.Adj u (g u) then 1 else 0 := fun u => by
      simp [adjQ, adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    exact this
  have hJ : (∑ u : V, allOnes V (g u) u) = (Fintype.card V : ℚ) := by simp [allOnes]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1, hA, hJ]

/-- Exact spectral trace on `E_{57}`: `tr(P_g E_{57}) = 1`. -/
theorem trace_perm_E57 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (g : G ≃g G) :
    (permMatrix g * E57 V).trace = 1 := by
  have hE : E57 V = (0 : ℚ) • (1 : Matrix V V ℚ) + (0 : ℚ) • adjQ G + (1 / 3250 : ℚ) • allOnes V := by
    simp [E57]
  rw [hE, trace_perm_comb, hG.card_eq]
  norm_num

/-- Exact spectral trace on `E_7`: `15 * tr(P_g E_7) = 8 a_0(g) + a_1(g) - 65`. -/
theorem trace_perm_E7 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (g : G ≃g G) :
    15 * (permMatrix g * E7 G).trace = 8 * (a0 g : ℚ) + (a1 G g : ℚ) - 65 := by
  have hE : E7 G = (400 / 750 : ℚ) • (1 : Matrix V V ℚ) + (50 / 750 : ℚ) • adjQ G +
      (-1 / 750 : ℚ) • allOnes V := by
    ext u v; simp [E7, N7]; ring
  rw [hE, trace_perm_comb, hG.card_eq]
  ring

/-- Exact spectral trace on `E_{-8}`: `15 * tr(P_g E_{-8}) = 7 a_0(g) - a_1(g) + 50`. -/
theorem trace_perm_Em8 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (g : G ≃g G) :
    15 * (permMatrix g * Em8 G).trace = 7 * (a0 g : ℚ) - (a1 G g : ℚ) + 50 := by
  have hE : Em8 G = (455 / 975 : ℚ) • (1 : Matrix V V ℚ) + (-65 / 975 : ℚ) • adjQ G +
      (1 / 975 : ℚ) • allOnes V := by
    ext u v; simp [Em8, Nm8]; ring
  rw [hE, trace_perm_comb, hG.card_eq]
  ring

end AutBasics

/-! ## Section 2: Cyclotomic Linear Algebra over `ℚ` (Zero-`ℂ` Integrality, Galois, & Splittings) -/

section CyclotomicLinAlg

/-- **Core Irreducible-Annihilator Theorem over `ℚ`:**
If `P : ℚ[X]` is monic and irreducible, and `T : Module.End ℚ W` on a finite-dimensional
`ℚ`-vector space `W` satisfies `aeval T P = 0`, then `W` is a vector space over the field
`AdjoinRoot P`, giving an integer multiplicity `m : ℕ` with:
- `finrank ℚ W = m * P.natDegree`,
- `LinearMap.trace ℚ W T = (m : ℚ) * (-P.nextCoeff)`,
- `LinearMap.det (1 - T) = (P.eval 1) ^ m`. -/
theorem irred_annihilated_data {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W)
    {P : Polynomial ℚ} (hP_monic : P.Monic) (hP_irr : Irreducible P)
    (hann : Polynomial.aeval T P = 0) :
    ∃ m : ℕ,
      Module.finrank ℚ W = m * P.natDegree ∧
      LinearMap.trace ℚ W T = (m : ℚ) * (-P.nextCoeff) ∧
      LinearMap.det (1 - T) = (P.eval 1) ^ m := by
  let K := AdjoinRoot P
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  -- Lift `aeval T : ℚ[X] →ₐ[ℚ] End ℚ W` to an algebra hom `K →ₐ[ℚ] End ℚ W`.
  let φ : K →ₐ[ℚ] Module.End ℚ W :=
    Ideal.Quotient.liftₐ (Ideal.span {P}) (Polynomial.aeval T) (fun q hq => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul, hann, zero_mul])
  let _ : Module K W := Module.compHom W φ.toRingHom
  have _ : IsScalarTower ℚ K W := {
    smul_assoc := fun q x w => by
      change (φ (q • x)) w = q • (φ x) w
      rw [map_smul, LinearMap.smul_apply]
  }
  have _ : FiniteDimensional K W := Module.Finite.of_restrictScalars_finite ℚ K W
  let m : ℕ := Module.finrank K W
  let bK : Module.Basis (Fin m) K W := Module.finBasis K W
  -- `ℚ`-linear equiv `e : (Fin m → K) ≃ₗ[ℚ] W`.
  let e : (Fin m → K) ≃ₗ[ℚ] W := bK.equivFun.symm.restrictScalars ℚ
  -- Multiplication by `α = AdjoinRoot.root P` on `K`.
  let α : K := AdjoinRoot.root P
  let L : Module.End ℚ K := LinearMap.mulLeft ℚ α
  -- Show `e.symm ∘ T ∘ e` acts coordinatewise as `L` on `Fin m → K`.
  let diagL : Module.End ℚ (Fin m → K) := {
    toFun := fun f i => L (f i)
    map_add' := fun f g => by ext i; exact map_add L (f i) (g i)
    map_smul' := fun c f => by ext i; exact map_smul L c (f i)
  }
  have hconj : e.conj diagL = T := by
    apply LinearMap.ext
    intro w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hsmul : ∀ x : K, ∀ v : W, x • v = φ x v := fun _ _ => rfl
    have hroot : φ α = T := by
      have hcomp := Ideal.Quotient.liftₐ_comp (Ideal.span {P}) (Polynomial.aeval T) (fun q hq => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
        rw [map_mul, hann, zero_mul])
      have hX := congrArg (fun f => f Polynomial.X) hcomp
      change Ideal.Quotient.lift (Ideal.span {P}) (Polynomial.aeval T).toRingHom _
        (Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X) = T
      simp
    have hew : e (e.symm w) = w := e.apply_symm_apply w
    have hdiag_apply : e (diagL (e.symm w)) = α • e (e.symm w) := by
      change bK.equivFun.symm (fun i => α * bK.equivFun w i) = α • bK.equivFun.symm (bK.equivFun w)
      rw [← map_smul]
      congr 1
    rw [hdiag_apply, hew, hsmul, hroot]
  -- Compute `finrank ℚ K = P.natDegree` and `L.charpoly = P`.
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hP_monic.ne_zero
  have hdimK : Module.finrank ℚ K = P.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hP_monic.ne_zero]
  have hfinrankW : Module.finrank ℚ W = m * P.natDegree := by
    rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hdimK]
  have hminpoly_L : minpoly ℚ L = P := by
    have hminα : minpoly ℚ α = P := by
      have h := AdjoinRoot.minpoly_root hP_monic.ne_zero
      rw [hP_monic.leadingCoeff, inv_one, map_one, mul_one] at h
      exact h
    have hsame : ∀ q : Polynomial ℚ, Polynomial.aeval L q = 0 ↔ Polynomial.aeval α q = 0 := by
      intro q
      have heval : ∀ x : K, (Polynomial.aeval L q) x = (Polynomial.aeval α q) * x := by
        intro x
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [map_add, LinearMap.add_apply, add_mul, ih₁, ih₂]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, LinearMap.smul_apply,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          congr 1
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, ihn]
            simp [L, mul_assoc]
      constructor
      · intro h0
        have := heval 1
        rw [h0, LinearMap.zero_apply, mul_one] at this
        exact this.symm
      · intro h0
        ext x
        rw [heval x, h0, zero_mul, LinearMap.zero_apply]
    apply Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral L))
      hP_monic
    refine associated_of_dvd_dvd ?_ ?_
    · have hαP : Polynomial.aeval α P = 0 := by
        have h := minpoly.aeval ℚ α
        rwa [hminα] at h
      exact minpoly.dvd ℚ L ((hsame P).mpr hαP)
    · have hd := minpoly.dvd ℚ α ((hsame (minpoly ℚ L)).mp (minpoly.aeval ℚ L))
      rwa [hminα] at hd
  have hcharpoly_L : L.charpoly = P := by
    have hdvd : P ∣ L.charpoly := by
      have h := LinearMap.minpoly_dvd_charpoly L
      rwa [hminpoly_L] at h
    have hdeg : L.charpoly.natDegree = P.natDegree := by
      rw [LinearMap.charpoly_natDegree, hdimK]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic L.charpoly_monic hdvd (le_of_eq hdeg)
  -- `trace ℚ K L = -P.nextCoeff` and `det (1 - L) = P.eval 1`.
  have htrace_L : LinearMap.trace ℚ K L = -P.nextCoeff := by
    let b := pb.basis
    rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace_eq_neg_charpoly_nextCoeff,
      LinearMap.charpoly_toMatrix L b, hcharpoly_L]
  have hdet_L : LinearMap.det (1 - L) = P.eval 1 := by
    have h := LinearMap.eval_charpoly L 1
    rw [map_one, hcharpoly_L] at h
    exact h.symm
  -- Compute `trace ℚ W T` and `det (1 - T)` on the block-diagonal representation `Fin m → K`.
  let b := pb.basis
  -- Directly compute matrix of `diagL` in the product basis `fun (i, j) => Pi.single i (b j)`.
  let bPi : Module.Basis (Fin m × Fin pb.dim) ℚ (Fin m → K) :=
    Module.Basis.ofEquivFun {
      toFun := fun f p => b.equivFun (f p.1) p.2
      invFun := fun c i => b.equivFun.symm (fun j => c (i, j))
      map_add' := fun f g => by ext ⟨i, j⟩; simp [map_add]
      map_smul' := fun r f => by ext ⟨i, j⟩; simp [map_smul]
      left_inv := fun f => by ext i; exact b.equivFun.symm_apply_apply (f i)
      right_inv := fun c => by
        ext ⟨i, j⟩
        change b.equivFun (b.equivFun.symm (fun j' => c (i, j'))) j = c (i, j)
        rw [b.equivFun.apply_symm_apply]
    }
  have hmat_diagL : ∀ (f : Module.End ℚ K) (i₁ i₂ : Fin m) (j₁ j₂ : Fin pb.dim),
      LinearMap.toMatrix bPi bPi
        ({ toFun := fun v i => f (v i)
           map_add' := fun u v => by ext i; exact map_add f (u i) (v i)
           map_smul' := fun r v => by ext i; exact map_smul f r (v i) } : Module.End ℚ (Fin m → K))
        (i₁, j₁) (i₂, j₂) =
        if i₁ = i₂ then LinearMap.toMatrix b b f j₁ j₂ else 0 := by
    intro f i₁ i₂ j₁ j₂
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbPi_apply : ∀ (i : Fin m) (j : Fin pb.dim),
        bPi (i, j) = Pi.single (M := fun _ : Fin m => K) i (b j) := by
      intro i j
      apply bPi.equivFun.injective
      ext ⟨i', j'⟩
      rw [Module.Basis.equivFun_self]
      change (if (i, j) = (i', j') then (1 : ℚ) else 0) =
        b.equivFun (Pi.single (M := fun _ : Fin m => K) i (b j) i') j'
      by_cases hi : i' = i
      · subst hi
        simp [Module.Basis.equivFun_self]
      · simp [hi, Ne.symm hi]
    rw [hbPi_apply]
    change b.equivFun (f (Pi.single (M := fun _ : Fin m => K) i₂ (b j₂) i₁)) j₁ = _
    by_cases hi : i₁ = i₂
    · subst hi; simp [Module.Basis.equivFun_apply]
    · simp [hi]
  have htrace_T : LinearMap.trace ℚ W T = (m : ℚ) * (-P.nextCoeff) := by
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℚ bPi, Matrix.trace]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        ∑ j : Fin pb.dim, (LinearMap.toMatrix bPi bPi diagL).diag (i, j) =
          LinearMap.trace ℚ K L := by
      intro i
      rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply]
      simpa [diagL] using hmat_diagL L i i j j
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htrace_L]
  have hdet_T : LinearMap.det (1 - T) = (P.eval 1) ^ m := by
    have hconj1 : e.conj (1 - diagL) = 1 - T := by
      rw [map_sub, hconj]
      congr 1
      apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply]
    rw [← hconj1]
    have hdet_conj : LinearMap.det (e.conj (1 - diagL)) = LinearMap.det (1 - diagL) := by
      rw [← LinearMap.det_toMatrix bPi, ← LinearMap.det_toMatrix (bPi.map e)]
      congr 1
      ext p q
      simp [LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
    rw [hdet_conj, ← LinearMap.det_toMatrix bPi]
    have hsub_eq : (1 - diagL : Module.End ℚ (Fin m → K)) =
        { toFun := fun v i => (1 - L) (v i)
          map_add' := fun u v => by ext i; exact map_add (1 - L) (u i) (v i)
          map_smul' := fun r v => by ext i; exact map_smul (1 - L) r (v i) } := by
      ext v i; simp [diagL]
    rw [hsub_eq]
    -- `blockDiagonal` takes `(j, i)` order; reindex via `Equiv.prodComm`.
    have hblock' : (LinearMap.toMatrix bPi bPi
        ({ toFun := fun v i => (1 - L) (v i)
           map_add' := fun u v => by ext i; exact map_add (1 - L) (u i) (v i)
           map_smul' := fun r v => by ext i; exact map_smul (1 - L) r (v i) } : Module.End ℚ (Fin m → K))).det =
        (Matrix.blockDiagonal (fun _ : Fin m => LinearMap.toMatrix b b (1 - L))).det := by
      rw [← Matrix.det_reindex_self (Equiv.prodComm (Fin m) (Fin pb.dim))]
      congr 1
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
      rw [hmat_diagL (1 - L) i₁ i₂ j₁ j₂]
    rw [hblock', Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      LinearMap.det_toMatrix, hdet_L]
  exact ⟨m, hfinrankW, htrace_T, hdet_T⟩

private theorem aeval_comm_self {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Module.End ℚ W) (P : Polynomial ℚ) :
    Polynomial.aeval T P * T = T * Polynomial.aeval T P := by
  calc Polynomial.aeval T P * T
      = Polynomial.aeval T P * Polynomial.aeval T Polynomial.X := by rw [Polynomial.aeval_X]
    _ = Polynomial.aeval T (P * Polynomial.X) := (map_mul _ _ _).symm
    _ = Polynomial.aeval T (Polynomial.X * P) := by rw [mul_comm]
    _ = T * Polynomial.aeval T P := by rw [map_mul, Polynomial.aeval_X]

/-- **Coprime Polynomial Kernel Splitting:**
If `IsCoprime P Q` in `ℚ[X]` and `aeval T (P * Q) = 0`, then `W` splits as the `T`-invariant
direct sum `ker (aeval T P) ⊕ ker (aeval T Q)`, and both `finrank` and `trace` of any
polynomial `aeval T R` add across the splitting. -/
theorem coprime_ker_splitting {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W)
    {P Q : Polynomial ℚ} (hcop : IsCoprime P Q) (hann : Polynomial.aeval T (P * Q) = 0) :
    let WP := LinearMap.ker (Polynomial.aeval T P)
    let WQ := LinearMap.ker (Polynomial.aeval T Q)
    have hP_inv : ∀ x ∈ WP, T x ∈ WP := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      calc (Polynomial.aeval T P) (T x)
          = (T * Polynomial.aeval T P) x := by rw [← aeval_comm_self T P]; rfl
        _ = T ((Polynomial.aeval T P) x) := rfl
        _ = 0 := by rw [hx, map_zero]
    have hQ_inv : ∀ x ∈ WQ, T x ∈ WQ := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      calc (Polynomial.aeval T Q) (T x)
          = (T * Polynomial.aeval T Q) x := by rw [← aeval_comm_self T Q]; rfl
        _ = T ((Polynomial.aeval T Q) x) := rfl
        _ = 0 := by rw [hx, map_zero]
    IsCompl WP WQ ∧
    Module.finrank ℚ W = Module.finrank ℚ WP + Module.finrank ℚ WQ ∧
    ∀ k : ℕ, LinearMap.trace ℚ W (T ^ k) =
      LinearMap.trace ℚ WP ((T.restrict hP_inv) ^ k) +
      LinearMap.trace ℚ WQ ((T.restrict hQ_inv) ^ k) := by
  intro WP WQ hP_inv hQ_inv
  obtain ⟨u, v, huv⟩ := hcop
  have hcompl : IsCompl WP WQ := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxP, hxQ⟩
      have hxP' : (Polynomial.aeval T P) x = 0 := LinearMap.mem_ker.mp hxP
      have hxQ' : (Polynomial.aeval T Q) x = 0 := LinearMap.mem_ker.mp hxQ
      have h1 : (Polynomial.aeval T (u * P + v * Q)) x = x := by rw [huv, map_one]; rfl
      rw [map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, hxP', hxQ', map_zero, map_zero, add_zero] at h1
      exact h1.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx_eq : x = (Polynomial.aeval T (v * Q)) x + (Polynomial.aeval T (u * P)) x := by
        have h1 : (Polynomial.aeval T (u * P + v * Q)) x = x := by rw [huv, map_one]; rfl
        rw [map_add, LinearMap.add_apply, add_comm] at h1
        exact h1.symm
      rw [hx_eq]
      apply Submodule.add_mem_sup
      · rw [LinearMap.mem_ker]
        have : Polynomial.aeval T P * Polynomial.aeval T (v * Q) =
            Polynomial.aeval T v * Polynomial.aeval T (P * Q) := by
          rw [← map_mul, ← map_mul]; ring_nf
        calc (Polynomial.aeval T P) ((Polynomial.aeval T (v * Q)) x)
            = (Polynomial.aeval T P * Polynomial.aeval T (v * Q)) x := rfl
          _ = (Polynomial.aeval T v * Polynomial.aeval T (P * Q)) x := by rw [this]
          _ = 0 := by rw [hann, mul_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker]
        have : Polynomial.aeval T Q * Polynomial.aeval T (u * P) =
            Polynomial.aeval T u * Polynomial.aeval T (P * Q) := by
          rw [← map_mul, ← map_mul]; ring_nf
        calc (Polynomial.aeval T Q) ((Polynomial.aeval T (u * P)) x)
            = (Polynomial.aeval T Q * Polynomial.aeval T (u * P)) x := rfl
          _ = (Polynomial.aeval T u * Polynomial.aeval T (P * Q)) x := by rw [this]
          _ = 0 := by rw [hann, mul_zero, LinearMap.zero_apply]
  let e : (WP × WQ) ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl WP WQ hcompl
  have hdim : Module.finrank ℚ W = Module.finrank ℚ WP + Module.finrank ℚ WQ := by
    rw [← e.finrank_eq, Module.finrank_prod]
  refine ⟨hcompl, hdim, fun k => ?_⟩
  have hconj : e.conj (LinearMap.prodMap ((T.restrict hP_inv) ^ k) ((T.restrict hQ_inv) ^ k)) =
      T ^ k := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    change ((((T.restrict hP_inv) ^ k) x : WP) : W) + ((((T.restrict hQ_inv) ^ k) y : WQ) : W) =
      (T ^ k) ((x : W) + (y : W))
    rw [map_add]
    have hpow_res : ∀ (U : Submodule ℚ W) (hU : ∀ z ∈ U, T z ∈ U) (z : U),
        ((((T.restrict hU) ^ k) z : U) : W) = (T ^ k) (z : W) := by
      intro U hU z
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change T ((((T.restrict hU) ^ k) z : U) : W) = T ((T ^ k) (z : W))
        rw [ih]
    rw [hpow_res WP hP_inv x, hpow_res WQ hQ_inv y]
  rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap']

/-- For any finite-dimensional `ℚ`-space `W` and finite-order endomorphism `T` (`T ^ n = 1`,
`n ≥ 1`), `LinearMap.trace ℚ W T` is an integer! Proved by cyclotomic splitting over `ℚ`. -/
theorem finite_order_trace_int.{u} {W : Type u} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W) {n : ℕ} (hn : 0 < n) (hTn : T ^ n = 1) :
    ∃ z : ℤ, (z : ℚ) = LinearMap.trace ℚ W T := by
  -- Induction on any finite set `s : Finset ℕ` of positive divisors with `aeval T (∏ d ∈ s, Φ_d) = 0`.
  have hgen : ∀ (s : Finset ℕ), (∀ d ∈ s, 0 < d) →
      ∀ {U : Type u} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
        (S : Module.End ℚ U),
        Polynomial.aeval S (∏ d ∈ s, Polynomial.cyclotomic d ℚ) = 0 →
        ∃ z : ℤ, (z : ℚ) = LinearMap.trace ℚ U S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ U _ _ _ S hann
      simp only [Finset.prod_empty, map_one] at hann
      have hsub : Subsingleton U := ⟨fun x y => by
        have hx : (1 : Module.End ℚ U) x = 0 := by rw [hann]; rfl
        have hy : (1 : Module.End ℚ U) y = 0 := by rw [hann]; rfl
        exact hx.trans hy.symm⟩
      refine ⟨0, ?_⟩
      have h0 : S = 0 := Subsingleton.elim _ _
      simp [h0]
    | insert a s ha ih =>
      intro hpos U _ _ _ S hann
      rw [Finset.prod_insert ha] at hann
      have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
      have ha_irr : Irreducible (Polynomial.cyclotomic a ℚ) :=
        Polynomial.cyclotomic.irreducible_rat ha_pos
      have hcop : IsCoprime (Polynomial.cyclotomic a ℚ) (∏ d ∈ s, Polynomial.cyclotomic d ℚ) := by
        apply IsCoprime.prod_right
        intro d hd
        have hd_pos : 0 < d := hpos d (Finset.mem_insert_of_mem hd)
        have hd_irr : Irreducible (Polynomial.cyclotomic d ℚ) :=
          Polynomial.cyclotomic.irreducible_rat hd_pos
        have hne_ad : a ≠ d := fun h => ha (h ▸ hd)
        have hne_poly : Polynomial.cyclotomic a ℚ ≠ Polynomial.cyclotomic d ℚ := by
          intro heq
          let m := a * d
          have hm : 0 < m := Nat.mul_pos ha_pos hd_pos
          have hsub : ({a, d} : Finset ℕ) ⊆ m.divisors := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with hka | hkd
            · rw [hka]; exact Nat.mem_divisors.mpr ⟨dvd_mul_right a d, hm.ne'⟩
            · rw [hkd]; exact Nat.mem_divisors.mpr ⟨dvd_mul_left d a, hm.ne'⟩
          have hdvd_prod : (∏ k ∈ ({a, d} : Finset ℕ), Polynomial.cyclotomic k ℚ) ∣
              (∏ k ∈ m.divisors, Polynomial.cyclotomic k ℚ) :=
            Finset.prod_dvd_prod_of_subset _ _ _ hsub
          rw [Finset.prod_pair hne_ad, heq,
            Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℚ] at hdvd_prod
          have hsep : Polynomial.Separable (Polynomial.X ^ m - Polynomial.C (1 : ℚ)) :=
            Polynomial.separable_X_pow_sub_C (1 : ℚ) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
          rw [map_one] at hsep
          have hunit : IsUnit (Polynomial.cyclotomic d ℚ) := hsep.squarefree _ hdvd_prod
          exact hd_irr.not_isUnit hunit
        exact ha_irr.coprime_iff_not_dvd.mpr fun ⟨q, hq⟩ => by
          rcases hd_irr.isUnit_or_isUnit hq with hu | hqu
          · exact ha_irr.not_isUnit hu
          · exact hne_poly (Polynomial.eq_of_monic_of_associated
              (Polynomial.cyclotomic.monic a ℚ) (Polynomial.cyclotomic.monic d ℚ)
              ⟨hqu.unit, hq.symm⟩)
      obtain ⟨_, _, htr⟩ := coprime_ker_splitting S hcop hann
      have htr1 := htr 1
      simp only [pow_one] at htr1
      -- First summand: annihilated by `cyclotomic a ℚ`.
      let U1 := LinearMap.ker (Polynomial.aeval S (Polynomial.cyclotomic a ℚ))
      have hU1_inv : ∀ x ∈ U1, S x ∈ U1 := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        calc (Polynomial.aeval S (Polynomial.cyclotomic a ℚ)) (S x)
            = (Polynomial.aeval S (Polynomial.cyclotomic a ℚ) * S) x := rfl
          _ = (S * Polynomial.aeval S (Polynomial.cyclotomic a ℚ)) x := by
                rw [aeval_comm_self S _]
          _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
      have hS1_ann : Polynomial.aeval (S.restrict hU1_inv) (Polynomial.cyclotomic a ℚ) = 0 := by
        apply LinearMap.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        have hval : ∀ (p : Polynomial ℚ) (y : U1),
            ((Polynomial.aeval (S.restrict hU1_inv) p y : U1) : U) = (Polynomial.aeval S p) (y : U) := by
          intro p y
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ih₁, ih₂]
          | monomial k c =>
            simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
              Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
              Submodule.coe_smul_of_tower]
            congr 1
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
              change S ((((S.restrict hU1_inv) ^ k) y : U1) : U) = S ((S ^ k) (y : U))
              rw [ihk]
        rw [hval]
        exact LinearMap.mem_ker.mp hx
      obtain ⟨m₁, _, htr_U1, _⟩ :=
        irred_annihilated_data (S.restrict hU1_inv) (Polynomial.cyclotomic.monic a ℚ) ha_irr hS1_ann
      have hnext_int : ∃ c : ℤ, (c : ℚ) = -(Polynomial.cyclotomic a ℚ).nextCoeff := by
        refine ⟨-(Polynomial.cyclotomic a ℤ).nextCoeff, ?_⟩
        rw [Int.cast_neg, ← Polynomial.map_cyclotomic_int a ℚ]
        have hdeg : ((Polynomial.cyclotomic a ℤ).map (Int.castRingHom ℚ)).natDegree =
            (Polynomial.cyclotomic a ℤ).natDegree := by
          rw [Polynomial.map_cyclotomic_int a ℚ, Polynomial.natDegree_cyclotomic,
            Polynomial.natDegree_cyclotomic]
        simp only [Polynomial.nextCoeff, hdeg]
        split_ifs
        · simp
        · rw [Polynomial.coeff_map]; simp
      obtain ⟨c₁, hc₁⟩ := hnext_int
      -- Second summand: annihilated by `∏ d ∈ s, cyclotomic d ℚ`.
      let U2 := LinearMap.ker (Polynomial.aeval S (∏ d ∈ s, Polynomial.cyclotomic d ℚ))
      have hU2_inv : ∀ x ∈ U2, S x ∈ U2 := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        calc (Polynomial.aeval S (∏ d ∈ s, Polynomial.cyclotomic d ℚ)) (S x)
            = (Polynomial.aeval S (∏ d ∈ s, Polynomial.cyclotomic d ℚ) * S) x := rfl
          _ = (S * Polynomial.aeval S (∏ d ∈ s, Polynomial.cyclotomic d ℚ)) x := by
                rw [aeval_comm_self S _]
          _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
      have hS2_ann : Polynomial.aeval (S.restrict hU2_inv) (∏ d ∈ s, Polynomial.cyclotomic d ℚ) = 0 := by
        apply LinearMap.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        have hval : ∀ (p : Polynomial ℚ) (y : U2),
            ((Polynomial.aeval (S.restrict hU2_inv) p y : U2) : U) = (Polynomial.aeval S p) (y : U) := by
          intro p y
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ih₁, ih₂]
          | monomial k c =>
            simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
              Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
              Submodule.coe_smul_of_tower]
            congr 1
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
              change S ((((S.restrict hU2_inv) ^ k) y : U2) : U) = S ((S ^ k) (y : U))
              rw [ihk]
        rw [hval]
        exact LinearMap.mem_ker.mp hx
      obtain ⟨z₂, hz₂⟩ := ih (fun d hd => hpos d (Finset.mem_insert_of_mem hd)) (S.restrict hU2_inv) hS2_ann
      refine ⟨(m₁ : ℤ) * c₁ + z₂, ?_⟩
      rw [htr1, htr_U1, ← hc₁, ← hz₂]
      push_cast
      ring
  have hann : Polynomial.aeval T (∏ d ∈ n.divisors, Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ, map_sub, map_pow, Polynomial.aeval_X,
      map_one, hTn, sub_self]
  exact hgen n.divisors (fun d hd => Nat.pos_of_mem_divisors hd) T hann

/-- Helper: trace of `P * E` (where `P` commutes with idempotent `E`) equals the trace of
`P` restricted to `range E.toLin'`. -/
theorem trace_mul_idemp_eq_trace_restrict {V : Type*} [Fintype V] [DecidableEq V]
    {P E : Matrix V V ℚ} (hE_sq : E * E = E) (hcomm : P * E = E * P) :
    let U := LinearMap.range E.toLin'
    have hinv : ∀ v ∈ U, P.toLin' v ∈ U := by
      rintro v ⟨w, rfl⟩
      refine ⟨P.toLin' w, ?_⟩
      calc E.toLin' (P.toLin' w) = (E.toLin'.comp P.toLin') w := rfl
        _ = (E * P).toLin' w := by rw [← Matrix.toLin'_mul]
        _ = (P * E).toLin' w := by rw [hcomm]
        _ = P.toLin' (E.toLin' w) := by rw [Matrix.toLin'_mul]; rfl
    (P * E).trace = LinearMap.trace ℚ U (P.toLin'.restrict hinv) := by
  intro U hinv
  have hidemp : IsIdempotentElem E.toLin' := by
    show E.toLin'.comp E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul, hE_sq]
  have hcompl : IsCompl U (LinearMap.ker E.toLin') :=
    ((LinearMap.isProj_range_iff_isIdempotentElem E.toLin').mpr hidemp).isCompl
  let e : (U × LinearMap.ker E.toLin') ≃ₗ[ℚ] (V → ℚ) :=
    Submodule.prodEquivOfIsCompl U (LinearMap.ker E.toLin') hcompl
  have hconj : e.conj (LinearMap.prodMap (P.toLin'.restrict hinv) 0) = (P * E).toLin' := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.zero_apply]
    change (P.toLin' (x : V → ℚ)) + 0 = (P * E).toLin' ((x : V → ℚ) + (y : V → ℚ))
    rw [add_zero, map_add, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have hx : E.toLin' (x : V → ℚ) = (x : V → ℚ) := by
      obtain ⟨w, hw⟩ := x.2
      rw [← hw]
      change (E.toLin'.comp E.toLin') w = E.toLin' w
      rw [← Matrix.toLin'_mul, hE_sq]
    have hy : E.toLin' (y : V → ℚ) = 0 := LinearMap.mem_ker.mp y.2
    rw [hx, hy, map_zero, add_zero]
  rw [← Matrix.trace_toLin'_eq, ← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap',
    map_zero, add_zero]

/-- **Unconditional Spectral Trace Integrality (`IsMoore57 G`):**
For EVERY graph automorphism `g : G ≃g G`, both `tr(P_g E_7)` and `tr(P_g E_{-8})` are integers,
forcing `15 ∣ (8 a_0(g) + a_1(g) - 65)` and `15 ∣ (7 a_0(g) - a_1(g) + 50)` in `ℤ`. -/
theorem trace_perm_E7_Em8_int {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) (g : G ≃g G) :
    (∃ z7 : ℤ, (z7 : ℚ) = (permMatrix g * E7 G).trace) ∧
    (∃ zm8 : ℤ, (zm8 : ℚ) = (permMatrix g * Em8 G).trace) ∧
    (15 : ℤ) ∣ (8 * (a0 g : ℤ) + (a1 G g : ℤ) - 65) ∧
    (15 : ℤ) ∣ (7 * (a0 g : ℤ) - (a1 G g : ℤ) + 50) := by
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hpow : (permMatrix g) ^ orderOf g = 1 := by
    rw [← permMatrix_pow, pow_orderOf_eq_one, permMatrix_eq_permMat]
    exact permMat_one
  have hres_int : ∀ (E : Matrix V V ℚ), E * E = E → permMatrix g * E = E * permMatrix g →
      ∃ z : ℤ, (z : ℚ) = (permMatrix g * E).trace := by
    intro E hE hcomm
    rw [trace_mul_idemp_eq_trace_restrict hE hcomm]
    refine finite_order_trace_int _ hord_pos ?_
    have hinvE : ∀ v ∈ LinearMap.range E.toLin', (permMatrix g).toLin' v ∈ LinearMap.range E.toLin' := by
      rintro v ⟨w, rfl⟩
      refine ⟨(permMatrix g).toLin' w, ?_⟩
      calc E.toLin' ((permMatrix g).toLin' w) = (E.toLin'.comp (permMatrix g).toLin') w := rfl
        _ = (E * permMatrix g).toLin' w := by rw [← Matrix.toLin'_mul]
        _ = (permMatrix g * E).toLin' w := by rw [hcomm]
        _ = (permMatrix g).toLin' (E.toLin' w) := by rw [Matrix.toLin'_mul]; rfl
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have hpow_res : ∀ k (y : LinearMap.range E.toLin'),
        ((((permMatrix g).toLin'.restrict hinvE : Module.End ℚ _) ^ k) y : V → ℚ) =
          (((permMatrix g) ^ k).toLin') (y : V → ℚ) := by
      intro k y
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.toLin'_mul, LinearMap.comp_apply]
        exact congrArg (permMatrix g).toLin' ih
    rw [hpow_res (orderOf g) ⟨x, hx⟩, hpow]
    simp
  obtain ⟨z7, hz7⟩ := hres_int (E7 G) (E7_sq hG) (permMatrix_comm_E7 g)
  obtain ⟨zm8, hzm8⟩ := hres_int (Em8 G) (Em8_sq hG) (permMatrix_comm_Em8 g)
  have hd7 : (15 : ℤ) ∣ (8 * (a0 g : ℤ) + (a1 G g : ℤ) - 65) := by
    refine ⟨z7, ?_⟩
    have hq := trace_perm_E7 hG g
    rw [← hz7] at hq
    exact_mod_cast hq.symm
  have hdm8 : (15 : ℤ) ∣ (7 * (a0 g : ℤ) - (a1 G g : ℤ) + 50) := by
    refine ⟨zm8, ?_⟩
    have hq := trace_perm_Em8 hG g
    rw [← hzm8] at hq
    exact_mod_cast hq.symm
  exact ⟨⟨z7, hz7⟩, ⟨zm8, hzm8⟩, hd7, hdm8⟩

/-- **Prime-Order Cyclotomic Splitting over `ℚ`:**
For any prime `p` and `T : Module.End ℚ W` with `T ^ p = 1`, `W` splits into
`W₁ = ker (T - 1)` (dimension `m₀`) and `W_p = ker (∑_{i < p} T ^ i)` (dimension `(p - 1) * m₁`),
with `tr(T) = m₀ - m₁`, `det(1 - T|_{W_p}) = p ^ m₁`, and Galois invariance `tr(T ^ r) = tr(T)`
for every `r` coprime to `p`. -/
theorem prime_order_splitting_data {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W)
    {p : ℕ} [hp : Fact p.Prime] (hTp : T ^ p = 1) :
    let W1 := LinearMap.ker (T - 1)
    let Wp := LinearMap.ker (∑ i ∈ Finset.range p, T ^ i)
    have hWp_inv : ∀ x ∈ Wp, T x ∈ Wp := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm : (∑ i ∈ Finset.range p, T ^ i) * T = T * (∑ i ∈ Finset.range p, T ^ i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← pow_succ, ← pow_succ']
      calc (∑ i ∈ Finset.range p, T ^ i) (T x)
          = (T * ∑ i ∈ Finset.range p, T ^ i) x := by rw [← hcomm]; rfl
        _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
    ∃ m₀ m₁ : ℕ,
      Module.finrank ℚ W1 = m₀ ∧
      Module.finrank ℚ Wp = m₁ * (p - 1) ∧
      LinearMap.trace ℚ W T = (m₀ : ℚ) - (m₁ : ℚ) ∧
      LinearMap.det (1 - T.restrict hWp_inv) = (p : ℚ) ^ m₁ ∧
      ∀ r : ℕ, ¬ p ∣ r → LinearMap.trace ℚ W (T ^ r) = (m₀ : ℚ) - (m₁ : ℚ) := by
  intro W1 Wp hWp_inv
  have hP1 : Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ) = T - 1 := by simp
  have hPp : Polynomial.aeval T (Polynomial.cyclotomic p ℚ) = ∑ i ∈ Finset.range p, T ^ i := by
    rw [Polynomial.cyclotomic_prime, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hprod : (Polynomial.X - 1 : Polynomial ℚ) * Polynomial.cyclotomic p ℚ =
      Polynomial.X ^ p - 1 := by
    rw [mul_comm, Polynomial.cyclotomic_prime_mul_X_sub_one]
  have hann : Polynomial.aeval T ((Polynomial.X - 1 : Polynomial ℚ) * Polynomial.cyclotomic p ℚ) = 0 := by
    rw [hprod, map_sub, map_pow, Polynomial.aeval_X, map_one, hTp, sub_self]
  have hcop : IsCoprime (Polynomial.X - 1 : Polynomial ℚ) (Polynomial.cyclotomic p ℚ) := by
    have hp_irr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp.out.pos
    have hX1_irr : Irreducible (Polynomial.X - 1 : Polynomial ℚ) :=
      Polynomial.irreducible_X_sub_C 1
    refine hX1_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have heval0 : (Polynomial.cyclotomic p ℚ).eval 1 = 0 :=
      Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.eval_one_cyclotomic_prime] at heval0
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact this heval0
  obtain ⟨_, _, htr⟩ := coprime_ker_splitting T hcop hann
  have hW1_eq : LinearMap.ker (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ)) = W1 := by
    rw [hP1]
  have hWp_eq : LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic p ℚ)) = Wp := by
    rw [hPp]
  have hW1_inv : ∀ x ∈ W1, T x ∈ W1 := by
    intro x hx
    have hxT : T x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hxT, hxT, sub_self]
  have hT1_eq_one : T.restrict hW1_inv = 1 := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
  have hTp_ann : Polynomial.aeval (T.restrict hWp_inv) (Polynomial.cyclotomic p ℚ) = 0 := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rw [Polynomial.cyclotomic_prime, map_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.zero_apply, Submodule.coe_zero,
      AddSubmonoidClass.coe_finsetSum]
    have hpow_res : ∀ i : ℕ, ((((T.restrict hWp_inv) ^ i) ⟨x, hx⟩ : Wp) : W) = (T ^ i) x := by
      intro i
      induction i with
      | zero => rfl
      | succ i ihi =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg T ihi
    have hsum : ∑ i ∈ Finset.range p, ((((T.restrict hWp_inv) ^ i) ⟨x, hx⟩ : Wp) : W) =
        (∑ i ∈ Finset.range p, T ^ i) x := by
      simp_rw [hpow_res]; simp
    simpa [Polynomial.aeval_X_pow] using hsum.trans (LinearMap.mem_ker.mp hx)
  obtain ⟨m₁, hdim_p, htr_p, hdet_p⟩ :=
    irred_annihilated_data (T.restrict hWp_inv) (Polynomial.cyclotomic.monic p ℚ)
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos) hTp_ann
  have hdeg_p : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp.out]
  have hnext_p : (Polynomial.cyclotomic p ℚ).nextCoeff = 1 := by
    rw [Polynomial.cyclotomic_prime]
    have hge2 : 2 ≤ p := hp.out.two_le
    have hdeg_sum : (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ i).natDegree = p - 1 := by
      rw [← Polynomial.cyclotomic_prime, hdeg_p]
    rw [Polynomial.nextCoeff, hdeg_sum, ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (p - 2)]
    · rw [Polynomial.coeff_X_pow]; simp [show p - 2 = p - 1 - 1 by omega]
    · intro b _ hb; rw [Polynomial.coeff_X_pow]; simp [show p - 1 - 1 ≠ b by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have heval1_p : (Polynomial.cyclotomic p ℚ).eval 1 = (p : ℚ) :=
    Polynomial.eval_one_cyclotomic_prime
  rw [hdeg_p] at hdim_p
  rw [hnext_p] at htr_p
  rw [heval1_p] at hdet_p
  -- Trace formula for any `r` coprime to `p` (including `r = 1`).
  have htr_r : ∀ r : ℕ, ¬ p ∣ r → LinearMap.trace ℚ W (T ^ r) = (Module.finrank ℚ W1 : ℚ) - (m₁ : ℚ) := by
    intro r hr
    have hsp := htr r
    -- Identify the two restricted traces on `W1` and `Wp`.
    have htr1_r : LinearMap.trace ℚ W1 ((T.restrict hW1_inv) ^ r) = (Module.finrank ℚ W1 : ℚ) := by
      rw [hT1_eq_one, one_pow, LinearMap.trace_one]
    -- On `Wp`, `(T.restrict hWp_inv) ^ r` is ALSO annihilated by `cyclotomic p ℚ`!
    have hTr_ann : Polynomial.aeval ((T.restrict hWp_inv) ^ r) (Polynomial.cyclotomic p ℚ) = 0 := by
      have hTp_res : (T.restrict hWp_inv) ^ p = 1 := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hpow_res : ∀ k : ℕ, ((((T.restrict hWp_inv) ^ k) ⟨x, hx⟩ : Wp) : W) = (T ^ k) x := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congrArg T ihk
        rw [hpow_res p, hTp]; rfl
      -- Since `¬ p ∣ r`, `r` has a multiplicative inverse `s` mod `p`: `((T|_Wp)^r)^s = T|_Wp`.
      obtain ⟨s, hs⟩ : ∃ s : ℕ, (r * s) % p = 1 := by
        refine ⟨((r : ZMod p)⁻¹).val, ?_⟩
        have hunit : (r : ZMod p) ≠ 0 := by
          intro h0; exact hr ((ZMod.natCast_eq_zero_iff r p).mp h0)
        have hmul : ((r * ((r : ZMod p)⁻¹).val : ℕ) : ZMod p) = (1 : ZMod p) := by
          push_cast
          rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hunit]
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, ZMod.val_one] at hval
        exact hval
      have hpow_rs : ((T.restrict hWp_inv) ^ r) ^ s = T.restrict hWp_inv := by
        rw [← pow_mul]
        have hdiv : r * s = p * ((r * s) / p) + 1 := by
          have := Nat.div_add_mod (r * s) p
          omega
        rw [hdiv, pow_add, pow_mul, hTp_res, one_pow, one_mul, pow_one]
      -- `((T|_Wp)^r - 1)` is injective on `Wp`: if `(T|_Wp)^r v = v`, then `T|_Wp v = v`,
      -- forcing `p • v = 0`, so `v = 0`.
      have hinj_sub : Function.Injective (((T.restrict hWp_inv) ^ r) - (1 : Module.End ℚ Wp)) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hfix_r : ((T.restrict hWp_inv) ^ r) v = v := sub_eq_zero.mp hv
        have hfix_pow_r : ∀ k : ℕ, (((T.restrict hWp_inv) ^ r) ^ k) v = v := fun k => by
          induction k with
          | zero => rfl
          | succ k ihk => rw [pow_succ', Module.End.mul_apply, ihk, hfix_r]
        have hfix_rs : (T.restrict hWp_inv) v = v := by
          rw [← hpow_rs]; exact hfix_pow_r s
        have hfix_pow : ∀ i : ℕ, ((T.restrict hWp_inv) ^ i) v = v := by
          intro i; induction i with
          | zero => rfl
          | succ i ihi => rw [pow_succ', Module.End.mul_apply, ihi, hfix_rs]
        have hsum0 : (Polynomial.aeval (T.restrict hWp_inv) (Polynomial.cyclotomic p ℚ)) v = 0 := by
          rw [hTp_ann]; rfl
        rw [Polynomial.cyclotomic_prime, map_sum, LinearMap.sum_apply] at hsum0
        have hsum_v : (∑ i ∈ Finset.range p, (Polynomial.aeval (T.restrict hWp_inv) ((Polynomial.X : Polynomial ℚ) ^ i)) v) =
            (p : ℚ) • v := by
          have hterm : ∀ i ∈ Finset.range p,
              (Polynomial.aeval (T.restrict hWp_inv) ((Polynomial.X : Polynomial ℚ) ^ i)) v = v :=
            fun i _ => by simpa [Polynomial.aeval_X_pow] using hfix_pow i
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
        rw [hsum_v] at hsum0
        exact (smul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      apply LinearMap.ext
      intro v
      apply hinj_sub
      rw [LinearMap.zero_apply, map_zero]
      change ((((T.restrict hWp_inv) ^ r) - (1 : Module.End ℚ Wp)) *
        Polynomial.aeval ((T.restrict hWp_inv) ^ r) (Polynomial.cyclotomic p ℚ)) v = 0
      have hmul0 : (((T.restrict hWp_inv) ^ r) - (1 : Module.End ℚ Wp)) *
          Polynomial.aeval ((T.restrict hWp_inv) ^ r) (Polynomial.cyclotomic p ℚ) = 0 := by
        have h1 : (((T.restrict hWp_inv) ^ r) - (1 : Module.End ℚ Wp)) =
            Polynomial.aeval ((T.restrict hWp_inv) ^ r) (Polynomial.X - 1 : Polynomial ℚ) := by simp
        rw [h1, ← map_mul, hprod, map_sub, map_pow, Polynomial.aeval_X, map_one, ← pow_mul,
          mul_comm r p, pow_mul, hTp_res, one_pow, sub_self]
      rw [hmul0]; rfl
    obtain ⟨m₁', hdim_p', htr_p', _⟩ :=
      irred_annihilated_data ((T.restrict hWp_inv) ^ r) (Polynomial.cyclotomic.monic p ℚ)
        (Polynomial.cyclotomic.irreducible_rat hp.out.pos) hTr_ann
    rw [hdeg_p] at hdim_p'
    rw [hnext_p] at htr_p'
    have hm1_eq : m₁' = m₁ := by
      have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
      exact Nat.eq_of_mul_eq_mul_right hp1 (hdim_p'.symm.trans hdim_p)
    rw [hm1_eq] at htr_p'
    -- Transport `hsp` across `hW1_eq` and `hWp_eq`.
    have hinv1 : ∀ x ∈ LinearMap.ker (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ)),
        T x ∈ LinearMap.ker (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ)) := by
      rw [hW1_eq]; exact hW1_inv
    have hinvp : ∀ x ∈ LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic p ℚ)),
        T x ∈ LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic p ℚ)) := by
      rw [hWp_eq]; exact hWp_inv
    have heq1 : LinearMap.trace ℚ (LinearMap.ker (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ)))
          ((T.restrict hinv1) ^ r) =
        LinearMap.trace ℚ W1 ((T.restrict hW1_inv) ^ r) := by
      let e1 : LinearMap.ker (Polynomial.aeval T (Polynomial.X - 1 : Polynomial ℚ)) ≃ₗ[ℚ] W1 :=
        LinearEquiv.ofEq _ _ hW1_eq
      have hc1 : e1.conj (T.restrict hinv1) = T.restrict hW1_inv := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
      have hc : ∀ n : ℕ, e1.conj ((T.restrict hinv1) ^ n) = (T.restrict hW1_inv) ^ n := by
        intro n; induction n with
        | zero => apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
        | succ k ihk =>
          apply LinearMap.ext; rintro ⟨v, hv⟩
          calc e1.conj ((T.restrict hinv1) ^ (k + 1)) ⟨v, hv⟩
              = e1.conj (T.restrict hinv1) (e1.conj ((T.restrict hinv1) ^ k) ⟨v, hv⟩) := by
                  simp [LinearEquiv.conj_apply, pow_succ']
            _ = (T.restrict hW1_inv) (((T.restrict hW1_inv) ^ k) ⟨v, hv⟩) := by rw [hc1, ihk]
            _ = ((T.restrict hW1_inv) ^ (k + 1)) ⟨v, hv⟩ := by rw [pow_succ']; rfl
      rw [← hc r, LinearMap.trace_conj']
    have heq2 : LinearMap.trace ℚ (LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic p ℚ)))
          ((T.restrict hinvp) ^ r) =
        LinearMap.trace ℚ Wp ((T.restrict hWp_inv) ^ r) := by
      let e2 : LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic p ℚ)) ≃ₗ[ℚ] Wp :=
        LinearEquiv.ofEq _ _ hWp_eq
      have hc1 : e2.conj (T.restrict hinvp) = T.restrict hWp_inv := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
      have hc : ∀ n : ℕ, e2.conj ((T.restrict hinvp) ^ n) = (T.restrict hWp_inv) ^ n := by
        intro n; induction n with
        | zero => apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
        | succ k ihk =>
          apply LinearMap.ext; rintro ⟨v, hv⟩
          calc e2.conj ((T.restrict hinvp) ^ (k + 1)) ⟨v, hv⟩
              = e2.conj (T.restrict hinvp) (e2.conj ((T.restrict hinvp) ^ k) ⟨v, hv⟩) := by
                  simp [LinearEquiv.conj_apply, pow_succ']
            _ = (T.restrict hWp_inv) (((T.restrict hWp_inv) ^ k) ⟨v, hv⟩) := by rw [hc1, ihk]
            _ = ((T.restrict hWp_inv) ^ (k + 1)) ⟨v, hv⟩ := by rw [pow_succ']; rfl
      rw [← hc r, LinearMap.trace_conj']
    rw [hsp, heq1, heq2, htr1_r, htr_p']
    ring
  refine ⟨Module.finrank ℚ W1, m₁, rfl, hdim_p, ?_, hdet_p, htr_r⟩
  have h1 := htr_r 1 (fun hd => hp.out.not_dvd_one hd)
  simpa using h1

/-- **Order-`49` Divisibility Theorem:**
If `T : Module.End ℚ W` satisfies `T ^ 49 = 1`, then
`∃ c : ℕ, (finrank ℚ W : ℚ) - trace ℚ W (T ^ 7) = 49 * c`. -/
theorem order49_sub_trace_pow7_dvd {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W) (hT49 : T ^ 49 = 1) :
    ∃ c : ℕ, (Module.finrank ℚ W : ℚ) - LinearMap.trace ℚ W (T ^ 7) = 49 * (c : ℚ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hP49 : Polynomial.cyclotomic 49 ℚ = (Polynomial.cyclotomic 7 ℚ).comp (Polynomial.X ^ 7) := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 1) (by decide : Nat.Prime 7)
    rw [pow_one] at h
    rw [show (49 : ℕ) = 7 ^ (1 + 1) by norm_num, h, Polynomial.cyclotomic_prime ℚ 7]
    simp [Polynomial.sum_comp, Polynomial.pow_comp]
  have hfac : (Polynomial.X ^ 7 - 1 : Polynomial ℚ) * Polynomial.cyclotomic 49 ℚ =
      Polynomial.X ^ 49 - 1 := by
    have h := Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℚ 7 1
    simpa [mul_comm] using h
  have hann : Polynomial.aeval T ((Polynomial.X ^ 7 - 1 : Polynomial ℚ) * Polynomial.cyclotomic 49 ℚ) = 0 := by
    rw [hfac, map_sub, map_pow, Polynomial.aeval_X, map_one, hT49, sub_self]
  have hcop : IsCoprime (Polynomial.X ^ 7 - 1 : Polynomial ℚ) (Polynomial.cyclotomic 49 ℚ) := by
    have h49_irr : Irreducible (Polynomial.cyclotomic 49 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by omega)
    refine (h49_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hdeg1 : (Polynomial.cyclotomic 49 ℚ).natDegree = 42 := by
      rw [Polynomial.natDegree_cyclotomic]; decide
    have hdeg2 : (Polynomial.X ^ 7 - 1 : Polynomial ℚ).natDegree = 7 := by
      compute_degree!
    have hne0 : (Polynomial.X ^ 7 - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      norm_num at this
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne0
    omega
  obtain ⟨_, hdim, htr⟩ := coprime_ker_splitting T hcop hann
  have htr7 := htr 7
  let W7 := LinearMap.ker (Polynomial.aeval T (Polynomial.X ^ 7 - 1 : Polynomial ℚ))
  let W49 := LinearMap.ker (Polynomial.aeval T (Polynomial.cyclotomic 49 ℚ))
  have hW7_inv : ∀ x ∈ W7, T x ∈ W7 := by
    intro x hx; rw [LinearMap.mem_ker] at hx ⊢
    calc (Polynomial.aeval T (Polynomial.X ^ 7 - 1 : Polynomial ℚ)) (T x)
        = (T * Polynomial.aeval T (Polynomial.X ^ 7 - 1 : Polynomial ℚ)) x := by
            rw [← aeval_comm_self T _]; rfl
      _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
  have hW49_inv : ∀ x ∈ W49, T x ∈ W49 := by
    intro x hx; rw [LinearMap.mem_ker] at hx ⊢
    calc (Polynomial.aeval T (Polynomial.cyclotomic 49 ℚ)) (T x)
        = (T * Polynomial.aeval T (Polynomial.cyclotomic 49 ℚ)) x := by
            rw [← aeval_comm_self T _]; rfl
      _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
  -- On `W7`, `T ^ 7 = 1`, so `tr((T|_W7)^7) = finrank W7`.
  have hT7_one : (T.restrict hW7_inv) ^ 7 = 1 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hpow_res : ∀ k : ℕ, ((((T.restrict hW7_inv) ^ k) ⟨x, hx⟩ : W7) : W) = (T ^ k) x := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg T ihk
    rw [hpow_res 7]
    have hx' : (T ^ 7 - (1 : Module.End ℚ W)) x = 0 := by simpa using LinearMap.mem_ker.mp hx
    exact sub_eq_zero.mp hx'
  have htr_W7 : LinearMap.trace ℚ W7 ((T.restrict hW7_inv) ^ 7) = (Module.finrank ℚ W7 : ℚ) := by
    rw [hT7_one, LinearMap.trace_one]
  -- On `W49`, `aeval (T|_W49) (Φ_49) = 0` AND `aeval ((T|_W49)^7) (Φ_7) = 0`.
  have hT49_ann : Polynomial.aeval (T.restrict hW49_inv) (Polynomial.cyclotomic 49 ℚ) = 0 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hval : ∀ (p : Polynomial ℚ) (y : W49),
        ((Polynomial.aeval (T.restrict hW49_inv) p y : W49) : W) = (Polynomial.aeval T p) (y : W) := by
      intro p y
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ih₁, ih₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          Submodule.coe_smul_of_tower]
        congr 1
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T ihk
    rw [hval]
    exact LinearMap.mem_ker.mp hx
  have hT49_7_ann : Polynomial.aeval ((T.restrict hW49_inv) ^ 7) (Polynomial.cyclotomic 7 ℚ) = 0 := by
    have hcomp : Polynomial.aeval ((T.restrict hW49_inv) ^ 7) (Polynomial.cyclotomic 7 ℚ) =
        Polynomial.aeval (T.restrict hW49_inv) ((Polynomial.cyclotomic 7 ℚ).comp (Polynomial.X ^ 7)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    rw [hcomp, ← hP49, hT49_ann]
  obtain ⟨c, hdim49, _, _⟩ :=
    irred_annihilated_data (T.restrict hW49_inv) (Polynomial.cyclotomic.monic 49 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega)) hT49_ann
  obtain ⟨m7, hdim49_7, htr49_7, _⟩ :=
    irred_annihilated_data ((T.restrict hW49_inv) ^ 7) (Polynomial.cyclotomic.monic 7 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega)) hT49_7_ann
  have hdeg49 : (Polynomial.cyclotomic 49 ℚ).natDegree = 42 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hdeg7 : (Polynomial.cyclotomic 7 ℚ).natDegree = 6 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  have hnext7 : (Polynomial.cyclotomic 7 ℚ).nextCoeff = 1 := by
    rw [Polynomial.cyclotomic_prime]
    have hdeg_s : (∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℚ) ^ i).natDegree = 6 := by
      rw [← Polynomial.cyclotomic_prime, hdeg7]
    rw [Polynomial.nextCoeff, hdeg_s, ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 5]
    · rw [Polynomial.coeff_X_pow]; simp
    · intro b _ hb; rw [Polynomial.coeff_X_pow]; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hdeg49] at hdim49
  rw [hdeg7] at hdim49_7
  rw [hnext7] at htr49_7
  have hm7 : m7 = 7 * c := by omega
  rw [hm7] at htr49_7
  refine ⟨c, ?_⟩
  rw [hdim, htr7, htr_W7, htr49_7, hdim49]
  push_cast
  ring

end CyclotomicLinAlg

/-! ## Section 3: Pure-`ℤ` Lattice Proof of Prime-Order Brauer Trace–Rank (Ishida) -/

section BrauerTraceRank

/-- Helper: on a prime-order permutation `σ` (`σ ^ p = 1`) of a finite set `V`, every non-fixed
point has exact orbit size `p` (`∀ i j < p, σ^i u = σ^j u → i = j`). -/
private theorem prime_perm_orbit_inj {V : Type*} {σ : Equiv.Perm V} {p : ℕ} [hp : Fact p.Prime]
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
  -- Since `0 < j - i < p` and `p` is prime, `∃ s, ((j - i) * s) % p = 1`, giving `σ u = u`.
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
  have hpow_s : ∀ k : ℕ, ((σ ^ (j - i)) ^ k) u = u := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
  have h1 := hpow_s s
  rw [← pow_mul] at h1
  have hdiv : (j - i) * s = p * (((j - i) * s) / p) + 1 := by
    have := Nat.div_add_mod ((j - i) * s) p; omega
  rw [hdiv, pow_add, pow_mul, hσp, one_pow, one_mul, pow_one] at h1
  exact hnotfix h1

/-- Helper: cardinality of a finite-dimensional `ZMod p`-vector space `U` is `p ^ finrank`. -/
private theorem natCard_eq_prime_pow_finrank {p : ℕ} [Fact p.Prime]
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] :
    Nat.card U = p ^ Module.finrank (ZMod p) U := by
  let b := Module.finBasis (ZMod p) U
  have hcard := Nat.card_congr b.equivFun.toEquiv
  rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Helper: `Nat.card (K ⧸ (p • ⊤)) = p ^ finrank ℤ K` for any finitely generated free `ℤ`-module `K`. -/
private theorem natCard_quotient_smul_prime {K : Type*} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {p : ℕ} (hp : 0 < p) :
    Nat.card (K ⧸ (LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := K)))) =
      p ^ Module.finrank ℤ K := by
  have hinj : Function.Injective ((p : ℤ) • LinearMap.id (R := ℤ) (M := K)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_zero] at hx
    exact hx.resolve_left (by omega)
  let e : K ≃ₗ[ℤ] LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := K)) :=
    LinearEquiv.ofInjective _ hinj
  have hdet := Submodule.natAbs_det_equiv
    (LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := K))) e.toAddEquiv
  have hcomp : (LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := K))).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e.toAddEquiv : K →+ _) =
      (p : ℤ) • LinearMap.id (R := ℤ) (M := K) := by
    ext x; rfl
  rw [hcomp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Int.natAbs_pow, Int.natAbs_natCast] at hdet
  exact hdet.symm

/-- Helper: if `φ : S →ₗ[ℤ] U` embeds a finitely generated free `ℤ`-module `S` into a
finite-dimensional `ℚ`-vector space `U` as a full-rank lattice (every `u ∈ U` has a positive
integer multiple in `range φ`), then `finrank ℤ S = finrank ℚ U` and any compatible
`ℤ`/`ℚ`-endomorphisms share the same determinant. -/
private theorem lattice_rank_det {S U : Type*}
    [AddCommGroup S] [instM : Module ℤ S] [Module.Free ℤ S] [Module.Finite ℤ S]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (φ : S →+ U) (hφ_inj : Function.Injective φ)
    (hφ_full : ∀ u : U, ∃ k : ℕ, 0 < k ∧ ∃ s : S, φ s = (k : ℚ) • u) :
    Module.finrank ℤ S = Module.finrank ℚ U ∧
    ∀ (fZ : Module.End ℤ S) (fQ : Module.End ℚ U),
      (∀ s : S, φ (fZ s) = fQ (φ s)) →
      ((LinearMap.det fZ : ℤ) : ℚ) = LinearMap.det fQ := by
  obtain rfl : instM = AddCommGroup.toIntModule S := Subsingleton.elim _ _
  let bS := Module.Free.chooseBasis ℤ S
  let ι := Module.Free.ChooseBasisIndex ℤ S
  let bQ_vec : ι → U := fun i => φ (bS i)
  have hlin : LinearIndependent ℚ bQ_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Kden : ℕ := ∏ i : ι, (c i).den
    have hKpos : 0 < Kden := Finset.prod_pos fun i _ => (c i).pos
    let cZ : ι → ℤ := fun i => (c i).num * ((Kden / (c i).den : ℕ) : ℤ)
    have hcZ_cast : ∀ i : ι, (cZ i : ℚ) = (Kden : ℚ) * c i := fun i => by
      have hdvd : (c i).den ∣ Kden := Finset.dvd_prod_of_mem (fun x => (c x).den) (Finset.mem_univ i)
      have hmul : ((Kden / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (Kden : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      simp only [cZ, Int.cast_mul, Int.cast_natCast]
      calc ((c i).num : ℚ) * ((Kden / (c i).den : ℕ) : ℚ)
          = ((c i).num : ℚ) * (((Kden / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) / ((c i).den : ℚ) := by
              field_simp [hden0]
        _ = ((c i).num : ℚ) * (Kden : ℚ) / ((c i).den : ℚ) := by rw [hmul]
        _ = (Kden : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
        _ = (Kden : ℚ) * c i := by rw [Rat.num_div_den]
    have hsumZ : ∑ i : ι, cZ i • bS i = 0 := by
      apply hφ_inj
      rw [map_zero, map_sum]
      have hval : ∑ i : ι, φ (cZ i • bS i) = ∑ i : ι, (cZ i : ℚ) • bQ_vec i :=
        Finset.sum_congr rfl fun i _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
      rw [hval]
      calc ∑ i : ι, (cZ i : ℚ) • bQ_vec i
          = (Kden : ℚ) • ∑ i : ι, c i • bQ_vec i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [hcZ_cast i, mul_smul]
        _ = 0 := by rw [hc, smul_zero]
    have hcz0 := (Fintype.linearIndependent_iff.mp bS.linearIndependent) cZ hsumZ
    intro i
    have h1 := hcZ_cast i
    rw [hcz0 i, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hKpos.ne')
  have hspan : Submodule.span ℚ (Set.range bQ_vec) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    obtain ⟨k, hk_pos, s, hs⟩ := hφ_full u
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hrep := bS.sum_repr s
    have hku : (k : ℚ) • u = ∑ i : ι, (bS.repr s i : ℚ) • bQ_vec i := by
      calc (k : ℚ) • u = φ s := hs.symm
        _ = φ (∑ i : ι, bS.repr s i • bS i) := by rw [hrep]
        _ = ∑ i : ι, φ (bS.repr s i • bS i) := map_sum φ _ _
        _ = ∑ i : ι, (bS.repr s i : ℚ) • bQ_vec i :=
            Finset.sum_congr rfl fun i _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
    have hu_eq : u = ∑ i : ι, ((bS.repr s i : ℚ) / (k : ℚ)) • bQ_vec i := by
      calc u = (k : ℚ)⁻¹ • ((k : ℚ) • u) := by rw [inv_smul_smul₀ hk0]
        _ = (k : ℚ)⁻¹ • ∑ i : ι, (bS.repr s i : ℚ) • bQ_vec i := by rw [hku]
        _ = ∑ i : ι, ((bS.repr s i : ℚ) / (k : ℚ)) • bQ_vec i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ : Module.Basis ι ℚ U := Module.Basis.mk hlin (le_of_eq hspan.symm)
  have hdim_eq : Module.finrank ℤ S = Module.finrank ℚ U := by
    rw [Module.finrank_eq_card_basis bS, Module.finrank_eq_card_basis bQ]
  refine ⟨hdim_eq, fun fZ fQ hf => ?_⟩
  rw [← LinearMap.det_toMatrix bS, ← LinearMap.det_toMatrix bQ]
  change (Int.castRingHom ℚ) (LinearMap.toMatrix bS bS fZ).det = (LinearMap.toMatrix bQ bQ fQ).det
  rw [RingHom.map_det (Int.castRingHom ℚ)]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  have hQ_vec : ∀ k, bQ k = bQ_vec k := fun k => Module.Basis.mk_apply hlin _ k
  have hZ_sum := bS.sum_repr (fZ (bS j))
  have hQ_sum := bQ.sum_repr (fQ (bQ j))
  have hrel : ∑ k : ι, ((LinearMap.toMatrix bS bS fZ k j : ℤ) : ℚ) • bQ k =
      ∑ k : ι, (LinearMap.toMatrix bQ bQ fQ k j) • bQ k := by
    have h1 : ∑ k : ι, ((LinearMap.toMatrix bS bS fZ k j : ℤ) : ℚ) • bQ k = φ (fZ (bS j)) := by
      rw [← hZ_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [LinearMap.toMatrix_apply, hQ_vec k, map_zsmul, Int.cast_smul_eq_zsmul]
    have h2 : ∑ k : ι, (LinearMap.toMatrix bQ bQ fQ k j) • bQ k = fQ (bQ j) := by
      simp [LinearMap.toMatrix_apply, hQ_sum]
    rw [h1, h2, hQ_vec j]
    exact hf (bS j)
  have hdiff : ∑ k : ι, (((LinearMap.toMatrix bS bS fZ k j : ℤ) : ℚ) -
      LinearMap.toMatrix bQ bQ fQ k j) • bQ k = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hrel, sub_self]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp bQ.linearIndependent) _ hdiff i)

/-- Helper: transport `det (1 - T|_{ker Σ T^i}) = p ^ m₁` from an abstract `ℚ`-vector space `W`
to a full-rank `ℤ`-lattice `S` without re-synthesizing `Sub` on nested submodules. -/
private theorem lattice_det_one_sub {S W : Type*}
    [AddCommGroup S] [Module ℤ S] [Module.Free ℤ S] [Module.Finite ℤ S]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (T : Module.End ℚ W) (p m₁ : ℕ)
    (hWq : ∀ x ∈ LinearMap.ker (∑ i ∈ Finset.range p, T ^ i),
      T x ∈ LinearMap.ker (∑ i ∈ Finset.range p, T ^ i))
    (hdet : LinearMap.det ((1 : Module.End ℚ ↥(LinearMap.ker (∑ i ∈ Finset.range p, T ^ i))) -
      T.restrict hWq) = (p : ℚ) ^ m₁)
    (φ : S →+ ↥(LinearMap.ker (∑ i ∈ Finset.range p, T ^ i)))
    (hφ_inj : Function.Injective φ)
    (hφ_full : ∀ u : ↥(LinearMap.ker (∑ i ∈ Finset.range p, T ^ i)),
      ∃ k : ℕ, 0 < k ∧ ∃ s : S, φ s = (k : ℚ) • u)
    (fZ : Module.End ℤ S)
    (hcompat : ∀ s : S, φ (fZ s) = φ s - T.restrict hWq (φ s)) :
    LinearMap.det fZ = (p : ℤ) ^ m₁ := by
  have h := (lattice_rank_det (S := S) (U := LinearMap.ker (∑ i ∈ Finset.range p, T ^ i))
    φ hφ_inj hφ_full).2 fZ (1 - T.restrict hWq) hcompat
  rw [hdet] at h
  exact_mod_cast h

/-- Helper: canonical orbit representative `rep : V → V` for a prime-order permutation `σ^p = 1`. -/
private theorem prime_perm_orbit_rep {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1) :
    ∃ rep : V → V,
      (∀ u, rep (σ u) = rep u) ∧
      (∀ k u, rep ((σ ^ k) u) = rep u) ∧
      (∀ u, ∃ i < p, (σ ^ i) u = rep u) ∧
      (∀ u, ∃ j < p, (σ ^ j) (rep u) = u) := by
  let orb : V → Finset V := fun u => (Finset.range p).image (fun i => (σ ^ i) u)
  have horb_self : ∀ u, u ∈ orb u := fun u =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.out.pos, rfl⟩
  have horb_step : ∀ u, orb (σ u) = orb u := by
    intro u; ext y
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(i + 1) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ]
      have hdiv : i + 1 = p * ((i + 1) / p) + (i + 1) % p := (Nat.div_add_mod (i + 1) p).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, hσp, one_pow, one_mul]
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨p - 1, by have := hp.out.pos; omega, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.out.pos, hσp]; rfl
      · refine ⟨i - 1, by omega, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have horb_pow : ∀ k u, orb ((σ ^ k) u) = orb u := fun k u => by
    induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, horb_step, ihk]
  let repOf : ∀ (O : Finset V), O.Nonempty → V := fun _ h => Classical.choose h
  let rep : V → V := fun u => repOf (orb u) ⟨u, horb_self u⟩
  have hrep_in : ∀ u, rep u ∈ orb u := fun u => Classical.choose_spec (⟨u, horb_self u⟩ : (orb u).Nonempty)
  have hrep_step : ∀ u, rep (σ u) = rep u := fun u => by
    dsimp only [rep]
    have h := horb_step u
    simp only [h]
  have hrep_pow : ∀ k u, rep ((σ ^ k) u) = rep u := fun k u => by
    induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, hrep_step, ihk]
  have hrep_orb : ∀ u, orb (rep u) = orb u := fun u => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hrep_in u)
    rw [← hi, horb_pow i u]
  refine ⟨rep, hrep_step, hrep_pow, fun u => ?_, fun u => ?_⟩
  · obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp (hrep_in u)
    exact ⟨i, Finset.mem_range.mp hi, hiu⟩
  · have hu : u ∈ orb (rep u) := hrep_orb u ▸ horb_self u
    obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hu
    exact ⟨j, Finset.mem_range.mp hj, hju⟩

/-- Helper: exactness `ker(normZ) = range(1 - gZ)` on `V → ℤ` for prime-order `σ^p = 1`. -/
private theorem prime_perm_ker_norm_eq_range_delta {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1)
    (v : V → ℤ) (hv : ∀ u, ∑ i ∈ Finset.range p, v ((σ ^ i) u) = 0) :
    ∃ w : V → ℤ, ∀ u, w u - w (σ u) = v u := by
  obtain ⟨rep, hrep_step, _, _, hidx_ex⟩ := prime_perm_orbit_rep σ hσp
  let idx : V → ℕ := fun u => (hidx_ex u).choose
  have hidx_lt : ∀ u, idx u < p := fun u => (hidx_ex u).choose_spec.1
  have hidx_eq : ∀ u, (σ ^ idx u) (rep u) = u := fun u => (hidx_ex u).choose_spec.2
  let w : V → ℤ := fun u => - ∑ t ∈ Finset.range (idx u), v ((σ ^ t) (rep u))
  refine ⟨w, fun u => ?_⟩
  by_cases hfix : σ (rep u) = rep u
  · have hpow_fix : ∀ k, (σ ^ k) (rep u) = rep u := fun k => by
      induction k with
      | zero => rfl
      | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
    have hu_eq : u = rep u := (hidx_eq u).symm.trans (hpow_fix (idx u))
    have hσu_eq : σ u = u := by rw [hu_eq, hfix]
    rw [hσu_eq, sub_self]
    have hv0 := hv u
    have hterm : ∀ i ∈ Finset.range p, v ((σ ^ i) u) = v u := fun i _ => by
      rw [hu_eq, hpow_fix i]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv0
    have := (mul_eq_zero.mp hv0).resolve_left (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact this.symm
  · have hrep_s : rep (σ u) = rep u := hrep_step u
    have hidx_succ : idx (σ u) = (idx u + 1) % p := by
      have h1 : (σ ^ idx (σ u)) (rep u) = (σ ^ ((idx u + 1) % p)) (rep u) := by
        rw [← hrep_s, hidx_eq (σ u), hrep_s]
        have h2 : σ u = (σ ^ (idx u + 1)) (rep u) := by
          rw [pow_succ', Equiv.Perm.mul_apply, hidx_eq u]
        rw [h2]
        have hdiv : idx u + 1 = p * ((idx u + 1) / p) + (idx u + 1) % p :=
          (Nat.div_add_mod (idx u + 1) p).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, hσp, one_pow, one_mul]
      exact prime_perm_orbit_inj hσp hfix (hidx_lt (σ u)) (Nat.mod_lt _ hp.out.pos) h1
    simp only [w, hrep_s, hidx_succ]
    by_cases hlast : idx u + 1 = p
    · rw [hlast, Nat.mod_self, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero]
      have hsum0 := hv (rep u)
      rw [← hlast, Finset.sum_range_succ, hidx_eq u] at hsum0
      linarith
    · have hlt : idx u + 1 < p := by have := hidx_lt u; omega
      rw [Nat.mod_eq_of_lt hlt, Finset.sum_range_succ, hidx_eq u]
      ring

/-- Helper: any `σ`-invariant `ZMod p`-valued function sums to `0` over the non-fixed points of
a prime-order permutation `σ ^ p = 1`. -/
private theorem prime_perm_nonfix_sum_mod_p {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1)
    (gval : V → ZMod p) (hinv : ∀ y, gval (σ y) = gval y) :
    ∑ y ∈ Finset.univ.filter (fun y : V => σ y ≠ y), gval y = 0 := by
  have hgval_pow : ∀ k y, gval ((σ ^ k) y) = gval y := fun k y => by
    induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ihk]
  let Snf := Finset.univ.filter (fun y : V => σ y ≠ y)
  let orb : V → Finset V := fun y => (Finset.range p).image (fun i => (σ ^ i) y)
  have hfib_card : ∀ y ∈ Snf, (Snf.filter (fun z => orb z = orb y)).card = p := by
    intro y hy
    have hfy : σ y ≠ y := (Finset.mem_filter.mp hy).2
    have heq : Snf.filter (fun z => orb z = orb y) = orb y := by
      ext z
      simp only [Finset.mem_filter, Snf, Finset.mem_univ, true_and, orb, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨_, hEq⟩
        have hz_in : z ∈ (Finset.range p).image (fun i => (σ ^ i) z) :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.out.pos, rfl⟩
        rw [hEq] at hz_in
        obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp hz_in
        exact ⟨i, Finset.mem_range.mp hi, hzi⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨fun h => ?_, ?_⟩
        · have h1 : (σ ^ i) (σ y) = (σ ^ i) y := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact h
          exact hfy ((σ ^ i).injective h1)
        · ext w; simp only [Finset.mem_image, Finset.mem_range]; constructor
          · rintro ⟨j, hj, rfl⟩
            refine ⟨(j + i) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hdiv : j + i = p * ((j + i) / p) + (j + i) % p := (Nat.div_add_mod _ _).symm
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
    have hinj : Set.InjOn (fun i => (σ ^ i) y) ↑(Finset.range p) := fun i hi j hj h =>
      prime_perm_orbit_inj hσp hfy (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := Snf.image orb)
    (fun y hy => Finset.mem_image_of_mem orb hy)]
  refine Finset.sum_eq_zero fun O hO => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
  have hconst_O : ∀ z ∈ Snf.filter (fun z => orb z = orb y), gval z = gval y := by
    intro z hz
    have hEq : orb z = orb y := (Finset.mem_filter.mp hz).2
    have hz_in : z ∈ orb y := hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.out.pos, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_in
    exact hgval_pow i y
  rw [Finset.sum_congr rfl hconst_O, Finset.sum_const, hfib_card y hy, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

/-- **Pure-`ℤ` Lattice Proof of Prime-Order Brauer Trace–Rank Theorem (Ishida):**
Let `σ : Equiv.Perm V` have prime order dividing `p` (`σ ^ p = 1`, `p` prime), let
`E : Matrix V V ℚ` be an idempotent (`E * E = E`) commuting with `σ` (`∀ u v, E (σ u) (σ v) = E u v`),
and suppose `E` is `ℤ_p`-integral with integer numerator `N : Matrix V V ℤ` and denominator `D > 0`
coprime to `p` (`D * E = N`, `¬ p ∣ D`). Then
`tr(P_σ * E) = rank_{𝔽_p}(N[Fix(σ)] mod p)`. -/
theorem prime_order_brauer_trace_rank_core {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1)
    (E : Matrix V V ℚ) (hE_sq : E * E = E)
    (hE_comm : ∀ u v, E (σ u) (σ v) = E u v)
    (D : ℕ) (hD_pos : 0 < D) (hDp : ¬ p ∣ D)
    (N : Matrix V V ℤ) (hEN : ∀ u v, (D : ℚ) * E u v = (N u v : ℚ)) :
    (permMat σ * E).trace =
      (Matrix.rank (Matrix.of fun (u v : { x : V // σ x = x }) => (N u.1 v.1 : ZMod p)) : ℚ) := by
  classical
  have hDq0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hDz0 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD_pos.ne'
  -- Matrix commutation `permMat σ * E = E * permMat σ`, `N * N = D • N`, and `N (σ u) (σ v) = N u v`.
  have hN_comm_entry : ∀ u v, N (σ u) (σ v) = N u v := fun u v => by
    have h1 := hEN (σ u) (σ v)
    have h2 := hEN u v
    rw [hE_comm u v] at h1
    exact_mod_cast h1.symm.trans h2
  have hN_sq : N * N = (D : ℤ) • N := by
    ext u v
    have hq : ((N * N) u v : ℚ) = (((D : ℤ) • N) u v : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast]
      have hterm : ∀ x : V, (N u x : ℚ) * (N x v : ℚ) = (D : ℚ) * (D : ℚ) * (E u x * E x v) := fun x => by
        rw [← hEN u x, ← hEN x v]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hEuv : (∑ x : V, E u x * E x v) = E u v := by
        have := congrFun (congrFun hE_sq u) v
        simpa [Matrix.mul_apply] using this
      rw [hEuv, mul_assoc, hEN u v]
    exact_mod_cast hq
  have hP_comm_E : permMat σ * E = E * permMat σ := by
    ext u v
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
    have h1 : (∑ x : V, (if σ u = x then (1 : ℚ) else 0) * E x v) = E (σ u) v := by simp
    have h2 : (∑ x : V, E u x * (if σ x = v then (1 : ℚ) else 0)) = E u (σ.symm v) := by
      rw [Finset.sum_eq_single (σ.symm v)]
      · simp
      · intro x _ hne
        have hgx : σ x ≠ v := fun h => hne (by rw [← h, σ.symm_apply_apply])
        simp [hgx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    have := hE_comm u (σ.symm v)
    simpa using this
  -- Rational eigenspace `VE = range E.toLin'` and `T = (permMat σ).toLin'|_{VE}`.
  let VE := LinearMap.range E.toLin'
  have hVE_inv : ∀ v ∈ VE, (permMat σ).toLin' v ∈ VE := by
    rintro v ⟨w, rfl⟩
    refine ⟨(permMat σ).toLin' w, ?_⟩
    calc E.toLin' ((permMat σ).toLin' w) = (E.toLin'.comp (permMat σ).toLin') w := rfl
      _ = (E * permMat σ).toLin' w := by rw [← Matrix.toLin'_mul]
      _ = (permMat σ * E).toLin' w := by rw [hP_comm_E]
      _ = (permMat σ).toLin' (E.toLin' w) := by rw [Matrix.toLin'_mul]; rfl
  let TQ : Module.End ℚ VE := (permMat σ).toLin'.restrict hVE_inv
  have hTQp : TQ ^ p = 1 := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    have hpow : ∀ k (y : VE), (((TQ ^ k) y : VE) : V → ℚ) = ((permMat σ) ^ k).toLin' (y : V → ℚ) := by
      intro k y; induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.toLin'_mul, LinearMap.comp_apply]
        exact congrArg (permMat σ).toLin' ihk
    rw [hpow p ⟨v, hv⟩, ← permMat_pow, hσp, permMat_one]; simp
  obtain ⟨m₀, m₁, hm₀_dim, hm₁_dim, hTQ_tr, hTQ_det, _⟩ :=
    prime_order_splitting_data TQ hTQp
  have htr_main : (permMat σ * E).trace = (m₀ : ℚ) - (m₁ : ℚ) := by
    rw [trace_mul_idemp_eq_trace_restrict hE_sq hP_comm_E, hTQ_tr]
  -- Define the `ℤ`-module `M0 = V → ℤ`, the permutation map `gZ`, `normZ`, `deltaZ`,
  -- and the saturated `ℤ`-lattice `L0 = {v : V → ℤ | N *ᵥ v = D • v}`.
  let gZ : Module.End ℤ (V → ℤ) := {
    toFun := fun v u => v (σ u)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hgZ_pow : ∀ k (v : V → ℤ) u, (gZ ^ k) v u = v ((σ ^ k) u) := by
    intro k
    induction k with
    | zero => intro v u; rfl
    | succ k ih =>
      intro v u
      rw [pow_succ', Module.End.mul_apply]
      change (gZ ^ k) v (σ u) = v ((σ ^ (k + 1)) u)
      rw [ih v (σ u), ← Equiv.Perm.mul_apply, ← pow_succ]
  have hgZp : gZ ^ p = 1 := by
    apply LinearMap.ext; intro v; ext u; rw [hgZ_pow, hσp]; rfl
  have hgZ_comm_N : gZ ∘ₗ N.mulVecLin = N.mulVecLin ∘ₗ gZ := by
    apply LinearMap.ext; intro v; ext u
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, gZ,
      LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ x : V, N (σ u) x * v x
        = ∑ x : V, N (σ u) (σ x) * v (σ x) :=
          (Equiv.sum_comp σ (fun x => N (σ u) x * v x)).symm
      _ = ∑ x : V, N u x * v (σ x) := by
          refine Finset.sum_congr rfl fun x _ => by rw [hN_comm_entry u x]
  let normZ : Module.End ℤ (V → ℤ) := ∑ i ∈ Finset.range p, gZ ^ i
  let deltaZ : Module.End ℤ (V → ℤ) := 1 - gZ
  have htele : ∑ i ∈ Finset.range p, gZ ^ i - ∑ i ∈ Finset.range p, gZ ^ (i + 1) = 0 := by
    have hsub := Finset.sum_range_sub (fun i => gZ ^ i) p
    rw [hgZp, pow_zero, sub_self] at hsub
    rw [← Finset.sum_sub_distrib]
    have hneg : ∑ i ∈ Finset.range p, (gZ ^ i - gZ ^ (i + 1)) =
        -(∑ i ∈ Finset.range p, (gZ ^ (i + 1) - gZ ^ i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by abel
    rw [hneg, hsub, neg_zero]
  have hnorm_delta : normZ * deltaZ = 0 := by
    change (∑ i ∈ Finset.range p, gZ ^ i) * (1 - gZ) = 0
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hshift : ∑ i ∈ Finset.range p, gZ ^ i * gZ = ∑ i ∈ Finset.range p, gZ ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ gZ i).symm
    rw [hshift]
    exact htele
  have hdelta_norm : deltaZ * normZ = 0 := by
    change (1 - gZ) * (∑ i ∈ Finset.range p, gZ ^ i) = 0
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range p, gZ * gZ ^ i = ∑ i ∈ Finset.range p, gZ ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ' gZ i).symm
    rw [hshift]
    exact htele
  have hnorm_comm_N : normZ ∘ₗ N.mulVecLin = N.mulVecLin ∘ₗ normZ := by
    have hpow_comm : ∀ k, (gZ ^ k) ∘ₗ N.mulVecLin = N.mulVecLin ∘ₗ (gZ ^ k) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        apply LinearMap.ext; intro v; ext u
        have h1 : ((gZ ^ (k + 1)) ∘ₗ N.mulVecLin) v = gZ (((gZ ^ k) ∘ₗ N.mulVecLin) v) := by
          rw [pow_succ']; rfl
        rw [h1, ih]
        change (gZ ∘ₗ N.mulVecLin) ((gZ ^ k) v) u = (N.mulVecLin ∘ₗ gZ ^ (k + 1)) v u
        rw [hgZ_comm_N]
        change N.mulVecLin ((gZ * gZ ^ k) v) u = N.mulVecLin ((gZ ^ (k + 1)) v) u
        rw [← pow_succ']
    apply LinearMap.ext; intro v; ext u
    simp only [normZ, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => by
      have := congrArg (fun f => f v u) (hpow_comm i)
      exact this
  have hdelta_comm_N : deltaZ ∘ₗ N.mulVecLin = N.mulVecLin ∘ₗ deltaZ := by
    apply LinearMap.ext; intro v; ext u
    simp only [deltaZ, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      Pi.sub_apply]
    have := congrArg (fun f => f v u) hgZ_comm_N
    simp only [LinearMap.comp_apply] at this
    rw [this]
  let L0 : Submodule ℤ (V → ℤ) := LinearMap.ker (N.mulVecLin - (D : ℤ) • LinearMap.id)
  have hmem_L0 : ∀ v : V → ℤ, v ∈ L0 ↔ N.mulVecLin v = (D : ℤ) • v := fun v => by
    simp [L0, LinearMap.mem_ker, sub_eq_zero]
  have hN_into_L0 : ∀ w : V → ℤ, N.mulVecLin w ∈ L0 := by
    intro w
    rw [hmem_L0]
    have hmul_N : N.mulVecLin (N.mulVecLin w) = (N * N).mulVecLin w := by
      simp [Matrix.mulVec_mulVec]
    rw [hmul_N, hN_sq]
    ext u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have hL0_inv : ∀ v ∈ L0, gZ v ∈ L0 := by
    intro v hv
    rw [hmem_L0] at hv ⊢
    have := congrArg (fun f => f v) hgZ_comm_N
    simp only [LinearMap.comp_apply] at this
    rw [← this, hv, map_smul]
  let gL : Module.End ℤ L0 := gZ.restrict hL0_inv
  let normL : Module.End ℤ L0 := ∑ i ∈ Finset.range p, gL ^ i
  let deltaL : Module.End ℤ L0 := 1 - gL
  have hnormL_coe : ∀ v : L0, ((normL v : L0) : V → ℤ) = normZ (v : V → ℤ) := by
    intro v
    have hpowL : ∀ i : ℕ, (((gL ^ i) v : L0) : V → ℤ) = (gZ ^ i) (v : V → ℤ) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ihi =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg gZ ihi
    simp only [normL, normZ, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => hpowL i
  have hdeltaL_coe : ∀ v : L0, ((deltaL v : L0) : V → ℤ) = deltaZ (v : V → ℤ) := fun _ => rfl
  let Lfix : Submodule ℤ L0 := LinearMap.ker deltaL
  let K0 : Submodule ℤ L0 := LinearMap.ker normL
  -- Connect `ℤ`-ranks of `Lfix` and `K0` and `det(deltaL|_{K0})` to `ℚ`-spaces `VE^g` and `ker(norm|_VE)`!
  -- Every saturated submodule `S ≤ V → ℤ` has `finrank ℤ S = finrank ℚ (span_ℚ S)`.
  let castQ : (V → ℤ) →ₗ[ℤ] (V → ℚ) := {
    toFun := fun v u => (v u : ℚ)
    map_add' := fun _ _ => by ext u; simp
    map_smul' := fun _ _ => by ext u; simp
  }
  have hcastQ_inj : Function.Injective castQ := fun v₁ v₂ h => by
    ext u
    have hu : (v₁ u : ℚ) = (v₂ u : ℚ) := congrFun h u
    exact_mod_cast hu
  have hcastQ_gZ : ∀ v : V → ℤ, castQ (gZ v) = (permMat σ).toLin' (castQ v) := by
    intro v; ext u
    simp only [castQ, gZ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, permMat, Matrix.of_apply]
    simp
  have hcastQ_L0 : ∀ v : V → ℤ, v ∈ L0 ↔ castQ v ∈ VE := by
    intro v
    constructor
    · intro hv
      rw [hmem_L0] at hv
      refine ⟨castQ v, ?_⟩
      ext u
      have hvu := congrFun hv u
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hvu
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, castQ,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∑ x : V, E u x * (v x : ℚ) =
          (1 / (D : ℚ)) * (∑ x : V, (N u x : ℚ) * (v x : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hEN u x]; field_simp [hDq0]
      rw [hsum]
      have hqv : (∑ x : V, (N u x : ℚ) * (v x : ℚ)) = (D : ℚ) * (v u : ℚ) := by
        exact_mod_cast hvu
      rw [hqv]; field_simp [hDq0]
    · rintro ⟨w, hw⟩
      rw [hmem_L0]
      have hEv : E.toLin' (castQ v) = castQ v := by
        rw [← hw]
        change (E.toLin'.comp E.toLin') w = E.toLin' w
        rw [← Matrix.toLin'_mul, hE_sq]
      ext u
      have hqu := congrFun hEv u
      have hq : ((N.mulVecLin v) u : ℚ) = (((D : ℤ) • v) u : ℚ) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
          Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
        have hterm : ∀ x : V, (N u x : ℚ) * (v x : ℚ) = (D : ℚ) * (E u x * (v x : ℚ)) := fun x => by
          rw [← hEN u x]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, castQ] using congrArg ((D : ℚ) * ·) hqu
      exact_mod_cast hq
  -- Helper: any rational vector `w : V → ℚ` has a positive integer multiple `k • w` in `range castQ`.
  have hclear_denom : ∀ w : V → ℚ, ∃ k : ℕ, 0 < k ∧ ∃ v : V → ℤ, castQ v = (k : ℚ) • w := by
    intro w
    let k : ℕ := ∏ u : V, (w u).den
    have hk : 0 < k := Finset.prod_pos fun u _ => (w u).pos
    refine ⟨k, hk, fun u => (w u).num * ((k / (w u).den : ℕ) : ℤ), ?_⟩
    ext u
    have hdvd : (w u).den ∣ k := Finset.dvd_prod_of_mem (fun x => (w x).den) (Finset.mem_univ u)
    have hmul : ((k / (w u).den : ℕ) : ℚ) * ((w u).den : ℚ) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [castQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast]
    have hden0 : ((w u).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w u).den_nz
    calc ((w u).num : ℚ) * ((k / (w u).den : ℕ) : ℚ)
        = ((w u).num : ℚ) * (((k / (w u).den : ℕ) : ℚ) * ((w u).den : ℚ)) / ((w u).den : ℚ) := by
            field_simp [hden0]
      _ = ((w u).num : ℚ) * (k : ℚ) / ((w u).den : ℚ) := by rw [hmul]
      _ = (k : ℚ) * (((w u).num : ℚ) / ((w u).den : ℚ)) := by ring
      _ = (k : ℚ) * w u := by rw [Rat.num_div_den]
  -- Apply `lattice_rank_det` to `Lfix` and `K0`.
  have hLfix_match : ∀ v : L0, v ∈ Lfix ↔
      (⟨castQ v.1, (hcastQ_L0 v.1).mp v.2⟩ : VE) ∈ LinearMap.ker (TQ - 1) := by
    intro v
    simp only [Lfix, LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro hv
      ext u
      have h0 := congrFun hv u
      have hq := hcastQ_gZ v.1
      change ((permMat σ).toLin' (castQ v.1) - castQ v.1) u = 0
      rw [← hq, Pi.sub_apply, sub_eq_zero]
      exact congrArg (fun z : ℤ => (z : ℚ)) (sub_eq_zero.mp h0).symm
    · intro hv
      apply hcastQ_inj; rw [map_zero]
      have h0 : (permMat σ).toLin' (castQ v.1) - castQ v.1 = 0 := hv
      rw [← hcastQ_gZ] at h0
      have h1 : castQ (deltaL v).1 = castQ v.1 - castQ (gZ v.1) := by
        change castQ (v.1 - gZ v.1) = _; rw [map_sub]
      rw [h1, sub_eq_zero]
      exact (sub_eq_zero.mp h0).symm
  have hLfix_rank : Module.finrank ℤ Lfix = m₀ := by
    let φ1 : Lfix →+ LinearMap.ker (TQ - 1) := {
      toFun := fun v => ⟨⟨castQ v.1.1, (hcastQ_L0 v.1.1).mp v.1.2⟩, (hLfix_match v.1).mp v.2⟩
      map_zero' := by apply Subtype.ext; apply Subtype.ext; exact map_zero castQ
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; exact map_add castQ _ _
    }
    have hφ1_inj : Function.Injective φ1 := fun a b h => by
      apply Subtype.ext; apply Subtype.ext; exact hcastQ_inj (congrArg (fun x => x.1.1) h)
    have hφ1_full : ∀ u : LinearMap.ker (TQ - 1), ∃ k : ℕ, 0 < k ∧ ∃ s : Lfix, φ1 s = (k : ℚ) • u := by
      intro u
      obtain ⟨k, hk_pos, v, hv⟩ := hclear_denom u.1.1
      have hvL0 : v ∈ L0 := (hcastQ_L0 v).mpr (by rw [hv]; exact VE.smul_mem (k : ℚ) u.1.2)
      have hvFix : (⟨v, hvL0⟩ : L0) ∈ Lfix := (hLfix_match ⟨v, hvL0⟩).mpr (by
        have heq : (⟨castQ v, (hcastQ_L0 v).mp hvL0⟩ : VE) = (k : ℚ) • u.1 := Subtype.ext hv
        rw [heq]; exact (LinearMap.ker (TQ - 1)).smul_mem (k : ℚ) u.2)
      exact ⟨k, hk_pos, ⟨⟨v, hvL0⟩, hvFix⟩, Subtype.ext (Subtype.ext hv)⟩
    rw [(lattice_rank_det (S := Lfix) (U := LinearMap.ker (TQ - 1)) φ1 hφ1_inj hφ1_full).1, hm₀_dim]
  have hK0_inv : ∀ v ∈ K0, deltaL v ∈ K0 := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply Subtype.ext
    rw [hnormL_coe, hdeltaL_coe]
    have := congrArg (fun f => f v.1) hnorm_delta
    exact this
  have hK0_match : ∀ v : L0, v ∈ K0 ↔
      (⟨castQ v.1, (hcastQ_L0 v.1).mp v.2⟩ : VE) ∈ LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i) := by
    intro v
    have hpow_cast : ∀ i : ℕ, (((TQ ^ i) ⟨castQ v.1, (hcastQ_L0 v.1).mp v.2⟩ : VE) : V → ℚ) =
        castQ ((gZ ^ i) v.1) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ihi =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change (permMat σ).toLin' (((TQ ^ i) _ : VE) : V → ℚ) = _
        rw [ihi, ← hcastQ_gZ]
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      apply Subtype.ext
      have h0 : normZ v.1 = 0 := by
        rw [← hnormL_coe v, hv]; rfl
      have hsum : (((∑ i ∈ Finset.range p, TQ ^ i) ⟨castQ v.1, (hcastQ_L0 v.1).mp v.2⟩ : VE) : V → ℚ) =
          castQ (normZ v.1) := by
        simp only [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, normZ, map_sum]
        refine Finset.sum_congr rfl fun i _ => hpow_cast i
      rw [hsum, h0, map_zero]; rfl
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      apply Subtype.ext
      rw [hnormL_coe]
      apply hcastQ_inj; rw [ZeroMemClass.coe_zero, map_zero]
      have hsum : (((∑ i ∈ Finset.range p, TQ ^ i) ⟨castQ v.1, (hcastQ_L0 v.1).mp v.2⟩ : VE) : V → ℚ) =
          castQ (normZ v.1) := by
        simp only [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, normZ, map_sum]
        refine Finset.sum_congr rfl fun i _ => hpow_cast i
      rw [← hsum, hv]; rfl
  have hK0_det : LinearMap.det (deltaL.restrict hK0_inv) = (p : ℤ) ^ m₁ := by
    have hWq_inv : ∀ x ∈ LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i),
        TQ x ∈ LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm : (∑ i ∈ Finset.range p, TQ ^ i) * TQ = TQ * (∑ i ∈ Finset.range p, TQ ^ i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← pow_succ, ← pow_succ']
      calc (∑ i ∈ Finset.range p, TQ ^ i) (TQ x)
          = (TQ * ∑ i ∈ Finset.range p, TQ ^ i) x := by rw [← hcomm]; rfl
        _ = 0 := by rw [Module.End.mul_apply, hx, map_zero]
    let φ2 : K0 →+ LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i) := {
      toFun := fun v => ⟨⟨castQ v.1.1, (hcastQ_L0 v.1.1).mp v.1.2⟩, (hK0_match v.1).mp v.2⟩
      map_zero' := by apply Subtype.ext; apply Subtype.ext; exact map_zero castQ
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; exact map_add castQ _ _
    }
    have hφ2_inj : Function.Injective φ2 := fun a b h => by
      apply Subtype.ext; apply Subtype.ext; exact hcastQ_inj (congrArg (fun x => x.1.1) h)
    have hφ2_full : ∀ u : LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i),
        ∃ k : ℕ, 0 < k ∧ ∃ s : K0, φ2 s = (k : ℚ) • u := by
      intro u
      obtain ⟨k, hk_pos, v, hv⟩ := hclear_denom u.1.1
      have hvL0 : v ∈ L0 := (hcastQ_L0 v).mpr (by rw [hv]; exact VE.smul_mem (k : ℚ) u.1.2)
      have hvK0 : (⟨v, hvL0⟩ : L0) ∈ K0 := (hK0_match ⟨v, hvL0⟩).mpr (by
        have heq : (⟨castQ v, (hcastQ_L0 v).mp hvL0⟩ : VE) = (k : ℚ) • u.1 := Subtype.ext hv
        rw [heq]; exact (LinearMap.ker (∑ i ∈ Finset.range p, TQ ^ i)).smul_mem (k : ℚ) u.2)
      exact ⟨k, hk_pos, ⟨⟨v, hvL0⟩, hvK0⟩, Subtype.ext (Subtype.ext hv)⟩
    exact lattice_det_one_sub TQ p m₁ hWq_inv hTQ_det φ2 hφ2_inj hφ2_full
      (deltaL.restrict hK0_inv) fun v => by
        apply Subtype.ext; apply Subtype.ext
        simp only [φ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.restrict_apply,
          Submodule.coe_sub, hdeltaL_coe]
        change castQ (v.1.1 - gZ v.1.1) = castQ v.1.1 - (permMat σ).toLin' (castQ v.1.1)
        rw [map_sub, hcastQ_gZ]
  -- STEP A: `Nat.card (K0 ⧸ range (deltaL|_{K0})) = p ^ m₁`.
  have hdeltaK_inj : Function.Injective (deltaL.restrict hK0_inv) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvfix : deltaL v.1 = 0 := congrArg Subtype.val hv
    have hg_fix : gL v.1 = v.1 := (sub_eq_zero.mp hvfix).symm
    have hpow_fix : ∀ i, (gL ^ i) v.1 = v.1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ihi => rw [pow_succ', Module.End.mul_apply, ihi, hg_fix]
    have hnorm0 : normL v.1 = 0 := LinearMap.mem_ker.mp v.2
    have hnorm_p : normL v.1 = (p : ℤ) • v.1 := by
      simp only [normL, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl (fun i _ => hpow_fix i), Finset.sum_const, Finset.card_range,
        ← natCast_zsmul]
    rw [hnorm_p] at hnorm0
    have h0 : v.1 = 0 := (smul_eq_zero.mp hnorm0).resolve_left (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    exact Subtype.ext h0
  let RdeltaK : Submodule ℤ K0 := LinearMap.range (deltaL.restrict hK0_inv)
  have hcard_K0_deltaK : Nat.card (K0 ⧸ RdeltaK) = p ^ m₁ := by
    let eK : K0 ≃ₗ[ℤ] RdeltaK := LinearEquiv.ofInjective _ hdeltaK_inj
    have hdet := Submodule.natAbs_det_equiv RdeltaK eK.toAddEquiv
    have hcomp : RdeltaK.subtype ∘ₗ AddMonoidHom.toIntLinearMap (eK.toAddEquiv : K0 →+ RdeltaK) =
        deltaL.restrict hK0_inv := by ext x; rfl
    rw [hcomp, hK0_det, Int.natAbs_pow, Int.natAbs_natCast] at hdet
    exact hdet.symm
  -- STEP B: Exactness on `V → ℤ` (`ker normZ = range deltaZ`) and hence `deltaL(L0) = K0`!
  have hker_normZ_eq_range_deltaZ : ∀ v : V → ℤ, normZ v = 0 → ∃ w : V → ℤ, deltaZ w = v := by
    intro v hv
    have hv_sum : ∀ u, ∑ i ∈ Finset.range p, v ((σ ^ i) u) = 0 := fun u => by
      have h0 := congrFun hv u
      simp only [normZ, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply] at h0
      simpa [hgZ_pow] using h0
    obtain ⟨w, hw⟩ := prime_perm_ker_norm_eq_range_delta σ hσp v hv_sum
    exact ⟨w, by ext u; exact hw u⟩
  -- Deduce `deltaL` surjects `L0 → K0`!
  have hdeltaL_mem_K0 : ∀ v : L0, deltaL v ∈ K0 := by
    intro v; rw [LinearMap.mem_ker]; apply Subtype.ext
    rw [hnormL_coe, hdeltaL_coe]
    exact congrArg (fun f => f v.1) hnorm_delta
  have hdeltaL_surj_K0 : ∀ v : K0, ∃ u : L0, deltaL u = v.1 := by
    intro v
    have hD_in : ∃ u : L0, deltaL u = (D : ℤ) • v.1 := by
      have hv_norm0 : normZ v.1.1 = 0 := by rw [← hnormL_coe v.1, LinearMap.mem_ker.mp v.2]; rfl
      obtain ⟨w, hw⟩ := hker_normZ_eq_range_deltaZ v.1.1 hv_norm0
      refine ⟨⟨N.mulVecLin w, hN_into_L0 w⟩, ?_⟩
      apply Subtype.ext
      change deltaZ (N.mulVecLin w) = (D : ℤ) • v.1.1
      have hcomm := congrArg (fun f => f w) hdelta_comm_N
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hw]
      exact (hmem_L0 v.1.1).mp v.1.2
    have hpm_in : ∃ u : L0, deltaL u = ((p ^ m₁ : ℕ) : ℤ) • v.1 := by
      have hq0 : (p ^ m₁ : ℕ) • RdeltaK.mkQ v = 0 := by
        rw [← hcard_K0_deltaK]
        exact card_nsmul_eq_zero'
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0
      obtain ⟨y, hy⟩ := hq0
      refine ⟨y.1, ?_⟩
      have hval := congrArg Subtype.val hy
      rw [natCast_zsmul]; exact hval
    have hcop_D : Nat.Coprime D (p ^ m₁) :=
      ((hp.out.coprime_iff_not_dvd.mpr hDp).symm).pow_right m₁
    obtain ⟨u₁, hu₁⟩ := hD_in
    obtain ⟨u₂, hu₂⟩ := hpm_in
    let a : ℤ := Nat.gcdA D (p ^ m₁)
    let b : ℤ := Nat.gcdB D (p ^ m₁)
    have hbez : (D : ℤ) * a + ((p ^ m₁ : ℕ) : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab D (p ^ m₁)
      rw [hcop_D.gcd_eq_one] at h
      exact h.symm
    refine ⟨a • u₁ + b • u₂, ?_⟩
    rw [map_add, map_smul, map_smul, hu₁, hu₂, smul_smul, smul_smul, ← add_smul,
      mul_comm a (D : ℤ), mul_comm b ((p ^ m₁ : ℕ) : ℤ), hbez, one_smul]
  -- STEP C: Equate `Nat.card (L0 ⧸ (Lfix ⊔ K0))` via `deltaL` and `normL`!
  let dMap : L0 →ₗ[ℤ] K0 := LinearMap.codRestrict K0 deltaL hdeltaL_mem_K0
  have hdMap_surj : Function.Surjective dMap := fun v => by
    obtain ⟨u, hu⟩ := hdeltaL_surj_K0 v
    exact ⟨u, Subtype.ext hu⟩
  let dQuot : L0 →ₗ[ℤ] (K0 ⧸ RdeltaK) := RdeltaK.mkQ ∘ₗ dMap
  have hdQuot_surj : Function.Surjective dQuot := (Submodule.mkQ_surjective RdeltaK).comp hdMap_surj
  have hdQuot_ker : LinearMap.ker dQuot = Lfix ⊔ K0 := by
    ext x
    simp only [dQuot, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, RdeltaK, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      have hdiff : deltaL (x - y.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (congrArg Subtype.val hy).symm
      have hx_eq : x = (x - y.1) + y.1 := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hdiff y.2
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      change deltaL b = deltaL (a + b)
      rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
  have hcard_mid_1 : Nat.card (L0 ⧸ (Lfix ⊔ K0)) = p ^ m₁ := by
    rw [← hdQuot_ker]
    exact (Nat.card_congr (dQuot.quotKerEquivOfSurjective hdQuot_surj).toEquiv).trans hcard_K0_deltaK
  have hnormL_mem_Lfix : ∀ v : L0, normL v ∈ Lfix := by
    intro v; rw [LinearMap.mem_ker]; apply Subtype.ext
    rw [hdeltaL_coe, hnormL_coe]
    exact congrArg (fun f => f v.1) hdelta_norm
  let nMap : L0 →ₗ[ℤ] Lfix := LinearMap.codRestrict Lfix normL hnormL_mem_Lfix
  let RnormL : Submodule ℤ Lfix := LinearMap.range nMap
  let pLfix : Submodule ℤ Lfix := LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := Lfix))
  have hnorm_on_fix : ∀ a ∈ Lfix, normL a = (p : ℤ) • a := by
    intro a ha
    have hg_fix : gL a = a := (sub_eq_zero.mp (LinearMap.mem_ker.mp ha)).symm
    have hpow_fix : ∀ i, (gL ^ i) a = a := fun i => by
      induction i with
      | zero => rfl
      | succ i ihi => rw [pow_succ', Module.End.mul_apply, ihi, hg_fix]
    simp only [normL, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl (fun i _ => hpow_fix i), Finset.sum_const, Finset.card_range,
      ← natCast_zsmul]
  have hpLfix_le : pLfix ≤ RnormL := by
    rintro y ⟨x, rfl⟩
    exact ⟨x.1, Subtype.ext (hnorm_on_fix x.1 x.2)⟩
  let pInR : Submodule ℤ RnormL := pLfix.comap RnormL.subtype
  let nQuot : L0 →ₗ[ℤ] (RnormL ⧸ pInR) := pInR.mkQ ∘ₗ nMap.rangeRestrict
  have hnQuot_surj : Function.Surjective nQuot :=
    (Submodule.mkQ_surjective pInR).comp nMap.surjective_rangeRestrict
  have hnQuot_ker : LinearMap.ker nQuot = Lfix ⊔ K0 := by
    ext x
    simp only [nQuot, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, pInR, Submodule.mem_comap, Submodule.coe_subtype,
      pLfix, LinearMap.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      have hna := hnorm_on_fix a.1 a.2
      have hdiff : normL (x - a.1) = 0 := by
        rw [map_sub, hna, sub_eq_zero]
        exact (congrArg Subtype.val ha).symm
      have hx_eq : x = a.1 + (x - a.1) := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup a.2 hdiff
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      change (p : ℤ) • a = normL (a + b)
      rw [map_add, LinearMap.mem_ker.mp hb, add_zero, hnorm_on_fix a ha]
  have hcard_R_p : Nat.card (RnormL ⧸ pInR) = p ^ m₁ := by
    rw [← hcard_mid_1, ← hnQuot_ker]
    exact (Nat.card_congr (nQuot.quotKerEquivOfSurjective hnQuot_surj).toEquiv).symm
  have hcard_Lfix_p : Nat.card (Lfix ⧸ pLfix) = p ^ m₀ := by
    rw [natCard_quotient_smul_prime hp.out.pos, hLfix_rank]
  have hcard_mul : Nat.card (Lfix ⧸ RnormL) * p ^ m₁ = p ^ m₀ := by
    let qMap : (Lfix ⧸ pLfix) →+ (Lfix ⧸ RnormL) :=
      (Submodule.factor hpLfix_le).toAddMonoidHom
    have hqMap_surj : Function.Surjective qMap := Submodule.factor_surjective hpLfix_le
    have hker_iso : (RnormL ⧸ pInR) ≃+ AddMonoidHom.ker qMap := {
      toFun := fun x => Quotient.liftOn' x
        (fun y => ⟨Submodule.Quotient.mk y.1, by
          show Submodule.Quotient.mk y.1 = (0 : Lfix ⧸ RnormL)
          exact (Submodule.Quotient.mk_eq_zero RnormL).mpr y.2⟩)
        (fun y₁ y₂ h => by
          apply Subtype.ext
          rw [Submodule.Quotient.eq]
          exact (Submodule.quotientRel_def pInR).mp h)
      invFun := fun z =>
        let y : Lfix := Quotient.out z.1
        have hyR : y ∈ RnormL := by
          have hz0 : qMap z.1 = 0 := z.2
          have hout : Submodule.Quotient.mk y = z.1 := Quotient.out_eq z.1
          rw [← hout] at hz0
          exact (Submodule.Quotient.mk_eq_zero RnormL).mp hz0
        Submodule.Quotient.mk ⟨y, hyR⟩
      left_inv := fun x => Quotient.inductionOn' x fun y => by
        change Submodule.Quotient.mk ⟨Quotient.out (Submodule.Quotient.mk y.1 : Lfix ⧸ pLfix), _⟩ =
          Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        change (Quotient.out (Submodule.Quotient.mk y.1 : Lfix ⧸ pLfix) - y.1) ∈ pLfix
        rw [← Submodule.Quotient.eq]
        exact Quotient.out_eq _
      right_inv := fun z => by
        apply Subtype.ext
        exact Quotient.out_eq z.1
      map_add' := fun x₁ x₂ => Quotient.inductionOn₂' x₁ x₂ fun _ _ => rfl
    }
    have hfinite_all : Finite (Lfix ⧸ pLfix) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_Lfix_p]; exact pow_ne_zero _ hp.out.ne_zero)
    have hmul := AddSubgroup.card_mul_index (AddMonoidHom.ker qMap)
    have hind : (AddMonoidHom.ker qMap).index = Nat.card (Lfix ⧸ RnormL) := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qMap hqMap_surj).toEquiv
    have hker_card : Nat.card (AddMonoidHom.ker qMap) = p ^ m₁ :=
      (Nat.card_congr hker_iso.toEquiv.symm).trans hcard_R_p
    rw [hind, hker_card, hcard_Lfix_p, mul_comm] at hmul
    exact hmul
  -- STEP D: Compute `Nat.card (Lfix ⧸ RnormL) = p ^ rank_{𝔽_p}(N[Fix(σ)] mod p)`!
  let FixT := { x : V // σ x = x }
  let Nfix : Matrix FixT FixT (ZMod p) := Matrix.of fun u v => (N u.1 v.1 : ZMod p)
  let rMap : Lfix →+ (FixT → ZMod p) := {
    toFun := fun v x => (v.1.1 x.1 : ZMod p)
    map_zero' := by ext x; simp
    map_add' := fun _ _ => by ext x; simp
  }
  have hrMap_ker : ∀ v : Lfix, rMap v = 0 ↔ v ∈ RnormL := by
    intro v
    constructor
    · intro hr0
      obtain ⟨rep, _, hrep_pow, hrep_ex, _⟩ := prime_perm_orbit_rep σ hσp
      have hfix_v : ∀ k u, v.1.1 ((σ ^ k) u) = v.1.1 u := by
        have h1 : ∀ u, v.1.1 (σ u) = v.1.1 u := fun u => by
          have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp v.2)) u
          exact (sub_eq_zero.mp this).symm
        intro k u; induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, h1, ihk]
      let w : V → ℤ := fun u =>
        if σ u = u then v.1.1 u / (p : ℤ)
        else if u = rep u then v.1.1 u
        else 0
      have hnorm_w : normZ w = v.1.1 := by
        ext u
        simp only [normZ, LinearMap.sum_apply, Finset.sum_apply]
        simp_rw [hgZ_pow]
        by_cases hfu : σ u = u
        · have hpow_u : ∀ i, (σ ^ i) u = u := fun i => by
            induction i with
            | zero => rfl
            | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, ihi, hfu]
          have hterm : ∀ i ∈ Finset.range p, w ((σ ^ i) u) = v.1.1 u / (p : ℤ) := fun i _ => by
            rw [hpow_u i]; simp [w, hfu]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hdvd_p : (p : ℤ) ∣ v.1.1 u := by
            have hz : (v.1.1 u : ZMod p) = 0 := congrFun hr0 ⟨u, hfu⟩
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
          exact Int.mul_ediv_cancel' hdvd_p
        · have hnotfix_i : ∀ i, σ ((σ ^ i) u) ≠ (σ ^ i) u := fun i h => by
            have h1 : (σ ^ i) (σ u) = (σ ^ i) u := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact h
            exact hfu ((σ ^ i).injective h1)
          obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := hrep_ex u
          have hi₀_mem : i₀ ∈ Finset.range p := Finset.mem_range.mpr hi₀_lt
          have hsum_single : ∑ i ∈ Finset.range p, w ((σ ^ i) u) = w ((σ ^ i₀) u) := by
            refine Finset.sum_eq_single i₀ ?_ (fun h => absurd hi₀_mem h)
            intro i hi hne
            simp only [w, hnotfix_i i, ↓reduceIte, hrep_pow i u]
            have hne_rep : (σ ^ i) u ≠ rep u := fun heq =>
              hne (prime_perm_orbit_inj hσp hfu (Finset.mem_range.mp hi) hi₀_lt
                (heq.trans hi₀_eq.symm))
            simp [hne_rep]
          rw [hsum_single]
          simp only [w, hnotfix_i i₀, ↓reduceIte, hrep_pow i₀ u]
          rw [hi₀_eq]; simp only [↓reduceIte]; rw [← hi₀_eq, hfix_v i₀ u]
      have hDv : (D : ℤ) • v ∈ RnormL := by
        refine ⟨⟨N.mulVecLin w, hN_into_L0 w⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp only [nMap, LinearMap.codRestrict_apply, hnormL_coe]
        change normZ (N.mulVecLin w) = (D : ℤ) • v.1.1
        have hcomm := congrArg (fun f => f w) hnorm_comm_N
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm, hnorm_w]
        exact (hmem_L0 v.1.1).mp v.1.2
      have hpv : (p : ℤ) • v ∈ RnormL := hpLfix_le ⟨v, rfl⟩
      have hcop_Dp : Nat.Coprime D p := (hp.out.coprime_iff_not_dvd.mpr hDp).symm
      have hbez : (D : ℤ) * Nat.gcdA D p + (p : ℤ) * Nat.gcdB D p = 1 := by
        have h := Nat.gcd_eq_gcd_ab D p
        rw [hcop_Dp.gcd_eq_one] at h; exact h.symm
      have hv_eq : v = Nat.gcdA D p • ((D : ℤ) • v) + Nat.gcdB D p • ((p : ℤ) • v) := by
        rw [smul_smul, smul_smul, ← add_smul, mul_comm _ (D : ℤ), mul_comm _ (p : ℤ), hbez, one_smul]
      rw [hv_eq]
      exact RnormL.add_mem (RnormL.smul_mem _ hDv) (RnormL.smul_mem _ hpv)
    · rintro ⟨u, rfl⟩
      ext ⟨x, hx⟩
      simp only [rMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nMap, LinearMap.codRestrict_apply,
        hnormL_coe, Pi.zero_apply]
      simp only [normZ, LinearMap.sum_apply, Finset.sum_apply]
      simp_rw [hgZ_pow]
      have hpow_x : ∀ i, (σ ^ i) x = x := fun i => by
        induction i with
        | zero => rfl
        | succ i ihi => rw [pow_succ', Equiv.Perm.mul_apply, ihi, hx]
      have hterm : ∀ i ∈ Finset.range p, u.1 ((σ ^ i) x) = u.1 x := fun i _ => by rw [hpow_x i]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hrMap_range : ∀ f : FixT → ZMod p, (∃ v : Lfix, rMap v = f) ↔ f ∈ LinearMap.range Nfix.mulVecLin := by
    intro f
    constructor
    · rintro ⟨v, rfl⟩
      have hD_unit : (D : ZMod p) ≠ 0 := by
        intro h0; exact hDp ((ZMod.natCast_eq_zero_iff D p).mp h0)
      refine ⟨(D : ZMod p)⁻¹ • rMap v, ?_⟩
      ext ⟨x, hx⟩
      have hDv : (D : ℤ) * v.1.1 x = ∑ y : V, N x y * v.1.1 y :=
        (congrFun ((hmem_L0 v.1.1).mp v.1.2) x).symm
      have hDv_mod : (D : ZMod p) * (v.1.1 x : ZMod p) =
          ∑ y : V, (N x y : ZMod p) * (v.1.1 y : ZMod p) := by
        have := congrArg (Int.cast : ℤ → ZMod p) hDv
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at this
        exact this
      have hnonfix_zero : ∑ y ∈ Finset.univ.filter (fun y : V => σ y ≠ y),
          (N x y : ZMod p) * (v.1.1 y : ZMod p) = 0 := by
        apply prime_perm_nonfix_sum_mod_p σ hσp (fun y => (N x y : ZMod p) * (v.1.1 y : ZMod p))
        intro y
        have hN1 : N x (σ y) = N x y := by have := hN_comm_entry x y; rwa [hx] at this
        have hv1 : v.1.1 (σ y) = v.1.1 y := by
          have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp v.2)) y
          exact (sub_eq_zero.mp this).symm
        rw [hN1, hv1]
      have hsplit : ∑ y : V, (N x y : ZMod p) * (v.1.1 y : ZMod p) =
          (∑ y ∈ Finset.univ.filter (fun y : V => σ y = y), (N x y : ZMod p) * (v.1.1 y : ZMod p)) +
          (∑ y ∈ Finset.univ.filter (fun y : V => σ y ≠ y), (N x y : ZMod p) * (v.1.1 y : ZMod p)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V => σ y = y)]
      rw [hsplit, hnonfix_zero, add_zero] at hDv_mod
      have hsub_sum : ∑ y ∈ Finset.univ.filter (fun y : V => σ y = y),
          (N x y : ZMod p) * (v.1.1 y : ZMod p) =
          ∑ y : FixT, Nfix ⟨x, hx⟩ y * (rMap v y) := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun y : V => σ y = y))
          (p := fun y : V => σ y = y) (fun y => by simp)]
        rfl
      rw [hsub_sum] at hDv_mod
      change (Nfix.mulVecLin ((D : ZMod p)⁻¹ • rMap v)) ⟨x, hx⟩ = (v.1.1 x : ZMod p)
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change (D : ZMod p)⁻¹ * (∑ y : FixT, Nfix ⟨x, hx⟩ y * rMap v y) = (v.1.1 x : ZMod p)
      rw [← hDv_mod, inv_mul_cancel_left₀ hD_unit]
    · rintro ⟨c, rfl⟩
      let w : V → ℤ := fun u => if h : σ u = u then ((c ⟨u, h⟩).val : ℤ) else 0
      have hw_fix : gZ w = w := by
        ext u
        by_cases h : σ u = u
        · simp [gZ, w, h]
        · have h' : σ (σ u) ≠ σ u := fun heq => h (σ.injective heq)
          simp [gZ, w, h, h']
      let v0 : L0 := ⟨N.mulVecLin w, hN_into_L0 w⟩
      have hv0_fix : v0 ∈ Lfix := by
        rw [LinearMap.mem_ker]; apply Subtype.ext
        change N.mulVecLin w - gZ (N.mulVecLin w) = 0
        have hcomm := congrArg (fun f => f w) hgZ_comm_N
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm, hw_fix, sub_self]
      refine ⟨⟨v0, hv0_fix⟩, ?_⟩
      ext ⟨x, hx⟩
      change ((∑ y : V, N x y * w y : ℤ) : ZMod p) = ∑ y : FixT, (N x y.1 : ZMod p) * c y
      rw [Int.cast_sum]
      have hsplit : ∑ y : V, ((N x y * w y : ℤ) : ZMod p) =
          ∑ y ∈ Finset.univ.filter (fun y : V => σ y = y), ((N x y * w y : ℤ) : ZMod p) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : σ y = y <;> simp [w, hy]
      rw [hsplit, Finset.sum_subtype (Finset.univ.filter (fun y : V => σ y = y))
        (p := fun y : V => σ y = y) (fun y => by simp)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [w, y.2]
  -- Now `Lfix ⧸ RnormL ≃+ LinearMap.range Nfix.mulVecLin`!
  let rToRange : Lfix →+ LinearMap.range Nfix.mulVecLin := {
    toFun := fun v => ⟨rMap v, (hrMap_range (rMap v)).mp ⟨v, rfl⟩⟩
    map_zero' := by apply Subtype.ext; exact map_zero rMap
    map_add' := fun u v => by apply Subtype.ext; exact map_add rMap u v
  }
  have hrToRange_surj : Function.Surjective rToRange := fun ⟨f, hf⟩ => by
    obtain ⟨v, hv⟩ := (hrMap_range f).mpr hf
    exact ⟨v, Subtype.ext hv⟩
  have hrToRange_ker : AddMonoidHom.ker rToRange = RnormL.toAddSubgroup := by
    ext v
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, rToRange, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact hrMap_ker v
  have hcard_Lfix_Rnorm : Nat.card (Lfix ⧸ RnormL) = p ^ Matrix.rank Nfix := by
    have hfin : FiniteDimensional (ZMod p) (LinearMap.range Nfix.mulVecLin) :=
      Module.Finite.range Nfix.mulVecLin
    have h1 : Nat.card (Lfix ⧸ RnormL) = Nat.card (Lfix ⧸ AddMonoidHom.ker rToRange) := by
      rw [hrToRange_ker]; rfl
    rw [h1, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective rToRange hrToRange_surj).toEquiv,
      @natCard_eq_prime_pow_finrank p hp (LinearMap.range Nfix.mulVecLin) _ _ hfin]
    rfl
  -- Combine `p ^ rank * p ^ m₁ = p ^ m₀` to deduce `m₀ - m₁ = rank`!
  rw [hcard_Lfix_Rnorm, ← pow_add] at hcard_mul
  have hexp : Matrix.rank Nfix + m₁ = m₀ := Nat.pow_right_injective hp.out.two_le hcard_mul
  rw [htr_main, ← hexp]
  push_cast
  ring

end BrauerTraceRank

/-! ## Section 4: Hoffman–Singleton / Higman Fixed-Subgraph Classification & Neighborhood Faithfulness -/

section FixedSubgraphClassification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `F ⊆ V` is geodesically closed in `G` iff every distinct non-adjacent pair in `F`
has a common neighbor in `F`. -/
def IsGeodesicallyClosed (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ¬G.Adj u v → ∃ w ∈ F, G.Adj u w ∧ G.Adj w v

omit [DecidableEq V] in
/-- The common fixed-point set of any set of automorphisms of a diameter-2 Moore graph is
geodesically closed. -/
theorem fixSet_isGeodesicallyClosed {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : IsMooreGraph G k) (S : Set (G ≃g G)) [DecidablePred (fun v => ∀ g ∈ S, g v = v)] :
    IsGeodesicallyClosed G (Finset.univ.filter fun v => ∀ g ∈ S, g v = v) := by
  intro u hu v hv hne hna
  obtain ⟨w, ⟨huw, hwv⟩, huniq⟩ := hG.existsUnique_commonNeighbor hne hna
  refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun g hg => ?_⟩, huw, hwv⟩
  have hgu : g u = u := (Finset.mem_filter.mp hu).2 g hg
  have hgv : g v = v := (Finset.mem_filter.mp hv).2 g hg
  exact huniq (g w) ⟨hgu ▸ g.map_rel_iff.mpr huw, hgv ▸ g.map_rel_iff.mpr hwv⟩

/-- For any single automorphism `g`, `Fix g` is geodesically closed. -/
theorem fix_isGeodesicallyClosed {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : IsMooreGraph G k) (g : G ≃g G) :
    IsGeodesicallyClosed G (Fix g) := by
  classical
  have h := fixSet_isGeodesicallyClosed hG {g}
  have heq : (Finset.univ.filter fun v => ∀ h' ∈ ({g} : Set (G ≃g G)), h' v = v) = Fix g := by
    ext v; simp [Fix]
  rwa [heq] at h

/-- **Hoffman–Singleton Regularity Lemma:**
In any diameter-2 Moore graph `G`, if `F ⊆ V` is nonempty, geodesically closed, and every
vertex in `F` has internal degree `≥ 2`, then `G.induce F` is a diameter-2 Moore graph of some
degree `d ≥ 2`. -/
theorem geodesicallyClosed_minDeg_ge_two_isMoore {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : IsMooreGraph G k) {F : Finset V} (hF_ne : F.Nonempty)
    (hgeo : IsGeodesicallyClosed G F)
    (hdeg2 : ∀ u ∈ F, 2 ≤ (G.neighborFinset u ∩ F).card) :
    ∃ d : ℕ, 2 ≤ d ∧ IsMooreGraph (G.induce (F : Set V)) d := by
  -- Step 1: any two distinct non-adjacent vertices `u, v ∈ F` have the same internal degree in `F`.
  have hdeg_nonadj : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ¬G.Adj u v →
      (G.neighborFinset u ∩ F).card = (G.neighborFinset v ∩ F).card := by
    have hle : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ¬G.Adj u v →
        (G.neighborFinset u ∩ F).card ≤ (G.neighborFinset v ∩ F).card := by
      intro u hu v hv hne hna
      obtain ⟨w₀, hw₀F, huw₀, hw₀v⟩ := hgeo u hu v hv hne hna
      have hw₀_u : w₀ ∈ G.neighborFinset u ∩ F :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w₀).mpr huw₀, hw₀F⟩
      have hw₀_v : w₀ ∈ G.neighborFinset v ∩ F :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w₀).mpr hw₀v.symm, hw₀F⟩
      -- Map each `x ∈ (N_F(u) \ {w₀})` to the unique common neighbor of `(x, v)` in `N_F(v) \ {w₀}`.
      have hmap_ex : ∀ x ∈ (G.neighborFinset u ∩ F).erase w₀,
          ∃ z ∈ (G.neighborFinset v ∩ F).erase w₀, G.Adj x z := by
        intro x hx
        have hxw₀ : x ≠ w₀ := (Finset.mem_erase.mp hx).1
        have hxF : x ∈ F := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
        have hux : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
        have hxv_ne : x ≠ v := fun h => hna (h ▸ hux)
        have hxv_na : ¬G.Adj x v := fun hadj => by
          obtain ⟨w, _, hw_u⟩ := hG.existsUnique_commonNeighbor hne hna
          exact hxw₀ ((hw_u x ⟨hux, hadj⟩).trans (hw_u w₀ ⟨huw₀, hw₀v⟩).symm)
        obtain ⟨z, hzF, hxz, hzv⟩ := hgeo x hxF v hv hxv_ne hxv_na
        have hzw₀ : z ≠ w₀ := fun h => hG.triangle_free hux (h ▸ hxz) huw₀
        exact ⟨z, Finset.mem_erase.mpr ⟨hzw₀, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v z).mpr hzv.symm, hzF⟩⟩, hxz⟩
      have hcard_le : ((G.neighborFinset u ∩ F).erase w₀).card ≤ ((G.neighborFinset v ∩ F).erase w₀).card := by
        refine Finset.card_le_card_of_injOn (fun x => if h : x ∈ (G.neighborFinset u ∩ F).erase w₀
            then (hmap_ex x h).choose else w₀) ?_ ?_
        · intro x hx
          have hx' : x ∈ (G.neighborFinset u ∩ F).erase w₀ := Finset.mem_coe.mp hx
          simp only [hx', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hmap_ex x hx').choose_spec.1
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ (G.neighborFinset u ∩ F).erase w₀ := Finset.mem_coe.mp hx₁
          have hx₂' : x₂ ∈ (G.neighborFinset u ∩ F).erase w₀ := Finset.mem_coe.mp hx₂
          simp only [hx₁', hx₂', ↓reduceDIte] at heq
          by_contra hxne
          set z := (hmap_ex x₁ hx₁').choose
          have h1 : G.Adj x₁ z := (hmap_ex x₁ hx₁').choose_spec.2
          have h2 : G.Adj x₂ z := heq ▸ (hmap_ex x₂ hx₂').choose_spec.2
          have hu1 : G.Adj u x₁ := (mem_neighborFinset G u x₁).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx₁').2).1
          have hu2 : G.Adj u x₂ := (mem_neighborFinset G u x₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx₂').2).1
          have huz : u ≠ z := fun h => by
            have hzv : G.Adj v z := (mem_neighborFinset G v z).mp
              (Finset.mem_inter.mp (Finset.mem_erase.mp (hmap_ex x₁ hx₁').choose_spec.1).2).1
            exact hna (h ▸ hzv.symm)
          exact hG.c4_free huz hxne hu1 h1 h2.symm hu2.symm
      rw [Finset.card_erase_of_mem hw₀_u, Finset.card_erase_of_mem hw₀_v] at hcard_le
      have hpos_u : 1 ≤ (G.neighborFinset u ∩ F).card := by have := hdeg2 u hu; omega
      have hpos_v : 1 ≤ (G.neighborFinset v ∩ F).card := by have := hdeg2 v hv; omega
      omega
    exact fun u hu v hv hne hna => le_antisymm (hle u hu v hv hne hna) (hle v hv u hu hne.symm (fun h => hna h.symm))
  -- Step 2: adjacent vertices `u ~ v` in `F` also have the same internal degree in `F`.
  have hdeg_all : ∀ u ∈ F, ∀ v ∈ F, (G.neighborFinset u ∩ F).card = (G.neighborFinset v ∩ F).card := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : G.Adj u v
      · have hex_u : ((G.neighborFinset u ∩ F).erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem
            (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr hadj, hv⟩)]
          have := hdeg2 u hu; omega
        have hex_v : ((G.neighborFinset v ∩ F).erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem
            (Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u).mpr hadj.symm, hu⟩)]
          have := hdeg2 v hv; omega
        obtain ⟨u', hu'⟩ := hex_u
        obtain ⟨v', hv'⟩ := hex_v
        have hu'v : u' ≠ v := (Finset.mem_erase.mp hu').1
        have hu'F : u' ∈ F := (Finset.mem_inter.mp (Finset.mem_erase.mp hu').2).2
        have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu').2).1
        have hv'u : v' ≠ u := (Finset.mem_erase.mp hv').1
        have hv'F : v' ∈ F := (Finset.mem_inter.mp (Finset.mem_erase.mp hv').2).2
        have hvv' : G.Adj v v' := (mem_neighborFinset G v v').mp (Finset.mem_inter.mp (Finset.mem_erase.mp hv').2).1
        have hu'v_na : ¬G.Adj u' v := fun h => hG.triangle_free huu' h hadj
        have hv'u_na : ¬G.Adj v' u := fun h => hG.triangle_free hvv' h hadj.symm
        have hu'v'_ne : u' ≠ v' := fun h => hG.triangle_free hadj (h ▸ hvv') huu'
        have hu'v'_na : ¬G.Adj u' v' := fun h => hG.c4_free hv'u.symm hu'v.symm hadj hvv' h.symm huu'.symm
        calc (G.neighborFinset u ∩ F).card
            = (G.neighborFinset v' ∩ F).card := hdeg_nonadj u hu v' hv'F hv'u.symm (fun h => hv'u_na h.symm)
          _ = (G.neighborFinset u' ∩ F).card := hdeg_nonadj v' hv'F u' hu'F hu'v'_ne.symm (fun h => hu'v'_na h.symm)
          _ = (G.neighborFinset v ∩ F).card := hdeg_nonadj u' hu'F v hv hu'v hu'v_na
      · exact hdeg_nonadj u hu v hv huv hadj
  obtain ⟨u₀, hu₀⟩ := hF_ne
  let d := (G.neighborFinset u₀ ∩ F).card
  refine ⟨d, hdeg2 u₀ hu₀, ?_⟩
  refine {
    nonempty := ⟨⟨u₀, hu₀⟩⟩
    regular := fun ⟨u, hu⟩ => by
      rw [← card_neighborFinset_eq_degree]
      have hbij : ((G.induce (F : Set V)).neighborFinset ⟨u, hu⟩).card = (G.neighborFinset u ∩ F).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          rw [mem_neighborFinset] at hx
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u x.1).mpr hx, x.2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_inter, mem_neighborFinset] at hw
          exact ⟨⟨w, hw.2⟩, (mem_neighborFinset _ _ _).mpr hw.1, rfl⟩
      rw [hbij]
      exact hdeg_all u hu u₀ hu₀
    of_adj := fun ⟨u, hu⟩ ⟨v, hv⟩ hadj => by
      rw [card_commonNeighbors_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨w, _⟩ hw
      have h := (Finset.mem_filter.mp hw).2
      exact hG.triangle_free h.1 h.2.symm hadj
    of_not_adj := fun ⟨u, hu⟩ ⟨v, hv⟩ hne hna => by
      have hne' : u ≠ v := fun h => hne (Subtype.ext h)
      obtain ⟨w, hwF, huw, hwv⟩ := hgeo u hu v hv hne' hna
      obtain ⟨w', _, hw'_uniq⟩ := hG.existsUnique_commonNeighbor hne' hna
      rw [card_commonNeighbors_eq_card_filter, Finset.card_eq_one]
      refine ⟨⟨w, hwF⟩, ?_⟩
      ext ⟨z, hz⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · rintro ⟨huz, hvz⟩
        exact (hw'_uniq z ⟨huz, hvz.symm⟩).trans (hw'_uniq w ⟨huw, hwv⟩).symm
      · rintro rfl; exact ⟨huw, hwv.symm⟩
  }

/-- Helper: when the Hoffman–Singleton quadratic `X^2 + X - (d - 1)` is reducible over `ℚ`
(`d ≥ 2`), it has a rational root `r` with `2 r + 1 = ±t` for a positive integer `t` satisfying
`t ^ 2 = 4 d - 3`. -/
private theorem hoffman_singleton_poly_root {d : ℕ} (hd : 2 ≤ d)
    (hP_monic : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1) : Polynomial ℚ).Monic)
    (hirr : ¬Irreducible (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1) : Polynomial ℚ)) :
    ∃ (r : ℚ) (t : ℕ),
      r ^ 2 + r - ((d : ℚ) - 1) = 0 ∧
      (2 * r + 1) ^ 2 = ((4 * d - 3 : ℕ) : ℚ) ∧
      t ^ 2 = 4 * d - 3 ∧
      0 < t ∧
      (2 * r + 1 = (t : ℚ) ∨ 2 * r + 1 = -(t : ℚ)) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1)
  have hP_monic' : P.Monic := hP_monic
  have hirr' : ¬Irreducible P := hirr
  have hdegP : P.natDegree = 2 := by unfold P; compute_degree!
  have hroot : ∃ r : ℚ, P.eval r = 0 := by
    rw [irreducible_iff] at hirr'
    push Not at hirr'
    have hnotu : ¬IsUnit P := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨f, g, hfg, hfu, hgu⟩ := hirr' hnotu
    have hf0 : f ≠ 0 := fun h => hP_monic'.ne_zero (by rw [hfg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h => hP_monic'.ne_zero (by rw [hfg, h, mul_zero])
    have hdeg_add : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdegP]
    have hf_pos : 0 < f.natDegree := by
      by_contra h0
      exact hfu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hf0]; norm_cast; omega))
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      exact hgu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hg0]; norm_cast; omega))
    have hf1 : f.natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_degree_le_one (by
      rw [Polynomial.degree_eq_natDegree hf0, hf1]; exact le_rfl)
    refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
    have hc1 : f.coeff 1 ≠ 0 := by
      rw [← hf1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    rw [hfg, Polynomial.eval_mul]
    have hfr : f.eval (-f.coeff 0 / f.coeff 1) = 0 := by
      conv_lhs => rw [hlin]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      field_simp; ring
    rw [hfr, zero_mul]
  obtain ⟨r, hr⟩ := hroot
  have hr_eq : r ^ 2 + r - ((d : ℚ) - 1) = 0 := by simpa [P] using hr
  have hdisc : (2 * r + 1) ^ 2 = ((4 * d - 3 : ℕ) : ℚ) := by
    have : ((4 * d - 3 : ℕ) : ℚ) = 4 * (d : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; linarith
  let q := 2 * r + 1
  have hq_sq : q ^ 2 = ((4 * d - 3 : ℕ) : ℚ) := hdisc
  have hq_den1 : q.den = 1 := by
    have h1 : (q.num : ℚ) ^ 2 = ((4 * d - 3 : ℕ) : ℚ) * (q.den : ℚ) ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [← Rat.num_div_den q, div_pow] at hq_sq
      field_simp [hden0] at hq_sq
      linarith
    have h2 : q.num ^ 2 = ((4 * d - 3 : ℕ) : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨((4 * d - 3 : ℕ) : ℤ) * q.den, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow] at hdvd
      exact hdvd
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa [sq] using hdvd_nat))
  let t : ℕ := q.num.natAbs
  have ht_sq : t ^ 2 = 4 * d - 3 := by
    have hq_int : (q.num : ℚ) = q := by
      rw [← Rat.num_div_den q, hq_den1]; simp
    have h1 : (t : ℚ) ^ 2 = ((4 * d - 3 : ℕ) : ℚ) := by
      calc (t : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by exact_mod_cast Int.natAbs_sq q.num
        _ = q ^ 2 := by rw [hq_int]
        _ = ((4 * d - 3 : ℕ) : ℚ) := hq_sq
    exact_mod_cast h1
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_sq
    omega
  have hqt : q = (t : ℚ) ∨ q = -(t : ℚ) := by
    have hq_sq' : q ^ 2 = (t : ℚ) ^ 2 := by rw [hq_sq, ← ht_sq]; push_cast; rfl
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hq_sq'
  exact ⟨r, t, hr_eq, hdisc, ht_sq, ht_pos, hqt⟩

/-- Helper: pure integer divisibility conclusion of Hoffman–Singleton (`tn ∣ 15` and
`tn ^ 2 = 4 d - 3` with `d ≥ 2` imply `d ∈ {2, 3, 7, 57}`). -/
private theorem hoffman_singleton_reducible_arith {d a₁ a₂ tn : ℕ} {q : ℚ}
    (hd : 2 ≤ d) (ht_sq : tn ^ 2 = 4 * d - 3) (ht_pos : 0 < tn)
    (hqt : q = (tn : ℚ) ∨ q = -(tn : ℚ))
    (hident : q * ((a₁ : ℚ) - (a₂ : ℚ)) = (d : ℚ) ^ 2 - 2 * (d : ℚ)) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have h4d : 4 * (d : ℤ) = (tn : ℤ) ^ 2 + 3 := by
    have hnat : 4 * d = tn ^ 2 + 3 := by omega
    exact_mod_cast hnat
  have hdiv15 : (tn : ℤ) ∣ 15 := by
    have h16 : (16 : ℚ) * q * ((a₁ : ℚ) - (a₂ : ℚ)) =
        ((tn : ℚ) ^ 4 - 2 * (tn : ℚ) ^ 2 - 15) := by
      have h4dq : 4 * (d : ℚ) = (tn : ℚ) ^ 2 + 3 := by exact_mod_cast h4d
      calc (16 : ℚ) * q * ((a₁ : ℚ) - (a₂ : ℚ))
          = 16 * (q * ((a₁ : ℚ) - (a₂ : ℚ))) := by ring
        _ = 16 * ((d : ℚ) ^ 2 - 2 * (d : ℚ)) := by rw [hident]
        _ = (4 * (d : ℚ)) ^ 2 - 8 * (4 * (d : ℚ)) := by ring
        _ = ((tn : ℚ) ^ 2 + 3) ^ 2 - 8 * ((tn : ℚ) ^ 2 + 3) := by rw [h4dq]
        _ = (tn : ℚ) ^ 4 - 2 * (tn : ℚ) ^ 2 - 15 := by ring
    rcases hqt with hpos_q | hneg_q
    · rw [hpos_q] at h16
      have h16z : ((16 * (tn : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) : ℤ) : ℚ) =
          (((tn : ℤ) ^ 4 - 2 * (tn : ℤ) ^ 2 - 15 : ℤ) : ℚ) := by
        push_cast; exact h16
      have hz := Int.cast_injective h16z
      refine ⟨(tn : ℤ) ^ 3 - 2 * (tn : ℤ) - 16 * ((a₁ : ℤ) - (a₂ : ℤ)), ?_⟩
      have h1 : (tn : ℤ) * ((tn : ℤ) ^ 3 - 2 * (tn : ℤ) - 16 * ((a₁ : ℤ) - (a₂ : ℤ))) =
          (tn : ℤ) ^ 4 - 2 * (tn : ℤ) ^ 2 - 16 * (tn : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) := by ring
      rw [h1, hz]; ring
    · rw [hneg_q] at h16
      have h16z : ((-16 * (tn : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) : ℤ) : ℚ) =
          (((tn : ℤ) ^ 4 - 2 * (tn : ℤ) ^ 2 - 15 : ℤ) : ℚ) := by
        push_cast; rw [← h16]; ring
      have hz := Int.cast_injective h16z
      refine ⟨(tn : ℤ) ^ 3 - 2 * (tn : ℤ) + 16 * ((a₁ : ℤ) - (a₂ : ℤ)), ?_⟩
      have h1 : (tn : ℤ) * ((tn : ℤ) ^ 3 - 2 * (tn : ℤ) + 16 * ((a₁ : ℤ) - (a₂ : ℤ))) =
          (tn : ℤ) ^ 4 - 2 * (tn : ℤ) ^ 2 - (-16 * (tn : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ))) := by ring
      rw [h1, hz]; ring
  have hdiv15_nat : tn ∣ 15 := by exact_mod_cast hdiv15
  have ht_le : tn ≤ 15 := Nat.le_of_dvd (by omega) hdiv15_nat
  interval_cases tn <;> omega

omit [DecidableEq V] in
/-- **Hoffman–Singleton Theorem (1960):**
Every diameter-2 Moore graph of degree `d ≥ 2` has `d ∈ {2, 3, 7, 57}`. -/
theorem hoffman_singleton_degree {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : IsMooreGraph H d) (hd : 2 ≤ d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  classical
  let A : Matrix V V ℚ := adjQ H
  let J : Matrix V V ℚ := allOnes V
  have hAJ : A * J = (d : ℚ) • J := adjQ_mul_allOnes hH.regular
  have hJA : J * A = (d : ℚ) • J := allOnes_mul_adjQ hH.regular
  have hsq : A * A + A - ((d : ℚ) - 1) • (1 : Matrix V V ℚ) = J := hH.adjQ_sq
  have hcard : Fintype.card V = d ^ 2 + 1 := hH.card_eq
  -- Split `V → ℚ` into `⟨1⟩ = range J` (dim `1`, eigenvalue `d`) and `W = ker J` (dim `d^2`).
  let EJ : Matrix V V ℚ := (1 / (Fintype.card V : ℚ)) • J
  have hcard_pos : (Fintype.card V : ℚ) ≠ 0 := by rw [hcard]; positivity
  have hEJ_sq : EJ * EJ = EJ := by
    simp only [EJ, J, Matrix.smul_mul, Matrix.mul_smul, allOnes_mul_allOnes, smul_smul]
    congr 1; field_simp
  have hEJ_comm : A * EJ = EJ * A := by
    simp [EJ, hAJ, hJA]
  let W : Submodule ℚ (V → ℚ) := LinearMap.ker EJ.toLin'
  have hW_inv : ∀ v ∈ W, A.toLin' v ∈ W := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    calc EJ.toLin' (A.toLin' v) = (EJ.toLin'.comp A.toLin') v := rfl
      _ = (EJ * A).toLin' v := by rw [← Matrix.toLin'_mul]
      _ = (A * EJ).toLin' v := by rw [← hEJ_comm]
      _ = A.toLin' (EJ.toLin' v) := by rw [Matrix.toLin'_mul]; rfl
      _ = 0 := by rw [hv, map_zero]
  let AW : Module.End ℚ W := A.toLin'.restrict hW_inv
  have hidemp_EJ : IsIdempotentElem EJ.toLin' := by
    show EJ.toLin'.comp EJ.toLin' = EJ.toLin'
    rw [← Matrix.toLin'_mul, hEJ_sq]
  have hdim_range : Module.finrank ℚ (LinearMap.range EJ.toLin') = 1 := by
    have htr : EJ.trace = 1 := by
      simp only [EJ, J, Matrix.trace_smul, allOnes_trace, smul_eq_mul]; field_simp
    have htr' := ((LinearMap.isProj_range_iff_isIdempotentElem EJ.toLin').mpr hidemp_EJ).trace
    rw [Matrix.trace_toLin'_eq, htr] at htr'
    exact_mod_cast htr'.symm
  have hdim_W : Module.finrank ℚ W = d ^ 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker EJ.toLin'
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one, hdim_range, hcard] at hrk
    change Module.finrank ℚ (LinearMap.ker EJ.toLin') = d ^ 2
    omega
  -- `tr(A|_W) = -d` because `tr(A) = 0` and `tr(A * EJ) = d`.
  have htr_W : LinearMap.trace ℚ W AW = -(d : ℚ) := by
    have hI_EJ_sq : (1 - EJ) * (1 - EJ) = 1 - EJ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEJ_sq]
      abel
    have hI_EJ_comm : A * (1 - EJ) = (1 - EJ) * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hEJ_comm]
    have hW_eq : W = LinearMap.range (1 - EJ).toLin' := by
      ext v
      simp only [W, LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hv
        refine ⟨v, ?_⟩
        rw [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply, hv, sub_zero]
      · rintro ⟨w, rfl⟩
        rw [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply, map_sub]
        have hcomp : EJ.toLin' (EJ.toLin' w) = EJ.toLin' w := by
          change (EJ.toLin'.comp EJ.toLin') w = EJ.toLin' w
          rw [← Matrix.toLin'_mul, hEJ_sq]
        rw [hcomp, sub_self]
    have htr1 : (A * (1 - EJ)).trace = -(d : ℚ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, adjQ_trace]
      have hAEJ : (A * EJ).trace = (d : ℚ) := by
        simp only [EJ, J, Matrix.mul_smul, hAJ, Matrix.trace_smul, allOnes_trace, smul_eq_mul]
        field_simp
      rw [hAEJ]; ring
    have htr2 := trace_mul_idemp_eq_trace_restrict hI_EJ_sq hI_EJ_comm
    rw [htr1] at htr2
    have hU_inv : ∀ v ∈ LinearMap.range (1 - EJ).toLin',
        A.toLin' v ∈ LinearMap.range (1 - EJ).toLin' := by
      rintro v ⟨w, rfl⟩
      refine ⟨A.toLin' w, ?_⟩
      calc (1 - EJ).toLin' (A.toLin' w) = ((1 - EJ) * A).toLin' w := by rw [Matrix.toLin'_mul]; rfl
        _ = (A * (1 - EJ)).toLin' w := by rw [hI_EJ_comm]
        _ = A.toLin' ((1 - EJ).toLin' w) := by rw [Matrix.toLin'_mul]; rfl
    have hcongr : LinearMap.trace ℚ W AW =
        LinearMap.trace ℚ (LinearMap.range (1 - EJ).toLin') (A.toLin'.restrict hU_inv) := by
      let e : W ≃ₗ[ℚ] LinearMap.range (1 - EJ).toLin' := LinearEquiv.ofEq _ _ hW_eq
      have hconj : e.conj AW = A.toLin'.restrict hU_inv := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; rfl
      rw [← hconj, LinearMap.trace_conj']
    rw [hcongr, ← htr2]
  -- On `W`, `AW ^ 2 + AW - (d - 1) • 1 = 0`.
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1)
  have hP_monic : P.Monic := by
    unfold P
    have hdeg1 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hdeg2 : (Polynomial.X - Polynomial.C ((d : ℚ) - 1) : Polynomial ℚ).natDegree ≤ 1 := by
      compute_degree!
    have hrew : Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1) =
        Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C ((d : ℚ) - 1)) := by ring
    rw [hrew]
    exact (Polynomial.monic_X_pow 2).add_of_left (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow 2).ne_zero, hdeg1]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg2))
  have hAW_ann : Polynomial.aeval AW P = 0 := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    have hJv : J.toLin' v = 0 := by
      have h0 : EJ.toLin' v = 0 := LinearMap.mem_ker.mp hv
      have h1 : (1 / (Fintype.card V : ℚ)) • J.toLin' v = 0 := by
        simpa only [EJ, map_smul, LinearMap.smul_apply] using h0
      exact (smul_eq_zero.mp h1).resolve_left (by positivity)
    have hval : ((Polynomial.aeval AW P ⟨v, hv⟩ : W) : V → ℚ) =
        (A * A + A - ((d : ℚ) - 1) • (1 : Matrix V V ℚ)).toLin' v := by
      simp only [P, map_sub, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_sub,
        Submodule.coe_add, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply, Submodule.coe_smul_of_tower, map_smul, Matrix.toLin'_mul,
        Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply, sq, AW,
        LinearMap.restrict_apply, sub_smul, one_smul]
    rw [hval, hsq, hJv]; rfl
  by_cases hirr : Irreducible P
  · -- Case 1: `P` is irreducible over `ℚ` ⟹ `d = 2`!
    obtain ⟨m, hdim_m, htr_m, _⟩ := irred_annihilated_data AW hP_monic hirr hAW_ann
    have hdegP : P.natDegree = 2 := by unfold P; compute_degree!
    have hnextP : P.nextCoeff = 1 := by
      rw [Polynomial.nextCoeff, hdegP]
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rw [hdim_W, hdegP] at hdim_m
    rw [htr_W, hnextP] at htr_m
    have hmd : m = d := by
      have : (m : ℚ) = (d : ℚ) := by linarith only [htr_m]
      exact_mod_cast this
    rw [hmd] at hdim_m
    left; nlinarith only [hdim_m, hd]
  · -- Case 2: `P` is reducible over `ℚ` ⟹ `4 d - 3 = t ^ 2` for odd `t ≥ 1`, and `t ∣ 15`!
    obtain ⟨r, t, hr_eq, hdisc, ht_sq, ht_pos, hqt⟩ :=
      hoffman_singleton_poly_root hd hP_monic hirr
    let q : ℚ := 2 * r + 1
    have hq_sq : q ^ 2 = ((4 * d - 3 : ℕ) : ℚ) := hdisc
    -- Split `W = ker(AW - r I) ⊕ ker(AW - s I)` where `s = -1 - r`, `r ≠ s`.
    let s : ℚ := -1 - r
    have hP_fac : P = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) := by
      dsimp only [P, s]
      have hCeq : Polynomial.C ((d : ℚ) - 1) = Polynomial.C (r ^ 2 + r) :=
        congrArg Polynomial.C (by linarith only [hr_eq])
      rw [hCeq, map_add, map_pow, map_sub, map_neg, map_one]
      ring
    have hrs_ne : r ≠ s := by
      intro heq
      have hq0 : q = 0 := by dsimp only [q, s] at heq ⊢; linarith only [heq]
      rw [hq0] at hq_sq
      norm_num at hq_sq
      have : 4 * d - 3 = 0 := by exact_mod_cast hq_sq.symm
      omega
    have hcop_rs : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C s) := by
      refine ⟨Polynomial.C (1 / (s - r)), Polynomial.C (1 / (r - s)), ?_⟩
      have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs_ne.symm
      have hrs : r - s ≠ 0 := sub_ne_zero.mpr hrs_ne
      have h1 : Polynomial.C (1 / (s - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C (1 / (r - s)) * (Polynomial.X - Polynomial.C s) =
          (Polynomial.C (1 / (s - r)) + Polynomial.C (1 / (r - s))) * Polynomial.X -
          (Polynomial.C (1 / (s - r)) * Polynomial.C r + Polynomial.C (1 / (r - s)) * Polynomial.C s) := by
        ring
      rw [h1, ← map_add, ← map_mul, ← map_mul, ← map_add]
      have hc0 : 1 / (s - r) + 1 / (r - s) = 0 := by field_simp [hsr, hrs]; ring
      have hc1 : 1 / (s - r) * r + 1 / (r - s) * s = -1 := by field_simp [hsr, hrs]; ring
      rw [hc0, hc1, map_zero, zero_mul, zero_sub, map_neg, map_one, neg_neg]
    rw [hP_fac] at hAW_ann
    obtain ⟨_, hdim_rs, htr_rs⟩ := coprime_ker_splitting AW hcop_rs hAW_ann
    let m₁ := Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C r)))
    let m₂ := Module.finrank ℚ (LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C s)))
    have hm_sum : m₁ + m₂ = d ^ 2 := by rw [← hdim_rs, hdim_W]
    have htr1 := htr_rs 1
    simp only [pow_one] at htr1
    have hr_inv : ∀ x ∈ LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C r)),
        AW x ∈ LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C r)) := fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      have h1 : AW x = r • x := sub_eq_zero.mp (by simpa using hx)
      simp [h1]
    have hs_inv : ∀ x ∈ LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C s)),
        AW x ∈ LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C s)) := fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      have h1 : AW x = s • x := sub_eq_zero.mp (by simpa using hx)
      simp [h1]
    have htr_m1 : LinearMap.trace ℚ (LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C r)))
        (AW.restrict hr_inv) = (m₁ : ℚ) * r := by
      have hsc : AW.restrict hr_inv = r • (1 : Module.End ℚ _) := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hx)
      let Ur := LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C r))
      have : Module.Free ℚ Ur := Module.Free.of_divisionRing ℚ Ur
      have htr_id : LinearMap.trace ℚ Ur (1 : Module.End ℚ Ur) = (m₁ : ℚ) :=
        LinearMap.trace_one ℚ Ur
      rw [hsc, map_smul, htr_id, smul_eq_mul, mul_comm]
    have htr_m2 : LinearMap.trace ℚ (LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C s)))
        (AW.restrict hs_inv) = (m₂ : ℚ) * s := by
      have hsc : AW.restrict hs_inv = s • (1 : Module.End ℚ _) := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hx)
      let Us := LinearMap.ker (Polynomial.aeval AW (Polynomial.X - Polynomial.C s))
      have : Module.Free ℚ Us := Module.Free.of_divisionRing ℚ Us
      have htr_id : LinearMap.trace ℚ Us (1 : Module.End ℚ Us) = (m₂ : ℚ) :=
        LinearMap.trace_one ℚ Us
      rw [hsc, map_smul, htr_id, smul_eq_mul, mul_comm]
    rw [htr_W, htr_m1, htr_m2] at htr1
    -- Eliminate `r, s`: `(r - s)(m₁ - m₂) = 2(r m₁ + s m₂) - (r + s)(m₁ + m₂) = d^2 - 2 d`!
    -- Since `r - s = 2 r + 1 = q = ±t`, `t ∣ (16 * (d^2 - 2 d)) = t^4 - 2 t^2 - 15`, so `t ∣ 15`!
    have hident : q * ((m₁ : ℚ) - (m₂ : ℚ)) = (d : ℚ) ^ 2 - 2 * (d : ℚ) := by
      have hms : (m₁ : ℚ) + (m₂ : ℚ) = (d : ℚ) ^ 2 := by exact_mod_cast hm_sum
      dsimp only [q, s] at htr1 ⊢
      calc (2 * r + 1) * ((m₁ : ℚ) - (m₂ : ℚ))
          = 2 * ((m₁ : ℚ) * r + (m₂ : ℚ) * (-1 - r)) + ((m₁ : ℚ) + (m₂ : ℚ)) := by ring
        _ = 2 * -(d : ℚ) + (d : ℚ) ^ 2 := by rw [← htr1, hms]
        _ = (d : ℚ) ^ 2 - 2 * (d : ℚ) := by ring
    exact hoffman_singleton_reducible_arith (q := q) (a₁ := m₁) (a₂ := m₂) hd ht_sq ht_pos hqt hident

/-- **Complete Fixed-Subgraph Classification (`IsMoore57 G`):**
Every nonempty geodesically closed subset `F ⊆ V` in `IsMoore57 G` is either:
- a singleton `K_1` (`|F| = 1`),
- a star `K_{1, m}` (`1 ≤ m ≤ 57`, `|F| = m + 1`, with center `c ∈ F` adjacent to every `u ∈ F \ {c}`),
- or a `d`-regular Moore graph with `|F| ∈ {5, 10, 50, 3250}`. -/
theorem geodesicallyClosed_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {F : Finset V} (hF_ne : F.Nonempty) (hgeo : IsGeodesicallyClosed G F) :
    F.card = 1 ∨
    (∃ c ∈ F, 2 ≤ F.card ∧ ∀ u ∈ F, u ≠ c → G.Adj c u) ∨
    F.card = 5 ∨ F.card = 10 ∨ F.card = 50 ∨ F.card = 3250 := by
  by_cases hdeg2 : ∀ u ∈ F, 2 ≤ (G.neighborFinset u ∩ F).card
  · obtain ⟨d, hd2, hM⟩ := geodesicallyClosed_minDeg_ge_two_isMoore hG hF_ne hgeo hdeg2
    have hcard : F.card = d ^ 2 + 1 := by simpa using hM.card_eq
    rcases hoffman_singleton_degree hM hd2 with rfl | rfl | rfl | rfl
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; omega
  · push Not at hdeg2
    obtain ⟨u₀, hu₀F, hlt2⟩ := hdeg2
    rcases Nat.eq_zero_or_pos (G.neighborFinset u₀ ∩ F).card with h0 | hpos
    · -- `deg_F(u₀) = 0` ⟹ `F = {u₀}` (`|F| = 1`).
      left
      have heq : F = {u₀} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hxF
          by_contra hne
          have hna : ¬G.Adj u₀ x := fun hadj => by
            have hmem : x ∈ G.neighborFinset u₀ ∩ F :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ x).mpr hadj, hxF⟩
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact Finset.notMem_empty x hmem
          obtain ⟨w, hwF, hu₀w, _⟩ := hgeo u₀ hu₀F x hxF (Ne.symm hne) hna
          have hmem : w ∈ G.neighborFinset u₀ ∩ F :=
            Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ w).mpr hu₀w, hwF⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty w hmem
        · rintro rfl; exact hu₀F
      rw [heq, Finset.card_singleton]
    · -- `deg_F(u₀) = 1` (unique neighbor `c ∈ F`) ⟹ `F` is a star centered at `c`!
      have h1 : (G.neighborFinset u₀ ∩ F).card = 1 := by omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
      have hc_mem : c ∈ G.neighborFinset u₀ ∩ F := hc_eq.symm ▸ Finset.mem_singleton_self c
      have hcF : c ∈ F := (Finset.mem_inter.mp hc_mem).2
      have hu₀c : G.Adj u₀ c := (mem_neighborFinset G u₀ c).mp (Finset.mem_inter.mp hc_mem).1
      right; left
      refine ⟨c, hcF, ?_, ?_⟩
      · have hsub : {u₀, c} ⊆ F := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu₀F
          · rw [Finset.mem_singleton.mp hx']; exact hcF
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hu₀c.ne] at hle
        exact hle
      · intro x hxF hxc
        by_cases hxu₀ : x = u₀
        · exact hxu₀ ▸ hu₀c.symm
        · have hna : ¬G.Adj u₀ x := fun hadj => by
            have hmem : x ∈ G.neighborFinset u₀ ∩ F :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ x).mpr hadj, hxF⟩
            rw [hc_eq, Finset.mem_singleton] at hmem
            exact hxc hmem
          obtain ⟨w, hwF, hu₀w, hwx⟩ := hgeo u₀ hu₀F x hxF (Ne.symm hxu₀) hna
          have hwc : w = c := by
            have hmem : w ∈ G.neighborFinset u₀ ∩ F :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₀ w).mpr hu₀w, hwF⟩
            rw [hc_eq, Finset.mem_singleton] at hmem
            exact hmem
          exact hwc ▸ hwx

/-- **Neighborhood Faithfulness:**
No non-identity automorphism `h : G ≃g G` fixes a vertex `v₀` together with all `57` neighbors
`N(v₀)` pointwise. -/
theorem neighborhood_faithful {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (h : G ≃g G) (v₀ : V) (hv₀ : h v₀ = v₀) (hN : ∀ u ∈ G.neighborFinset v₀, h u = u) :
    h = 1 := by
  by_contra hne1
  have hsub : insert v₀ (G.neighborFinset v₀) ⊆ Fix h := by
    intro u hu
    rw [Fix, Finset.mem_filter]
    refine ⟨Finset.mem_univ u, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huN
    · exact hv₀
    · exact hN u huN
  have h58 : 58 ≤ (Fix h).card := by
    have hc : (insert v₀ (G.neighborFinset v₀)).card = 58 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        card_neighborFinset_eq_degree, hG.regular v₀]
    rw [← hc]
    exact Finset.card_le_card hsub
  have hlt3250 : (Fix h).card < 3250 := by
    have hex : ∃ u : V, h u ≠ u := by
      by_contra hall
      push Not at hall
      exact hne1 (by ext u; exact hall u)
    obtain ⟨u, hu⟩ := hex
    have hnot : u ∉ Fix h := fun hm => hu (Finset.mem_filter.mp hm).2
    have hss : Fix h ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => hnot (by rw [heq]; exact Finset.mem_univ u)
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, hG.card_eq] at hlt
  have hgeo := fix_isGeodesicallyClosed hG h
  have hneF : (Fix h).Nonempty := Finset.card_pos.mp (by omega)
  rcases geodesicallyClosed_classification hG hneF hgeo with
    h1 | ⟨c, hcF, _, hcstar⟩ | h5 | h10 | h50 | h3250
  · omega
  · -- `Fix h` is a star `K_{1, m}`, so `|Fix h| ≤ 58`, hence `Fix h = {v₀} ∪ N(v₀)`!
    have hle58 : (Fix h).card ≤ 58 := by
      have hsub_c : Fix h ⊆ insert c (G.neighborFinset c) := by
        intro u hu
        by_cases huc : u = c
        · simp [huc]
        · exact Finset.mem_insert_of_mem ((mem_neighborFinset G c u).mpr (hcstar u hu huc))
      have hc_card : (insert c (G.neighborFinset c)).card = 58 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self c),
          card_neighborFinset_eq_degree, hG.regular c]
      rw [← hc_card]
      exact Finset.card_le_card hsub_c
    have ha0 : a0 h = 58 := by change (Fix h).card = 58; omega
    -- Every `w ∉ Fix h` has a neighbor in `N(v₀) ⊆ Fix h`, so `w ~ h w` would form a triangle!
    have ha1 : a1 G h = 0 := by
      unfold a1 dispSet
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hwh : G.Adj w (h w) := by simpa using (Finset.mem_filter.mp hw).2
      have hw_not_fix : w ∉ insert v₀ (G.neighborFinset v₀) := fun hm =>
        G.loopless.irrefl w (by have := (Finset.mem_filter.mp (hsub hm)).2; rwa [this] at hwh)
      have hwv₀ : v₀ ≠ w := fun heq => hw_not_fix (heq ▸ Finset.mem_insert_self v₀ _)
      have hna : ¬G.Adj v₀ w := fun hadj =>
        hw_not_fix (Finset.mem_insert_of_mem ((mem_neighborFinset G v₀ w).mpr hadj))
      obtain ⟨u, ⟨hv₀u, huw⟩, _⟩ := hG.existsUnique_commonNeighbor hwv₀ hna
      have hhu : h u = u := hN u ((mem_neighborFinset G v₀ u).mpr hv₀u)
      have huhw : G.Adj u (h w) := hhu ▸ h.map_rel_iff.mpr huw
      exact hG.triangle_free huw hwh huhw
    -- Contradict `15 ∣ (8 * a0 h + a1 G h - 65) = 399`!
    have hdvd := (trace_perm_E7_Em8_int hG h).2.2.1
    rw [ha0, ha1] at hdvd
    omega
  · omega
  · omega
  · omega
  · omega

end FixedSubgraphClassification

/-! ## Section 5: Order-7 / $C_{49}$ / $C_7 \times C_7$ / $343 = 7^3 \nmid |\operatorname{Aut}(\Gamma)|$ Obstructions -/

section Order7And343Obstructions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any order-`7` automorphism `x : G ≃g G` of `IsMoore57 G`, `Fix x` is a star `K_{1, m}`
with `1 ≤ m ≤ 57`, `a_0(x) = m + 1 ≡ 2 [MOD 7]`, and `a_0(x) ≤ 58`. -/
theorem order7_fix_is_star {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (x : G ≃g G) (hord : orderOf x = 7) :
    (a0 x) % 7 = 2 ∧
    ∃ c ∈ Fix x, 2 ≤ a0 x ∧ a0 x ≤ 58 ∧ ∀ u ∈ Fix x, u ≠ c → G.Adj c u := by
  have hx7 : x ^ 7 = 1 := hord ▸ pow_orderOf_eq_one x
  have hx_ne1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  -- Every non-fixed orbit of `x` has size `7`, so `a0 x ≡ 3250 ≡ 2 [MOD 7]`.
  have hmod7 : (a0 x) % 7 = 2 := by
    let Snf := (Fix x)ᶜ
    have hsplit : a0 x + Snf.card = 3250 := by
      have h := Finset.card_add_card_compl (Fix x)
      change a0 x + Snf.card = Fintype.card V at h
      rwa [hG.card_eq] at h
    -- Partition `Snf` into orbits of size `7`.
    let σ : Equiv.Perm V := x.toEquiv
    have hσ7 : σ ^ 7 = 1 := by
      rw [← iso_pow_toEquiv x 7, hx7]; rfl
    let orb : V → Finset V := fun u => (Finset.range 7).image (fun i => (σ ^ i) u)
    have hfib : ∀ u ∈ Snf, (Snf.filter (fun z => orb z = orb u)).card = 7 := by
      intro u hu
      have hfu : σ u ≠ u := fun h => (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      have heq : Snf.filter (fun z => orb z = orb u) = orb u := by
        ext z
        simp only [Finset.mem_filter, Snf, Finset.mem_compl, Fix, Finset.mem_univ, true_and,
          orb, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨_, hEq⟩
          have hz : z ∈ (Finset.range 7).image (fun i => (σ ^ i) z) :=
            Finset.mem_image.mpr ⟨0, by decide, rfl⟩
          rw [hEq] at hz
          obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp hz
          exact ⟨i, Finset.mem_range.mp hi, hzi⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨fun h => ?_, ?_⟩
          · have h1 : (σ ^ i) (σ u) = (σ ^ i) u := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact h
            exact hfu ((σ ^ i).injective h1)
          · ext w; simp only [Finset.mem_image, Finset.mem_range]; constructor
            · rintro ⟨j, hj, rfl⟩
              refine ⟨(j + i) % 7, Nat.mod_lt _ (by omega), ?_⟩
              rw [← Equiv.Perm.mul_apply, ← pow_add]
              have hdiv := (Nat.div_add_mod (j + i) 7).symm
              conv_rhs => rw [hdiv, pow_add, pow_mul, hσ7, one_pow, one_mul]
            · rintro ⟨j, hj, rfl⟩
              refine ⟨(j + (7 - i)) % 7, Nat.mod_lt _ (by omega), ?_⟩
              rw [← Equiv.Perm.mul_apply, ← pow_add]
              have hmod_eq : ((j + (7 - i)) % 7 + i) % 7 = j := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt hi),
                  Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              have hdiv := (Nat.div_add_mod ((j + (7 - i)) % 7 + i) 7).symm
              conv_lhs => rw [hdiv, hmod_eq, pow_add, pow_mul, hσ7, one_pow, one_mul]
      rw [heq]
      have hinj : Set.InjOn (fun i => (σ ^ i) u) ↑(Finset.range 7) := fun i hi j hj h =>
        prime_perm_orbit_inj hσ7 hfu (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have h7_dvd : 7 ∣ Snf.card := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := Snf) (t := Snf.image orb)
        (fun y hy => Finset.mem_image_of_mem orb hy)
      rw [hsum]
      refine Finset.dvd_sum fun O hO => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
      rw [hfib y hy]
    obtain ⟨q, hq⟩ := h7_dvd
    omega
  have hneF : (Fix x).Nonempty := Finset.card_pos.mp (by change 0 < a0 x; omega)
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
  · change (Fix x).card % 7 = 2 at hmod7; omega
  · have hle58 : a0 x ≤ 58 := by
      have hsub_c : Fix x ⊆ insert c (G.neighborFinset c) := by
        intro u hu
        by_cases huc : u = c
        · simp [huc]
        · exact Finset.mem_insert_of_mem ((mem_neighborFinset G c u).mpr (hcstar u hu huc))
      have hc_card : (insert c (G.neighborFinset c)).card = 58 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self c),
          card_neighborFinset_eq_degree, hG.regular c]
      rw [← hc_card]
      exact Finset.card_le_card hsub_c
    exact ⟨hmod7, c, hcF, hge2, hle58, hcstar⟩
  · change (Fix x).card % 7 = 2 at hmod7; omega
  · change (Fix x).card % 7 = 2 at hmod7; omega
  · change (Fix x).card % 7 = 2 at hmod7; omega
  · change (Fix x).card < 3250 at hlt3250; omega

/-- **Exact `𝔽_7`-Rank Evaluation on Stars `K_{1, m}` for `N_{-8}` and `N_7`:**
For any order-`7` automorphism `x : G ≃g G` of `IsMoore57 G`:
- `tr(P_x E_{-8}) = 1`,
- `tr(P_x E_7) = a_0(x) - 2`,
- `a_1(x) = 7 a_0(x) + 35`. -/
theorem order7_spectral_traces {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (x : G ≃g G) (hord : orderOf x = 7) :
    (permMatrix x * Em8 G).trace = 1 ∧
    (permMatrix x * E7 G).trace = (a0 x : ℚ) - 2 ∧
    a1 G x = 7 * a0 x + 35 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hmod7, c, hcF, hge2, _, hcstar⟩ := order7_fix_is_star hG x hord
  let σ : Equiv.Perm V := x.toEquiv
  have hx7 : x ^ 7 = 1 := hord ▸ pow_orderOf_eq_one x
  have hσ7 : σ ^ 7 = 1 := by
    rw [← iso_pow_toEquiv x 7, hx7]; rfl
  -- Integer numerator matrix `Nm8Z = 455 I - 65 A + J` (`975 * Em8 = Nm8Z`, `¬ 7 ∣ 975`).
  let Nm8Z : Matrix V V ℤ := Matrix.of fun u v =>
    (if u = v then 455 else 0) - (if G.Adj u v then 65 else 0) + 1
  have hEm8_comm : ∀ u v, Em8 G (σ u) (σ v) = Em8 G u v := fun u v => by
    simp only [Em8, Nm8, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      adjQ, adjMatrix_apply, allOnes_apply, smul_eq_mul]
    have h1 : (σ u = σ v) ↔ (u = v) := σ.injective.eq_iff
    have h2 : G.Adj (σ u) (σ v) ↔ G.Adj u v := x.map_rel_iff
    simp [h1, h2]
  have hEm8_num : ∀ u v, (975 : ℚ) * Em8 G u v = (Nm8Z u v : ℚ) := fun u v => by
    simp only [Em8, Nm8, Nm8Z, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, adjQ, adjMatrix_apply, allOnes_apply, Matrix.of_apply, smul_eq_mul]
    by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj] <;> norm_num
  have htr_m8_rank := prime_order_brauer_trace_rank_core σ hσ7 (Em8 G) (Em8_sq hG) hEm8_comm
    975 (by omega) (by decide) Nm8Z hEm8_num
  -- Evaluate `Matrix.rank (Nm8Z[Fix σ] mod 7) = 1`!
  let FixT := { u : V // σ u = u }
  let M : Matrix FixT FixT (ZMod 7) := Matrix.of fun u v => (Nm8Z u.1 v.1 : ZMod 7)
  let sgn : FixT → ZMod 7 := fun u => if u.1 = c then 1 else -1
  have hM_outer : ∀ u v : FixT, M u v = sgn u * sgn v := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have huF : u ∈ Fix x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hvF : v ∈ Fix x := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    change (Nm8Z u v : ZMod 7) = sgn ⟨u, hu⟩ * sgn ⟨v, hv⟩
    have h456 : (456 : ZMod 7) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff 456 1 7).mpr rfl
    have h64 : (64 : ZMod 7) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff 64 1 7).mpr rfl
    by_cases huc : u = c <;> by_cases hvc : v = c
    · subst huc; subst hvc
      simp [Nm8Z, sgn, h456]
    · subst huc
      have hadj : G.Adj u v := hcstar v hvF hvc
      simp [Nm8Z, sgn, hvc, Ne.symm hvc, hadj, h64]
    · subst hvc
      have hadj : G.Adj u v := (hcstar u huF huc).symm
      simp [Nm8Z, sgn, huc, hadj, h64]
    · have hna : ¬G.Adj u v := fun hadj =>
        hG.triangle_free (hcstar u huF huc) hadj (hcstar v hvF hvc)
      by_cases huv : u = v
      · subst huv; simp [Nm8Z, sgn, huc, h456]
      · simp [Nm8Z, sgn, huc, hvc, huv, hna]
  have hrank_M : Matrix.rank M = 1 := by
    have hrange_eq : LinearMap.range M.mulVecLin = Submodule.span (ZMod 7) {sgn} := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨∑ v : FixT, sgn v * w v, ?_⟩
        ext u
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          hM_outer]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by ring
      · rw [Submodule.span_singleton_le_iff_mem]
        let c_fix : FixT := ⟨c, (Finset.mem_filter.mp hcF).2⟩
        refine ⟨Pi.single c_fix (1 : ZMod 7), ?_⟩
        ext u
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM_outer,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, sgn, c_fix, mul_one]
    have hsgn_ne : sgn ≠ 0 := by
      intro h0
      have hc0 := congrFun h0 ⟨c, (Finset.mem_filter.mp hcF).2⟩
      simp [sgn] at hc0
    change Module.finrank (ZMod 7) (LinearMap.range M.mulVecLin) = 1
    rw [hrange_eq, finrank_span_singleton hsgn_ne]
  have htr_m8 : (permMatrix x * Em8 G).trace = 1 := by
    rw [permMatrix_eq_permMat, htr_m8_rank, hrank_M]; simp
  have h15_m8 := trace_perm_Em8 hG x
  rw [htr_m8] at h15_m8
  have ha1_q : (a1 G x : ℚ) = 7 * (a0 x : ℚ) + 35 := by linarith
  have ha1_eq : a1 G x = 7 * a0 x + 35 := by exact_mod_cast ha1_q
  have h15_7 := trace_perm_E7 hG x
  rw [ha1_q] at h15_7
  have htr_7 : (permMatrix x * E7 G).trace = (a0 x : ℚ) - 2 := by linarith
  exact ⟨htr_m8, htr_7, ha1_eq⟩

/-- **Computer-Free Elimination of `C_{49}`:**
No automorphism `g : G ≃g G` of `IsMoore57 G` has order `49`. -/
theorem no_order_49_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (g : G ≃g G) : orderOf g ≠ 49 := by
  intro hord
  let x : G ≃g G := g ^ 7
  have hord_x : orderOf x = 7 := by
    dsimp only [x]
    rw [orderOf_pow, hord]
    decide
  obtain ⟨hmod7, c, hcF, hge2, hle58, hcstar⟩ := order7_fix_is_star hG x hord_x
  obtain ⟨_, htr_x7, _⟩ := order7_spectral_traces hG x hord_x
  -- Apply `order49_sub_trace_pow7_dvd` to `permMatrix g` restricted to `range (E7 G).toLin'`.
  let V7 := LinearMap.range (E7 G).toLin'
  have hV7_inv : ∀ v ∈ V7, (permMatrix g).toLin' v ∈ V7 := by
    rintro v ⟨w, rfl⟩
    refine ⟨(permMatrix g).toLin' w, ?_⟩
    calc (E7 G).toLin' ((permMatrix g).toLin' w) = ((E7 G).toLin'.comp (permMatrix g).toLin') w := rfl
      _ = (E7 G * permMatrix g).toLin' w := by rw [← Matrix.toLin'_mul]
      _ = (permMatrix g * E7 G).toLin' w := by rw [permMatrix_comm_E7]
      _ = (permMatrix g).toLin' ((E7 G).toLin' w) := by rw [Matrix.toLin'_mul]; rfl
  let T7 : Module.End ℚ V7 := (permMatrix g).toLin'.restrict hV7_inv
  have hT7_pow : ∀ k (y : V7), (((T7 ^ k) y : V7) : V → ℚ) = ((permMatrix (g ^ k)).toLin') (y : V → ℚ) := by
    intro k y
    induction k with
    | zero => simp [permMatrix_one]
    | succ k ihk =>
      rw [pow_succ', Module.End.mul_apply]
      change (permMatrix g).toLin' (((T7 ^ k) y : V7) : V → ℚ) = _
      rw [ihk, permMatrix_pow, permMatrix_pow, pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply]
  have hT7_49 : T7 ^ 49 = 1 := by
    apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    have hg49 : g ^ 49 = 1 := hord ▸ pow_orderOf_eq_one g
    rw [hT7_pow 49 ⟨v, hv⟩, hg49, permMatrix_one]; simp
  obtain ⟨k49, hk49⟩ := order49_sub_trace_pow7_dvd T7 hT7_49
  have hdim_V7 : Module.finrank ℚ V7 = 1729 := by
    have hidemp : IsIdempotentElem (E7 G).toLin' := by
      show (E7 G).toLin'.comp (E7 G).toLin' = (E7 G).toLin'
      rw [← Matrix.toLin'_mul, E7_sq hG]
    have htr := ((LinearMap.isProj_range_iff_isIdempotentElem (E7 G).toLin').mpr hidemp).trace
    rw [Matrix.trace_toLin'_eq, trace_E7 hG] at htr
    exact_mod_cast htr.symm
  have htr_T7_7 : LinearMap.trace ℚ V7 (T7 ^ 7) = (permMatrix x * E7 G).trace := by
    have hres_eq : T7 ^ 7 = (permMatrix x).toLin'.restrict (fun v hv => by
        obtain ⟨w, rfl⟩ := hv
        refine ⟨(permMatrix x).toLin' w, ?_⟩
        calc (E7 G).toLin' ((permMatrix x).toLin' w) = ((E7 G).toLin'.comp (permMatrix x).toLin') w := rfl
          _ = (E7 G * permMatrix x).toLin' w := by rw [← Matrix.toLin'_mul]
          _ = (permMatrix x * E7 G).toLin' w := by rw [permMatrix_comm_E7]
          _ = (permMatrix x).toLin' ((E7 G).toLin' w) := by rw [Matrix.toLin'_mul]; rfl) := by
      apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; exact hT7_pow 7 ⟨v, hv⟩
    rw [hres_eq, trace_mul_idemp_eq_trace_restrict (E7_sq hG) (permMatrix_comm_E7 x)]
  rw [hdim_V7, htr_T7_7, htr_x7] at hk49
  have ha0_eq_16 : a0 x = 16 := by
    have hz : (1731 : ℤ) - (a0 x : ℤ) = 49 * (k49 : ℤ) := by
      have : (1729 : ℚ) - ((a0 x : ℚ) - 2) = 49 * (k49 : ℚ) := hk49
      exact_mod_cast (by linarith : (1731 : ℚ) - (a0 x : ℚ) = 49 * (k49 : ℚ))
    omega
  -- Center `c` of `Fix x ≅ K_{1, 15}` is unique (every leaf has `deg_{Fix x} = 1 < 15`), so `g c = c`!
  have hgc : g c = c := by
    have hgx_mem : g c ∈ Fix x := by
      rw [Fix, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomm : x * g = g * x := by dsimp only [x]; rw [← pow_succ, ← pow_succ']
      have h1 : x (g c) = (x * g) c := rfl
      rw [h1, hcomm]
      change g (x c) = g c
      rw [(Finset.mem_filter.mp hcF).2]
    by_contra hne
    -- Every leaf `u ∈ (Fix x).erase c` (15 leaves!) maps to `g u ∈ Fix x` adjacent to `g c`!
    -- Since `g c ≠ c`, `c` is adjacent to `g c` and also to every `u ∈ Fix x \ {c}`, so `g c`
    -- has ONLY `c` as neighbor in `Fix x` (`deg_{Fix x}(g c) = 1`), yet `g` preserves degree `15`!
    have hdeg_c : (G.neighborFinset c ∩ Fix x).card = 15 := by
      have heq : G.neighborFinset c ∩ Fix x = (Fix x).erase c := by
        ext u
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hcu, huF⟩; exact ⟨hcu.ne.symm, huF⟩
        · rintro ⟨huc, huF⟩; exact ⟨hcstar u huF huc, huF⟩
      rw [heq, Finset.card_erase_of_mem hcF]
      change a0 x - 1 = 15; omega
    have hdeg_gc : (G.neighborFinset (g c) ∩ Fix x).card = 15 := by
      rw [← hdeg_c]
      refine Finset.card_bij (fun u _ => g.symm u) ?_ ?_ ?_
      · intro u hu
        have h1 : G.Adj (g c) u := (mem_neighborFinset G (g c) u).mp (Finset.mem_inter.mp hu).1
        have h2 : u ∈ Fix x := (Finset.mem_inter.mp hu).2
        refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G c (g.symm u)).mpr ?_, ?_⟩
        · rw [← g.map_rel_iff, g.apply_symm_apply]; exact h1
        · rw [Fix, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hcomm : g * x = x * g := by dsimp only [x]; rw [← pow_succ', ← pow_succ]
          apply g.injective
          change (g * x) (g.symm u) = g (g.symm u)
          rw [hcomm, g.apply_symm_apply]
          change x (g (g.symm u)) = u
          rw [g.apply_symm_apply, (Finset.mem_filter.mp h2).2]
      · intro u₁ _ u₂ _ h; exact g.symm.injective h
      · intro u hu
        have h1 : G.Adj c u := (mem_neighborFinset G c u).mp (Finset.mem_inter.mp hu).1
        have h2 : u ∈ Fix x := (Finset.mem_inter.mp hu).2
        refine ⟨g u, Finset.mem_inter.mpr ⟨(mem_neighborFinset G (g c) (g u)).mpr (g.map_rel_iff.mpr h1), ?_⟩,
          g.symm_apply_apply u⟩
        rw [Fix, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcomm : x * g = g * x := by dsimp only [x]; rw [← pow_succ, ← pow_succ']
        change (x * g) u = g u
        rw [hcomm]; change g (x u) = g u; rw [(Finset.mem_filter.mp h2).2]
    have hdeg_gc_le1 : G.neighborFinset (g c) ∩ Fix x ⊆ {c} := by
      intro u hu
      rw [Finset.mem_singleton]
      by_contra huc
      have h1 : G.Adj c (g c) := hcstar (g c) hgx_mem hne
      have h2 : G.Adj (g c) u := (mem_neighborFinset G (g c) u).mp (Finset.mem_inter.mp hu).1
      have h3 : G.Adj c u := hcstar u (Finset.mem_inter.mp hu).2 huc
      exact hG.triangle_free h1 h2 h3
    have hle1 := Finset.card_le_card hdeg_gc_le1
    rw [hdeg_gc, Finset.card_singleton] at hle1
    omega
  -- By `neighborhood_faithful`, `x = g ^ 7` cannot fix all `57` neighbors of `c`.
  have hex_move : ∃ u ∈ G.neighborFinset c, x u ≠ u := by
    by_contra hall
    push Not at hall
    have hx1 : x = 1 := neighborhood_faithful hG x c (Finset.mem_filter.mp hcF).2 hall
    rw [hx1, orderOf_one] at hord_x; omega
  obtain ⟨u, huN, hxu⟩ := hex_move
  -- The `g`-orbit of `u` inside `G.neighborFinset c` has exact size `49` and is disjoint from the
  -- `15` fixed leaves `(Fix x).erase c ⊆ G.neighborFinset c`, forcing `49 + 15 = 64 ≤ 57`!
  let orb49 : Finset V := (Finset.range 49).image (fun i => (g ^ i) u)
  have hpow_c : ∀ i : ℕ, (g ^ i) c = c := fun i => by
    induction i with
    | zero => rfl
    | succ i ihi => rw [pow_succ']; change g ((g ^ i) c) = c; rw [ihi, hgc]
  have horb49_sub : orb49 ⊆ G.neighborFinset c := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_neighborFinset, ← hpow_c i]
    exact (g ^ i).map_rel_iff.mpr ((mem_neighborFinset G c u).mp huN)
  have horb49_inj : Set.InjOn (fun i => (g ^ i) u) ↑(Finset.range 49) := by
    intro i hi j hj heq
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi heq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hi49 : i < 49 := Finset.mem_range.mp hi
    have hj49 : j < 49 := Finset.mem_range.mp hj
    have hd_pos : 0 < j - i := by omega
    have hd_lt : j - i < 49 := by omega
    have hfix_d : (g ^ (j - i)) u = u := by
      apply (g ^ i).injective
      change ((g ^ i) * (g ^ (j - i))) u = (g ^ i) u
      rw [← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    -- `gcd(j - i, 49)` divides `49` and is `< 49`, hence divides `7`!
    have hgcd_dvd7 : Nat.gcd (j - i) 49 ∣ 7 := by
      have hdvd49 : Nat.gcd (j - i) 49 ∣ 7 ^ 2 := by
        simpa [show (7 : ℕ) ^ 2 = 49 by norm_num] using Nat.gcd_dvd_right (j - i) 49
      have hle_d : Nat.gcd (j - i) 49 ≤ j - i := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)
      obtain ⟨k, hk2, hgk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdvd49
      interval_cases k
      · rw [hgk]; decide
      · rw [hgk]; decide
      · rw [hgk] at hle_d; omega
    -- Write `Nat.gcd (j - i) 49` as an integer linear combination of `(j - i)` and `49`, so `g ^ gcd` fixes `u`,
    -- hence `x = g ^ 7` fixes `u`, contradicting `hxu`!
    have hfix_7 : x u = u := by
      have hg49 : g ^ 49 = 1 := hord ▸ pow_orderOf_eq_one g
      have hpow_zpow : ∀ z : ℤ, (g ^ z) u = u → ∀ m : ℤ, (g ^ (z * m)) u = u := by
        intro z hz m
        rw [zpow_mul g z m]
        induction m using Int.induction_on with
        | zero => rfl
        | succ n ihn =>
          rw [zpow_add, zpow_one]; change ((g ^ z) ^ (n : ℤ)) ((g ^ z) u) = u; rw [hz, ihn]
        | pred n ihn =>
          rw [zpow_sub, zpow_one]
          have hinv : (g ^ z)⁻¹ u = u := by apply (g ^ z).injective; simp [hz]
          change ((g ^ z) ^ (-(n : ℤ))) ((g ^ z)⁻¹ u) = u; rw [hinv, ihn]
      have hzd : (g ^ ((j - i : ℕ) : ℤ)) u = u := by simpa using hfix_d
      have hz49 : (g ^ (49 : ℤ)) u = u := by
        change (g ^ (49 : ℕ)) u = u; rw [hg49]; rfl
      have hbez : ((Nat.gcd (j - i) 49 : ℕ) : ℤ) =
          ((j - i : ℕ) : ℤ) * Nat.gcdA (j - i) 49 + (49 : ℤ) * Nat.gcdB (j - i) 49 :=
        Nat.gcd_eq_gcd_ab (j - i) 49
      have hfix_gcd : (g ^ ((Nat.gcd (j - i) 49 : ℕ) : ℤ)) u = u := by
        rw [hbez, zpow_add]
        change (g ^ (((j - i : ℕ) : ℤ) * Nat.gcdA (j - i) 49))
          ((g ^ ((49 : ℤ) * Nat.gcdB (j - i) 49)) u) = u
        rw [hpow_zpow 49 hz49 _, hpow_zpow ((j - i : ℕ) : ℤ) hzd _]
      obtain ⟨q, hq⟩ := hgcd_dvd7
      have h7z : (7 : ℤ) = ((Nat.gcd (j - i) 49 : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
      have hfx : (g ^ (7 : ℤ)) u = u := by rw [h7z]; exact hpow_zpow _ hfix_gcd (q : ℤ)
      simpa [x] using hfx
    exact hxu hfix_7
  have horb49_card : orb49.card = 49 := by
    rw [Finset.card_image_of_injOn horb49_inj, Finset.card_range]
  have hleaves_sub : (Fix x).erase c ⊆ G.neighborFinset c := by
    intro w hw
    rw [mem_neighborFinset]
    exact hcstar w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
  have hdisj : Disjoint orb49 ((Fix x).erase c) := by
    rw [Finset.disjoint_left]
    intro w hwo hwl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwo
    have hxw : x ((g ^ i) u) = (g ^ i) u := (Finset.mem_filter.mp (Finset.mem_erase.mp hwl).2).2
    have hcomm : x * g ^ i = g ^ i * x := by
      dsimp only [x]; rw [← pow_add, ← pow_add, add_comm]
    apply hxu
    apply (g ^ i).injective
    change (g ^ i * x) u = (g ^ i) u
    rw [← hcomm]
    exact hxw
  have hunion_le := Finset.card_le_card (Finset.union_subset horb49_sub hleaves_sub)
  rw [Finset.card_union_of_disjoint hdisj, horb49_card, Finset.card_erase_of_mem hcF,
    card_neighborFinset_eq_degree, hG.regular c] at hunion_le
  change 49 + (a0 x - 1) ≤ 57 at hunion_le
  omega

/-- **Reduction of Any Order-`49` Subgroup `E` to `|Fix(E)| = 2`:**
Every subgroup `E ≤ Aut(Γ)` of order `49` has `|Fix(E)| = 2` (`Fix(E) ≅ K_2`). -/
theorem order_49_subgroup_fix_card_two {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (E : Subgroup (G ≃g G)) (hcardE : Nat.card E = 49) :
    haveI := Classical.decPred (fun v : V => ∀ g ∈ E, g v = v)
    (Finset.univ.filter fun v : V => ∀ g ∈ E, g v = v).card = 2 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE' : Fintype.card E = 49 := by rwa [← Nat.card_eq_fintype_card]
  let FE : Finset V := Finset.univ.filter fun v : V => ∀ g ∈ E, g v = v
  -- Every non-identity element of `E` has prime order `7` (by `no_order_49_aut`).
  have hord7 : ∀ g ∈ E, g ≠ 1 → orderOf g = 7 := by
    intro g hg hne
    have hdvd49 : orderOf g ∣ 49 := by
      have := Subgroup.orderOf_dvd_natCard E hg
      rwa [hcardE] at this
    have h49 : 49 = 7 ^ 2 := by norm_num
    rw [h49] at hdvd49
    obtain ⟨k, hk2, hok⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdvd49
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hok)) hne
    · simpa using hok
    · exact absurd (by simpa using hok) (no_order_49_aut hG g)
  -- Orbit-stabilizer mod `7`: every non-fixed `E`-orbit has size `7` or `49`, so `|FE| ≡ 3250 ≡ 2 [MOD 7]`.
  have hmod7 : FE.card % 7 = 2 := by
    -- Every `E`-orbit has size dividing `49`; orbits of size `1` are `FE`, others have size `7` or `49`.
    let orb : V → Finset V := fun u => Finset.univ.image (fun g : E => g.1 u)
    have h7_dvd_compl : 7 ∣ FEᶜ.card := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := FEᶜ) (t := FEᶜ.image orb)
        (fun y hy => Finset.mem_image_of_mem orb hy)
      rw [hsum]
      refine Finset.dvd_sum fun O hO => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
      -- Fiber of `orb y` inside `FEᶜ` is literally `orb y`, whose size is `[E : stab(y)] ∈ {7, 49}`!
      have hfib_eq : FEᶜ.filter (fun z => orb z = orb y) = orb y := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_compl, FE, Finset.mem_univ, true_and,
          orb, Finset.mem_image]
        constructor
        · rintro ⟨_, hEq⟩
          have hz : z ∈ Finset.univ.image (fun g : E => g.1 z) :=
            Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
          rw [hEq] at hz
          obtain ⟨g, _, hgz⟩ := Finset.mem_image.mp hz
          exact ⟨g, hgz⟩
        · rintro ⟨g, rfl⟩
          refine ⟨fun hall => ?_, ?_⟩
          · apply Finset.mem_compl.mp hy
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ y, fun h hh => ?_⟩
            have hgh : g.1 * h * g.1⁻¹ ∈ E := E.mul_mem (E.mul_mem g.2 hh) (E.inv_mem g.2)
            have hfix := hall (g.1 * h * g.1⁻¹) hgh
            apply g.1.injective
            have hstep : (g.1 * h * g.1⁻¹) (g.1 y) = g.1 (h y) := by
              change g.1 (h ((g.1⁻¹ * g.1) y)) = g.1 (h y)
              rw [inv_mul_cancel]; rfl
            rw [hstep] at hfix
            exact hfix
          · ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
            · rintro ⟨h, rfl⟩; exact ⟨h * g, rfl⟩
            · rintro ⟨h, rfl⟩
              refine ⟨h * g⁻¹, ?_⟩
              change h.1 ((g.1⁻¹ * g.1) y) = h.1 y
              rw [inv_mul_cancel]; rfl
      rw [hfib_eq]
      -- Count `|orb y| = [E : stab(y)]` via stabilizer subgroup of `E`.
      let stab : Subgroup E := {
        carrier := { g : E | g.1 y = y }
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb => by change a.1 (b.1 y) = y; rw [hb, ha]
        inv_mem' := fun {a} ha => by
          apply a.1.injective
          change (a.1 * a.1⁻¹) y = a.1 y
          rw [mul_inv_cancel]; exact ha.symm
      }
      have hcard_orb : (orb y).card * Fintype.card stab = 49 := by
        rw [← hcardE']
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun g : E => g.1 y)
          (s := Finset.univ) (t := orb y) (fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
        have hfib_stab : ∀ w ∈ orb y, (Finset.univ.filter (fun g : E => g.1 y = w)).card = Fintype.card stab := by
          intro w hw
          obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hw
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
          · intro g hg
            rw [Finset.mem_filter] at hg ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            change g₀.1⁻¹ (g.1 y) = y
            rw [hg.2]
            change (g₀.1⁻¹ * g₀.1) y = y
            rw [inv_mul_cancel]; rfl
          · intro g₁ _ g₂ _ h; exact mul_left_cancel h
          · intro s hs
            refine ⟨g₀ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            change g₀.1 (s.1 y) = g₀.1 y
            rw [(Finset.mem_filter.mp hs).2]
        rw [Finset.card_univ] at hpart
        rw [hpart, Finset.sum_congr rfl hfib_stab, Finset.sum_const, smul_eq_mul]
      have hne1 : (orb y).card ≠ 1 := by
        intro h1
        apply Finset.mem_compl.mp hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ y, fun g hg => ?_⟩
        have hmem_y : y ∈ orb y := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
        have hmem_gy : g y ∈ orb y := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        rw [hw, Finset.mem_singleton] at hmem_y hmem_gy
        exact hmem_gy.trans hmem_y.symm
      have hdvd : (orb y).card ∣ 49 := ⟨Fintype.card stab, hcard_orb.symm⟩
      have h49 : 49 = 7 ^ 2 := by norm_num
      rw [h49] at hdvd
      obtain ⟨k, hk2, hok⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdvd
      interval_cases k
      · exact absurd (by simpa using hok) hne1
      · rw [hok]; decide
      · rw [hok]; decide
    have hsplit : FE.card + FEᶜ.card = 3250 := by
      have := Finset.card_add_card_compl FE
      rwa [hG.card_eq] at this
    obtain ⟨q, hq⟩ := h7_dvd_compl
    omega
  -- Classify `FE` via `geodesicallyClosed_classification`: must be a star `K_{1, m}` (`m ≥ 1`).
  have hFE_geo : IsGeodesicallyClosed G FE := fixSet_isGeodesicallyClosed hG (E : Set (G ≃g G))
  have hFE_ne : FE.Nonempty := Finset.card_pos.mp (by omega)
  have hFE_lt : FE.card < 3250 := by
    have hex_g : ∃ g : E, g ≠ 1 := by
      have h1lt : 1 < Fintype.card E := by omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1lt
      by_cases ha : a = 1
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    obtain ⟨⟨g, hgE⟩, hg1⟩ := hex_g
    have hg_ne1 : g ≠ 1 := fun h => hg1 (Subtype.ext h)
    obtain ⟨u, hu⟩ : ∃ u : V, g u ≠ u := by
      by_contra hall; push Not at hall; exact hg_ne1 (by ext u; exact hall u)
    have hnot : u ∉ FE := fun hm => hu ((Finset.mem_filter.mp hm).2 g hgE)
    have hss : FE ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => hnot (by rw [heq]; exact Finset.mem_univ u)
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_univ, hG.card_eq] at hlt
  rcases geodesicallyClosed_classification hG hFE_ne hFE_geo with
    h1 | ⟨c, hcFE, hge2, hcstar⟩ | h5 | h10 | h50 | h3250
  · omega
  · -- Suppose `|FE| ≥ 3` (`m_E ≥ 2`). Then `c` is the UNIQUE center of `FE`, and for EVERY
    -- `1 ≠ g ∈ E`, `Fix g ⊇ FE` is a star whose center MUST also be `c` (`Fix g ⊆ {c} ∪ N(c)`),
    -- so `E` acts FREELY on `Γ₂(c)` (`3192` vertices), contradicting `49 ∤ 3192`!
    by_contra hne2
    change FE.card ≠ 2 at hne2
    have hge3 : 3 ≤ FE.card := by omega
    let H2 : Finset V := (insert c (G.neighborFinset c))ᶜ
    have hH2_card : H2.card = 3192 := (secondNeighborhood_is_56_regular_3192 hG c).1
    have hE_pres_H2 : ∀ g ∈ E, ∀ w ∈ H2, g w ∈ H2 := by
      intro g hg w hw
      have hgc : g c = c := (Finset.mem_filter.mp hcFE).2 g hg
      rw [Finset.mem_compl, Finset.mem_insert, mem_neighborFinset, not_or] at hw ⊢
      refine ⟨fun h => hw.1 (g.injective (h.trans hgc.symm)), fun hadj => hw.2 ?_⟩
      rw [← g.map_rel_iff, hgc]; exact hadj
    have hE_free_H2 : ∀ g ∈ E, g ≠ 1 → ∀ w ∈ H2, g w ≠ w := by
      intro g hg hne1 w hw hgw
      obtain ⟨_, c', hc'F, _, _, hc'star⟩ := order7_fix_is_star hG g (hord7 g hg hne1)
      have hFE_sub : FE ⊆ Fix g := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2 g hg⟩
      -- Since `|FE| ≥ 3`, `c` has at least `2` neighbors in `FE ⊆ Fix g`, forcing `c' = c`!
      have hc'_eq : c' = c := by
        by_contra hcc'
        have h2leaves : 2 ≤ (FE.erase c).card := by rw [Finset.card_erase_of_mem hcFE]; omega
        have hex_leaf : ∃ u ∈ FE.erase c, u ≠ c' := by
          have hne_s : ((FE.erase c).erase c').Nonempty := by
            rw [← Finset.card_pos]
            by_cases hm : c' ∈ FE.erase c
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
          obtain ⟨u, hu⟩ := hne_s
          exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
        obtain ⟨u, hu, huc'⟩ := hex_leaf
        have huc : u ≠ c := (Finset.mem_erase.mp hu).1
        have huFE : u ∈ FE := (Finset.mem_erase.mp hu).2
        have h1 : G.Adj c u := hcstar u huFE huc
        have h2 : G.Adj c' u := hc'star u (hFE_sub huFE) huc'
        have h3 : G.Adj c' c := hc'star c (hFE_sub hcFE) (Ne.symm hcc')
        exact hG.triangle_free h3 h1 h2
      rw [hc'_eq] at hc'star
      have hwF : w ∈ Fix g := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgw⟩
      have hwc : w ≠ c := fun h => (Finset.mem_compl.mp hw) (by rw [h]; exact Finset.mem_insert_self c _)
      exact (Finset.mem_compl.mp hw)
        (Finset.mem_insert_of_mem ((mem_neighborFinset G c w).mpr (hc'star w hwF hwc)))
    -- Since `E` acts freely on `H2`, every `E`-orbit in `H2` has exact size `49`, so `49 ∣ 3192`, impossible!
    let orb : V → Finset V := fun u => Finset.univ.image (fun g : E => g.1 u)
    have h49_dvd : 49 ∣ H2.card := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := H2) (t := H2.image orb)
        (fun y hy => Finset.mem_image_of_mem orb hy)
      rw [hsum]
      refine Finset.dvd_sum fun O hO => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
      have hfib_eq : H2.filter (fun z => orb z = orb y) = orb y := by
        ext z
        simp only [Finset.mem_filter, orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hEq⟩
          have hz : z ∈ Finset.univ.image (fun g : E => g.1 z) :=
            Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
          rw [hEq] at hz
          obtain ⟨g, _, hgz⟩ := Finset.mem_image.mp hz
          exact ⟨g, hgz⟩
        · rintro ⟨g, rfl⟩
          refine ⟨hE_pres_H2 g.1 g.2 y hy, ?_⟩
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
          · rintro ⟨h, rfl⟩; exact ⟨h * g, rfl⟩
          · rintro ⟨h, rfl⟩
            refine ⟨h * g⁻¹, ?_⟩
            change h.1 ((g.1⁻¹ * g.1) y) = h.1 y
            rw [inv_mul_cancel]; rfl
      rw [hfib_eq]
      have hinj : Function.Injective (fun g : E => g.1 y) := by
        intro g₁ g₂ heq
        by_contra hne
        have hprod_ne : g₁.1⁻¹ * g₂.1 ≠ 1 := fun h => hne (Subtype.ext (inv_mul_eq_one.mp h))
        have hprod_mem : g₁.1⁻¹ * g₂.1 ∈ E := E.mul_mem (E.inv_mem g₁.2) g₂.2
        apply hE_free_H2 _ hprod_mem hprod_ne y hy
        change g₁.1⁻¹ (g₂.1 y) = y
        dsimp only at heq
        rw [← heq]
        change (g₁.1⁻¹ * g₁.1) y = y
        rw [inv_mul_cancel]; rfl
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardE']
    rw [hH2_card] at h49_dvd
    omega
  · omega
  · omega
  · omega
  · omega

/-- **No Subgroup of Order `343 = 7^3`:**
No subgroup `P ≤ Aut(Γ)` of `IsMoore57 G` has order `343` (simultaneously eliminating all `5`
groups of order `343`, including exponent-`7` `C_7^3` and `Heis(𝔽_7)`). -/
theorem no_subgroup_card_343 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (P : Subgroup (G ≃g G)) : Nat.card P ≠ 343 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  intro hcardP
  have hcardP' : Fintype.card P = 343 := by rwa [← Nat.card_eq_fintype_card]
  -- Every non-identity element `x ∈ P` has prime order `7` (since `no_order_49_aut` rules out
  -- orders `49` and `343` — if `orderOf x = 343`, then `orderOf (x^7) = 49`!).
  have hord7 : ∀ x : P, x ≠ 1 → orderOf x.1 = 7 := by
    intro x hne
    have hne1 : x.1 ≠ 1 := fun h => hne (Subtype.ext h)
    have hdvd : orderOf x.1 ∣ 343 := by
      have := Subgroup.orderOf_dvd_natCard P x.2
      rwa [hcardP] at this
    have h343 : 343 = 7 ^ 3 := by norm_num
    rw [h343] at hdvd
    obtain ⟨k, hk3, hok⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hdvd
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hok)) hne1
    · simpa using hok
    · exact absurd (by simpa using hok) (no_order_49_aut hG x.1)
    · have hord_pow7 : orderOf (x.1 ^ 7) = 49 := by
        rw [orderOf_pow, hok]; decide
      exact absurd hord_pow7 (no_order_49_aut hG (x.1 ^ 7))
  -- Build the `P`-invariant projection idempotent `Q = (1 / 343) • ∑_{x ∈ P} (permMatrix x * Em8 G)`.
  let Q : Matrix V V ℚ := (1 / 343 : ℚ) • ∑ x : P, permMatrix x.1 * Em8 G
  have hQ_sq : Q * Q = Q := by
    have hsum_mul : ∀ y : P, (∑ x : P, permMatrix x.1) * permMatrix y.1 = ∑ x : P, permMatrix x.1 := by
      intro y
      rw [Finset.sum_mul]
      have hterm : ∀ x : P, permMatrix x.1 * permMatrix y.1 = permMatrix (y * x).1 := fun x => by
        rw [permMatrix_eq_permMat, permMatrix_eq_permMat, permMatrix_eq_permMat, ← permMat_mul]
        rfl
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun _ => rfl)
    have hQ_alt : Q = (1 / 343 : ℚ) • ((∑ x : P, permMatrix x.1) * Em8 G) := by
      simp [Q, Finset.sum_mul]
    rw [hQ_alt]
    have hcomm_sum : (∑ x : P, permMatrix x.1) * Em8 G = Em8 G * (∑ x : P, permMatrix x.1) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => permMatrix_comm_Em8 x.1
    calc (1 / 343 : ℚ) • ((∑ x : P, permMatrix x.1) * Em8 G) *
          ((1 / 343 : ℚ) • ((∑ x : P, permMatrix x.1) * Em8 G))
        = ((1 / 343 : ℚ) * (1 / 343 : ℚ)) •
            ((∑ x : P, permMatrix x.1) * (Em8 G * (∑ x : P, permMatrix x.1)) * Em8 G) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
      _ = ((1 / 343 : ℚ) * (1 / 343 : ℚ)) •
            (((∑ x : P, permMatrix x.1) * (∑ x : P, permMatrix x.1)) * (Em8 G * Em8 G)) := by
          rw [← hcomm_sum]; simp [Matrix.mul_assoc]
      _ = ((1 / 343 : ℚ) * (1 / 343 : ℚ)) •
            ((343 : ℚ) • (∑ x : P, permMatrix x.1) * Em8 G) := by
          rw [Em8_sq hG, Finset.mul_sum, Finset.sum_congr rfl (fun y _ => hsum_mul y),
            Finset.sum_const, Finset.card_univ, hcardP', ← Nat.cast_smul_eq_nsmul ℚ 343]
          simp [Nat.cast_ofNat]
      _ = (1 / 343 : ℚ) • ((∑ x : P, permMatrix x.1) * Em8 G) := by
          rw [Matrix.smul_mul, smul_smul]
          congr 1; norm_num
  -- Since `Q * Q = Q`, `Q.trace = finrank ℚ (range Q.toLin') ∈ ℕ`!
  have hQ_trace_nat : ∃ d : ℕ, Q.trace = (d : ℚ) := by
    have hidemp : IsIdempotentElem Q.toLin' := by
      show Q.toLin'.comp Q.toLin' = Q.toLin'
      rw [← Matrix.toLin'_mul, hQ_sq]
    refine ⟨Module.finrank ℚ (LinearMap.range Q.toLin'), ?_⟩
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem Q.toLin').mpr hidemp).trace
  -- Compute `Q.trace = (1520 + 342 * 1) / 343 = 1862 / 343 = 38 / 7 ∉ ℕ`!
  have hQ_trace_val : Q.trace = 1862 / 343 := by
    simp only [Q, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : P))]
    have h1_tr : (permMatrix (1 : P).1 * Em8 G).trace = 1520 := by
      change (permMatrix (1 : G ≃g G) * Em8 G).trace = 1520
      rw [permMatrix_one, Matrix.one_mul, trace_Em8 hG]
    have hother_tr : ∀ x ∈ (Finset.univ : Finset P).erase 1, (permMatrix x.1 * Em8 G).trace = 1 := by
      intro x hx
      exact (order7_spectral_traces hG x.1 (hord7 x (Finset.mem_erase.mp hx).1)).1
    rw [h1_tr, Finset.sum_congr rfl hother_tr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (1 : P)), Finset.card_univ, hcardP']
    norm_num
  obtain ⟨d, hd⟩ := hQ_trace_nat
  rw [hQ_trace_val] at hd
  have h343 : 343 * d = 1862 := by
    have hq : (343 : ℚ) * (d : ℚ) = 1862 := by linarith
    exact_mod_cast hq
  omega

/-- **`343 = 7^3 ∤ |Aut(Γ)|` for Every `IsMoore57 G` (No Assumption on `Aut(G)`):**
For every degree-57 Moore graph `G`, `343` does not divide `|Aut(G)|`. -/
theorem not_343_dvd_card_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    ¬ 343 ∣ Nat.card (G ≃g G) := by
  intro hdvd
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow : 7 ^ 3 ∣ Nat.card (G ≃g G) := by simpa using hdvd
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 7 hpow
  exact no_subgroup_card_343 hG P (by rw [hP]; norm_num)

end Order7And343Obstructions

/-! ## Section 6: $C_4$-Isolation, Odd-Order $a_1 \le 500$, & $p = 5$ Equitability -/

section DispSetAndP5Equitability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **$C_4$-Isolation / Strict `2`-Regularity of Displacement Sets:**
In any diameter-2 Moore graph `G`, for any automorphism `g` and step `k` such that
`(g ^ (2 * k)) u ≠ u` for all `u ∈ S_k(g)`, the induced subgraph on `S_k(g)` is strictly
`2`-regular: `N(u) ∩ S_k(g) = {g^k(u), g^(-k)(u)}`. -/
theorem dispSet_two_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (g : G ≃g G) (k : ℕ)
    (hno_inv : ∀ u ∈ dispSet G g k, (g ^ (2 * k)) u ≠ u) :
    ∀ u ∈ dispSet G g k, (G.neighborFinset u ∩ dispSet G g k).card = 2 := by
  intro u hu
  let h : G ≃g G := g ^ k
  have huh : G.Adj u (h u) := (Finset.mem_filter.mp hu).2
  have hne_pair : h u ≠ h.symm u := by
    intro heq
    apply hno_inv u hu
    have h2 : g ^ (2 * k) = h * h := by dsimp only [h]; rw [two_mul, pow_add]
    rw [h2]
    change h (h u) = u
    rw [heq, h.apply_symm_apply]
  have hhu_in : h u ∈ dispSet G g k := by
    rw [dispSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h.map_rel_iff.mpr huh⟩
  have hsu_in : h.symm u ∈ dispSet G g k := by
    rw [dispSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change G.Adj (h.symm u) (h (h.symm u))
    rw [h.apply_symm_apply, ← h.map_rel_iff, h.apply_symm_apply]
    exact huh
  have hset : G.neighborFinset u ∩ dispSet G g k = {h u, h.symm u} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huw, hwS⟩
      have hwh : G.Adj w (h w) := (Finset.mem_filter.mp hwS).2
      have hhu_hw : G.Adj (h u) (h w) := h.map_rel_iff.mpr huw
      by_contra hnot
      push Not at hnot
      have hw1 : w ≠ h u := hnot.1
      have hw2 : u ≠ h w := fun heq => hnot.2 (by rw [heq, h.symm_apply_apply])
      exact hG.c4_free hw2 hw1 huw hwh hhu_hw.symm huh.symm
    · rintro (rfl | rfl)
      · exact ⟨huh, hhu_in⟩
      · have hus : G.Adj u (h.symm u) := by
          rw [← h.map_rel_iff, h.apply_symm_apply]; exact huh.symm
        exact ⟨hus, hsu_in⟩
  rw [hset, Finset.card_pair hne_pair]

/-- **Universal Odd-Order Bound `a_1(g) ≤ 500`:**
For every odd-order automorphism `g` of `IsMoore57 G`, `a_1(g) ≤ 500`. -/
theorem odd_order_a1_le_500 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (g : G ≃g G) (hodd : Odd (orderOf g)) :
    a1 G g ≤ 500 := by
  have hno_inv : ∀ u ∈ dispSet G g 1, (g ^ (2 * 1)) u ≠ u := by
    intro u hu hfix
    have hgu : G.Adj u (g u) := by simpa using (Finset.mem_filter.mp hu).2
    have hne : g u ≠ u := hgu.ne.symm
    -- `g ^ 2` fixes `u` AND `g ^ (orderOf g) = 1` fixes `u`; since `orderOf g` is odd,
    -- `gcd(2, orderOf g) = 1`, forcing `g u = u`, contradiction!
    have hpow2 : (g ^ 2) u = u := by simpa using hfix
    have hpow_even : ∀ m : ℕ, (g ^ (2 * m)) u = u := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [mul_add, mul_one, pow_add]
        change (g ^ (2 * m)) ((g ^ 2) u) = u
        rw [hpow2, ihm]
    obtain ⟨m, hm⟩ := hodd
    have hord_fix : (g ^ (2 * m + 1)) u = u := by
      rw [← hm, pow_orderOf_eq_one]; rfl
    rw [pow_succ] at hord_fix
    change (g ^ (2 * m)) (g u) = u at hord_fix
    have h1 : g ((g ^ (2 * m)) u) = u := by
      have hcomm : g * g ^ (2 * m) = g ^ (2 * m) * g := by rw [← pow_succ', ← pow_succ]
      change (g * g ^ (2 * m)) u = u; rw [hcomm]; exact hord_fix
    rw [hpow_even m] at h1
    exact hne h1
  have h2reg := dispSet_two_regular hG g 1 hno_inv
  have hle := induced_regular_card_le_linear hG h2reg
  simpa [a1] using hle

/-- **$p = 5, a_0 = 0, a_1 = 500$ Strict Equitability:**
If `g : G ≃g G` has `orderOf g = 5`, `a_0(g) = 0`, and `a_1(g) = 500`, then putting
`S₁ = dispSet G g 1`, `S₂ = dispSet G g 2`, and `R = (S₁ ∪ S₂)ᶜ`:
- `S₁` and `S₂` are disjoint with `|S₁| = 500`, `|S₂| = 500`, `|R| = 2250`,
- `e(S₁, S₂) = 5000`,
- `(S₁, S₂, R)` is **strictly equitable** with quotient matrix
  `[[2, 10, 45], [10, 2, 45], [10, 10, 37]]`! -/
theorem p5_a1_500_equitability {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (g : G ≃g G) (hord : orderOf g = 5) (ha0 : a0 g = 0) (ha1 : a1 G g = 500) :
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
      (G.neighborFinset u ∩ R).card = 37) := by
  intro S₁ S₂ R
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg5 : g ^ 5 = 1 := hord ▸ pow_orderOf_eq_one g
  -- Step 1: `S₁` and `S₂` are disjoint (else `v ~ g v ~ g² v ~ v` is a triangle!).
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : G.Adj v (g v) := by simpa [S₁, dispSet] using (Finset.mem_filter.mp hv1).2
    have h2 : G.Adj v ((g ^ 2) v) := (Finset.mem_filter.mp hv2).2
    have h12 : G.Adj (g v) ((g ^ 2) v) := by
      have : (g ^ 2) v = g (g v) := by rw [sq]; rfl
      rw [this]
      exact g.map_rel_iff.mpr h1
    exact hG.triangle_free h1 h12 h2
  -- Step 2: Galois invariance at `p = 5` proves `|S₂| = a_1(g^2) = a_1(g) = 500`!
  have hS2_card : S₂.card = 500 := by
    have ha0_g2 : a0 (g ^ 2) = 0 := by
      have heq : Fix (g ^ 2) = Fix g := by
        ext v; simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hfix2
          have h4 : (g ^ 4) v = v := by
            have : g ^ 4 = (g ^ 2) * (g ^ 2) := by rw [← pow_add]
            rw [this]; change (g ^ 2) ((g ^ 2) v) = v; rw [hfix2, hfix2]
          have h5 : (g ^ 5) v = v := by rw [hg5]; rfl
          have : g ^ 5 = g * g ^ 4 := by rw [← pow_succ']
          rw [this] at h5
          change g ((g ^ 4) v) = v at h5
          rwa [h4] at h5
        · intro hfix
          rw [sq]; change g (g v) = v; rw [hfix, hfix]
      change (Fix (g ^ 2)).card = 0
      rw [heq]; exact ha0
    -- Apply `prime_order_splitting_data` on `V_7` to show `tr(P_{g^2} E_7) = tr(P_g E_7)`.
    let V7 := LinearMap.range (E7 G).toLin'
    have hV7_inv : ∀ v ∈ V7, (permMatrix g).toLin' v ∈ V7 := by
      rintro v ⟨w, rfl⟩
      refine ⟨(permMatrix g).toLin' w, ?_⟩
      calc (E7 G).toLin' ((permMatrix g).toLin' w) = ((E7 G).toLin'.comp (permMatrix g).toLin') w := rfl
        _ = (E7 G * permMatrix g).toLin' w := by rw [← Matrix.toLin'_mul]
        _ = (permMatrix g * E7 G).toLin' w := by rw [permMatrix_comm_E7]
        _ = (permMatrix g).toLin' ((E7 G).toLin' w) := by rw [Matrix.toLin'_mul]; rfl
    let T7 : Module.End ℚ V7 := (permMatrix g).toLin'.restrict hV7_inv
    have hT7_pow : ∀ k (y : V7), (((T7 ^ k) y : V7) : V → ℚ) = ((permMatrix (g ^ k)).toLin') (y : V → ℚ) := by
      intro k y; induction k with
      | zero => simp [permMatrix_one]
      | succ k ihk =>
        rw [pow_succ', Module.End.mul_apply]
        change (permMatrix g).toLin' (((T7 ^ k) y : V7) : V → ℚ) = _
        rw [ihk, permMatrix_pow, permMatrix_pow, pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply]
    have hT7_5 : T7 ^ 5 = 1 := by
      apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
      rw [hT7_pow 5 ⟨v, hv⟩, hg5, permMatrix_one]; simp
    obtain ⟨m₀, m₁, _, _, htr1, _, htr_r⟩ := prime_order_splitting_data T7 hT7_5
    have htr_eq : LinearMap.trace ℚ V7 (T7 ^ 2) = LinearMap.trace ℚ V7 T7 := by
      rw [htr_r 2 (by decide), htr1]
    have htr_g : (permMatrix g * E7 G).trace = LinearMap.trace ℚ V7 T7 :=
      trace_mul_idemp_eq_trace_restrict (E7_sq hG) (permMatrix_comm_E7 g)
    have htr_g2 : (permMatrix (g ^ 2) * E7 G).trace = LinearMap.trace ℚ V7 (T7 ^ 2) := by
      have hres2 : T7 ^ 2 = (permMatrix (g ^ 2)).toLin'.restrict (fun v hv => by
          obtain ⟨w, rfl⟩ := hv
          refine ⟨(permMatrix (g ^ 2)).toLin' w, ?_⟩
          calc (E7 G).toLin' ((permMatrix (g ^ 2)).toLin' w) =
                ((E7 G).toLin'.comp (permMatrix (g ^ 2)).toLin') w := rfl
            _ = (E7 G * permMatrix (g ^ 2)).toLin' w := by rw [← Matrix.toLin'_mul]
            _ = (permMatrix (g ^ 2) * E7 G).toLin' w := by rw [permMatrix_comm_E7]
            _ = (permMatrix (g ^ 2)).toLin' ((E7 G).toLin' w) := by rw [Matrix.toLin'_mul]; rfl) := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; exact hT7_pow 2 ⟨v, hv⟩
      rw [hres2, trace_mul_idemp_eq_trace_restrict (E7_sq hG) (permMatrix_comm_E7 (g ^ 2))]
    have h1 := trace_perm_E7 hG g
    have h2 := trace_perm_E7 hG (g ^ 2)
    rw [htr_g, ha0, ha1] at h1
    rw [htr_g2, htr_eq, ha0_g2] at h2
    push_cast at h1 h2
    have hq : (a1 G (g ^ 2) : ℚ) = 500 := by linarith
    have heq_S2 : dispSet G (g ^ 2) 1 = S₂ := by
      ext v; simp [S₂, dispSet]
    have hnat : a1 G (g ^ 2) = 500 := by exact_mod_cast hq
    simpa [a1, heq_S2] using hnat
  -- Step 3: Both `S₁` and `S₂` are strictly `2`-regular of size `500`!
  have hS1_2reg : ∀ u ∈ S₁, (G.neighborFinset u ∩ S₁).card = 2 := by
    apply dispSet_two_regular hG g 1
    intro u _ hfix
    have h4 : (g ^ 4) u = u := by
      have : g ^ 4 = (g ^ 2) * (g ^ 2) := by rw [← pow_add]
      rw [this]; change (g ^ 2) ((g ^ 2) u) = u
      have h2 : (g ^ 2) u = u := by simpa using hfix
      rw [h2, h2]
    have h5 : (g ^ 5) u = u := by rw [hg5]; rfl
    have : g ^ 5 = g * g ^ 4 := by rw [← pow_succ']
    rw [this] at h5
    change g ((g ^ 4) u) = u at h5
    rw [h4] at h5
    have hm : u ∈ Fix g := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h5⟩
    have hpos : 0 < a0 g := Finset.card_pos.mpr ⟨u, hm⟩
    omega
  have hS2_2reg : ∀ u ∈ S₂, (G.neighborFinset u ∩ S₂).card = 2 := by
    apply dispSet_two_regular hG g 2
    intro u _ hfix
    have h5 : (g ^ 5) u = u := by rw [hg5]; rfl
    have h4 : (g ^ 4) u = u := by simpa using hfix
    have : g ^ 5 = g * g ^ 4 := by rw [← pow_succ']
    rw [this] at h5
    change g ((g ^ 4) u) = u at h5
    rw [h4] at h5
    have hm : u ∈ Fix g := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h5⟩
    have hpos : 0 < a0 g := Finset.card_pos.mpr ⟨u, hm⟩
    omega
  -- Step 4: Tight `E_7` equality! Any `2`-regular `500`-set `S` satisfies `N_7 *ᵥ 1_S = 0`,
  -- forcing EVERY vertex `v ∉ S` to have **exact degree `10`** into `S`!
  have hdeg10_out : ∀ (S : Finset V), S.card = 500 →
      (∀ u ∈ S, (G.neighborFinset u ∩ S).card = 2) →
      ∀ v ∉ S, (G.neighborFinset v ∩ S).card = 10 := by
    intro S hSc hS2 v hv
    have hdir : directedEdgesIn G S = 1000 := by
      unfold directedEdgesIn
      rw [Finset.sum_congr rfl hS2, Finset.sum_const, smul_eq_mul, hSc]
    have hN7_0 : (N7 G).mulVec (indVec S) = 0 := by
      rw [← N7_quadForm_eq_zero_iff hG, N7_quadForm_indVec, hSc, hdir]
      norm_num
    have hv0 := congrFun hN7_0 v
    unfold N7 at hv0
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hv0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      indVec, hv, ↓reduceIte, mul_zero, zero_add, mulVec_adjQ_indVec, mulVec_allOnes_indVec,
      hSc] at hv0
    have hq : ((G.neighborFinset v ∩ S).card : ℚ) = 10 := by norm_num at hv0; linarith
    exact_mod_cast hq
  have hS1_card : S₁.card = 500 := ha1
  -- Partition accounting for `N(v)` across `(S₁, S₂, R)`.
  have hR_card : R.card = 2250 := by
    have h1 := Finset.card_add_card_compl (S₁ ∪ S₂)
    change (S₁ ∪ S₂).card + R.card = Fintype.card V at h1
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card, hG.card_eq] at h1
    omega
  have hpart : ∀ v : V,
      (G.neighborFinset v ∩ S₁).card + (G.neighborFinset v ∩ S₂).card +
      (G.neighborFinset v ∩ R).card = 57 := by
    intro v
    have hd1 : Disjoint (G.neighborFinset v ∩ S₁) (G.neighborFinset v ∩ S₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    have hd2 : Disjoint (G.neighborFinset v ∩ (S₁ ∪ S₂)) (G.neighborFinset v ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hc1 : (G.neighborFinset v ∩ S₁).card + (G.neighborFinset v ∩ S₂).card =
        (G.neighborFinset v ∩ (S₁ ∪ S₂)).card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.inter_union_distrib_left]
    have hc2 : (G.neighborFinset v ∩ (S₁ ∪ S₂)).card + (G.neighborFinset v ∩ R).card = 57 := by
      rw [← Finset.card_union_of_disjoint hd2, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ, card_neighborFinset_eq_degree, hG.regular v]
    omega
  have hS1_row : ∀ u ∈ S₁, (G.neighborFinset u ∩ S₁).card = 2 ∧
      (G.neighborFinset u ∩ S₂).card = 10 ∧ (G.neighborFinset u ∩ R).card = 45 := by
    intro u hu
    have h1 := hS1_2reg u hu
    have h2 := hdeg10_out S₂ hS2_card hS2_2reg u (Finset.disjoint_left.mp hdisj hu)
    have h57 := hpart u
    exact ⟨h1, h2, by omega⟩
  have hS2_row : ∀ u ∈ S₂, (G.neighborFinset u ∩ S₁).card = 10 ∧
      (G.neighborFinset u ∩ S₂).card = 2 ∧ (G.neighborFinset u ∩ R).card = 45 := by
    intro u hu
    have h1 := hdeg10_out S₁ hS1_card hS1_2reg u (Finset.disjoint_right.mp hdisj hu)
    have h2 := hS2_2reg u hu
    have h57 := hpart u
    exact ⟨h1, h2, by omega⟩
  have hR_row : ∀ u ∈ R, (G.neighborFinset u ∩ S₁).card = 10 ∧
      (G.neighborFinset u ∩ S₂).card = 10 ∧ (G.neighborFinset u ∩ R).card = 37 := by
    intro u hu
    have hu_not : u ∉ S₁ ∪ S₂ := Finset.mem_compl.mp hu
    have h1 := hdeg10_out S₁ hS1_card hS1_2reg u (fun h => hu_not (Finset.mem_union_left S₂ h))
    have h2 := hdeg10_out S₂ hS2_card hS2_2reg u (fun h => hu_not (Finset.mem_union_right S₁ h))
    have h57 := hpart u
    exact ⟨h1, h2, by omega⟩
  have hedges : edgesBetween G S₁ S₂ = 5000 := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl (fun u hu => (hS1_row u hu).2.1), Finset.sum_const, smul_eq_mul, hS1_card]
  exact ⟨hdisj, hS1_card, hS2_card, hR_card, hedges, hS1_row, hS2_row, hR_row⟩

end DispSetAndP5Equitability

/-! ## Section 7: Frobenius `F_{pq}` Displacement-Fixed Disjointness -/

section FrobeniusDisplacementDisjointness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Frobenius Triangle Obstruction:**
In any diameter-2 Moore graph `G` (in fact any triangle-free graph), if `x, y : G ≃g G`
satisfy `x ^ p = 1`, `y * x * y⁻¹ = x ^ r`, and there exist `a, b, c : ℕ` with
`(r ^ a + r ^ b) % p = r ^ c % p ∨ (r ^ a + r ^ b + r ^ c) % p = 0`, then
`Fix y` is completely disjoint from `dispSet G x k` for EVERY `k : ℕ`! -/
theorem frobenius_fix_disjoint_dispSet {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x y : G ≃g G) {p r : ℕ}
    (hxp : x ^ p = 1) (hconj : y * x * y⁻¹ = x ^ r)
    (hsum : ∃ a b c : ℕ, (r ^ a + r ^ b) % p = r ^ c % p ∨ (r ^ a + r ^ b + r ^ c) % p = 0)
    (k : ℕ) :
    Disjoint (Fix y) (dispSet G x k) := by
  rw [Finset.disjoint_left]
  intro w hwy hwx
  have hyw : y w = w := (Finset.mem_filter.mp hwy).2
  have hadj0 : G.Adj w ((x ^ k) w) := (Finset.mem_filter.mp hwx).2
  -- Conjugation identity: `(y ^ t) * (x ^ m) * (y ^ t)⁻¹ = x ^ (r ^ t * m)` for all `t, m`.
  have hconj_m : ∀ m : ℕ, y * x ^ m * y⁻¹ = x ^ (r * m) := fun m => by
    induction m with
    | zero => simp
    | succ m ihm =>
      calc y * x ^ (m + 1) * y⁻¹
          = (y * x ^ m * y⁻¹) * (y * x * y⁻¹) := by group
        _ = x ^ (r * m) * x ^ r := by rw [ihm, hconj]
        _ = x ^ (r * (m + 1)) := by rw [← pow_add, mul_add, mul_one]
  have hconj_t : ∀ t m : ℕ, (y ^ t) * x ^ m * (y ^ t)⁻¹ = x ^ (r ^ t * m) := fun t => by
    induction t with
    | zero => intro m; simp
    | succ t iht =>
      intro m
      calc y ^ (t + 1) * x ^ m * (y ^ (t + 1))⁻¹
          = y * (y ^ t * x ^ m * (y ^ t)⁻¹) * y⁻¹ := by
            rw [pow_succ', _root_.mul_inv_rev]; group
        _ = y * x ^ (r ^ t * m) * y⁻¹ := by rw [iht m]
        _ = x ^ (r * (r ^ t * m)) := hconj_m (r ^ t * m)
        _ = x ^ (r ^ (t + 1) * m) := by rw [pow_succ', mul_assoc]
  have hy_pow_w : ∀ t : ℕ, (y ^ t) w = w := fun t => by
    induction t with
    | zero => rfl
    | succ t iht => rw [pow_succ']; change y ((y ^ t) w) = w; rw [iht, hyw]
  -- Hence `w ~ x^(r^t * k)(w)` for EVERY `t : ℕ`!
  have hadj_t : ∀ t : ℕ, G.Adj w ((x ^ (r ^ t * k)) w) := fun t => by
    have h1 : G.Adj ((y ^ t) w) ((y ^ t) ((x ^ k) w)) := (y ^ t).map_rel_iff.mpr hadj0
    rw [hy_pow_w t] at h1
    have h2 : (y ^ t) ((x ^ k) w) = (x ^ (r ^ t * k)) w := by
      have hc := hconj_t t k
      have hval := congrArg (fun φ : G ≃g G => φ w) hc
      have hinv : (y ^ t)⁻¹ w = w := by
        apply (y ^ t).injective
        change ((y ^ t) * (y ^ t)⁻¹) w = (y ^ t) w
        rw [mul_inv_cancel, hy_pow_w t]; rfl
      change (y ^ t) ((x ^ k) ((y ^ t)⁻¹ w)) = (x ^ (r ^ t * k)) w at hval
      rwa [hinv] at hval
    rwa [h2] at h1
  -- Power mod `p` reduction helper.
  have hx_mod : ∀ m : ℕ, x ^ m = x ^ (m % p) := fun m => by
    have hdiv := (Nat.div_add_mod m p).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hxp, one_pow, one_mul]
  obtain ⟨a, b, c, hcase⟩ := hsum
  rcases hcase with hplus | hzero
  · -- `r^a + r^b ≡ r^c (mod p)`: triangle `{w, x^(r^a * k)(w), x^(r^c * k)(w)}`!
    have h1 : G.Adj w ((x ^ (r ^ a * k)) w) := hadj_t a
    have h2 : G.Adj ((x ^ (r ^ a * k)) w) ((x ^ (r ^ c * k)) w) := by
      have hstep : G.Adj ((x ^ (r ^ a * k)) w) ((x ^ (r ^ a * k)) ((x ^ (r ^ b * k)) w)) :=
        (x ^ (r ^ a * k)).map_rel_iff.mpr (hadj_t b)
      have heq_pow : x ^ (r ^ a * k) * x ^ (r ^ b * k) = x ^ (r ^ c * k) := by
        rw [← pow_add, ← add_mul, hx_mod ((r ^ a + r ^ b) * k), hx_mod (r ^ c * k),
          Nat.mul_mod, hplus, ← Nat.mul_mod]
      have hval : (x ^ (r ^ a * k)) ((x ^ (r ^ b * k)) w) = (x ^ (r ^ c * k)) w :=
        congrArg (fun φ : G ≃g G => φ w) heq_pow
      rwa [hval] at hstep
    have h3 : G.Adj w ((x ^ (r ^ c * k)) w) := hadj_t c
    exact hG.triangle_free h1 h2 h3
  · -- `r^a + r^b + r^c ≡ 0 (mod p)`: triangle `{w, x^(r^a * k)(w), x^((r^a + r^b) * k)(w)}`!
    have h1 : G.Adj w ((x ^ (r ^ a * k)) w) := hadj_t a
    have h2 : G.Adj ((x ^ (r ^ a * k)) w) ((x ^ ((r ^ a + r ^ b) * k)) w) := by
      have hstep : G.Adj ((x ^ (r ^ a * k)) w) ((x ^ (r ^ a * k)) ((x ^ (r ^ b * k)) w)) :=
        (x ^ (r ^ a * k)).map_rel_iff.mpr (hadj_t b)
      have hval : (x ^ (r ^ a * k)) ((x ^ (r ^ b * k)) w) = (x ^ ((r ^ a + r ^ b) * k)) w := by
        change (x ^ (r ^ a * k) * x ^ (r ^ b * k)) w = _
        rw [← pow_add, ← add_mul]
      rwa [hval] at hstep
    have h3 : G.Adj ((x ^ ((r ^ a + r ^ b) * k)) w) w := by
      have hstep : G.Adj ((x ^ ((r ^ a + r ^ b) * k)) w)
          ((x ^ ((r ^ a + r ^ b) * k)) ((x ^ (r ^ c * k)) w)) :=
        (x ^ ((r ^ a + r ^ b) * k)).map_rel_iff.mpr (hadj_t c)
      have heq_one : x ^ ((r ^ a + r ^ b) * k) * x ^ (r ^ c * k) = 1 := by
        rw [← pow_add, ← add_mul, hx_mod, Nat.mul_mod, hzero, zero_mul, Nat.zero_mod, pow_zero]
      have hval : (x ^ ((r ^ a + r ^ b) * k)) ((x ^ (r ^ c * k)) w) = w := by
        change (x ^ ((r ^ a + r ^ b) * k) * x ^ (r ^ c * k)) w = w
        rw [heq_one]; rfl
      rwa [hval] at hstep
    exact hG.triangle_free h1 h2 h3.symm

/-- **All 4 Non-Abelian Frobenius Semiprimes `F_{21}, F_{39}, F_{55}, F_{57}`:**
For every `F_{pq} = C_p ⋊ C_q` with `(p, q) ∈ {(7, 3), (13, 3), (19, 3), (11, 5)}` (and ANY
nontrivial conjugation multiplier `r` of order `q` mod `p`), `Fix y` is disjoint from EVERY
displacement set `dispSet G x k`. -/
theorem frobenius_all_four_disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x y : G ≃g G) {p r : ℕ}
    (hcase : (p = 7 ∧ (r % 7 = 2 ∨ r % 7 = 4)) ∨
             (p = 13 ∧ (r % 13 = 3 ∨ r % 13 = 9)) ∨
             (p = 19 ∧ (r % 19 = 7 ∨ r % 19 = 11)) ∨
             (p = 11 ∧ (r % 11 = 3 ∨ r % 11 = 4 ∨ r % 11 = 5 ∨ r % 11 = 9)))
    (hxp : x ^ p = 1) (hconj : y * x * y⁻¹ = x ^ r) (k : ℕ) :
    Disjoint (Fix y) (dispSet G x k) := by
  apply frobenius_fix_disjoint_dispSet hG x y hxp hconj _ k
  rcases hcase with ⟨rfl, hr | hr⟩ | ⟨rfl, hr | hr⟩ | ⟨rfl, hr | hr⟩ | ⟨rfl, hr | hr | hr | hr⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 7 = (r % 7) ^ 2 % 7 := Nat.pow_mod r 2 7
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 7 = (r % 7) ^ 2 % 7 := Nat.pow_mod r 2 7
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 13 = (r % 13) ^ 2 % 13 := Nat.pow_mod r 2 13
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 13 = (r % 13) ^ 2 % 13 := Nat.pow_mod r 2 13
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 19 = (r % 19) ^ 2 % 19 := Nat.pow_mod r 2 19
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 2, Or.inr (by
      have h2 : r ^ 2 % 19 = (r % 19) ^ 2 % 19 := Nat.pow_mod r 2 19
      rw [pow_zero, pow_one, Nat.add_mod, Nat.add_mod 1 r, h2, hr]; clear * -; decide)⟩
  · exact ⟨0, 1, 4, Or.inl (by
      have hpow : r ^ 4 % 11 = (r % 11) ^ 4 % 11 := Nat.pow_mod r 4 11
      rw [pow_zero, pow_one, hpow, Nat.add_mod, hr]; clear * -; decide)⟩
  · exact ⟨0, 4, 1, Or.inl (by
      have hpow : r ^ 4 % 11 = (r % 11) ^ 4 % 11 := Nat.pow_mod r 4 11
      rw [pow_zero, pow_one, Nat.add_mod, hpow, hr]; clear * -; decide)⟩
  · exact ⟨0, 3, 1, Or.inl (by
      have hpow3 : r ^ 3 % 11 = (r % 11) ^ 3 % 11 := Nat.pow_mod r 3 11
      rw [pow_zero, pow_one, Nat.add_mod, hpow3, hr]; clear * -; decide)⟩
  · exact ⟨0, 3, 2, Or.inl (by
      have hpow3 : r ^ 3 % 11 = (r % 11) ^ 3 % 11 := Nat.pow_mod r 3 11
      have hpow2 : r ^ 2 % 11 = (r % 11) ^ 2 % 11 := Nat.pow_mod r 2 11
      rw [pow_zero, Nat.add_mod, hpow3, hpow2, hr]; clear * -; decide)⟩

end FrobeniusDisplacementDisjointness

end MooreGraph57
