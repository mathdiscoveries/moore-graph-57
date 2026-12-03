/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MooreGraph57.Defs

import MooreGraph57.BrauerAutomorphisms

/-!
# Canonical Export of `prime_order_brauer_trace_rank` (`MooreGraph57.BrauerTraceRank`)

Re-exports `MooreGraph57.prime_order_brauer_trace_rank` under the exact public import
surface of `Challenge.lean` (via `MooreGraph57.Defs`, keeping `Mathlib.Algebra.Field.ZMod`
out of public scope) so that its kernel type matches `Challenge.lean` identically.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MooreGraph57

open Finset Matrix SimpleGraph

/-- **Prime-Order Brauer Trace–Rank Theorem (Ishida, 2026):**
For any prime `p`, permutation `σ` with `σ ^ p = 1`, and rational idempotent `E` commuting
with `σ` such that `D • E = N ∈ M_V(ℤ)` with `¬ p ∣ D`, `tr(P_σ E)` equals the `𝔽_p`-rank
of `N` restricted to `Fix(σ)`. -/
theorem prime_order_brauer_trace_rank {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {p : ℕ} [hp : Fact p.Prime] (hσp : σ ^ p = 1)
    (E : Matrix V V ℚ) (hE_sq : E * E = E)
    (hE_comm : ∀ u v, E (σ u) (σ v) = E u v)
    (D : ℕ) (hD_pos : 0 < D) (hDp : ¬ p ∣ D)
    (N : Matrix V V ℤ) (hEN : ∀ u v, (D : ℚ) * E u v = (N u v : ℚ)) :
    (permMat σ * E).trace =
      (Matrix.rank (Matrix.of fun (u v : { x : V // σ x = x }) => (N u.1 v.1 : ZMod p)) : ℚ) :=
  prime_order_brauer_trace_rank_core σ hσp E hE_sq hE_comm D hD_pos hDp N hEN

end MooreGraph57
