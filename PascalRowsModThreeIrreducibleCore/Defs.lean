/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

/-!
# Definitions

The row polynomial `B n = ∑_{k ≤ n} (C(n,k) mod 3) X^k` of Pascal's triangle mod `3`,
the sets `places n d` of positions of the base-`3` digit `d` of `n`, and the core
polynomial `G D` attached to a set `D` of digit-`2` places. `Challenge.lean` restates
these definitions character for character; the kernel-`Expr` comparator checks that
they agree.

Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace PascalRowsModThreeIrreducibleCore

/-- The row polynomial `B n = ∑_{k ≤ n} (C(n,k) mod 3) X^k` over `ℚ`, whose coefficients
are the residues of the binomial coefficients modulo `3`, read as `0`, `1` or `2`. -/
noncomputable def B (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k % 3 : ℕ) : ℚ) * X ^ k

/-- The places `i` (counted from the units digit `i = 0`) where the base-`3` digit of `n`
equals `d`. -/
def places (n d : ℕ) : Finset ℕ :=
  (Finset.range (Nat.digits 3 n).length).filter fun i => (Nat.digits 3 n).getD i 0 = d

/-- The core polynomial `G D = (3 ∏_{i ∈ D} (1 + y_i + y_i²) - ∏_{i ∈ D} (1 - y_i + y_i²)) / 2`
with `y_i = X^(3^i)`. -/
noncomputable def G (D : Finset ℕ) : ℚ[X] :=
  C (1 / 2 : ℚ) * (3 * ∏ i ∈ D, (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2) -
    ∏ i ∈ D, (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2))

end PascalRowsModThreeIrreducibleCore
