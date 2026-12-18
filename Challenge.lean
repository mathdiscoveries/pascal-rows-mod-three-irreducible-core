/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib

/-! # Palomar Challenge: The Irreducible Core of Pascal's Rows Mod Three -/
@[expose] public section
namespace PascalRowsModThreeIrreducibleCore

open Polynomial

/-- Row polynomial `B n = ∑_{k ≤ n} (C(n,k) mod 3) X^k` over `ℚ`, residues read as `0, 1, 2`. -/
noncomputable def B (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k % 3 : ℕ) : ℚ) * X ^ k

/-- Places `i` (units digit is `i = 0`) where the base-`3` digit of `n` equals `d`. -/
def places (n d : ℕ) : Finset ℕ :=
  (Finset.range (Nat.digits 3 n).length).filter fun i => (Nat.digits 3 n).getD i 0 = d

/-- Core `G D = (3 ∏_{i ∈ D} (1 + y_i + y_i²) - ∏_{i ∈ D} (1 - y_i + y_i²)) / 2`, `y_i = X^(3^i)`. -/
noncomputable def G (D : Finset ℕ) : ℚ[X] :=
  C (1 / 2 : ℚ) * (3 * ∏ i ∈ D, (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2) -
    ∏ i ∈ D, (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2))

/-- **Factorization.** With `O = places n 1` and `D = places n 2`,
`B n = (∏_{i ∈ O} (1 + X^(3^i))) * G D`. -/
theorem B_eq_prod_mul_G (n : ℕ) :
    B n = (∏ i ∈ places n 1, (1 + X ^ 3 ^ i)) * G (places n 2) := by sorry

/-- No digit `2`: `G ∅ = 1` (cf. Mathonet-Rigo-Stipulanti-Zenaidi, arXiv:2201.06636). -/
theorem G_empty : G ∅ = 1 := by sorry

/-- One digit `2`, at place `i`: `G {i} = (1 + X^(3^i))^2` (cf. arXiv:2201.06636, Prop. 7). -/
theorem G_singleton (i : ℕ) : G {i} = (1 + X ^ 3 ^ i) ^ 2 := by sorry

/-- Every core polynomial `G D` is monic. -/
theorem G_monic (D : Finset ℕ) : (G D).Monic := by sorry

/-- The degree of `G D` is `2 ∑_{i ∈ D} 3^i`. -/
theorem G_natDegree (D : Finset ℕ) : (G D).natDegree = 2 * ∑ i ∈ D, 3 ^ i := by sorry

/-- **Irreducible core.** When `D` has at least two elements, `G D` is irreducible over `ℚ`. -/
theorem G_irreducible (D : Finset ℕ) (hD : 2 ≤ D.card) : Irreducible (G D) := by sorry

/-- `1 + X^(3^i)` is the product of the cyclotomic polynomials `Φ_{2·3^j}` for `j ≤ i`. -/
theorem one_add_X_pow_eq_prod_cyclotomic (i : ℕ) :
    (1 + X ^ 3 ^ i : ℚ[X]) = ∏ j ∈ Finset.range (i + 1), cyclotomic (2 * 3 ^ j) ℚ := by sorry

/-- Each cyclotomic factor `Φ_{2·3^j}` is irreducible over `ℚ`. -/
theorem cyclotomic_irreducible (j : ℕ) : Irreducible (cyclotomic (2 * 3 ^ j) ℚ) := by sorry

/-- The cyclotomic factors `Φ_{2·3^j}` are pairwise distinct. -/
theorem cyclotomic_factor_injective :
    Function.Injective (fun j : ℕ => cyclotomic (2 * 3 ^ j) ℚ) := by sorry

/-- **Complete factorization** of `B n` into cyclotomic factors `Φ_{2·3^j}` and the core. -/
theorem B_eq_prod_cyclotomic_mul_G (n : ℕ) :
    B n = (∏ i ∈ places n 1, ∏ j ∈ Finset.range (i + 1), cyclotomic (2 * 3 ^ j) ℚ) *
      G (places n 2) := by sorry

/-- The row polynomial `B n` has degree exactly `n`. -/
theorem B_natDegree (n : ℕ) : (B n).natDegree = n := by sorry

/-- **Irreducibility criterion.** `B n` is irreducible over `ℚ` iff `n = 1`, or `n` has no
ternary digit `1` and at least two ternary digits `2`. -/
theorem B_irreducible_iff (n : ℕ) :
    Irreducible (B n) ↔ n = 1 ∨ (places n 1 = ∅ ∧ 2 ≤ (places n 2).card) := by sorry

/-- **Real roots.** When `D` has at least two elements, `G D` has exactly two real roots
`r < s`, both negative, with `r * s = 1`; each is a simple root. -/
theorem G_real_roots (D : Finset ℕ) (hD : 2 ≤ D.card) :
    ∃ r s : ℝ, r < s ∧ s < 0 ∧ r * s = 1 ∧
      ((G D).map (algebraMap ℚ ℝ)).roots = {r, s} := by sorry

end PascalRowsModThreeIrreducibleCore
