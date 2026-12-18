/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalRowsModThreeIrreducibleCore

/-!
# Sanity theorems for the Challenge statements

Named theorems only, every proof complete and kernel-checked:
* one binder-inhabitation theorem for each Challenge theorem with a substantive
  hypothesis (`G_irreducible`, `G_real_roots`, both under `2 ≤ D.card`), whose type
  is `∃ b₁, …, ∃ bₙ, True` over every binder, hypotheses included (the canonical
  proposition of the pure-kernel audit), inhabited by `D = {0, 1} = Finset.range 2`;
* the two theorems instantiated at that witness: `G {0, 1}` (the core of
  `n = 8 = 22₃`) is irreducible and has two negative real roots with product `1`;
* definition tests for `places` and `B`: `0 ∈ places 5 2` (`5 = 12₃`) and
  `B 1` is irreducible;
* negative tests: `G {0, 1} ≠ 1`, `G ∅` is not irreducible, `1 ∉ places 5 2`, and
  `B 3` does not have degree `2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PascalRowsModThreeIrreducibleCore

open Polynomial

/-! ## Binder inhabitation of the Challenge theorems -/

theorem G_irreducible_nonvacuous : ∃ D : Finset ℕ, ∃ _ : 2 ≤ D.card, True :=
  ⟨Finset.range 2, (Finset.card_range 2).ge, trivial⟩

theorem G_real_roots_nonvacuous : ∃ D : Finset ℕ, ∃ _ : 2 ≤ D.card, True :=
  ⟨Finset.range 2, (Finset.card_range 2).ge, trivial⟩

/-! ## The witness `D = {0, 1}` -/

/-- The core of row `8 = 22₃`, `G {0, 1}` of degree `8`, is irreducible over `ℚ`. -/
theorem G_range_two_irreducible : Irreducible (G (Finset.range 2)) :=
  G_irreducible _ (Finset.card_range 2).ge

/-- The core `G {0, 1}` has exactly two real roots, both negative, with product `1`. -/
theorem G_range_two_real_roots :
    ∃ r s : ℝ, r < s ∧ s < 0 ∧ r * s = 1 ∧
      ((G (Finset.range 2)).map (algebraMap ℚ ℝ)).roots = {r, s} :=
  G_real_roots _ (Finset.card_range 2).ge

/-! ## The digit places and the row polynomial -/

/-- `5 = 12₃` has units digit `2`, so place `0` is in `places 5 2`. -/
theorem zero_mem_places_five_two : 0 ∈ places 5 2 :=
  (mem_places (by decide)).2 (by decide)

/-- Row `1` of Pascal's triangle is `1, 1`, and `B 1 = 1 + X` is irreducible over `ℚ`. -/
theorem B_one_irreducible : Irreducible (B 1) :=
  (B_irreducible_iff 1).2 (Or.inl rfl)

/-! ## Negative tests -/

/-- `5 = 12₃` has digit `1`, not `2`, at place `1`, so place `1` is not in `places 5 2`. -/
theorem one_not_mem_places_five_two : ¬ (1 ∈ places 5 2) := fun h =>
  absurd ((mem_places (by decide)).1 h) (by decide)

/-- The row polynomial `B 3` has degree `3`, not `2`. -/
theorem B_three_natDegree_ne_two : (B 3).natDegree ≠ 2 := by
  rw [B_natDegree]
  decide

/-- The core `G {0, 1}` is not the trivial factor `1` (it is irreducible, hence no unit). -/
theorem G_range_two_ne_one : G (Finset.range 2) ≠ 1 := fun h =>
  G_range_two_irreducible.not_isUnit (by rw [h]; exact isUnit_one)

/-- With no digit `2` the core is `1`, which is a unit and so not irreducible: the
hypothesis `2 ≤ D.card` of `G_irreducible` cannot be dropped. -/
theorem G_empty_not_irreducible : ¬ Irreducible (G ∅) := fun h =>
  h.not_isUnit (by rw [G_empty]; exact isUnit_one)

end PascalRowsModThreeIrreducibleCore
