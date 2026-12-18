/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalRowsModThreeIrreducibleCore.Factor

/-!
# Irreducibility of the core

`G D` has an integral monic lift `gZ D`. Modulo `3` it is `(1 + X)^N`, and its
value at `-1` is `(3 - 3^|D|) / 2`, which is not divisible by `9` once
`|D| ≥ 2`. Hence `gZ D (X - 1)` is Eisenstein at `3`, and Gauss's lemma
gives irreducibility over `ℚ`. The row criterion (claim 5) follows.

Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace PascalRowsModThreeIrreducibleCore

/-! ### An integral lift of `G` -/

theorem exists_half (D : Finset ℕ) : ∃ h : ℤ[X], sProd ℤ D - tProd ℤ D = 2 * h := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp [sProd, tProd]⟩
  | insert a s ha ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨(1 - X ^ 3 ^ a + (X ^ 3 ^ a) ^ 2) * h + X ^ 3 ^ a * sProd ℤ s, ?_⟩
    rw [sProd_insert ℤ a s ha, tProd_insert ℤ a s ha]
    linear_combination (1 - X ^ 3 ^ a + (X ^ 3 ^ a) ^ 2 : ℤ[X]) * hh

/-- Half of `sProd - tProd` over `ℤ`. -/
noncomputable def hZ (D : Finset ℕ) : ℤ[X] := (exists_half D).choose

theorem hZ_spec (D : Finset ℕ) : sProd ℤ D - tProd ℤ D = 2 * hZ D :=
  (exists_half D).choose_spec

/-- Integral lift of the core `G D`. -/
noncomputable def gZ (D : Finset ℕ) : ℤ[X] := sProd ℤ D + hZ D

theorem two_mul_gZ (D : Finset ℕ) : 2 * gZ D = 3 * sProd ℤ D - tProd ℤ D := by
  unfold gZ
  linear_combination (-1 : ℤ[X]) * hZ_spec D

theorem map_sProd {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (D : Finset ℕ) :
    (sProd R D).map f = sProd R' D := by
  simp [sProd, Polynomial.map_prod]

theorem map_tProd {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (D : Finset ℕ) :
    (tProd R D).map f = tProd R' D := by
  simp [tProd, Polynomial.map_prod]

theorem map_gZ (D : Finset ℕ) : (gZ D).map (Int.castRingHom ℚ) = G D := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (two_mul_gZ D)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, map_sProd,
    map_tProd] at h
  rw [G_def]
  linear_combination C (1 / 2 : ℚ) * h - (gZ D).map (Int.castRingHom ℚ) * C_half_mul_two

theorem gZ_monic (D : Finset ℕ) : (gZ D).Monic := by
  apply monic_of_injective (RingHom.injective_int (Int.castRingHom ℚ))
  rw [map_gZ]
  exact G_monic D

theorem gZ_natDegree (D : Finset ℕ) : (gZ D).natDegree = 2 * ∑ i ∈ D, 3 ^ i := by
  rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), map_gZ,
    G_natDegree]

/-! ### Reduction modulo `3` -/

theorem three_eq_zero : (3 : (ZMod 3)[X]) = 0 := by
  have h := CharP.cast_eq_zero (ZMod 3)[X] 3
  simpa using h

theorem t_mod (i : ℕ) :
    (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : (ZMod 3)[X]) = (1 + X) ^ (2 * 3 ^ i) := by
  have h3 := three_eq_zero
  have hp : (1 + X : (ZMod 3)[X]) ^ 3 ^ i = 1 + X ^ 3 ^ i := by
    rw [add_pow_char_pow, one_pow]
  rw [pow_mul', hp]
  linear_combination (-(X ^ 3 ^ i : (ZMod 3)[X])) * h3

theorem map_gZ_zmod (D : Finset ℕ) :
    (gZ D).map (Int.castRingHom (ZMod 3)) = (1 + X) ^ (2 * ∑ i ∈ D, 3 ^ i) := by
  have h3 := three_eq_zero
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) (two_mul_gZ D)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, map_sProd,
    map_tProd] at h
  have hT : tProd (ZMod 3) D = (1 + X) ^ (2 * ∑ i ∈ D, 3 ^ i) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    unfold tProd
    exact Finset.prod_congr rfl fun i _ => t_mod i
  rw [← hT]
  linear_combination (-1 : (ZMod 3)[X]) * h +
    ((gZ D).map (Int.castRingHom (ZMod 3)) - sProd (ZMod 3) D) * h3

/-! ### The value at `-1` -/

theorem neg_one_pow_three_pow (i : ℕ) : (-1 : ℤ) ^ 3 ^ i = -1 :=
  Odd.neg_one_pow (Odd.pow ⟨1, by norm_num⟩)

theorem eval_sProd (D : Finset ℕ) : (sProd ℤ D).eval (-1) = 1 := by
  unfold sProd
  rw [eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [eval_add, eval_one, eval_pow, eval_X, neg_one_pow_three_pow]
  norm_num

theorem eval_tProd (D : Finset ℕ) : (tProd ℤ D).eval (-1) = 3 ^ D.card := by
  unfold tProd
  rw [eval_prod, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_sub, eval_one, eval_pow, eval_X, neg_one_pow_three_pow]
  norm_num

theorem two_mul_gZ_eval (D : Finset ℕ) : 2 * (gZ D).eval (-1) = 3 - 3 ^ D.card := by
  have h := congrArg (eval (-1 : ℤ)) (two_mul_gZ D)
  simp only [eval_mul, eval_sub, eval_ofNat, eval_sProd, eval_tProd] at h
  linear_combination h

/-! ### Eisenstein at `3` after the shift `X ↦ X - 1` -/

theorem taylor_one_add_X : taylor (-1 : ZMod 3) (1 + X) = X := by
  rw [map_add, taylor_one, taylor_X, map_neg, C_1]
  ring

theorem mem_span_three_of_cast {a : ℤ} (h : (Int.castRingHom (ZMod 3)) a = 0) :
    a ∈ Ideal.span {(3 : ℤ)} := by
  rw [Ideal.mem_span_singleton]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h

theorem shift_isEisenstein (D : Finset ℕ) (hD : 2 ≤ D.card) :
    (taylor (-1 : ℤ) (gZ D)).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hmon : (taylor (-1 : ℤ) (gZ D)).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact gZ_monic D
  have hdeg : (taylor (-1 : ℤ) (gZ D)).natDegree = 2 * ∑ i ∈ D, 3 ^ i := by
    rw [natDegree_taylor, gZ_natDegree]
  have hmap : (taylor (-1 : ℤ) (gZ D)).map (Int.castRingHom (ZMod 3)) =
      X ^ (2 * ∑ i ∈ D, 3 ^ i) := by
    rw [map_taylor, map_gZ_zmod, taylor_pow, map_neg, map_one, taylor_one_add_X]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    apply mem_span_three_of_cast
    rw [← coeff_map, hmap, coeff_X_pow, ite_eq_right (by omega)]
  · rw [taylor_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h9
    have h2 := two_mul_gZ_eval D
    have h27 : (9 : ℤ) ∣ 3 ^ D.card := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hD
      rw [hk, pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _
    have : (9 : ℤ) ∣ 3 := by
      have h18 : (9 : ℤ) ∣ 2 * (gZ D).eval (-1) := Dvd.dvd.mul_left h9 2
      rw [h2] at h18
      have := dvd_add h18 h27
      simp at this
    norm_num at this

/-- **Claim 3.** For `|D| ≥ 2`, `G D` is irreducible over `ℚ`. -/
theorem G_irreducible (D : Finset ℕ) (hD : 2 ≤ D.card) : Irreducible (G D) := by
  have hE := shift_isEisenstein D hD
  have hmon : (taylor (-1 : ℤ) (gZ D)).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact gZ_monic D
  have hpos : 0 < (taylor (-1 : ℤ) (gZ D)).natDegree := by
    rw [natDegree_taylor, gZ_natDegree]
    obtain ⟨a, ha⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
    have : 0 < ∑ i ∈ D, 3 ^ i :=
      Finset.sum_pos (fun i _ => by positivity) ⟨a, ha⟩
    omega
  have hirr : Irreducible (taylor (-1 : ℤ) (gZ D)) :=
    hE.irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three)
      hmon.isPrimitive hpos
  have hgZ : Irreducible (gZ D) :=
    (MulEquiv.irreducible_iff (taylorEquiv (-1 : ℤ))).mp hirr
  rw [← map_gZ]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (gZ_monic D).isPrimitive).mp hgZ

/-! ### The row criterion -/

theorem natDegree_one_add_X_pow (n : ℕ) : (1 + X ^ n : ℚ[X]).natDegree = n := by
  rw [add_comm, ← C_1, natDegree_X_pow_add_C]

theorem natDegree_one_add_X : (1 + X : ℚ[X]).natDegree = 1 := by
  simp

theorem not_isUnit_one_add_X_pow (i : ℕ) : ¬ IsUnit (1 + X ^ 3 ^ i : ℚ[X]) := by
  intro h
  have h0 := natDegree_eq_zero_of_isUnit h
  rw [natDegree_one_add_X_pow] at h0
  exact absurd h0 (by positivity)

/-- **Claim 5.** `B n` is irreducible iff `n = 1`, or `n` has no digit `1` and
at least two digits `2` in base `3`. -/
theorem B_irreducible_iff (n : ℕ) :
    Irreducible (B n) ↔ n = 1 ∨ (places n 1 = ∅ ∧ 2 ≤ (places n 2).card) := by
  constructor
  · intro hB
    by_cases hO : places n 1 = ∅
    · right
      refine ⟨hO, ?_⟩
      by_contra hlt
      rw [B_eq_prod_mul_G, hO, Finset.prod_empty, one_mul] at hB
      rcases (by omega : (places n 2).card = 0 ∨ (places n 2).card = 1) with h | h
      · rw [Finset.card_eq_zero.mp h, G_empty] at hB
        exact not_irreducible_one hB
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
        rw [hi, G_singleton, sq] at hB
        rcases hB.isUnit_or_isUnit rfl with hu | hu <;> exact not_isUnit_one_add_X_pow i hu
    · left
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hO
      have hdvd : (1 + X : ℚ[X]) ∣ B n := by
        rw [B_eq_prod_mul_G]
        refine Dvd.dvd.mul_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi)) _
        have := Odd.add_dvd_pow_add_pow (1 : ℚ[X]) X (Odd.pow ⟨1, by norm_num⟩ : Odd (3 ^ i))
        rwa [one_pow] at this
      obtain ⟨V, hV⟩ := hdvd
      have hV0 : V ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hV
        exact hB.ne_zero hV
      rcases hB.isUnit_or_isUnit hV with hu | hu
      · exact absurd hu (by simpa using not_isUnit_one_add_X_pow 0)
      · have h1 := natDegree_eq_zero_of_isUnit hu
        have hX : (1 + X : ℚ[X]) ≠ 0 := fun h => by
          simpa [h] using natDegree_one_add_X
        have := congrArg natDegree hV
        rw [B_natDegree, natDegree_mul hX hV0, h1, add_zero, natDegree_one_add_X] at this
        exact this
  · rintro (rfl | ⟨hO, hD⟩)
    · apply irreducible_of_degree_eq_one
      have := (degree_eq_iff_natDegree_eq_of_pos (p := B 1) one_pos).mpr (B_natDegree 1)
      exact_mod_cast this
    · rw [B_eq_prod_mul_G, hO, Finset.prod_empty, one_mul]
      exact G_irreducible _ hD

end PascalRowsModThreeIrreducibleCore
