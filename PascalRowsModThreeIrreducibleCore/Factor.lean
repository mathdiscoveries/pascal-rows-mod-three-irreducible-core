/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalRowsModThreeIrreducibleCore.Defs

/-!
# Factorization of the row polynomial

Lucas's theorem gives a base-`3` recursion for the row polynomials `B n`
and their doubled companions; induction on `n` yields
`B n = (∏_{i ∈ O} (1 + X^(3^i))) * G D`, where `O` and `D` are the places of
the digits `1` and `2` of `n`. The cyclotomic split of `1 + X^(3^i)`,
the degree and monicity of `G D`, and `deg B n = n` follow.

Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace PascalRowsModThreeIrreducibleCore

/-! ### Scaled rows and the Lucas recursion -/

/-- Row polynomial with residues of `c * C(n, k)` modulo `3`. -/
noncomputable def Bc (c n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (((c * n.choose k) % 3 : ℕ) : ℚ) * X ^ k

theorem B_eq_Bc (n : ℕ) : B n = Bc 1 n := by
  simp only [B, Bc, one_mul]

theorem coeff_Bc (c n k : ℕ) :
    (Bc c n).coeff k = (((c * n.choose k) % 3 : ℕ) : ℚ) := by
  simp only [Bc, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem lucas3 (c m r k : ℕ) (hr : r < 3) :
    c * (3 * m + r).choose k % 3 = c * (r.choose (k % 3) * m.choose (k / 3)) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : (3 * m + r).choose k ≡ ((3 * m + r) % 3).choose (k % 3) *
      ((3 * m + r) / 3).choose (k / 3) [MOD 3] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [show (3 * m + r) % 3 = r by omega, show (3 * m + r) / 3 = m by omega] at h
  exact Nat.ModEq.mul_left c h

theorem coeff_X_pow_mul_expand (f : ℚ[X]) {j s : ℕ} (q : ℕ) (hj : j < 3) (hs : s < 3) :
    (X ^ j * expand ℚ 3 f).coeff (3 * q + s) = if s = j then f.coeff q else 0 := by
  rw [coeff_X_pow_mul', coeff_expand (by norm_num : 0 < 3)]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem Bc_rec (c m r : ℕ) (hr : r < 3) :
    Bc c (3 * m + r) =
      ∑ j ∈ Finset.range (r + 1), X ^ j * expand ℚ 3 (Bc (c * r.choose j) m) := by
  ext k
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 3 ∧ k = 3 * q + s :=
    ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hsum : ∀ j ∈ Finset.range (r + 1),
      (X ^ j * expand ℚ 3 (Bc (c * r.choose j) m)).coeff (3 * q + s) =
        if s = j then (Bc (c * r.choose j) m).coeff q else 0 := by
    intro j hj
    exact coeff_X_pow_mul_expand _ q (by simp at hj; omega) hs
  rw [finsetSum_coeff, Finset.sum_congr rfl hsum, Finset.sum_ite_eq, coeff_Bc,
    lucas3 c m r _ hr, show (3 * q + s) % 3 = s by omega,
    show (3 * q + s) / 3 = q by omega]
  split_ifs with h
  · rw [coeff_Bc, mul_assoc]
  · have hrs : r < s := by
      rw [Finset.mem_range] at h
      omega
    rw [Nat.choose_eq_zero_of_lt hrs]
    simp

theorem Bc_rec0 (c m : ℕ) : Bc c (3 * m + 0) = expand ℚ 3 (Bc c m) := by
  have h := Bc_rec c m 0 (by norm_num)
  simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.choose_self,
    mul_one] at h
  exact h

theorem Bc_rec1 (c m : ℕ) : Bc c (3 * m + 1) = (1 + X) * expand ℚ 3 (Bc c m) := by
  have h := Bc_rec c m 1 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, one_mul, Nat.choose_self, Nat.choose_zero_right, mul_one] at h
  rw [h]
  ring

theorem Bc_rec2 (c m : ℕ) :
    Bc c (3 * m + 2) =
      (1 + X ^ 2) * expand ℚ 3 (Bc c m) + X * expand ℚ 3 (Bc (c * 2) m) := by
  have h := Bc_rec c m 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, one_mul, Nat.choose_self, Nat.choose_zero_right,
    Nat.choose_one_right, mul_one] at h
  rw [h]
  ring

theorem Bc_four (n : ℕ) : Bc 4 n = Bc 1 n := by
  ext k
  rw [coeff_Bc, coeff_Bc]
  congr 1
  omega

theorem Bc1_rec2 (m : ℕ) :
    Bc 1 (3 * m + 2) =
      (1 + X ^ 2) * expand ℚ 3 (Bc 1 m) + X * expand ℚ 3 (Bc 2 m) := by
  simpa only [one_mul] using Bc_rec2 1 m

theorem Bc2_rec2 (m : ℕ) :
    Bc 2 (3 * m + 2) =
      (1 + X ^ 2) * expand ℚ 3 (Bc 2 m) + X * expand ℚ 3 (Bc 1 m) := by
  have h := Bc_rec2 2 m
  rw [show (2 * 2 : ℕ) = 4 from rfl, Bc_four] at h
  exact h

/-! ### Digit places -/

theorem mem_places {n d i : ℕ} (hd : d ≠ 0) : i ∈ places n d ↔ n / 3 ^ i % 3 = d := by
  simp only [places, Finset.mem_filter, Finset.mem_range,
    Nat.getD_digits _ _ (by norm_num : 2 ≤ 3)]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hlt
    rw [not_lt] at hlt
    have hn : n < 3 ^ i :=
      lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) hlt)
    rw [Nat.div_eq_of_lt hn] at h
    exact hd (by simpa using h.symm)

theorem div_three_pow_succ (m r j : ℕ) (hr : r < 3) :
    (3 * m + r) / 3 ^ (j + 1) = m / 3 ^ j := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, show (3 * m + r) / 3 = m by omega]

theorem places_three_mul_add (m r d : ℕ) (hr : r < 3) (hd : d ≠ 0) (hrd : r ≠ d) :
    places (3 * m + r) d = (places m d).image (· + 1) := by
  ext i
  simp only [mem_places hd, Finset.mem_image]
  rcases i with _ | j
  · simp only [pow_zero, Nat.div_one]
    constructor
    · intro h
      omega
    · rintro ⟨a, -, ha⟩
      omega
  · rw [div_three_pow_succ m r j hr]
    constructor
    · intro h
      exact ⟨j, h, rfl⟩
    · rintro ⟨a, ha, hai⟩
      obtain rfl : a = j := by omega
      exact ha

theorem places_three_mul_add_self (m d : ℕ) (hd : d ≠ 0) (hd3 : d < 3) :
    places (3 * m + d) d = insert 0 ((places m d).image (· + 1)) := by
  ext i
  simp only [mem_places hd, Finset.mem_insert, Finset.mem_image]
  rcases i with _ | j
  · simp only [pow_zero, Nat.div_one, true_or, iff_true]
    omega
  · rw [div_three_pow_succ m d j hd3]
    constructor
    · intro h
      exact Or.inr ⟨j, h, rfl⟩
    · rintro (h | ⟨a, ha, hai⟩)
      · omega
      · obtain rfl : a = j := by omega
        exact ha

theorem zero_notMem_image (D : Finset ℕ) : 0 ∉ D.image (· + 1) := by
  simp

theorem injOn_succ (D : Finset ℕ) : Set.InjOn (· + 1 : ℕ → ℕ) (D : Set ℕ) := by
  intro a _ b _ h
  simpa using h

/-! ### The three products -/

section Generic

variable (R : Type*) [CommRing R]

/-- `∏_{i ∈ D} (1 + y_i + y_i²)` with `y_i = X^(3^i)`. -/
noncomputable def sProd (D : Finset ℕ) : R[X] :=
  ∏ i ∈ D, (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2)

/-- `∏_{i ∈ D} (1 - y_i + y_i²)` with `y_i = X^(3^i)`. -/
noncomputable def tProd (D : Finset ℕ) : R[X] :=
  ∏ i ∈ D, (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2)

/-- `∏_{i ∈ O} (1 + y_i)` with `y_i = X^(3^i)`. -/
noncomputable def oProd (O : Finset ℕ) : R[X] :=
  ∏ i ∈ O, (1 + X ^ 3 ^ i)

theorem expand_y (i : ℕ) : expand R 3 (X ^ 3 ^ i : R[X]) = X ^ 3 ^ (i + 1) := by
  rw [map_pow, expand_X, ← pow_mul, pow_succ']

theorem expand_s (i : ℕ) :
    expand R 3 (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : R[X]) =
      1 + X ^ 3 ^ (i + 1) + (X ^ 3 ^ (i + 1)) ^ 2 := by
  rw [map_add, map_add, map_one, map_pow (expand R 3) (X ^ 3 ^ i) 2, expand_y]

theorem expand_t (i : ℕ) :
    expand R 3 (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : R[X]) =
      1 - X ^ 3 ^ (i + 1) + (X ^ 3 ^ (i + 1)) ^ 2 := by
  rw [map_add, map_sub, map_one, map_pow (expand R 3) (X ^ 3 ^ i) 2, expand_y]

theorem expand_o (i : ℕ) :
    expand R 3 (1 + X ^ 3 ^ i : R[X]) = 1 + X ^ 3 ^ (i + 1) := by
  rw [map_add, map_one, expand_y]

theorem expand_sProd (D : Finset ℕ) :
    expand R 3 (sProd R D) = sProd R (D.image (· + 1)) := by
  unfold sProd
  rw [Finset.prod_image (injOn_succ D), map_prod]
  exact Finset.prod_congr rfl fun i _ => expand_s R i

theorem expand_tProd (D : Finset ℕ) :
    expand R 3 (tProd R D) = tProd R (D.image (· + 1)) := by
  unfold tProd
  rw [Finset.prod_image (injOn_succ D), map_prod]
  exact Finset.prod_congr rfl fun i _ => expand_t R i

theorem expand_oProd (O : Finset ℕ) :
    expand R 3 (oProd R O) = oProd R (O.image (· + 1)) := by
  unfold oProd
  rw [Finset.prod_image (injOn_succ O), map_prod]
  exact Finset.prod_congr rfl fun i _ => expand_o R i

theorem sProd_insert (a : ℕ) (D : Finset ℕ) (ha : a ∉ D) :
    sProd R (insert a D) = (1 + X ^ 3 ^ a + (X ^ 3 ^ a) ^ 2) * sProd R D := by
  unfold sProd
  rw [Finset.prod_insert ha]

theorem tProd_insert (a : ℕ) (D : Finset ℕ) (ha : a ∉ D) :
    tProd R (insert a D) = (1 - X ^ 3 ^ a + (X ^ 3 ^ a) ^ 2) * tProd R D := by
  unfold tProd
  rw [Finset.prod_insert ha]

theorem sProd_insert_zero (D : Finset ℕ) :
    sProd R (insert 0 (D.image (· + 1))) = (1 + X + X ^ 2) * sProd R (D.image (· + 1)) := by
  rw [sProd_insert R 0 _ (zero_notMem_image D), pow_zero, pow_one]

theorem tProd_insert_zero (D : Finset ℕ) :
    tProd R (insert 0 (D.image (· + 1))) = (1 - X + X ^ 2) * tProd R (D.image (· + 1)) := by
  rw [tProd_insert R 0 _ (zero_notMem_image D), pow_zero, pow_one]

theorem oProd_insert_zero (O : Finset ℕ) :
    oProd R (insert 0 (O.image (· + 1))) = (1 + X) * oProd R (O.image (· + 1)) := by
  unfold oProd
  rw [Finset.prod_insert (zero_notMem_image O), pow_zero, pow_one]

end Generic

/-! ### The core `G` and its companion -/

/-- Companion `(3 ∏ (1 + y + y²) + ∏ (1 - y + y²)) / 2` of the core `G`. -/
noncomputable def Gt (D : Finset ℕ) : ℚ[X] := C (1 / 2 : ℚ) * (3 * sProd ℚ D + tProd ℚ D)

theorem G_def (D : Finset ℕ) : G D = C (1 / 2 : ℚ) * (3 * sProd ℚ D - tProd ℚ D) := rfl

theorem Gt_def (D : Finset ℕ) : Gt D = C (1 / 2 : ℚ) * (3 * sProd ℚ D + tProd ℚ D) := rfl

theorem C_half_mul_two : C (1 / 2 : ℚ) * 2 = 1 := by
  have h : (2 : ℚ[X]) = C 2 := (C_ofNat 2).symm
  rw [h, ← C_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, C_1]

theorem expand_G (D : Finset ℕ) : expand ℚ 3 (G D) = G (D.image (· + 1)) := by
  simp only [G_def, map_mul, map_sub, expand_C, map_ofNat, expand_sProd, expand_tProd]

theorem expand_Gt (D : Finset ℕ) : expand ℚ 3 (Gt D) = Gt (D.image (· + 1)) := by
  simp only [Gt_def, map_mul, map_add, expand_C, map_ofNat, expand_sProd, expand_tProd]

theorem G_empty : G ∅ = 1 := by
  simp only [G, Finset.prod_empty]
  linear_combination C_half_mul_two

theorem G_singleton (i : ℕ) : G {i} = (1 + X ^ 3 ^ i) ^ 2 := by
  simp only [G, Finset.prod_singleton]
  linear_combination (1 + X ^ 3 ^ i : ℚ[X]) ^ 2 * C_half_mul_two

theorem places_zero (d : ℕ) : places 0 d = ∅ := by
  simp [places]

theorem Bc_factor (n : ℕ) :
    Bc 1 n = oProd ℚ (places n 1) * G (places n 2) ∧
      Bc 2 n = oProd ℚ (places n 1) * Gt (places n 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have b1 : Bc 1 0 = 1 := by simp [Bc]
    have b2 : Bc 2 0 = 2 := by simp [Bc]
    rw [places_zero, places_zero, b1, b2]
    simp only [oProd, G_def, Gt_def, sProd, tProd, Finset.prod_empty]
    constructor
    · linear_combination (-1 : ℚ[X]) * C_half_mul_two
    · linear_combination (-2 : ℚ[X]) * C_half_mul_two
  · obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨ih1, ih2⟩ := ih m (by omega)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · rw [Bc_rec0, Bc_rec0, places_three_mul_add m 0 1 (by norm_num) (by norm_num) (by norm_num),
        places_three_mul_add m 0 2 (by norm_num) (by norm_num) (by norm_num), ih1, ih2,
        map_mul, map_mul, expand_oProd, expand_G, expand_Gt]
      exact ⟨rfl, rfl⟩
    · rw [Bc_rec1, Bc_rec1, places_three_mul_add_self m 1 (by norm_num) (by norm_num),
        places_three_mul_add m 1 2 (by norm_num) (by norm_num) (by norm_num), ih1, ih2,
        map_mul, map_mul, expand_oProd, expand_G, expand_Gt, oProd_insert_zero]
      constructor <;> ring
    · rw [Bc1_rec2, Bc2_rec2, places_three_mul_add m 2 1 (by norm_num) (by norm_num) (by norm_num),
        places_three_mul_add_self m 2 (by norm_num) (by norm_num), ih1, ih2]
      simp only [map_mul, expand_oProd, expand_G, expand_Gt]
      simp only [G_def, Gt_def, sProd_insert_zero, tProd_insert_zero]
      constructor <;> ring

/-- **Claim 1.** `B n = (∏_{i ∈ O} (1 + X^(3^i))) * G D`. -/
theorem B_eq_prod_mul_G (n : ℕ) :
    B n = (∏ i ∈ places n 1, (1 + X ^ 3 ^ i)) * G (places n 2) := by
  rw [B_eq_Bc]
  exact (Bc_factor n).1

/-! ### Degree and monicity of `G` -/

theorem monic_add_sq {R : Type*} [CommRing R] [Nontrivial R] {p : R[X]} {N : ℕ}
    (hN : 0 < N) (hp : p.natDegree ≤ N) :
    (p + (X ^ N) ^ 2).Monic ∧ (p + (X ^ N) ^ 2).natDegree = 2 * N := by
  have hm : ((X ^ N : R[X]) ^ 2).Monic := (monic_X_pow N).pow 2
  have hd : ((X ^ N : R[X]) ^ 2).natDegree = 2 * N := by
    rw [← pow_mul, natDegree_X_pow]
    ring
  have hlt : p.degree < ((X ^ N : R[X]) ^ 2).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast (by omega : N < 2 * N))
  rw [add_comm]
  exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hd]⟩

theorem s_monic (i : ℕ) :
    (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : ℚ[X]).Monic ∧
      (1 + X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : ℚ[X]).natDegree = 2 * 3 ^ i :=
  monic_add_sq (by positivity) ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))

theorem t_monic (i : ℕ) :
    (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : ℚ[X]).Monic ∧
      (1 - X ^ 3 ^ i + (X ^ 3 ^ i) ^ 2 : ℚ[X]).natDegree = 2 * 3 ^ i :=
  monic_add_sq (by positivity) ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))

theorem sProd_monic (D : Finset ℕ) : (sProd ℚ D).Monic :=
  monic_prod_of_monic _ _ fun i _ => (s_monic i).1

theorem tProd_monic (D : Finset ℕ) : (tProd ℚ D).Monic :=
  monic_prod_of_monic _ _ fun i _ => (t_monic i).1

theorem sProd_natDegree (D : Finset ℕ) : (sProd ℚ D).natDegree = ∑ i ∈ D, 2 * 3 ^ i := by
  unfold sProd
  rw [natDegree_prod_of_monic (h := fun i _ => (s_monic i).1)]
  exact Finset.sum_congr rfl fun i _ => (s_monic i).2

theorem tProd_natDegree (D : Finset ℕ) : (tProd ℚ D).natDegree = ∑ i ∈ D, 2 * 3 ^ i := by
  unfold tProd
  rw [natDegree_prod_of_monic (h := fun i _ => (t_monic i).1)]
  exact Finset.sum_congr rfl fun i _ => (t_monic i).2

theorem G_eq (D : Finset ℕ) :
    G D = sProd ℚ D + C (1 / 2 : ℚ) * (sProd ℚ D - tProd ℚ D) := by
  rw [G_def]
  linear_combination sProd ℚ D * C_half_mul_two

theorem G_aux_lt (D : Finset ℕ) :
    (C (1 / 2 : ℚ) * (sProd ℚ D - tProd ℚ D)).degree < (sProd ℚ D).degree := by
  have hS := sProd_monic D
  have hT := tProd_monic D
  have hdeg : (sProd ℚ D).degree = (tProd ℚ D).degree := by
    rw [degree_eq_natDegree hS.ne_zero, degree_eq_natDegree hT.ne_zero, sProd_natDegree,
      tProd_natDegree]
  rw [degree_C_mul (by norm_num)]
  exact degree_sub_lt_left hdeg hS.ne_zero (by rw [hS.leadingCoeff, hT.leadingCoeff])

theorem G_monic (D : Finset ℕ) : (G D).Monic := by
  rw [G_eq]
  exact (sProd_monic D).add_of_left (G_aux_lt D)

theorem G_natDegree (D : Finset ℕ) : (G D).natDegree = 2 * ∑ i ∈ D, 3 ^ i := by
  rw [G_eq, natDegree_add_eq_left_of_degree_lt (G_aux_lt D), sProd_natDegree, Finset.mul_sum]

/-! ### Cyclotomic split of `1 + X^(3^i)` -/

theorem expand_prod_cyc (i : ℕ) :
    expand ℚ 3 (∏ j ∈ Finset.range (i + 1), cyclotomic (2 * 3 ^ j) ℚ) =
      ∏ j ∈ Finset.range (i + 2), cyclotomic (2 * 3 ^ j) ℚ := by
  induction i with
  | zero =>
    have h := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_three (by norm_num : ¬ 3 ∣ 2) ℚ
    simp only [zero_add, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, pow_zero, pow_one, mul_one] at h ⊢
    exact h.trans (mul_comm _ _)
  | succ i ih =>
    rw [Finset.prod_range_succ _ (i + 1), map_mul, ih, show i + 1 + 2 = i + 2 + 1 by ring,
      Finset.prod_range_succ _ (i + 2)]
    congr 1
    rw [cyclotomic_expand_eq_cyclotomic Nat.prime_three ⟨2 * 3 ^ i, by ring⟩ ℚ]
    congr 1
    ring

/-- **Claim 4.** `1 + X^(3^i) = ∏_{j ≤ i} Φ_{2·3^j}`. -/
theorem one_add_X_pow_eq_prod_cyclotomic (i : ℕ) :
    (1 + X ^ 3 ^ i : ℚ[X]) = ∏ j ∈ Finset.range (i + 1), cyclotomic (2 * 3 ^ j) ℚ := by
  induction i with
  | zero => simp [cyclotomic_two, add_comm]
  | succ i ih =>
    rw [← expand_o ℚ i, ih]
    exact expand_prod_cyc i

theorem cyclotomic_irreducible (j : ℕ) : Irreducible (cyclotomic (2 * 3 ^ j) ℚ) :=
  cyclotomic.irreducible_rat (by positivity)

theorem cyclotomic_factor_injective :
    Function.Injective (fun j : ℕ => cyclotomic (2 * 3 ^ j) ℚ) := by
  intro a b h
  have h2 : 2 * 3 ^ a = 2 * 3 ^ b := cyclotomic_injective h
  exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3))
    (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2)

theorem B_eq_prod_cyclotomic_mul_G (n : ℕ) :
    B n = (∏ i ∈ places n 1, ∏ j ∈ Finset.range (i + 1), cyclotomic (2 * 3 ^ j) ℚ) *
      G (places n 2) := by
  rw [B_eq_prod_mul_G]
  congr 1
  exact Finset.prod_congr rfl fun i _ => one_add_X_pow_eq_prod_cyclotomic i

theorem B_natDegree (n : ℕ) : (B n).natDegree = n := by
  rw [B_eq_Bc]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_Bc, Nat.choose_eq_zero_of_lt hN]
    simp
  · rw [coeff_Bc, Nat.choose_self]
    norm_num

end PascalRowsModThreeIrreducibleCore
