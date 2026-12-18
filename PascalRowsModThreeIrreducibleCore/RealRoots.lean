/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalRowsModThreeIrreducibleCore.Irreducible

/-!
# Real roots of the core

For `|D| ≥ 2`, `G D` has exactly two real roots, both negative, with product `1`.

Write `gR D x = 3 ∏ (1 + y_i + y_i²) - ∏ (1 - y_i + y_i²)` with `y_i = x^(3^i)`, so that
`G(x) = gR D x / 2`. For `x ≥ 0` every factor `1 - y + y²` is positive and at most
`1 + y + y²`, so `gR D x > 0`. For `x = -t` with `0 < t < 1`, `gR D (-t)` is a positive
multiple of `3 - ρ(t)` where `ρ(t) = ∏ (1 + u_i + u_i²) / (1 - u_i + u_i²)`, `u_i = t^(3^i)`,
is strictly increasing on `(0, 1]`; so `gR D` has at most one root in `(-1, 0)`, and one
exists by the intermediate value theorem since `gR D (-1) = 3 - 3^|D| < 0 < gR D 0`. The
palindromic identity `gR D x = (∏ y_i²) gR D x⁻¹` sends roots below `-1` to roots in
`(-1, 0)`. Irreducibility (claim 3) makes `G` separable, so both roots are simple.

Generated and checked by AI systems.
-/

@[expose] public section

open Polynomial

namespace PascalRowsModThreeIrreducibleCore

/-- `3 ∏ (1 + y_i + y_i²) - ∏ (1 - y_i + y_i²)` with `y_i = x^(3^i)`; it is `2 G(x)`. -/
noncomputable def gR (D : Finset ℕ) (x : ℝ) : ℝ :=
  3 * ∏ i ∈ D, (1 + x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) - ∏ i ∈ D, (1 - x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2)

/-- `ρ(t) = ∏ (1 + u_i + u_i²) / (1 - u_i + u_i²)` with `u_i = t^(3^i)`. -/
noncomputable def rho (D : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ D, (1 + t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2) / (1 - t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2)

theorem quad_minus_pos (y : ℝ) : 0 < 1 - y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * y - 1)]

theorem quad_plus_pos (y : ℝ) : 0 < 1 + y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * y + 1)]

theorem three_pow_odd (i : ℕ) : Odd (3 ^ i) :=
  Odd.pow ⟨1, by norm_num⟩

theorem eval_G_map (D : Finset ℕ) (x : ℝ) :
    ((G D).map (algebraMap ℚ ℝ)).eval x = gR D x / 2 := by
  have h2 : (algebraMap ℚ ℝ) (1 / 2) = 1 / 2 := by norm_num
  rw [eval_map_algebraMap, G, map_mul, aeval_C, h2, map_sub, map_mul, map_prod, map_prod]
  simp only [map_add, map_sub, map_one, map_pow, aeval_X, map_ofNat, gR]
  ring

theorem gR_pos {x : ℝ} (hx : 0 ≤ x) (D : Finset ℕ) : 0 < gR D x := by
  have hT : 0 < ∏ i ∈ D, (1 - x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) :=
    Finset.prod_pos fun i _ => quad_minus_pos _
  have hST : ∏ i ∈ D, (1 - x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) ≤
      ∏ i ∈ D, (1 + x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ => (quad_minus_pos _).le) fun i _ => by
      have := pow_nonneg hx (3 ^ i)
      linarith
  rw [gR]
  linarith

theorem gR_neg_one (D : Finset ℕ) : gR D (-1) = 3 - 3 ^ D.card := by
  have h : ∀ i : ℕ, (-1 : ℝ) ^ 3 ^ i = -1 := fun i => (three_pow_odd i).neg_one_pow
  simp only [gR, h]
  norm_num [Finset.prod_const, Finset.prod_const_one]

theorem gR_neg_one_lt (D : Finset ℕ) (hD : 2 ≤ D.card) : gR D (-1) < 0 := by
  have h9 : (9 : ℝ) ≤ 3 ^ D.card :=
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ D.card := pow_le_pow_right₀ (by norm_num) hD
  rw [gR_neg_one]
  linarith

theorem palin_plus {y : ℝ} (hy : y ≠ 0) : 1 + y + y ^ 2 = y ^ 2 * (1 + y⁻¹ + y⁻¹ ^ 2) := by
  have h1 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  linear_combination (-(y + y * y⁻¹ + 1)) * h1

theorem palin_minus {y : ℝ} (hy : y ≠ 0) : 1 - y + y ^ 2 = y ^ 2 * (1 - y⁻¹ + y⁻¹ ^ 2) := by
  have h1 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  linear_combination (-(1 + y * y⁻¹ - y)) * h1

/-- The palindromic identity `gR D x = (∏ y_i²) gR D x⁻¹`. -/
theorem gR_inv {x : ℝ} (hx : x ≠ 0) (D : Finset ℕ) :
    gR D x = (∏ i ∈ D, (x ^ 3 ^ i) ^ 2) * gR D x⁻¹ := by
  have hS : ∏ i ∈ D, (1 + x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) =
      (∏ i ∈ D, (x ^ 3 ^ i) ^ 2) * ∏ i ∈ D, (1 + x⁻¹ ^ 3 ^ i + (x⁻¹ ^ 3 ^ i) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_pow]
    exact palin_plus (pow_ne_zero _ hx)
  have hT : ∏ i ∈ D, (1 - x ^ 3 ^ i + (x ^ 3 ^ i) ^ 2) =
      (∏ i ∈ D, (x ^ 3 ^ i) ^ 2) * ∏ i ∈ D, (1 - x⁻¹ ^ 3 ^ i + (x⁻¹ ^ 3 ^ i) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_pow]
    exact palin_minus (pow_ne_zero _ hx)
  simp only [gR]
  rw [hS, hT]
  ring

theorem gR_neg (D : Finset ℕ) (t : ℝ) :
    gR D (-t) = (∏ i ∈ D, (1 - t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2)) * (3 - rho D t) := by
  have hn : ∀ i : ℕ, (-t) ^ 3 ^ i = -t ^ 3 ^ i := fun i => (three_pow_odd i).neg_pow t
  have h1 : ∏ i ∈ D, (1 + (-t) ^ 3 ^ i + ((-t) ^ 3 ^ i) ^ 2) =
      ∏ i ∈ D, (1 - t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2) :=
    Finset.prod_congr rfl fun i _ => by rw [hn]; ring
  have h2 : ∏ i ∈ D, (1 - (-t) ^ 3 ^ i + ((-t) ^ 3 ^ i) ^ 2) =
      ∏ i ∈ D, (1 + t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2) :=
    Finset.prod_congr rfl fun i _ => by rw [hn]; ring
  have h3 : ∏ i ∈ D, (1 + t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2) =
      (∏ i ∈ D, (1 - t ^ 3 ^ i + (t ^ 3 ^ i) ^ 2)) * rho D t := by
    rw [rho, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (quad_minus_pos _).ne').symm
  rw [gR, h1, h2, h3]
  ring

theorem ratio_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    (1 + u + u ^ 2) / (1 - u + u ^ 2) < (1 + v + v ^ 2) / (1 - v + v ^ 2) := by
  rw [div_lt_div_iff₀ (quad_minus_pos u) (quad_minus_pos v)]
  have h1 : 0 < 1 - u * v := by nlinarith
  have key : (u - v) * (1 - u * v) < 0 := mul_neg_of_neg_of_pos (by linarith) h1
  nlinarith [key]

/-- `ρ` is strictly increasing on `(0, 1]`. -/
theorem rho_lt {D : Finset ℕ} (hD : D.Nonempty) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) : rho D a < rho D b := by
  unfold rho
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => div_pos (quad_plus_pos _) (quad_minus_pos _))
    (fun i _ => ratio_lt (pow_pos ha _)
      (pow_lt_pow_left₀ hab ha.le (pow_ne_zero _ (by norm_num)))
      (pow_le_one₀ (ha.trans hab).le hb)) hD

theorem gR_exists_root (D : Finset ℕ) (hD : 2 ≤ D.card) :
    ∃ s : ℝ, -1 < s ∧ s < 0 ∧ gR D s = 0 := by
  have hc : Continuous (gR D) := by
    have h : gR D = fun x => 2 * ((G D).map (algebraMap ℚ ℝ)).eval x := by
      funext x
      rw [eval_G_map]
      ring
    rw [h]
    exact continuous_const.mul (Polynomial.continuous _)
  have hm := gR_neg_one_lt D hD
  have h0 : 0 < gR D 0 := gR_pos le_rfl D
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gR D (-1)) (gR D 0) := ⟨hm.le, h0.le⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn hmem0
  refine ⟨s, lt_of_le_of_ne hs1 ?_, lt_of_le_of_ne hs2 ?_, hs⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

theorem rho_eq_three_of_root (D : Finset ℕ) {x : ℝ} (hx : gR D x = 0) : rho D (-x) = 3 := by
  have h := gR_neg D (-x)
  rw [neg_neg, hx] at h
  have hQ : 0 < ∏ i ∈ D, (1 - (-x) ^ 3 ^ i + ((-x) ^ 3 ^ i) ^ 2) :=
    Finset.prod_pos fun i _ => quad_minus_pos _
  have := (mul_eq_zero.1 h.symm).resolve_left hQ.ne'
  linarith

/-- **Claim 6.** -/
theorem G_real_roots (D : Finset ℕ) (hD : 2 ≤ D.card) :
    ∃ r s : ℝ, r < s ∧ s < 0 ∧ r * s = 1 ∧
      ((G D).map (algebraMap ℚ ℝ)).roots = {r, s} := by
  have hne : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨s, hs1, hs0, hsz⟩ := gR_exists_root D hD
  have huniq : ∀ x : ℝ, -1 < x → x < 0 → gR D x = 0 → x = s := by
    intro x h1 h0 hx
    have ex := rho_eq_three_of_root D hx
    have es := rho_eq_three_of_root D hsz
    rcases lt_trichotomy x s with h | h | h
    · have := rho_lt hne (by linarith : 0 < -s) (by linarith : -s < -x) (by linarith : -x ≤ 1)
      linarith
    · exact h
    · have := rho_lt hne (by linarith : 0 < -x) (by linarith : -x < -s) (by linarith : -s ≤ 1)
      linarith
  have hs_ne : s ≠ 0 := hs0.ne
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
  have hsinv : s⁻¹ < -1 := by nlinarith
  have hrs : s⁻¹ < s := by linarith
  refine ⟨s⁻¹, s, hrs, hs0, inv_mul_cancel₀ hs_ne, ?_⟩
  have hp0 : (G D).map (algebraMap ℚ ℝ) ≠ 0 := ((G_monic D).map _).ne_zero
  have hnd : ((G D).map (algebraMap ℚ ℝ)).roots.Nodup :=
    nodup_roots (G_irreducible D hD).separable.map
  have hnd2 : ({s⁻¹, s} : Multiset ℝ).Nodup := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact ⟨by rw [Multiset.mem_singleton]; exact hrs.ne, Multiset.nodup_singleton _⟩
  have hmem : ∀ x : ℝ, x ∈ ((G D).map (algebraMap ℚ ℝ)).roots ↔ gR D x = 0 := by
    intro x
    rw [mem_roots hp0, IsRoot.def, eval_G_map]
    constructor <;> intro h <;> linarith
  rw [Multiset.Nodup.ext hnd hnd2]
  intro x
  rw [hmem]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  constructor
  · intro hx
    by_cases hx0 : 0 ≤ x
    · exact absurd hx (gR_pos hx0 D).ne'
    rw [not_le] at hx0
    rcases lt_trichotomy x (-1) with h1 | h1 | h1
    · left
      have hxne : x ≠ 0 := hx0.ne
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hxne
      have hc : ∏ i ∈ D, (x ^ 3 ^ i) ^ 2 ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pow_ne_zero _ hxne)
      have hinv : gR D x⁻¹ = 0 := by
        rw [gR_inv hxne D] at hx
        exact (mul_eq_zero.1 hx).resolve_left hc
      have := huniq x⁻¹ (by nlinarith) (by nlinarith) hinv
      rw [← this, inv_inv]
    · subst h1
      exact absurd hx (gR_neg_one_lt D hD).ne
    · right
      exact huniq x h1 hx0 hx
  · rintro (rfl | rfl)
    · rw [gR_inv (inv_ne_zero hs_ne) D, inv_inv, hsz, mul_zero]
    · exact hsz

end PascalRowsModThreeIrreducibleCore
