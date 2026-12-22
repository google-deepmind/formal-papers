module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Approximate Roots and Ultrametric Valuation Bounds

This module establishes the existence and uniqueness of `d`-th approximate roots of monic
polynomials over characteristic-zero rings, together with an ultrametric valuation bound
(`approxRoot_eval_bound`) for the `d`-th approximate root of a monic polynomial whose `d * q`
roots cluster into `q` groups of size `d` around well-separated centers `α : Fin q → K`.
-/

@[expose] public section

open scoped Polynomial WithZero
open Polynomial

namespace Polynomial.PlaneApproxRoot

/-! ### 1. Existence and uniqueness of approximate roots -/

section ApproxRoot

variable {R : Type*} [CommRing R]

theorem pow_sub_pow_eq_mul_geomSum (a b : R) (d : ℕ) :
    a ^ d - b ^ d = (a - b) * ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hsum : ∑ i ∈ Finset.range d, a ^ i * b ^ (d - i) =
        b * ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hsub : d - i = (d - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hsum, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
    ring

private theorem pow_sub_pow_ne_zero_and_natDegree_of_monic {d q : ℕ} (_hd : 0 < d)
    (hd_reg : IsRegular (d : R)) {G₁ G₂ : R[X]}
    (h₁ : G₁.Monic) (h₂ : G₂.Monic) (hd₁ : G₁.natDegree = q) (hd₂ : G₂.natDegree = q)
    (hdiff : G₁ ≠ G₂) :
    G₁ ^ d - G₂ ^ d ≠ 0 ∧ (G₁ ^ d - G₂ ^ d).natDegree = (G₁ - G₂).natDegree + (d - 1) * q := by
  have hfac : G₁ ^ d - G₂ ^ d = (G₁ - G₂) * ∑ i ∈ Finset.range d, G₁ ^ i * G₂ ^ (d - 1 - i) :=
    pow_sub_pow_eq_mul_geomSum G₁ G₂ d
  set S : R[X] := ∑ i ∈ Finset.range d, G₁ ^ i * G₂ ^ (d - 1 - i)
  have hS_deg : S.natDegree = (d - 1) * q ∧ S.leadingCoeff = (d : R) := by
    have hterm_deg : ∀ i ∈ Finset.range d, (G₁ ^ i * G₂ ^ (d - 1 - i)).natDegree = (d - 1) * q := by
      intro i hi
      have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      rw [(h₁.pow i).natDegree_mul (h₂.pow (d - 1 - i)), h₁.natDegree_pow, h₂.natDegree_pow,
        hd₁, hd₂, ← add_mul, Nat.add_sub_of_le hi_le]
    have hterm_lc : ∀ i ∈ Finset.range d, (G₁ ^ i * G₂ ^ (d - 1 - i)).leadingCoeff = 1 := by
      intro i _
      rw [((h₁.pow i).mul (h₂.pow (d - 1 - i))).leadingCoeff]
    have hS_le : S.natDegree ≤ (d - 1) * q :=
      natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hterm_deg i hi).le
    have hS_coeff : S.coeff ((d - 1) * q) = (d : R) := by
      change (Polynomial.lcoeff R ((d - 1) * q)) S = (d : R)
      rw [map_sum]
      simp only [lcoeff_apply]
      have hsum : ∑ i ∈ Finset.range d, (G₁ ^ i * G₂ ^ (d - 1 - i)).coeff ((d - 1) * q) =
          ∑ _i ∈ Finset.range d, (1 : R) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← hterm_deg i hi, coeff_natDegree, hterm_lc i hi]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hd_ne : (d : R) ≠ 0 := by
      intro h0
      have h10 : (1 : R) = 0 := hd_reg.left (by simp [h0])
      apply hdiff
      ext n
      rw [← mul_one (G₁.coeff n), h10, mul_zero, ← mul_one (G₂.coeff n), h10, mul_zero]
    have hS_ge : (d - 1) * q ≤ S.natDegree := le_natDegree_of_ne_zero (hS_coeff.symm ▸ hd_ne)
    have hS_eq : S.natDegree = (d - 1) * q := le_antisymm hS_le hS_ge
    exact ⟨hS_eq, by rw [leadingCoeff, hS_eq, hS_coeff]⟩
  have hlc_ne : (G₁ - G₂).leadingCoeff * S.leadingCoeff ≠ 0 := by
    rw [hS_deg.2]
    intro h0
    have h1 : (G₁ - G₂).leadingCoeff = 0 := hd_reg.right (by simpa using h0)
    exact sub_ne_zero.mpr hdiff (leadingCoeff_eq_zero.mp h1)
  refine ⟨?_, ?_⟩
  · intro h0
    have hlc0 : ((G₁ - G₂) * S).leadingCoeff = 0 := by rw [← hfac, h0, leadingCoeff_zero]
    rw [leadingCoeff_mul' hlc_ne] at hlc0
    exact hlc_ne hlc0
  · rw [hfac, natDegree_mul' hlc_ne, hS_deg.1]

/-- Uniqueness of the `d`-th approximate root of a monic polynomial `Φ` of degree `d * q`. -/
theorem approxRoot_unique {d q : ℕ} (hd : 0 < d) (hd_reg : IsRegular (d : R))
    {Φ G₁ G₂ : R[X]} (h₁ : G₁.Monic) (h₂ : G₂.Monic)
    (hd₁ : G₁.natDegree = q) (hd₂ : G₂.natDegree = q)
    (hrem₁ : (Φ - G₁ ^ d).degree < ((d - 1) * q : ℕ))
    (hrem₂ : (Φ - G₂ ^ d).degree < ((d - 1) * q : ℕ)) :
    G₁ = G₂ := by
  by_contra hne
  have hsub : G₁ ^ d - G₂ ^ d = (Φ - G₂ ^ d) - (Φ - G₁ ^ d) := by ring
  have hlt : (G₁ ^ d - G₂ ^ d).degree < ((d - 1) * q : ℕ) := by
    rw [hsub]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hrem₂ hrem₁)
  obtain ⟨hne_pow, hdeg_pow⟩ :=
    pow_sub_pow_ne_zero_and_natDegree_of_monic hd hd_reg h₁ h₂ hd₁ hd₂ hne
  rw [degree_eq_natDegree hne_pow, hdeg_pow, Nat.cast_lt] at hlt
  omega

/-- Existence of the `d`-th approximate root of a monic polynomial `Φ` of degree `d * q`
when `d` is a unit in `R`. -/
theorem exists_approxRoot [Nontrivial R] {d q : ℕ} (hd : 0 < d) (hd_unit : IsUnit (d : R))
    {Φ : R[X]} (hΦ : Φ.Monic) (hΦ_deg : Φ.natDegree = d * q) :
    ∃ G : R[X], G.Monic ∧ G.natDegree = q ∧ (Φ - G ^ d).degree < ((d - 1) * q : ℕ) := by
  suffices h : ∀ k ≤ q, ∃ G : R[X], G.Monic ∧ G.natDegree = q ∧
      (Φ - G ^ d).degree < (d * q - k : ℕ) by
    obtain ⟨G, hG, hG_deg, hrem⟩ := h q le_rfl
    have heq : d * q - q = (d - 1) * q := by rw [Nat.sub_mul, one_mul]
    rw [heq] at hrem
    exact ⟨G, hG, hG_deg, hrem⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨X ^ q, monic_X_pow q, natDegree_X_pow q, ?_⟩
    rw [Nat.sub_zero, ← pow_mul, mul_comm q d]
    by_cases hsub : Φ - X ^ (d * q) = 0
    · rw [hsub, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hsub, Nat.cast_lt]
      have hle : (Φ - X ^ (d * q)).natDegree ≤ d * q :=
        le_trans (natDegree_sub_le _ _) (max_le hΦ_deg.le (natDegree_X_pow_le _))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hlc : (Φ - X ^ (d * q)).coeff (d * q) = 0 := by
        rw [coeff_sub, ← hΦ_deg, coeff_natDegree, hΦ.leadingCoeff, hΦ_deg, coeff_X_pow_self,
          sub_self]
      have hne0 := leadingCoeff_ne_zero.mpr hsub
      rw [leadingCoeff, heq] at hne0
      exact hne0 hlc
  | succ k ih =>
    obtain ⟨G, hG, hG_deg, hrem⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨u, hu⟩ := hd_unit
    set r : ℕ := q - (k + 1)
    set m : ℕ := d * q - (k + 1)
    have hm_eq : (d - 1) * q + r = m := by
      have h1 : (d - 1) * q = d * q - q := by rw [Nat.sub_mul, one_mul]
      rw [h1]
      have h2 : q ≤ d * q := Nat.le_mul_of_pos_left q hd
      omega
    have hr_lt : r < q := by omega
    set c : R := (u⁻¹ : Rˣ) * (Φ - G ^ d).coeff m
    set G' : R[X] := G + C c * X ^ r
    have hG'_monic : G'.Monic := by
      refine hG.add_of_left ?_
      rw [degree_eq_natDegree hG.ne_zero, hG_deg]
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le r c) (Nat.cast_lt.mpr hr_lt)
    have hG'_deg : G'.natDegree = q := by
      have hlt : (C c * X ^ r).degree < G.degree := by
        rw [degree_eq_natDegree hG.ne_zero, hG_deg]
        exact lt_of_le_of_lt (degree_C_mul_X_pow_le r c) (Nat.cast_lt.mpr hr_lt)
      rw [natDegree_add_eq_left_of_degree_lt hlt, hG_deg]
    refine ⟨G', hG'_monic, hG'_deg, ?_⟩
    set tail : R[X] := ∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
      C (d.choose j : R) * (C c * X ^ r) ^ j * G ^ (d - j)
    have hexp : G' ^ d = G ^ d + C (d : R) * G ^ (d - 1) * (C c * X ^ r) + tail := by
      have hbin2 : G' ^ d =
          ∑ j ∈ Finset.range (d + 1), G ^ (d - j) * (C c * X ^ r) ^ j * (d.choose j : R[X]) := by
        rw [show G' = C c * X ^ r + G by ring, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hbin2]
      have hpart : Finset.range (d + 1) =
          insert 0 (insert 1 ((Finset.range (d + 1)).filter (2 ≤ ·))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
      rw [hpart, Finset.sum_insert, Finset.sum_insert]
      · simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
          pow_one, Nat.choose_one_right, add_assoc]
        congr 1
        rw [show G ^ (d - 1) * (C c * X ^ r) * (d : R[X]) =
            C (d : R) * G ^ (d - 1) * (C c * X ^ r) by rw [C_eq_natCast]; ring]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [C_eq_natCast]; ring
      · simp
      · simp
    have htail_lt : tail.degree < ((m : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp hj.1
      have hj2 : 2 ≤ j := hj.2
      have hpow_le : ((C c * X ^ r) ^ j).degree ≤ ((j * r : ℕ) : WithBot ℕ) := by
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm r j]
        exact degree_C_mul_X_pow_le (j * r) (c ^ j)
      have h1 : (C (d.choose j : R) * (C c * X ^ r) ^ j * G ^ (d - j)).degree ≤
          ((j * r + (d - j) * q : ℕ) : WithBot ℕ) := by
        calc (C (d.choose j : R) * (C c * X ^ r) ^ j * G ^ (d - j)).degree
            ≤ (C (d.choose j : R) * (C c * X ^ r) ^ j).degree + (G ^ (d - j)).degree :=
              degree_mul_le _ _
          _ ≤ ((C (d.choose j : R)).degree + ((C c * X ^ r) ^ j).degree) +
                (((d - j) * q : ℕ) : WithBot ℕ) := by
              gcongr
              · exact degree_mul_le _ _
              · rw [degree_eq_natDegree (hG.pow _).ne_zero, hG.natDegree_pow, hG_deg]
          _ ≤ (0 + ((j * r : ℕ) : WithBot ℕ)) + (((d - j) * q : ℕ) : WithBot ℕ) := by
              gcongr
              exact degree_C_le
          _ = ((j * r + (d - j) * q : ℕ) : WithBot ℕ) := by
              rw [zero_add, ← Nat.cast_add]
      refine lt_of_le_of_lt h1 (Nat.cast_lt.mpr ?_)
      rw [← hm_eq]
      have hstep : (j - 1) * r < (j - 1) * q :=
        Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
      have heq1 : j * r = (j - 1) * r + r := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r (by omega))]
      have heq2 : (d - 1) * q = (d - j) * q + (j - 1) * q := by
        rw [← add_mul]; congr 1; omega
      omega
    have hrem' : Φ - G' ^ d = (Φ - G ^ d - C (d : R) * G ^ (d - 1) * (C c * X ^ r)) - tail := by
      rw [hexp]; ring
    rw [hrem']
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ htail_lt)
    set D : R[X] := Φ - G ^ d - C (d : R) * G ^ (d - 1) * (C c * X ^ r)
    have hterm_le : (C (d : R) * G ^ (d - 1) * (C c * X ^ r)).degree ≤ ((m : ℕ) : WithBot ℕ) := by
      calc (C (d : R) * G ^ (d - 1) * (C c * X ^ r)).degree
          ≤ (C (d : R) * G ^ (d - 1)).degree + (C c * X ^ r).degree := degree_mul_le _ _
        _ ≤ ((C (d : R)).degree + (G ^ (d - 1)).degree) + ((r : ℕ) : WithBot ℕ) := by
            gcongr
            · exact degree_mul_le _ _
            · exact degree_C_mul_X_pow_le r c
        _ ≤ (0 + (((d - 1) * q : ℕ) : WithBot ℕ)) + ((r : ℕ) : WithBot ℕ) := by
            gcongr
            · exact degree_C_le
            · rw [degree_eq_natDegree (hG.pow _).ne_zero, hG.natDegree_pow, hG_deg]
        _ = ((m : ℕ) : WithBot ℕ) := by
            rw [zero_add, ← Nat.cast_add, hm_eq]
    have hrem_le : (Φ - G ^ d).degree ≤ ((m : ℕ) : WithBot ℕ) := by
      have hm1 : d * q - k = m + 1 := by
        have : k + 1 ≤ d * q := le_trans hk (Nat.le_mul_of_pos_left q hd)
        omega
      rw [hm1] at hrem
      cases hdeg : (Φ - G ^ d).degree with
      | bot => exact bot_le
      | coe a =>
        rw [hdeg] at hrem
        have ha : a < m + 1 := WithBot.coe_lt_coe.mp hrem
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp ha)
    have hD_le : D.degree ≤ ((m : ℕ) : WithBot ℕ) :=
      le_trans (degree_sub_le _ _) (max_le hrem_le hterm_le)
    have hD_coeff : D.coeff m = 0 := by
      have hGpow_coeff : (G ^ (d - 1)).coeff ((d - 1) * q) = 1 := by
        have hdeg_pow : (G ^ (d - 1)).natDegree = (d - 1) * q := by
          rw [hG.natDegree_pow, hG_deg]
        rw [← hdeg_pow, coeff_natDegree, (hG.pow (d - 1)).leadingCoeff]
      have hterm_eq : C (d : R) * G ^ (d - 1) * (C c * X ^ r) =
          C ((d : R) * c) * (X ^ r * G ^ (d - 1)) := by
        rw [show C ((d : R) * c) = C (d : R) * C c from map_mul C _ _]; ring
      rw [coeff_sub, hterm_eq, coeff_C_mul, ← hm_eq, coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left _ _)).elim),
        Nat.add_sub_cancel, hGpow_coeff, mul_one, ← hu, hm_eq]
      simp only [c, ← mul_assoc, Units.mul_inv, one_mul, sub_self]
    by_cases hD0 : D = 0
    · rw [hD0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hD0, Nat.cast_lt]
      refine lt_of_le_of_ne (Nat.cast_le.mp (degree_eq_natDegree hD0 ▸ hD_le)) fun hEq ↦ ?_
      have hne0 := leadingCoeff_ne_zero.mpr hD0
      rw [leadingCoeff, hEq] at hne0
      exact hne0 hD_coeff

end ApproxRoot

/-! ### 2. Euclidean division helpers for monic polynomials -/

section DivByMonicHelpers

private theorem eval_finset_sum_eq {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem withZero_prod_pos {ι : Type*} {s : Finset ι} {f : ι → ℤᵐ⁰}
    (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ne_of_gt (h i hi))

private theorem withBot_le_sub_one_of_lt {a : WithBot ℕ} {q : ℕ} (hq : 1 ≤ q)
    (h : a < (q : WithBot ℕ)) : a ≤ ((q - 1 : ℕ) : WithBot ℕ) := by
  cases a with
  | bot => exact bot_le
  | coe n =>
    have hn : n < q := WithBot.coe_lt_coe.mp h
    exact WithBot.coe_le_coe.mpr (by omega : n ≤ q - 1)

private theorem withBot_lt_of_add_lt_add_left {n : ℕ} {a b : WithBot ℕ}
    (h : (n : WithBot ℕ) + a < (n : WithBot ℕ) + b) : a < b := by
  cases a with
  | bot =>
    cases b with
    | bot => exact (lt_irrefl _ h).elim
    | coe m => exact WithBot.bot_lt_coe m
  | coe k =>
    cases b with
    | bot =>
      rw [WithBot.add_bot] at h
      exact (not_lt_bot h).elim
    | coe m =>
      have h' : n + k < n + m := WithBot.coe_lt_coe.mp h
      exact WithBot.coe_lt_coe.mpr (by omega : k < m)

private theorem withBot_add_lt_add {a : WithBot ℕ} {n m k : ℕ}
    (ha : a < (n : WithBot ℕ)) (h : m < k) :
    a + (m : WithBot ℕ) < ((n + k : ℕ) : WithBot ℕ) := by
  cases a with
  | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe _
  | coe j =>
    have hj : j < n := WithBot.coe_lt_coe.mp ha
    exact WithBot.coe_lt_coe.mpr (by omega : j + m < n + k)

private theorem degree_C_mul_le {R : Type*} [Semiring R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree := by
  calc (C c * p).degree ≤ (C c).degree + p.degree := Polynomial.degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + p.degree := add_le_add Polynomial.degree_C_le le_rfl
    _ = p.degree := zero_add _

private theorem degree_sum_lt {R : Type*} [Semiring R] {ι : Type*} {s : Finset ι}
    {f : ι → R[X]} {n : ℕ} (h : ∀ i ∈ s, (f i).degree < (n : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (n : WithBot ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr h)

private theorem divByMonic_eq_of_eq {R : Type*} [CommRing R]
    {p q a r : R[X]} (hq : q.Monic) (h : r + q * a = p) (hr : r.degree < q.degree) :
    p /ₘ q = a :=
  (Polynomial.div_modByMonic_unique a r hq ⟨h, hr⟩).1

private theorem sum_divByMonic {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∑ i ∈ s, f i) /ₘ q = ∑ i ∈ s, (f i /ₘ q) := by
  induction s using Finset.cons_induction with
  | empty => simp [Polynomial.zero_divByMonic]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Polynomial.add_divByMonic, ih]

private theorem C_mul_divByMonic {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (C c * p) /ₘ q = C c * (p /ₘ q) := by
  refine divByMonic_eq_of_eq hq (r := C c * (p %ₘ q)) ?_ ?_
  · have hdiv := Polynomial.modByMonic_add_div p q
    calc C c * (p %ₘ q) + q * (C c * (p /ₘ q))
        = C c * (p %ₘ q + q * (p /ₘ q)) := by ring
      _ = C c * p := by rw [hdiv]
  · exact lt_of_le_of_lt (degree_C_mul_le _ _) (Polynomial.degree_modByMonic_lt p hq)

private theorem divByMonic_mul_eq {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) {q₁ q₂ : R[X]} (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) :
    p /ₘ (q₁ * q₂) = (p /ₘ q₁) /ₘ q₂ := by
  have hq₁₂ : (q₁ * q₂).Monic := hq₁.mul hq₂
  refine divByMonic_eq_of_eq hq₁₂ (r := p %ₘ q₁ + q₁ * ((p /ₘ q₁) %ₘ q₂)) ?_ ?_
  · have h1 := Polynomial.modByMonic_add_div p q₁
    have h2 := Polynomial.modByMonic_add_div (p /ₘ q₁) q₂
    calc p %ₘ q₁ + q₁ * ((p /ₘ q₁) %ₘ q₂) + q₁ * q₂ * ((p /ₘ q₁) /ₘ q₂)
        = p %ₘ q₁ + q₁ * ((p /ₘ q₁) %ₘ q₂ + q₂ * ((p /ₘ q₁) /ₘ q₂)) := by ring
      _ = p %ₘ q₁ + q₁ * (p /ₘ q₁) := by rw [h2]
      _ = p := h1
  · have hdeg : (q₁ * q₂).degree = q₁.degree + q₂.degree :=
      Polynomial.degree_mul' (by
        rw [hq₁.leadingCoeff, hq₂.leadingCoeff, mul_one]; exact one_ne_zero)
    rw [hdeg]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_eq_natDegree hq₁.ne_zero, Polynomial.degree_eq_natDegree hq₂.ne_zero]
      have h1 := Polynomial.degree_modByMonic_lt p hq₁
      rw [Polynomial.degree_eq_natDegree hq₁.ne_zero] at h1
      exact lt_of_lt_of_le h1 (by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (by omega : q₁.natDegree ≤ q₁.natDegree + q₂.natDegree))
    · calc (q₁ * ((p /ₘ q₁) %ₘ q₂)).degree
          ≤ q₁.degree + ((p /ₘ q₁) %ₘ q₂).degree := Polynomial.degree_mul_le _ _
        _ < q₁.degree + q₂.degree := by
          have hlt := Polynomial.degree_modByMonic_lt (p /ₘ q₁) hq₂
          rw [Polynomial.degree_eq_natDegree hq₁.ne_zero]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot hlt

private theorem mul_divByMonic_mul_cancel_right {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) {q c : R[X]} (hq : q.Monic) (hc : c.Monic) :
    (p * c) /ₘ (q * c) = p /ₘ q := by
  have hqc : (q * c).Monic := hq.mul hc
  refine divByMonic_eq_of_eq hqc (r := (p %ₘ q) * c) ?_ ?_
  · have h1 := Polynomial.modByMonic_add_div p q
    calc p %ₘ q * c + q * c * (p /ₘ q)
        = (p %ₘ q + q * (p /ₘ q)) * c := by ring
      _ = p * c := by rw [h1]
  · have hdeg : (q * c).degree = q.degree + c.degree :=
      Polynomial.degree_mul' (by rw [hq.leadingCoeff, hc.leadingCoeff, mul_one]; exact one_ne_zero)
    rw [hdeg]
    calc (p %ₘ q * c).degree
        ≤ (p %ₘ q).degree + c.degree := Polynomial.degree_mul_le _ _
      _ < q.degree + c.degree := by
        have hlt := Polynomial.degree_modByMonic_lt p hq
        rw [Polynomial.degree_eq_natDegree hc.ne_zero]
        exact WithBot.add_lt_add_right WithBot.coe_ne_bot hlt

private theorem degree_divByMonic_lt_of_degree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {p q : R[X]} (hq : q.Monic) {n : ℕ}
    (hp : p.degree < ((n + q.natDegree : ℕ) : WithBot ℕ)) :
    (p /ₘ q).degree < (n : WithBot ℕ) := by
  by_cases h0 : p /ₘ q = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have hqp : q.degree ≤ p.degree := by
      by_contra hlt
      exact h0 ((Polynomial.divByMonic_eq_zero_iff hq).2 (lt_of_not_ge hlt))
    have hadd := Polynomial.degree_add_divByMonic hq hqp
    rw [Polynomial.degree_eq_natDegree hq.ne_zero] at hadd
    have hlt' : (q.natDegree : WithBot ℕ) + (p /ₘ q).degree <
        (q.natDegree : WithBot ℕ) + (n : WithBot ℕ) := by
      rw [hadd, ← Nat.cast_add, add_comm]; exact hp
    exact withBot_lt_of_add_lt_add_left hlt'

private theorem prod_X_sub_C_coeff_val_le {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {ι : Type*} (s : Finset ι) (c : ι → K) {ε : ℤᵐ⁰}
    (hc : ∀ i ∈ s, v (c i) ≤ ε) :
    ∀ j ≤ s.card, v ((∏ i ∈ s, (X - C (c i))).coeff j) ≤ ε ^ (s.card - j) := by
  induction s using Finset.cons_induction with
  | empty =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; simp
  | cons a s ha ih =>
    intro j hj
    rw [Finset.prod_cons, Finset.card_cons]
    have hcs : ∀ i ∈ s, v (c i) ≤ ε := fun i hi ↦ hc i (Finset.mem_cons_of_mem hi)
    have hca : v (c a) ≤ ε := hc a (Finset.mem_cons_self a s)
    rw [sub_mul, Polynomial.coeff_sub]
    cases j with
    | zero =>
      rw [Nat.sub_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_sub,
        v.map_neg, map_mul]
      calc v (c a) * v ((∏ i ∈ s, (X - C (c i))).coeff 0)
          ≤ ε * ε ^ (s.card - 0) := mul_le_mul' hca (ih hcs 0 (Nat.zero_le _))
        _ = ε ^ (s.card + 1) := by rw [Nat.sub_zero, pow_succ']
    | succ j =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
      · have hjle : j ≤ s.card := by
          rw [Finset.card_cons] at hj; omega
        have hsub : s.card + 1 - (j + 1) = s.card - j := by omega
        rw [hsub]; exact ih hcs j hjle
      · by_cases hjle : j + 1 ≤ s.card
        · rw [map_mul]
          calc v (c a) * v ((∏ i ∈ s, (X - C (c i))).coeff (j + 1))
              ≤ ε * ε ^ (s.card - (j + 1)) := mul_le_mul' hca (ih hcs (j + 1) hjle)
            _ = ε ^ (s.card + 1 - (j + 1)) := by
              rw [← pow_succ']; congr 1; omega
        · have hdeg : (∏ i ∈ s, (X - C (c i))).natDegree < j + 1 := by
            have hle : (∏ i ∈ s, (X - C (c i))).natDegree ≤ s.card := by
              calc (∏ i ∈ s, (X - C (c i))).natDegree
                  ≤ ∑ i ∈ s, (X - C (c i)).natDegree := Polynomial.natDegree_prod_le _ _
                _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _
                _ = s.card := by simp
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, map_zero]
          exact zero_le

private theorem prod_X_sub_C_nextCoeff {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} (s : Finset ι) (c : ι → R) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (c i))).coeff (s.card - 1) = -∑ i ∈ s, c i := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, Nat.add_sub_cancel]
    have hP_monic : (∏ i ∈ s, (X - C (c i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : (∏ i ∈ s, (X - C (c i))).natDegree = s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hs0 : s.card = 0
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
      subst hse; simp
    · have hs1 : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hs0
      have hsub : s.card = (s.card - 1) + 1 := by omega
      have hXcoeff : (X * ∏ i ∈ s, (X - C (c i))).coeff s.card =
          (∏ i ∈ s, (X - C (c i))).coeff (s.card - 1) := by
        conv_lhs => rw [hsub]
        exact Polynomial.coeff_X_mul _ _
      have hlead : (∏ i ∈ s, (X - C (c i))).coeff s.card = 1 := by
        rw [← hP_deg]; exact hP_monic.leadingCoeff
      rw [hXcoeff, ih hs1, hlead, mul_one]; ring

end DivByMonicHelpers

/-! ### 3. Lagrange interpolation and quotient valuation bounds -/

section LagrangeBounds

variable {K : Type*} [Field K]

private noncomputable def lagrangeDenom {q : ℕ} (α : Fin q → K) (i : Fin q) : K :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)

private noncomputable def lagrangeBasis {q : ℕ} (α : Fin q → K) (i : Fin q) : K[X] :=
  C (lagrangeDenom α i)⁻¹ * ∏ j ∈ Finset.univ.erase i, (X - C (α j))

private theorem lagrangeBasis_eval {q : ℕ} {α : Fin q → K} (hα : Function.Injective α)
    (i j : Fin q) :
    (lagrangeBasis α i).eval (α j) = if j = i then 1 else 0 := by
  have hne : lagrangeDenom α i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw ↦
      sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hw (hα h.symm)
  simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  split_ifs with hji
  · subst hji; exact inv_mul_cancel₀ hne
  · have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]

private theorem lagrangeBasis_degree_lt {q : ℕ} (hq : 1 ≤ q) (α : Fin q → K) (i : Fin q) :
    (lagrangeBasis α i).degree < (q : WithBot ℕ) := by
  have hm : (∏ j ∈ Finset.univ.erase i, (X - C (α j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : (∏ j ∈ Finset.univ.erase i, (X - C (α j))).degree =
      ((q - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  calc (lagrangeBasis α i).degree
      ≤ (∏ j ∈ Finset.univ.erase i, (X - C (α j))).degree := degree_C_mul_le _ _
    _ = ((q - 1 : ℕ) : WithBot ℕ) := hdeg
    _ < (q : WithBot ℕ) := Nat.cast_lt.mpr (by omega : q - 1 < q)

private theorem eq_sum_lagrangeBasis {q : ℕ} (hq : 1 ≤ q) {α : Fin q → K}
    (hα : Function.Injective α) {P : K[X]} (hP : P.degree < (q : WithBot ℕ)) :
    P = ∑ i : Fin q, C (P.eval (α i)) * lagrangeBasis α i := by
  set D : K[X] := P - ∑ i : Fin q, C (P.eval (α i)) * lagrangeBasis α i
  have hD_deg : D.degree < (q : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP (degree_sum_lt fun i _ ↦ ?_))
    exact lt_of_le_of_lt (degree_C_mul_le _ _) (lagrangeBasis_degree_lt hq α i)
  have hD_root : ∀ j : Fin q, D.eval (α j) = 0 := by
    intro j
    simp only [D, Polynomial.eval_sub, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      lagrangeBasis_eval hα, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hD0 : D = 0 := by
    by_contra hne
    have hnodup : (Finset.univ.val.map α).Nodup :=
      Multiset.Nodup.map hα Finset.univ.nodup
    have hle_ms : Finset.univ.val.map α ≤ D.roots := by
      rw [Multiset.le_iff_subset hnodup]
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hD_root j]
    have hcard : q ≤ D.roots.card := by
      calc q = (Finset.univ.val.map α).card := by simp
        _ ≤ D.roots.card := Multiset.card_le_card hle_ms
    have hle := Polynomial.card_roots' D
    have hlt : D.natDegree < q := by
      rw [Polynomial.degree_eq_natDegree hne] at hD_deg
      exact WithBot.coe_lt_coe.mp hD_deg
    omega
  exact sub_eq_zero.mp hD0

private theorem sum_lagrangeBasis {q : ℕ} (hq : 1 ≤ q) {α : Fin q → K}
    (hα : Function.Injective α) :
    ∑ i : Fin q, lagrangeBasis α i = 1 := by
  have h1 : (1 : K[X]).degree < (q : WithBot ℕ) := by
    rw [Polynomial.degree_one]
    exact Nat.cast_lt.mpr (by omega : 0 < q)
  simpa using (eq_sum_lagrangeBasis hq hα h1).symm

private theorem lagrange_injective_of_dist (v : Valuation K ℤᵐ⁰) {q : ℕ} {α : Fin q → K}
    {δ : ℤᵐ⁰} (hδ0 : 0 < δ) (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j)) :
    Function.Injective α := by
  intro i j hij
  by_contra hne
  have hlt := lt_of_lt_of_le hδ0 (hα_dist i j hne)
  rw [hij, sub_self, map_zero] at hlt
  exact lt_irrefl 0 hlt

private theorem lagrange_sigma_pos (v : Valuation K ℤᵐ⁰) {q : ℕ} (hq : 1 ≤ q) {α : Fin q → K}
    {δ σ₀ : ℤᵐ⁰} (hδ0 : 0 < δ)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀) :
    0 < σ₀ := by
  rw [← hσ₀ ⟨0, by omega⟩]
  exact withZero_prod_pos fun j hj ↦
    lt_of_lt_of_le hδ0 (hα_dist _ _ (Finset.ne_of_mem_erase hj).symm)

private theorem withZero_inv_mul_erase_prod {q : ℕ} {f : Fin q → ℤᵐ⁰} {σ₀ : ℤᵐ⁰}
    {a b : Fin q} (hab : a ≠ b) (hσ : ∏ j ∈ Finset.univ.erase a, f j = σ₀)
    (hpos : ∀ j ∈ Finset.univ.erase a, 0 < f j) :
    σ₀⁻¹ * ∏ j ∈ (Finset.univ.erase a).erase b, f j = (f b)⁻¹ := by
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hprod_eq : f b * ∏ j ∈ (Finset.univ.erase a).erase b, f j = σ₀ := by
    rw [Finset.mul_prod_erase _ _ hb_mem, hσ]
  have hrest_pos : 0 < ∏ j ∈ (Finset.univ.erase a).erase b, f j :=
    withZero_prod_pos fun j hj ↦ hpos j (Finset.mem_of_mem_erase hj)
  rw [← hprod_eq, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt hrest_pos), mul_one]

private theorem lagrange_eval_near_center (v : Valuation K ℤᵐ⁰) {q : ℕ} (hq : 1 ≤ q)
    {α : Fin q → K} {δ σ₀ : ℤᵐ⁰} (hδ0 : 0 < δ)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀)
    {i0 : Fin q} {x : K} (hx : v (x - α i0) ≤ δ)
    {P : K[X]} {B : ℤᵐ⁰} (hP : P.degree < (q : WithBot ℕ))
    (hB : ∀ i : Fin q, v (P.eval (α i)) ≤ B) :
    v (P.eval x) ≤ B := by
  have hα := lagrange_injective_of_dist v hδ0 hα_dist
  have hσ₀_pos := lagrange_sigma_pos v hq hδ0 hα_dist hσ₀
  have hdenom_val : ∀ i : Fin q, v (lagrangeDenom α i) = σ₀ := fun i ↦ by
    simp only [lagrangeDenom, map_prod]; exact hσ₀ i
  have hx_other : ∀ j : Fin q, j ≠ i0 → v (x - α j) ≤ v (α i0 - α j) := by
    intro j hj
    have hsplit : x - α j = (x - α i0) + (α i0 - α j) := by ring
    rw [hsplit]
    exact le_trans (v.map_add _ _) (max_le (le_trans hx (hα_dist i0 j hj.symm)) le_rfl)
  have hL_le : ∀ i : Fin q, v ((lagrangeBasis α i).eval x) ≤ 1 := by
    intro i
    simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, map_mul, map_inv₀, map_prod, hdenom_val]
    rw [inv_mul_le_iff₀ hσ₀_pos, mul_one]
    rcases eq_or_ne i i0 with rfl | hi
    · rw [← hσ₀ i]
      exact Finset.prod_le_prod fun j hj ↦ hx_other j (Finset.ne_of_mem_erase hj)
    · have hi0_mem : i0 ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
      have hi_mem : i ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hi0_mem, ← hσ₀ i0, ← Finset.mul_prod_erase _ _ hi_mem]
      refine mul_le_mul' (le_trans hx (hα_dist i0 i (Ne.symm hi))) ?_
      rw [Finset.erase_right_comm]
      exact Finset.prod_le_prod fun j hj ↦
        hx_other j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
  rw [eq_sum_lagrangeBasis hq hα hP, eval_finset_sum_eq]
  refine v.map_sum_le fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
  calc v (P.eval (α i)) * v ((lagrangeBasis α i).eval x)
      ≤ B * 1 := mul_le_mul' (hB i) (hL_le i)
    _ = B := mul_one B

private theorem divByMonic_prod_linear_bound (v : Valuation K ℤᵐ⁰) {q : ℕ} (hq : 1 ≤ q)
    {α : Fin q → K} {δ σ₀ : ℤᵐ⁰} (hδ0 : 0 < δ)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀)
    (S : Finset (Fin q)) (e : Fin q → ℕ) {W : K[X]} {B : ℤᵐ⁰}
    (hW : W.degree < (q : WithBot ℕ)) (hB : ∀ i : Fin q, v (W.eval (α i)) ≤ B) :
    ∀ i : Fin q, v ((W /ₘ ∏ j ∈ S, (X - C (α j)) ^ e j).eval (α i)) ≤
      B / δ ^ (∑ j ∈ S, e j) := by
  have hα := lagrange_injective_of_dist v hδ0 hα_dist
  have hdenom_val : ∀ i : Fin q, v (lagrangeDenom α i) = σ₀ := fun i ↦ by
    simp only [lagrangeDenom, map_prod]; exact hσ₀ i
  have hL_div_ne : ∀ (u a i : Fin q), u ≠ a →
      v ((lagrangeBasis α u /ₘ (X - C (α a))).eval (α i)) ≤ 1 / δ := by
    intro u a i hua
    have ha_mem : a ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨hua.symm, Finset.mem_univ _⟩
    let Q : K[X] := C (lagrangeDenom α u)⁻¹ *
      ∏ w ∈ (Finset.univ.erase u).erase a, (X - C (α w))
    have hLu_eq : lagrangeBasis α u = (X - C (α a)) * Q := by
      simp only [lagrangeBasis, Q]
      rw [← Finset.mul_prod_erase _ _ ha_mem]; ring
    have hdiv : lagrangeBasis α u /ₘ (X - C (α a)) = Q := by
      rw [hLu_eq, Polynomial.mul_divByMonic_cancel_left Q (Polynomial.monic_X_sub_C _)]
    rw [hdiv]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, map_mul, map_inv₀, map_prod, hdenom_val]
    rcases eq_or_ne i u with rfl | hiu
    · have hqeq := withZero_inv_mul_erase_prod hua (hσ₀ i) fun w hw ↦
        lt_of_lt_of_le hδ0 (hα_dist i w (Finset.ne_of_mem_erase hw).symm)
      rw [hqeq, one_div]
      exact (inv_le_inv₀ (lt_of_lt_of_le hδ0 (hα_dist i a hua)) hδ0).mpr (hα_dist i a hua)
    · rcases eq_or_ne i a with rfl | hia
      · rw [Finset.erase_right_comm]
        have hqeq := withZero_inv_mul_erase_prod hua.symm (hσ₀ i) fun w hw ↦
          lt_of_lt_of_le hδ0 (hα_dist i w (Finset.ne_of_mem_erase hw).symm)
        rw [hqeq, one_div]
        exact (inv_le_inv₀ (lt_of_lt_of_le hδ0 (hα_dist i u hua.symm)) hδ0).mpr
          (hα_dist i u hua.symm)
      · have hi_mem : i ∈ (Finset.univ.erase u).erase a :=
          Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩⟩
        rw [Finset.prod_eq_zero hi_mem (by rw [sub_self, map_zero]), mul_zero]
        exact zero_le
  have hL_div : ∀ (j a i : Fin q),
      v ((lagrangeBasis α j /ₘ (X - C (α a))).eval (α i)) ≤ 1 / δ := by
    intro j a i
    rcases eq_or_ne j a with rfl | hja
    · have hLa : lagrangeBasis α j = 1 - ∑ u ∈ Finset.univ.erase j, lagrangeBasis α u := by
        have h := sum_lagrangeBasis hq hα
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
        exact eq_sub_of_add_eq h
      have h1div : (1 : K[X]) /ₘ (X - C (α j)) = 0 := by
        rw [Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_sub_C _),
          Polynomial.degree_one, Polynomial.degree_X_sub_C]
        exact Nat.cast_lt.mpr Nat.zero_lt_one
      rw [hLa, Polynomial.sub_divByMonic, h1div, zero_sub, Polynomial.eval_neg, v.map_neg,
        sum_divByMonic, eval_finset_sum_eq]
      refine v.map_sum_le fun u hu ↦ ?_
      exact hL_div_ne u j i (Finset.ne_of_mem_erase hu)
    · exact hL_div_ne j a i hja
  have hdiv_linear : ∀ (P : K[X]) (M : ℤᵐ⁰) (a : Fin q), P.degree < (q : WithBot ℕ) →
      (∀ i : Fin q, v (P.eval (α i)) ≤ M) →
      (P /ₘ (X - C (α a))).degree < (q : WithBot ℕ) ∧
      ∀ i : Fin q, v ((P /ₘ (X - C (α a))).eval (α i)) ≤ M / δ := by
    intro P M a hP hM
    refine ⟨lt_of_le_of_lt (Polynomial.degree_divByMonic_le _ _) hP, fun i ↦ ?_⟩
    rw [eq_sum_lagrangeBasis hq hα hP, sum_divByMonic, eval_finset_sum_eq]
    refine v.map_sum_le fun j _ ↦ ?_
    rw [C_mul_divByMonic _ _ (Polynomial.monic_X_sub_C _), Polynomial.eval_mul,
      Polynomial.eval_C, map_mul]
    calc v (P.eval (α j)) * v ((lagrangeBasis α j /ₘ (X - C (α a))).eval (α i))
        ≤ M * (1 / δ) := mul_le_mul' (hM j) (hL_div j a i)
      _ = M / δ := by rw [mul_one_div]
  have hdiv_pow : ∀ (k : ℕ) (P : K[X]) (M : ℤᵐ⁰) (a : Fin q), P.degree < (q : WithBot ℕ) →
      (∀ i : Fin q, v (P.eval (α i)) ≤ M) →
      (P /ₘ (X - C (α a)) ^ k).degree < (q : WithBot ℕ) ∧
      ∀ i : Fin q, v ((P /ₘ (X - C (α a)) ^ k).eval (α i)) ≤ M / δ ^ k := by
    intro k
    induction k with
    | zero =>
      intro P M a hP hM; simpa [Polynomial.divByMonic_one] using And.intro hP hM
    | succ k ih =>
      intro P M a hP hM
      rw [pow_succ, divByMonic_mul_eq P ((Polynomial.monic_X_sub_C _).pow k)
        (Polynomial.monic_X_sub_C _)]
      obtain ⟨hP', hM'⟩ := ih P M a hP hM
      obtain ⟨hP'', hM''⟩ := hdiv_linear _ (M / δ ^ k) a hP' hM'
      refine ⟨hP'', fun i ↦ ?_⟩
      calc v (((P /ₘ (X - C (α a)) ^ k) /ₘ (X - C (α a))).eval (α i))
          ≤ (M / δ ^ k) / δ := hM'' i
        _ = M / δ ^ (k + 1) := by rw [div_div, pow_succ]
  revert W B
  induction S using Finset.cons_induction with
  | empty =>
    intro W B _ hB i; simpa [Polynomial.divByMonic_one] using hB i
  | cons a S ha ih =>
    intro W B hW hB i
    have hmS : (∏ j ∈ S, (X - C (α j)) ^ e j).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _
    rw [Finset.prod_cons, Finset.sum_cons,
      divByMonic_mul_eq W ((Polynomial.monic_X_sub_C _).pow (e a)) hmS]
    obtain ⟨hW', hB'⟩ := hdiv_pow (e a) W B a hW hB
    calc v (((W /ₘ (X - C (α a)) ^ e a) /ₘ ∏ j ∈ S, (X - C (α j)) ^ e j).eval (α i))
        ≤ (B / δ ^ e a) / δ ^ (∑ j ∈ S, e j) := ih hW' hB' i
      _ = B / δ ^ (e a + ∑ j ∈ S, e j) := by rw [div_div, pow_add]

private theorem pow_divByMonic_Gstar_bound (v : Valuation K ℤᵐ⁰) {q : ℕ} (hq : 1 ≤ q)
    {α : Fin q → K} {δ σ₀ : ℤᵐ⁰} (hδ0 : 0 < δ)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀)
    {k : ℕ} (hk : 1 ≤ k) {P : K[X]} {M : ℤᵐ⁰}
    (hP : P.degree < (q : WithBot ℕ)) (hM : ∀ i : Fin q, v (P.eval (α i)) ≤ M) :
    let Gstar : K[X] := ∏ i : Fin q, (X - C (α i))
    (P ^ k /ₘ Gstar ^ (k - 1)).degree < (q : WithBot ℕ) ∧
    ∀ i : Fin q, v ((P ^ k /ₘ Gstar ^ (k - 1)).eval (α i)) ≤ M ^ k / (δ * σ₀) ^ (k - 1) := by
  intro Gstar
  have hα := lagrange_injective_of_dist v hδ0 hα_dist
  have hσ₀_pos := lagrange_sigma_pos v hq hδ0 hα_dist hσ₀
  have hGstar_monic : Gstar.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hGstar_deg : Gstar.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hGstar_pow_monic : ∀ n : ℕ, (Gstar ^ n).Monic := fun n ↦ hGstar_monic.pow n
  have hGstar_pow_deg : ∀ n : ℕ, (Gstar ^ n).natDegree = n * q := fun n ↦ by
    rw [Polynomial.natDegree_pow, hGstar_deg]
  have hdenom_val : ∀ i : Fin q, v (lagrangeDenom α i) = σ₀ := fun i ↦ by
    simp only [lagrangeDenom, map_prod]; exact hσ₀ i
  have hL_mul_ne : ∀ (u w i : Fin q), u ≠ w →
      v (((lagrangeBasis α u * lagrangeBasis α w) /ₘ Gstar).eval (α i)) ≤ 1 / (δ * σ₀) := by
    intro u w i huw
    let Mpol : K[X] := C (lagrangeDenom α u * lagrangeDenom α w)⁻¹ *
      ∏ j ∈ (Finset.univ.erase u).erase w, (X - C (α j))
    have hprod_eq : lagrangeBasis α u * lagrangeBasis α w = Gstar * Mpol := by
      simp only [lagrangeBasis, Mpol, Gstar]
      have hG1 : ∏ j : Fin q, (X - C (α j)) =
          (X - C (α u)) * ∏ j ∈ Finset.univ.erase u, (X - C (α j)) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ u)).symm
      have hG2 : ∏ j ∈ Finset.univ.erase w, (X - C (α j)) =
          (X - C (α u)) * ∏ j ∈ (Finset.univ.erase w).erase u, (X - C (α j)) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩)).symm
      rw [hG1, hG2, Finset.erase_right_comm, mul_inv, map_mul]; ring
    have hdiv : (lagrangeBasis α u * lagrangeBasis α w) /ₘ Gstar = Mpol := by
      rw [hprod_eq, Polynomial.mul_divByMonic_cancel_left Mpol hGstar_monic]
    rw [hdiv]
    simp only [Mpol, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, map_mul, map_inv₀, map_prod, hdenom_val]
    rcases eq_or_ne i u with rfl | hiu
    · have hqeq := withZero_inv_mul_erase_prod huw (hσ₀ i) fun j hj ↦
        lt_of_lt_of_le hδ0 (hα_dist i j (Finset.ne_of_mem_erase hj).symm)
      rw [mul_inv, mul_assoc, hqeq, ← mul_inv, mul_comm σ₀, one_div]
      exact (inv_le_inv₀ (mul_pos (lt_of_lt_of_le hδ0 (hα_dist i w huw)) hσ₀_pos)
        (mul_pos hδ0 hσ₀_pos)).mpr (mul_le_mul_left (hα_dist i w huw) σ₀)
    · rcases eq_or_ne i w with rfl | hiw
      · rw [Finset.erase_right_comm]
        have hqeq := withZero_inv_mul_erase_prod huw.symm (hσ₀ i) fun j hj ↦
          lt_of_lt_of_le hδ0 (hα_dist i j (Finset.ne_of_mem_erase hj).symm)
        rw [mul_inv, mul_assoc, hqeq, ← mul_inv, mul_comm σ₀, one_div]
        exact (inv_le_inv₀ (mul_pos (lt_of_lt_of_le hδ0 (hα_dist i u huw.symm)) hσ₀_pos)
          (mul_pos hδ0 hσ₀_pos)).mpr (mul_le_mul_left (hα_dist i u huw.symm) σ₀)
      · have hi_mem : i ∈ (Finset.univ.erase u).erase w :=
          Finset.mem_erase.mpr ⟨hiw, Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩⟩
        rw [Finset.prod_eq_zero hi_mem (by rw [sub_self, map_zero]), mul_zero]
        exact zero_le
  have hL_mul_div : ∀ (u w i : Fin q),
      v (((lagrangeBasis α u * lagrangeBasis α w) /ₘ Gstar).eval (α i)) ≤ 1 / (δ * σ₀) := by
    intro u w i
    rcases eq_or_ne u w with rfl | huw
    · have hLu : lagrangeBasis α u = 1 - ∑ x ∈ Finset.univ.erase u, lagrangeBasis α x := by
        have h := sum_lagrangeBasis hq hα
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h
        exact eq_sub_of_add_eq h
      have hLu2 : lagrangeBasis α u * lagrangeBasis α u =
          lagrangeBasis α u -
            ∑ x ∈ Finset.univ.erase u, lagrangeBasis α u * lagrangeBasis α x := by
        conv_lhs => rhs; rw [hLu]
        rw [mul_sub, mul_one, Finset.mul_sum]
      have hLudiv : lagrangeBasis α u /ₘ Gstar = 0 := by
        rw [Polynomial.divByMonic_eq_zero_iff hGstar_monic,
          Polynomial.degree_eq_natDegree hGstar_monic.ne_zero, hGstar_deg]
        exact lagrangeBasis_degree_lt hq α u
      rw [hLu2, Polynomial.sub_divByMonic, hLudiv, zero_sub, Polynomial.eval_neg, v.map_neg,
        sum_divByMonic, eval_finset_sum_eq]
      refine v.map_sum_le fun x hx ↦ ?_
      exact hL_mul_ne u x i (Finset.ne_of_mem_erase hx).symm
    · exact hL_mul_ne u w i huw
  have hmul_div : ∀ (A B : K[X]) (M₁ M₂ : ℤᵐ⁰),
      A.degree < (q : WithBot ℕ) → B.degree < (q : WithBot ℕ) →
      (∀ i, v (A.eval (α i)) ≤ M₁) → (∀ i, v (B.eval (α i)) ≤ M₂) →
      ((A * B) /ₘ Gstar).degree < (q : WithBot ℕ) ∧
      ∀ i, v (((A * B) /ₘ Gstar).eval (α i)) ≤ M₁ * M₂ / (δ * σ₀) := by
    intro A B M₁ M₂ hA hB hM₁ hM₂
    refine ⟨?_, ?_⟩
    · refine degree_divByMonic_lt_of_degree_lt hGstar_monic ?_
      rw [hGstar_deg]
      have hdegA := withBot_le_sub_one_of_lt hq hA
      have hdegB := withBot_le_sub_one_of_lt hq hB
      calc (A * B).degree
          ≤ A.degree + B.degree := Polynomial.degree_mul_le _ _
        _ ≤ ((q - 1 : ℕ) : WithBot ℕ) + ((q - 1 : ℕ) : WithBot ℕ) := add_le_add hdegA hdegB
        _ < ((q + q : ℕ) : WithBot ℕ) := by
          rw [← Nat.cast_add]; exact Nat.cast_lt.mpr (by omega : q - 1 + (q - 1) < q + q)
    · intro i
      rw [eq_sum_lagrangeBasis hq hα hA, eq_sum_lagrangeBasis hq hα hB, Finset.sum_mul,
        sum_divByMonic, eval_finset_sum_eq]
      refine v.map_sum_le fun u _ ↦ ?_
      rw [Finset.mul_sum, sum_divByMonic, eval_finset_sum_eq]
      refine v.map_sum_le fun w _ ↦ ?_
      have hrearr : C (A.eval (α u)) * lagrangeBasis α u *
          (C (B.eval (α w)) * lagrangeBasis α w) =
          C (A.eval (α u) * B.eval (α w)) * (lagrangeBasis α u * lagrangeBasis α w) := by
        rw [map_mul]; ring
      rw [hrearr, C_mul_divByMonic _ _ hGstar_monic, Polynomial.eval_mul, Polynomial.eval_C,
        map_mul, map_mul]
      calc v (A.eval (α u)) * v (B.eval (α w)) *
            v (((lagrangeBasis α u * lagrangeBasis α w) /ₘ Gstar).eval (α i))
          ≤ (M₁ * M₂) * (1 / (δ * σ₀)) :=
            mul_le_mul' (mul_le_mul' (hM₁ u) (hM₂ w)) (hL_mul_div u w i)
        _ = M₁ * M₂ / (δ * σ₀) := by rw [mul_one_div]
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [Polynomial.divByMonic_one] using And.intro hP hM
    | succ k =>
      obtain ⟨hQdeg, hQval⟩ := ih (Nat.succ_pos k)
      set Q : K[X] := P ^ (k + 1) /ₘ Gstar ^ k
      set R : K[X] := P ^ (k + 1) %ₘ Gstar ^ k
      have hsplit : P ^ (k + 2) = Q * P * Gstar ^ k + R * P := by
        have hdiv := Polynomial.modByMonic_add_div (P ^ (k + 1)) (Gstar ^ k)
        calc P ^ (k + 2) = P ^ (k + 1) * P := pow_succ _ _
          _ = (R + Gstar ^ k * Q) * P := by rw [hdiv]
          _ = Q * P * Gstar ^ k + R * P := by ring
      have hRP_zero : (R * P) /ₘ Gstar ^ (k + 1) = 0 := by
        rw [Polynomial.divByMonic_eq_zero_iff (hGstar_pow_monic (k + 1)),
          Polynomial.degree_eq_natDegree (hGstar_pow_monic (k + 1)).ne_zero, hGstar_pow_deg]
        have hRlt : R.degree < ((k * q : ℕ) : WithBot ℕ) := by
          have := Polynomial.degree_modByMonic_lt (P ^ (k + 1)) (hGstar_pow_monic k)
          rwa [Polynomial.degree_eq_natDegree (hGstar_pow_monic k).ne_zero, hGstar_pow_deg] at this
        have hP_le := withBot_le_sub_one_of_lt hq hP
        calc (R * P).degree
            ≤ R.degree + P.degree := Polynomial.degree_mul_le _ _
          _ ≤ R.degree + ((q - 1 : ℕ) : WithBot ℕ) := add_le_add_right hP_le _
          _ < ((k * q + q : ℕ) : WithBot ℕ) := withBot_add_lt_add hRlt (by omega)
          _ = (((k + 1) * q : ℕ) : WithBot ℕ) := by congr 1; ring
      have hstep_eq : P ^ (k + 2) /ₘ Gstar ^ (k + 1) = (Q * P) /ₘ Gstar := by
        rw [hsplit, Polynomial.add_divByMonic, hRP_zero, add_zero,
          show Gstar ^ (k + 1) = Gstar * Gstar ^ k by rw [pow_succ, mul_comm],
          mul_divByMonic_mul_cancel_right (Q * P) hGstar_monic (hGstar_pow_monic k)]
      rw [Nat.add_sub_cancel, hstep_eq]
      obtain ⟨hdeg', hval'⟩ := hmul_div Q P (M ^ (k + 1) / (δ * σ₀) ^ k) M hQdeg hP hQval hM
      refine ⟨hdeg', fun i ↦ ?_⟩
      calc v (((Q * P) /ₘ Gstar).eval (α i))
          ≤ (M ^ (k + 1) / (δ * σ₀) ^ k) * M / (δ * σ₀) := hval' i
        _ = M ^ (k + 2) / (δ * σ₀) ^ (k + 1) := by
          rw [div_mul_eq_mul_div, div_div, ← pow_succ, ← pow_succ]

private theorem cluster_rhs_divByMonic_bound (v : Valuation K ℤᵐ⁰)
    {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (g : Fin q → Fin d → K) (α : Fin q → K)
    {ε δ σ₀ : ℤᵐ⁰} (hε0 : 0 < ε) (hεδ : ε < δ)
    (hg_dist : ∀ i r, v (g i r - α i) ≤ ε)
    (hg_sum : ∀ i, ∑ r : Fin d, (g i r - α i) = 0)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀) :
    let Φ : K[X] := ∏ i : Fin q, ∏ r : Fin d, (X - C (g i r))
    let Gstar : K[X] := ∏ i : Fin q, (X - C (α i))
    ((Φ - Gstar ^ d) /ₘ Gstar ^ (d - 1)).degree < (q : WithBot ℕ) ∧
    ∀ i : Fin q, v (((Φ - Gstar ^ d) /ₘ Gstar ^ (d - 1)).eval (α i)) ≤ σ₀ * ε * (ε / δ) := by
  intro Φ Gstar
  have hδ0 : 0 < δ := lt_trans hε0 hεδ
  have hGstar_monic : Gstar.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hGstar_deg : Gstar.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hGstar_pow_monic : ∀ k : ℕ, (Gstar ^ k).Monic := fun k ↦ hGstar_monic.pow k
  have hGstar_pow_deg : ∀ k : ℕ, (Gstar ^ k).natDegree = k * q := fun k ↦ by
    rw [Polynomial.natDegree_pow, hGstar_deg]
  let Pcl : Fin q → K[X] := fun i ↦ ∏ r : Fin d, (X - C (g i r - α i))
  let Rcl : Fin q → K[X] := fun i ↦
    ∑ k ∈ Finset.range (d - 1), C ((Pcl i).coeff k) * (X - C (α i)) ^ k
  have hQcl : ∀ i : Fin q, ∏ r : Fin d, (X - C (g i r)) = (X - C (α i)) ^ d + Rcl i := by
    intro i
    have hP_monic : (Pcl i).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : (Pcl i).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hP_next : (Pcl i).coeff (d - 1) = 0 := by
      have h := prod_X_sub_C_nextCoeff (Finset.univ : Finset (Fin d)) (fun r ↦ g i r - α i)
        (by simp; omega)
      simpa [Pcl, hg_sum i] using h
    have hP_eq : Pcl i = X ^ d + ∑ k ∈ Finset.range (d - 1), C ((Pcl i).coeff k) * X ^ k := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow (Pcl i)
      rw [hP_deg] at hsum
      have hsplit : Finset.range (d + 1) =
          insert d (insert (d - 1) (Finset.range (d - 1))) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hsum
      have hlead : (Pcl i).coeff d = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
      rw [hlead, map_one, one_mul, hP_next, map_zero, zero_mul, zero_add] at hsum
      exact hsum
    have hcomp : (Pcl i).comp (X - C (α i)) = ∏ r : Fin d, (X - C (g i r)) := by
      simp only [Pcl, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [map_sub]; ring
    rw [← hcomp, hP_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hcoeff_val : ∀ (i : Fin q) (k : ℕ), k < d - 1 → v ((Pcl i).coeff k) ≤ ε ^ (d - k) := by
    intro i k hk
    have h := prod_X_sub_C_coeff_val_le v (Finset.univ : Finset (Fin d))
      (fun r ↦ g i r - α i) (fun r _ ↦ hg_dist i r) k (by simp; omega)
    simpa [Pcl] using h
  have hΦ_sub : Φ - Gstar ^ d = ∑ S ∈ Finset.univ.powerset.erase ∅,
      (∏ i ∈ S, Rcl i) * ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ d := by
    have hΦ_eq : Φ = ∏ i : Fin q, (Rcl i + (X - C (α i)) ^ d) := by
      simp only [Φ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hQcl i, add_comm]
    rw [hΦ_eq, Finset.prod_add]
    have hmem : (∅ : Finset (Fin q)) ∈ (Finset.univ : Finset (Fin q)).powerset :=
      Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ hmem]
    have h0 : (∏ i ∈ (∅ : Finset (Fin q)), Rcl i) *
        ∏ j ∈ (Finset.univ : Finset (Fin q)) \ ∅, (X - C (α j)) ^ d = Gstar ^ d := by
      simp [Gstar, Finset.prod_pow]
    rw [h0, add_sub_cancel_left]
  have hΦ_sub_deg : (Φ - Gstar ^ d).degree < ((q + (d - 1) * q : ℕ) : WithBot ℕ) := by
    have hΦ_monic : Φ.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hΦ_deg : Φ.natDegree = d * q := by
      have hinner : ∀ i : Fin q, (∏ r : Fin d, (X - C (g i r))).natDegree = d := fun i ↦ by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp [hinner, mul_comm]
    have hlt : (Φ - Gstar ^ d).degree < ((d * q : ℕ) : WithBot ℕ) := by
      have h1 : Φ.leadingCoeff = (Gstar ^ d).leadingCoeff := by
        rw [hΦ_monic.leadingCoeff, (hGstar_pow_monic d).leadingCoeff]
      have h2 : Φ.degree = (Gstar ^ d).degree := by
        rw [Polynomial.degree_eq_natDegree hΦ_monic.ne_zero,
          Polynomial.degree_eq_natDegree (hGstar_pow_monic d).ne_zero, hΦ_deg, hGstar_pow_deg]
      have hlt' := Polynomial.degree_sub_lt_left h2 hΦ_monic.ne_zero h1
      rwa [Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg] at hlt'
    have heq : q + (d - 1) * q = d * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ d)
      calc q + (d - 1) * q = (1 + (d - 1)) * q := by ring
        _ = d * q := by rw [add_comm, this]
    rwa [heq]
  refine ⟨degree_divByMonic_lt_of_degree_lt (hGstar_pow_monic (d - 1))
    (by rwa [hGstar_pow_deg]), fun u ↦ ?_⟩
  rw [hΦ_sub, sum_divByMonic, eval_finset_sum_eq]
  refine v.map_sum_le fun S hS ↦ ?_
  have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
  have hexp : (∏ i ∈ S, Rcl i) * ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ d =
      ∑ p ∈ S.pi (fun _ ↦ Finset.range (d - 1)),
        C (∏ i ∈ S.attach, (Pcl i.val).coeff (p i.val i.property)) *
        ((∏ i ∈ S.attach, (X - C (α i.val)) ^ p i.val i.property) *
          ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ d) := by
    simp only [Rcl, Finset.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod, mul_assoc]
  rw [hexp, sum_divByMonic, eval_finset_sum_eq]
  refine v.map_sum_le fun p hp ↦ ?_
  rw [C_mul_divByMonic _ _ (hGstar_pow_monic (d - 1)), Polynomial.eval_mul, Polynomial.eval_C,
    map_mul]
  let e : Fin q → ℕ := fun i ↦ if hi : i ∈ S then d - 1 - p i hi else 0
  have hp_lt : ∀ (i : Fin q) (hi : i ∈ S), p i hi < d - 1 := fun i hi ↦
    Finset.mem_range.mp (Finset.mem_pi.mp hp i hi)
  let W : K[X] := ∏ j ∈ Finset.univ \ S, (X - C (α j))
  let D : K[X] := ∏ i ∈ S, (X - C (α i)) ^ e i
  let Cfac : K[X] := (∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ (d - 1)) *
    ∏ i ∈ S.attach, (X - C (α i.val)) ^ p i.val i.property
  have hCfac_monic : Cfac.Monic :=
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _).mul
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _)
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hnum_eq : (∏ i ∈ S.attach, (X - C (α i.val)) ^ p i.val i.property) *
      ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ d = W * Cfac := by
    have hpowd : ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ d =
        W * ∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ (d - 1) := by
      simp only [W, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hpowd]; simp only [Cfac]; ring
  have hden_eq : Gstar ^ (d - 1) = D * Cfac := by
    have hsplit : Gstar ^ (d - 1) =
        (∏ j ∈ Finset.univ \ S, (X - C (α j)) ^ (d - 1)) *
        ∏ i ∈ S, (X - C (α i)) ^ (d - 1) := by
      simp only [Gstar, ← Finset.prod_pow]
      exact (Finset.prod_sdiff (Finset.subset_univ S)).symm
    have hS_eq : ∏ i ∈ S, (X - C (α i)) ^ (d - 1) =
        D * ∏ i ∈ S.attach, (X - C (α i.val)) ^ p i.val i.property := by
      simp only [D]
      rw [← Finset.prod_attach S (fun i ↦ (X - C (α i)) ^ (d - 1)),
        ← Finset.prod_attach S (fun i ↦ (X - C (α i)) ^ e i), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add]
      have hlt := hp_lt i.val i.property
      congr 1; simp only [e, i.property, ↓reduceDIte]; omega
    rw [hsplit, hS_eq]; simp only [Cfac]; ring
  rw [hnum_eq, hden_eq, mul_divByMonic_mul_cancel_right W hD_monic hCfac_monic]
  have hW_deg : W.degree < (q : WithBot ℕ) := by
    have hWm : W.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hWm.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have hcard : (Finset.univ \ S).card < q := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have h2 : 0 < S.card := Finset.card_pos.mpr hS_ne
      simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
    exact Nat.cast_lt.mpr (by simpa using hcard)
  have hW_val : ∀ w : Fin q, v (W.eval (α w)) ≤ σ₀ / δ ^ (S.card - 1) := by
    intro w
    simp only [W, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, map_prod]
    by_cases hw : w ∈ S
    · have hsplit : Finset.univ.erase w = (Finset.univ \ S) ∪ S.erase w := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hx : x ∈ S
        · simp [hx]
        · have hxw : x ≠ w := fun h ↦ hx (h ▸ hw)
          simp [hx, hxw]
      have hdisj : Disjoint (Finset.univ \ S) (S.erase w) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_of_mem_erase hx2)
      have hσ_eq : (∏ j ∈ Finset.univ \ S, v (α w - α j)) *
          (∏ i ∈ S.erase w, v (α w - α i)) = σ₀ := by
        rw [← Finset.prod_union hdisj, ← hsplit, hσ₀ w]
      have hδ_le : δ ^ (S.card - 1) ≤ ∏ i ∈ S.erase w, v (α w - α i) := by
        have hcard : (S.erase w).card = S.card - 1 := Finset.card_erase_of_mem hw
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod fun i hi ↦
          hα_dist w i (Finset.ne_of_mem_erase hi).symm
      rw [le_div_iff₀ (pow_pos hδ0 _)]
      calc (∏ j ∈ Finset.univ \ S, v (α w - α j)) * δ ^ (S.card - 1)
          ≤ (∏ j ∈ Finset.univ \ S, v (α w - α j)) * ∏ i ∈ S.erase w, v (α w - α i) :=
            mul_le_mul_right hδ_le _
        _ = σ₀ := hσ_eq
    · have hw_mem : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
      rw [Finset.prod_eq_zero hw_mem (by rw [sub_self, map_zero])]
      exact zero_le
  have hWD_val := divByMonic_prod_linear_bound v (by omega : 1 ≤ q) hδ0 hα_dist hσ₀ S e
    hW_deg hW_val u
  let N : ℕ := ∑ i ∈ S.attach, (d - p i.val i.property)
  have hcoeff_prod : v (∏ i ∈ S.attach, (Pcl i.val).coeff (p i.val i.property)) ≤ ε ^ N := by
    rw [map_prod, show ε ^ N = ∏ i ∈ S.attach, ε ^ (d - p i.val i.property) from
      (Finset.prod_pow_eq_pow_sum _ _ _).symm]
    exact Finset.prod_le_prod fun i _ ↦
      hcoeff_val i.val (p i.val i.property) (hp_lt i.val i.property)
  have hN_eq : S.card - 1 + ∑ i ∈ S, e i = N - 1 := by
    have hsum_e : ∑ i ∈ S, e i = ∑ i ∈ S.attach, (d - 1 - p i.val i.property) := by
      rw [← Finset.sum_attach S e]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [e, i.property, ↓reduceDIte]
    have hsum_rel : (∑ i ∈ S.attach, (d - 1 - p i.val i.property)) + S.card = N := by
      rw [show S.card = ∑ _i ∈ S.attach, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt := hp_lt i.val i.property; omega
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    omega
  have hN_ge : 2 ≤ N := by
    obtain ⟨i₀, hi₀⟩ := hS_ne
    have hlt := hp_lt i₀ hi₀
    have hmem : (⟨i₀, hi₀⟩ : {x // x ∈ S}) ∈ S.attach := Finset.mem_attach _ _
    have hle : d - p i₀ hi₀ ≤ N :=
      Finset.single_le_sum (f := fun i : {x // x ∈ S} ↦ d - p i.val i.property)
        (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  set m : ℕ := N - 1
  have hNm : N = m + 1 := by omega
  calc v (∏ i ∈ S.attach, (Pcl i.val).coeff (p i.val i.property)) * v ((W /ₘ D).eval (α u))
      ≤ ε ^ N * ((σ₀ / δ ^ (S.card - 1)) / δ ^ (∑ i ∈ S, e i)) :=
        mul_le_mul' hcoeff_prod hWD_val
    _ = ε ^ N * (σ₀ / δ ^ m) := by rw [div_div, ← pow_add, hN_eq]
    _ = σ₀ * ε * (ε / δ) ^ m := by
      rw [hNm, pow_succ, div_pow, ← mul_div_assoc, ← mul_div_assoc]
      congr 1; ac_rfl
    _ ≤ σ₀ * ε * (ε / δ) := by
      have hle1 : ε / δ ≤ 1 := le_of_lt ((div_lt_one₀ hδ0).mpr hεδ)
      have hpow : (ε / δ) ^ m ≤ ε / δ := by
        rw [show m = (m - 1) + 1 by omega, pow_succ']
        calc (ε / δ) * (ε / δ) ^ (m - 1) ≤ (ε / δ) * 1 := mul_le_mul_right (pow_le_one hle1 _) _
          _ = ε / δ := mul_one _
      exact mul_le_mul_right hpow _

private noncomputable def approxRootStep (d : ℕ) (Gstar RHS P : K[X]) : K[X] :=
  C (d : K)⁻¹ *
    (RHS - ∑ k ∈ Finset.Icc 2 d, C (Nat.choose d k : K) * (P ^ k /ₘ Gstar ^ (k - 1)))

private noncomputable def approxRootIter (d : ℕ) (Gstar RHS : K[X]) : ℕ → K[X]
  | 0 => 0
  | n + 1 => approxRootStep d Gstar RHS (approxRootIter d Gstar RHS n)

private theorem approxRootStep_deg_diff_lt {d q : ℕ} (hq : 1 ≤ q)
    {Gstar RHS P₁ P₂ : K[X]} (hGm : Gstar.Monic) (hGd : Gstar.natDegree = q)
    (hP₁ : P₁.degree < (q : WithBot ℕ)) (hP₂ : P₂.degree < (q : WithBot ℕ))
    {n : ℕ} (hnq : n < q) (hdiff : (P₁ - P₂).degree < ((q - n : ℕ) : WithBot ℕ)) :
    (approxRootStep d Gstar RHS P₁ - approxRootStep d Gstar RHS P₂).degree <
      ((q - (n + 1) : ℕ) : WithBot ℕ) := by
  have hsub_eq : approxRootStep d Gstar RHS P₁ - approxRootStep d Gstar RHS P₂ =
      -(C (d : K)⁻¹ * ∑ k ∈ Finset.Icc 2 d,
        C (Nat.choose d k : K) * ((P₁ ^ k - P₂ ^ k) /ₘ Gstar ^ (k - 1))) := by
    simp only [approxRootStep, ← mul_sub, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.sub_divByMonic, ← mul_neg, neg_sub]
  rw [hsub_eq, Polynomial.degree_neg]
  refine lt_of_le_of_lt (degree_C_mul_le _ _) (degree_sum_lt fun k hk ↦ ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  refine lt_of_le_of_lt (degree_C_mul_le _ _)
    (degree_divByMonic_lt_of_degree_lt (hGm.pow (k - 1)) ?_)
  rw [Polynomial.natDegree_pow, hGd, pow_sub_pow_eq_mul_geomSum]
  have hP1 := withBot_le_sub_one_of_lt hq hP₁
  have hP2 := withBot_le_sub_one_of_lt hq hP₂
  have hgeom : (∑ j ∈ Finset.range k, P₁ ^ j * P₂ ^ (k - 1 - j)).degree ≤
      (((k - 1) * (q - 1) : ℕ) : WithBot ℕ) := by
    refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun j hj ↦ ?_)
    have hjlt : j < k := Finset.mem_range.mp hj
    calc (P₁ ^ j * P₂ ^ (k - 1 - j)).degree
        ≤ (P₁ ^ j).degree + (P₂ ^ (k - 1 - j)).degree := Polynomial.degree_mul_le _ _
      _ ≤ j • P₁.degree + (k - 1 - j) • P₂.degree :=
          add_le_add (Polynomial.degree_pow_le _ _) (Polynomial.degree_pow_le _ _)
      _ ≤ j • ((q - 1 : ℕ) : WithBot ℕ) + (k - 1 - j) • ((q - 1 : ℕ) : WithBot ℕ) :=
          add_le_add (nsmul_le_nsmul_right hP1 j) (nsmul_le_nsmul_right hP2 _)
      _ = (((k - 1) * (q - 1) : ℕ) : WithBot ℕ) := by
        simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add]
        congr 1; rw [← add_mul, Nat.add_sub_of_le (by omega)]
  by_cases h0 : P₁ - P₂ = 0
  · rw [h0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hnat : (P₁ - P₂).natDegree < q - n := by
      rw [Polynomial.degree_eq_natDegree h0] at hdiff
      exact WithBot.coe_lt_coe.mp hdiff
    calc ((P₁ - P₂) * ∑ j ∈ Finset.range k, P₁ ^ j * P₂ ^ (k - 1 - j)).degree
        ≤ (P₁ - P₂).degree +
          (∑ j ∈ Finset.range k, P₁ ^ j * P₂ ^ (k - 1 - j)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ ((P₁ - P₂).natDegree : WithBot ℕ) +
          (((k - 1) * (q - 1) : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree h0]; exact add_le_add le_rfl hgeom
      _ < (((q - (n + 1) + (k - 1) * q : ℕ)) : WithBot ℕ) := by
        rw [← Nat.cast_add]
        have hmul_eq : (k - 1) * (q - 1) + (k - 1) = (k - 1) * q := by
          calc (k - 1) * (q - 1) + (k - 1) = (k - 1) * (q - 1 + 1) := by ring
            _ = (k - 1) * q := by rw [Nat.sub_add_cancel hq]
        exact Nat.cast_lt.mpr (by omega)

/-- Core approximate-root valuation bound over a characteristic-zero valued field:
if the `d * q` roots of a monic polynomial `Φ` cluster into `q` groups of size `d` around
centers `α i` with zero cluster-mean error, within radius `ε < δ ≤ min_{i ≠ j} v(α i - α j)`,
and constant inter-center derivative valuation `σ₀`, then the `d`-th approximate root `G` of `Φ`
satisfies `v (G(g₀) - G*(g₀)) < σ₀ * ε` at `g₀ = g 0 0`. -/
theorem approxRoot_eval_bound [CharZero K]
    (v : Valuation K ℤᵐ⁰)
    (hv_nat : ∀ n : ℕ, v (n : K) ≤ 1)
    (hv_pos : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (g : Fin q → Fin d → K) (α : Fin q → K)
    {ε δ σ₀ : ℤᵐ⁰} (hε0 : 0 < ε) (hεδ : ε < δ)
    (hg_dist : ∀ i r, v (g i r - α i) ≤ ε)
    (hg_sum : ∀ i, ∑ r : Fin d, (g i r - α i) = 0)
    (hα_dist : ∀ i j : Fin q, i ≠ j → δ ≤ v (α i - α j))
    (hσ₀ : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase i, v (α i - α j) = σ₀)
    {G : K[X]} (hGm : G.Monic) (hGd : G.natDegree = q)
    (hGapx : (∏ i : Fin q, ∏ r : Fin d, (X - C (g i r)) - G ^ d).degree < ((d - 1) * q : ℕ)) :
    let Gstar : K[X] := ∏ i : Fin q, (X - C (α i))
    v (G.eval (g ⟨0, by omega⟩ ⟨0, by omega⟩) - Gstar.eval (g ⟨0, by omega⟩ ⟨0, by omega⟩)) <
      σ₀ * ε := by
  intro Gstar
  have hδ0 : 0 < δ := lt_trans hε0 hεδ
  have hσ₀_pos := lagrange_sigma_pos v (by omega : 1 ≤ q) hδ0 hα_dist hσ₀
  have hGstar_monic : Gstar.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hGstar_deg : Gstar.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hGstar_pow_monic : ∀ k : ℕ, (Gstar ^ k).Monic := fun k ↦ hGstar_monic.pow k
  have hGstar_pow_deg : ∀ k : ℕ, (Gstar ^ k).natDegree = k * q := fun k ↦ by
    rw [Polynomial.natDegree_pow, hGstar_deg]
  let B : ℤᵐ⁰ := σ₀ * ε * (ε / δ)
  have hB_lt : B < σ₀ * ε := by
    have hlt1 : ε / δ < 1 := (div_lt_one₀ hδ0).mpr hεδ
    have hσε_pos : 0 < σ₀ * ε := mul_pos hσ₀_pos hε0
    calc B = σ₀ * ε * (ε / δ) := rfl
      _ < σ₀ * ε * 1 := mul_lt_mul_of_pos_left hlt1 hσε_pos
      _ = σ₀ * ε := mul_one _
  have hB_le_δσ : B ≤ δ * σ₀ := by
    calc B ≤ σ₀ * ε := le_of_lt hB_lt
      _ ≤ σ₀ * δ := mul_le_mul_right (le_of_lt hεδ) σ₀
      _ = δ * σ₀ := mul_comm _ _
  let Φ : K[X] := ∏ i : Fin q, ∏ r : Fin d, (X - C (g i r))
  have hRHS_bound := cluster_rhs_divByMonic_bound v hd hq g α hε0 hεδ hg_dist hg_sum hα_dist hσ₀
  set H : K[X] := G - Gstar
  have hH_deg : H.degree < (q : WithBot ℕ) := by
    have h1 : G.leadingCoeff = Gstar.leadingCoeff := by
      rw [hGm.leadingCoeff, hGstar_monic.leadingCoeff]
    have h2 : G.degree = Gstar.degree := by
      rw [Polynomial.degree_eq_natDegree hGm.ne_zero,
        Polynomial.degree_eq_natDegree hGstar_monic.ne_zero, hGd, hGstar_deg]
    have hlt := Polynomial.degree_sub_lt_left h2 hGm.ne_zero h1
    rwa [Polynomial.degree_eq_natDegree hGm.ne_zero, hGd] at hlt
  let RHS : K[X] := (Φ - Gstar ^ d) /ₘ Gstar ^ (d - 1)
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH_fixed : approxRootStep d Gstar RHS H = H := by
    have hG_eq : G = Gstar + H := by simp [H]
    have hbinom : G ^ d - Gstar ^ d =
        C (d : K) * (Gstar ^ (d - 1) * H) +
        ∑ k ∈ Finset.Icc 2 d, C (Nat.choose d k : K) * (Gstar ^ (d - k) * H ^ k) := by
      rw [hG_eq, add_comm, add_pow]
      have hsplit : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right, Nat.sub_zero, add_sub_cancel_left]
      congr 1
      · rw [Polynomial.C_eq_natCast]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.C_eq_natCast]; ring
    have hrem0 : (Φ - G ^ d) /ₘ Gstar ^ (d - 1) = 0 := by
      rw [Polynomial.divByMonic_eq_zero_iff (hGstar_pow_monic (d - 1)),
        Polynomial.degree_eq_natDegree (hGstar_pow_monic (d - 1)).ne_zero, hGstar_pow_deg]
      exact hGapx
    have hdiv_eq : RHS = (G ^ d - Gstar ^ d) /ₘ Gstar ^ (d - 1) := by
      have hsplit : Φ - Gstar ^ d = (Φ - G ^ d) + (G ^ d - Gstar ^ d) := by ring
      simp only [RHS]
      rw [hsplit, Polynomial.add_divByMonic, hrem0, zero_add]
    have hdiv_RHS : RHS = C (d : K) * H +
        ∑ k ∈ Finset.Icc 2 d, C (Nat.choose d k : K) * (H ^ k /ₘ Gstar ^ (k - 1)) := by
      rw [hdiv_eq, hbinom, Polynomial.add_divByMonic, sum_divByMonic,
        C_mul_divByMonic _ _ (hGstar_pow_monic (d - 1)),
        Polynomial.mul_divByMonic_cancel_left H (hGstar_pow_monic (d - 1))]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hk_ge : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [C_mul_divByMonic _ _ (hGstar_pow_monic (d - 1))]
      congr 1
      rw [mul_comm (Gstar ^ (d - k)) (H ^ k),
        show Gstar ^ (d - 1) = Gstar ^ (k - 1) * Gstar ^ (d - k) by
          rw [← pow_add]; congr 1; omega,
        mul_divByMonic_mul_cancel_right (H ^ k) (hGstar_pow_monic (k - 1))
          (hGstar_pow_monic (d - k))]
    simp only [approxRootStep, hdiv_RHS, add_sub_cancel_right, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hd_ne, map_one, one_mul]
  have hIter_bound : ∀ n : ℕ, (approxRootIter d Gstar RHS n).degree < (q : WithBot ℕ) ∧
      ∀ i : Fin q, v ((approxRootIter d Gstar RHS n).eval (α i)) ≤ B := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [approxRootIter, Polynomial.degree_zero]; exact WithBot.bot_lt_coe q,
        fun i ↦ by simp [approxRootIter]⟩
    | succ n ih =>
      obtain ⟨hPdeg, hPval⟩ := ih
      rw [approxRootIter]
      have hsum_deg : (∑ k ∈ Finset.Icc 2 d, C (Nat.choose d k : K) *
          ((approxRootIter d Gstar RHS n) ^ k /ₘ Gstar ^ (k - 1))).degree < (q : WithBot ℕ) :=
        degree_sum_lt fun k hk ↦ by
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          exact lt_of_le_of_lt (degree_C_mul_le _ _)
            (pow_divByMonic_Gstar_bound v (by omega : 1 ≤ q) hδ0 hα_dist hσ₀
              hk1 hPdeg hPval).1
      refine ⟨?_, fun i ↦ ?_⟩
      · exact lt_of_le_of_lt (degree_C_mul_le _ _)
          (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hRHS_bound.1 hsum_deg))
      · rw [approxRootStep, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          eval_finset_sum_eq, map_mul, map_inv₀, hv_pos d (by omega), inv_one, one_mul]
        refine le_trans (v.map_sub _ _) (max_le (hRHS_bound.2 i) ?_)
        refine v.map_sum_le fun k hk ↦ ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
        have hpk := (pow_divByMonic_Gstar_bound v (by omega : 1 ≤ q) hδ0 hα_dist hσ₀
          hk1 hPdeg hPval).2 i
        have hB_pow : B ^ k / (δ * σ₀) ^ (k - 1) ≤ B := by
          set r : ℕ := k - 1
          have hkr : k = r + 1 := by omega
          rw [hkr, pow_succ', mul_div_assoc, ← div_pow]
          have hle1 : B / (δ * σ₀) ≤ 1 := (div_le_one₀ (mul_pos hδ0 hσ₀_pos)).mpr hB_le_δσ
          calc B * (B / (δ * σ₀)) ^ r
              ≤ B * 1 := mul_le_mul_right (pow_le_one hle1 _) B
            _ = B := mul_one B
        calc v (Nat.choose d k : K) *
              v (((approxRootIter d Gstar RHS n) ^ k /ₘ Gstar ^ (k - 1)).eval (α i))
            ≤ 1 * B := mul_le_mul' (hv_nat _) (le_trans hpk hB_pow)
          _ = B := one_mul B
  have hdeg_conv : ∀ n ≤ q,
      (H - approxRootIter d Gstar RHS n).degree < ((q - n : ℕ) : WithBot ℕ) := by
    intro n
    induction n with
    | zero => intro _; simpa [approxRootIter] using hH_deg
    | succ n ih =>
      intro hnq
      rw [approxRootIter, ← hH_fixed]
      exact approxRootStep_deg_diff_lt (by omega : 1 ≤ q) hGstar_monic hGstar_deg hH_deg
        (hIter_bound n).1 (by omega) (ih (by omega))
  have hH_eq : H = approxRootIter d Gstar RHS q := by
    have hlt := hdeg_conv q le_rfl
    rw [Nat.sub_self] at hlt
    by_contra hne
    have hne0 : H - approxRootIter d Gstar RHS q ≠ 0 := sub_ne_zero.mpr hne
    rw [Polynomial.degree_eq_natDegree hne0] at hlt
    have hlt' : (H - approxRootIter d Gstar RHS q).natDegree < 0 := WithBot.coe_lt_coe.mp hlt
    omega
  have hH_val : ∀ i : Fin q, v (H.eval (α i)) ≤ B := by
    rw [hH_eq]; exact (hIter_bound q).2
  have hgoal : v (H.eval (g ⟨0, by omega⟩ ⟨0, by omega⟩)) ≤ B :=
    lagrange_eval_near_center v (by omega : 1 ≤ q) hδ0 hα_dist hσ₀
      (le_trans (hg_dist ⟨0, by omega⟩ ⟨0, by omega⟩) (le_of_lt hεδ)) hH_deg hH_val
  simpa [H] using lt_of_le_of_lt hgoal hB_lt

end LagrangeBounds

end Polynomial.PlaneApproxRoot
