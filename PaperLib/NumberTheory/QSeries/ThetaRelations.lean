module

public import PaperLib.NumberTheory.QSeries.LaurentPochhammer

/-!
# Bilateral Jacobi Triple Product, Schröter's Formula, and Weierstrass's Three-Term Identity

This module establishes the formal bilateral Jacobi triple product identity, Schröter's formula,
and Weierstrass's three-term theta identity in `R⸨X⸩` and `K⸨X⸩` on top of
`PaperLib.NumberTheory.QSeries.LaurentPochhammer`.

## Main declarations

* `LaurentSeries.jtpFamily`, `LaurentSeries.jtp_laurent_pair`, `LaurentSeries.jtp_laurent`:
  formal bilateral Jacobi triple product in `R⸨X⸩` for any `0 < q.orderTop` and unit `a`.
* `LaurentSeries.schroterV0Family`, `LaurentSeries.schroterV1Family`,
  `LaurentSeries.schroter_laurent`: Schröter's parity-splitting formula in `R⸨X⸩`.
* `LaurentSeries.weierstrass_three_term_unit`, `LaurentSeries.weierstrass_three_term`:
  Weierstrass's three-term theta identity over commutative rings and fields.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LaurentSeries

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

section ThetaIdentities

private lemma zpow_unit_orderTop_ge {R : Type*} [CommRing R] [Nontrivial R] (a : (R⸨X⸩)ˣ) (n : ℤ) :
    (((-(((max (a : R⸨X⸩).order.natAbs (↑a⁻¹ : R⸨X⸩).order.natAbs : ℕ) : ℤ)) *
        (n.natAbs : ℤ) : ℤ)) : WithTop ℤ) ≤ (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)).orderTop := by
  set C : ℤ := ((max (a : R⸨X⸩).order.natAbs (↑a⁻¹ : R⸨X⸩).order.natAbs : ℕ) : ℤ)
  have ha_ge : ((-C : ℤ) : WithTop ℤ) ≤ (a : R⸨X⸩).orderTop := by
    rw [← order_eq_orderTop_of_ne_zero a.ne_zero, WithTop.coe_le_coe]
    have hC : ((a : R⸨X⸩).order.natAbs : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_left _ _)
    omega
  have hai_ge : ((-C : ℤ) : WithTop ℤ) ≤ (↑a⁻¹ : R⸨X⸩).orderTop := by
    rw [← order_eq_orderTop_of_ne_zero a⁻¹.ne_zero, WithTop.coe_le_coe]
    have hC : ((↑a⁻¹ : R⸨X⸩).order.natAbs : ℤ) ≤ C := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Int.natAbs_natCast]
    calc ((-C * (k : ℤ) : ℤ) : WithTop ℤ) = k • ((-C : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]; congr 1; ring
      _ ≤ k • (a : R⸨X⸩).orderTop := nsmul_le_nsmul_right ha_ge k
      _ ≤ ((a : R⸨X⸩) ^ k).orderTop := orderTop_nsmul_le_orderTop_pow
  | negSucc k =>
    simp only [zpow_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
    have hpow : (((a ^ (k + 1))⁻¹ : (R⸨X⸩)ˣ) : R⸨X⸩) = (↑a⁻¹ : R⸨X⸩) ^ (k + 1) := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    rw [hpow]
    calc ((-C * ((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) = (k + 1) • ((-C : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]; congr 1; ring
      _ ≤ (k + 1) • (↑a⁻¹ : R⸨X⸩).orderTop := nsmul_le_nsmul_right hai_ge (k + 1)
      _ ≤ ((↑a⁻¹ : R⸨X⸩) ^ (k + 1)).orderTop := orderTop_nsmul_le_orderTop_pow

private lemma orderTop_pow_ge_of_pos {R : Type*} [CommRing R] {q : R⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (T : ℕ) :
    ((T : ℤ) : WithTop ℤ) ≤ (q ^ T).orderTop := by
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  calc ((T : ℤ) : WithTop ℤ) = T • ((1 : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
    _ ≤ T • q.orderTop := by
        gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
    _ ≤ (q ^ T).orderTop := orderTop_nsmul_le_orderTop_pow

/-- Twice the integer triangular number `n * (n - 1) / 2` equals `n * (n - 1)`. -/
theorem two_mul_tri_int (n : ℤ) : 2 * (((n * (n - 1)).natAbs / 2 : ℕ) : ℤ) = n * (n - 1) := by
  have hnn : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hna : ((n * (n - 1)).natAbs : ℤ) = 2 * m := by rw [Int.natAbs_of_nonneg hnn, hm]
  omega

/-- Cofinite order bound for quadratic-exponent unit-power Laurent families. -/
theorem finite_quad_unit_term {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (hq : 0 < q.orderTop) (s : ℤ → (R⸨X⸩)ˣ) (hs : ∀ n, ((s n : R⸨X⸩) = 1 ∨ (s n : R⸨X⸩) = -1))
    (E : ℤ → ℕ) (hE0 : ∀ n, n ∉ Finset.Icc (-1 : ℤ) 1 → 0 < E n)
    (hE : ∀ n, n ^ 2 - 2 * (n.natAbs : ℤ) ≤ 2 * (E n : ℤ))
    (c e : ℤ) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      ((s n : R⸨X⸩) * q ^ (E n) * (((a ^ (c * n + e) : (R⸨X⸩)ˣ) : R⸨X⸩))).orderTop}.Finite := by
  by_cases hR : Subsingleton R; · exact Set.finite_empty.subset fun _ hn ↦ hn (by simp)
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  by_cases hq0 : q = 0
  · refine (Finset.Icc (-1 : ℤ) 1).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hn ⊢
    by_contra hout
    exact hn (by simp [hq0, zero_pow (hE0 n hout).ne'])
  set C : ℤ := ((max (a : R⸨X⸩).order.natAbs (↑a⁻¹ : R⸨X⸩).order.natAbs : ℕ) : ℤ)
  set B : ℕ := 2 * C.natAbs * c.natAbs + 2 * C.natAbs * e.natAbs + 2 * D.natAbs + 6
  refine (Finset.Icc (-(B : ℤ)) B).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
  by_contra hout
  have habs : B + 1 ≤ n.natAbs := by omega
  have hs_ord : (0 : WithTop ℤ) ≤ (s n : R⸨X⸩).orderTop := by rcases hs n with h | h <;> simp [h]
  have hqE := orderTop_pow_ge_of_pos hq0 hq (E n)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hc_abs : ((c * n + e).natAbs : ℤ) ≤ (c.natAbs : ℤ) * (n.natAbs : ℤ) + (e.natAbs : ℤ) := by
    have h1 : |(c * n + e : ℤ)| ≤ |c| * |n| + |e| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_mul c n).le _)
    simpa only [Int.abs_eq_natAbs] using h1
  have hbound : D ≤ (E n : ℤ) - C * ((c * n + e).natAbs : ℤ) := by
    have h2E := hE n
    have hn2 : (n.natAbs : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
    have hD : D ≤ (D.natAbs : ℤ) := by omega
    have hB_ge : 2 * C * (c.natAbs : ℤ) + 2 * C * (e.natAbs : ℤ) + 2 * (D.natAbs : ℤ) + 7 ≤
        (n.natAbs : ℤ) := by
      have hC_abs : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hC0
      have h1 : ((B + 1 : ℕ) : ℤ) ≤ (n.natAbs : ℤ) := Int.ofNat_le.mpr habs
      have hB_eq : ((B : ℕ) : ℤ) =
          2 * (C.natAbs : ℤ) * (c.natAbs : ℤ) + 2 * (C.natAbs : ℤ) * (e.natAbs : ℤ) +
            2 * (D.natAbs : ℤ) + 6 := by simp [B]
      rw [Nat.cast_add, Nat.cast_one, hB_eq, hC_abs] at h1
      linarith
    have hmulC : C * ((c * n + e).natAbs : ℤ) ≤
        C * (c.natAbs : ℤ) * (n.natAbs : ℤ) + C * (e.natAbs : ℤ) := by
      have := mul_le_mul_of_nonneg_left hc_abs hC0; linarith
    have hCe0 : 0 ≤ C * (e.natAbs : ℤ) := mul_nonneg hC0 (Nat.cast_nonneg _)
    have hCc0 : 0 ≤ C * (c.natAbs : ℤ) := mul_nonneg hC0 (Nat.cast_nonneg _)
    have hDa0 : 0 ≤ (D.natAbs : ℤ) := Nat.cast_nonneg _
    set X : ℤ := (n.natAbs : ℤ)
    have hquad : 0 ≤ X ^ 2 - (2 * (C * (c.natAbs : ℤ)) + 3) * X +
        (2 * (C * (c.natAbs : ℤ)) + 2) := by
      have hprod : 0 ≤ (X - (2 * (C * (c.natAbs : ℤ)) + 2)) * (X - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [show (X - (2 * (C * (c.natAbs : ℤ)) + 2)) * (X - 1) =
        X ^ 2 - (2 * (C * (c.natAbs : ℤ)) + 3) * X + (2 * (C * (c.natAbs : ℤ)) + 2) by ring]
    linarith
  refine hn ?_
  calc (D : WithTop ℤ) ≤ ((E n : ℤ) - C * ((c * n + e).natAbs : ℤ) : ℤ) :=
        WithTop.coe_le_coe.mpr hbound
    _ = (0 : WithTop ℤ) + ((E n : ℤ) : WithTop ℤ) +
          ((-C * ((c * n + e).natAbs : ℤ) : ℤ) : WithTop ℤ) := by
        rw [zero_add, ← WithTop.coe_add]; congr 1; ring
    _ ≤ (s n : R⸨X⸩).orderTop + (q ^ E n).orderTop +
          (((a ^ (c * n + e) : (R⸨X⸩)ˣ) : R⸨X⸩)).orderTop :=
        add_le_add (add_le_add hs_ord hqE) (zpow_unit_orderTop_ge a (c * n + e))
    _ ≤ _ := (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul

/-- Every integer power of `-1 : (R⸨X⸩)ˣ` has value `1` or `-1`. -/
theorem neg_one_unit_zpow_or {R : Type*} [CommRing R] (n : ℤ) :
    (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = 1 ∨
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = -1 := by
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left; rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, Units.val_one]
  · right; rw [zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul,
      zpow_one, Units.val_neg, Units.val_one]

/-- Cofinite order bound for the bilateral Jacobi triple product summand in `R⸨X⸩`. -/
theorem finite_jtp_term {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (((((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (n - 1)).natAbs / 2) *
        (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))).orderTop}.Finite := by
  refine (finite_quad_unit_term a q hq (fun n ↦ (-1 : (R⸨X⸩)ˣ) ^ n) neg_one_unit_zpow_or
    (fun n ↦ (n * (n - 1)).natAbs / 2) ?_ ?_ 1 0 D).subset fun n hn ↦ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have hge : (2 : ℤ) ≤ ((n * (n - 1)).natAbs : ℤ) := by
      rcases le_or_gt n (-2) with h1 | h1
      · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
      · have h2 : 2 ≤ n := by omega
        rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
    omega
  · intro n
    have h2T := two_mul_tri_int n
    have hn_le : -(n.natAbs : ℤ) ≤ n := by omega
    have hn_ge : n ≤ (n.natAbs : ℤ) := by omega
    linarith
  · simpa using hn

/-- Summable family for the bilateral Jacobi triple product in `R⸨X⸩`: for `0 < q.orderTop`,
`jtpFamily a q n = (-1)^n q^{n(n-1)/2} a^n`, guarded to `0` when `¬ 0 < q.orderTop`. -/
noncomputable def jtpFamily {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩) :
    HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun n : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) *
        q ^ ((n * (n - 1)).natAbs / 2) * (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))
      (finite_jtp_term a q hq)
  else 0

/-- Defining evaluation of `LaurentSeries.jtpFamily` when `0 < q.orderTop`. -/
theorem jtpFamily_def {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (n : ℤ) :
    jtpFamily a q n =
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (n - 1)).natAbs / 2) *
        (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
  classical rw [jtpFamily, dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

@[simp, grind =]
theorem jtpFamily_apply {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (n : ℤ) :
    jtpFamily a q n =
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (n - 1)).natAbs / 2) *
        (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) := jtpFamily_def a hq n

private lemma jacobiTerm_eq_jtpFamily_val {R : Type*} [CommRing R] (a : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (n : ℤ) :
    QAnalogue.jacobiTerm (-(a : R⸨X⸩)) (-(q * (↑a⁻¹ : R⸨X⸩))) n =
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (n - 1)).natAbs / 2) *
        (((a ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
  have hsign : ∀ m : ℕ, (-1 : R⸨X⸩) ^ m = ((((-1 : (R⸨X⸩)ˣ) ^ (m : ℤ) : (R⸨X⸩)ˣ)) : R⸨X⸩) :=
    fun m ↦ by rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsign_neg : ∀ m : ℕ, (-1 : R⸨X⸩) ^ (m + 1) =
      ((((-1 : (R⸨X⸩)ˣ) ^ (Int.negSucc m) : (R⸨X⸩)ˣ)) : R⸨X⸩) := fun m ↦ by
    rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  rw [QAnalogue.jacobiTerm_neg_neg]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, hsign m]
    have htri : ((m : ℤ) * ((m : ℤ) - 1)).natAbs / 2 = m * (m - 1) / 2 := by
      rcases m with _ | k; · rfl
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel]
      rw [show ((k : ℤ) + 1) * (k : ℤ) = (((k + 1) * k : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
    have hexp : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
      rcases m with _ | k; · rfl
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
      have hsub : k + 1 - 1 = k := rfl
      rw [hsub, Nat.mul_comm (k + 1) k]
      linarith
    have ha_pow : (((a ^ (m : ℤ) : (R⸨X⸩)ˣ)) : R⸨X⸩) = (a : R⸨X⸩) ^ m := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [htri, ha_pow, mul_pow, hexp, pow_add]
    calc ((((-1 : (R⸨X⸩)ˣ) ^ (m : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          (((a : R⸨X⸩) ^ (m * (m - 1) / 2) * (a : R⸨X⸩) ^ m) *
            (q ^ (m * (m - 1) / 2) * (↑a⁻¹ : R⸨X⸩) ^ (m * (m - 1) / 2)))
        = ((((-1 : (R⸨X⸩)ˣ) ^ (m : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) * q ^ (m * (m - 1) / 2) *
            ((a : R⸨X⸩) ^ m * (((a : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ^ (m * (m - 1) / 2))) := by
          rw [mul_pow]; ring
      _ = _ := by rw [a.mul_inv, one_pow, mul_one]
  | negSucc m =>
    rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, hsign_neg m]
    have htri : (Int.negSucc m * (Int.negSucc m - 1)).natAbs / 2 = (m + 1) * (m + 2) / 2 := by
      rw [show Int.negSucc m * (Int.negSucc m - 1) = (((m + 1) * (m + 2) : ℕ) : ℤ) by
        rw [Int.negSucc_eq]; push_cast; ring, Int.natAbs_natCast]
    have hexp : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
      have hadd : m + 1 + 1 = m + 2 := rfl
      rw [hadd] at h2; linarith
    have hinv_pow : (((a ^ (Int.negSucc m) : (R⸨X⸩)ˣ)) : R⸨X⸩) = (↑a⁻¹ : R⸨X⸩) ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [htri, hinv_pow, mul_pow]
    calc ((((-1 : (R⸨X⸩)ˣ) ^ Int.negSucc m : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          ((a : R⸨X⸩) ^ (m * (m + 1) / 2) *
            (q ^ ((m + 1) * (m + 2) / 2) * (↑a⁻¹ : R⸨X⸩) ^ ((m + 1) * (m + 2) / 2)))
        = ((((-1 : (R⸨X⸩)ˣ) ^ Int.negSucc m : (R⸨X⸩)ˣ) : R⸨X⸩)) *
            q ^ ((m + 1) * (m + 2) / 2) *
            ((((a : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ^ (m * (m + 1) / 2)) * (↑a⁻¹ : R⸨X⸩) ^ (m + 1)) := by
          rw [hexp, pow_add (↑a⁻¹ : R⸨X⸩), mul_pow]; ring
      _ = _ := by rw [a.mul_inv, one_pow, one_mul]

private lemma orderTop_qPochhammer_mul_qBinom_sub_one {R : Type*} [CommRing R]
    {q : R⸨X⸩} (hq : 0 < q.orderTop) {M N j : ℕ}
    (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    (((M + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (TauCeti.qPochhammer q q N * QAnalogue.qBinom q (2 * N) j - 1).orderTop := by
  set qps := LaurentSeries.toPowerSeries q
  have hqps0 := constantCoeff_toPowerSeries_eq_zero hq
  have hX_qps : (PowerSeries.X : R⟦X⟧) ∣ qps := PowerSeries.X_dvd_iff.mpr hqps0
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (M + 1) ∣
      TauCeti.qPochhammer qps qps N * QAnalogue.qBinom qps (2 * N) j - 1 := by
    have hdvd_sub_one : ∀ (c : R⟦X⟧) (d : ℕ), c ∣ TauCeti.qPochhammer c qps d - 1 := fun c d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [TauCeti.qPochhammer_succ, show TauCeti.qPochhammer c qps d * (1 - c * qps ^ d) - 1 =
          (TauCeti.qPochhammer c qps d - 1) - c * (TauCeti.qPochhammer c qps d * qps ^ d) by ring]
        exact dvd_sub ih (dvd_mul_right c _)
    have hdvd_self : ∀ {m : ℕ}, M ≤ m →
        qps ^ (M + 1) ∣ TauCeti.qPochhammer qps qps m - TauCeti.qPochhammer qps qps M :=
      fun {m} hMm ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
        rw [TauCeti.qPochhammer_add, ← mul_sub_one, ← pow_succ']
        exact dvd_mul_of_dvd_right (hdvd_sub_one (qps ^ (M + 1)) d) _
    have hbridge : ∀ n : ℕ, TauCeti.qPochhammer qps qps n = QAnalogue.qPochhammer qps qps n :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [TauCeti.qPochhammer_succ, QAnalogue.qPochhammer_succ_right, ih]
    have hmul : (TauCeti.qPochhammer qps qps j * TauCeti.qPochhammer qps qps (2 * N - j)) *
          (TauCeti.qPochhammer qps qps N * QAnalogue.qBinom qps (2 * N) j - 1) =
        TauCeti.qPochhammer qps qps N * TauCeti.qPochhammer qps qps (2 * N) -
          TauCeti.qPochhammer qps qps j * TauCeti.qPochhammer qps qps (2 * N - j) := by
      rw [mul_sub, mul_one]; congr 1; simp only [hbridge]
      rw [← QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer qps hj]; ring
    have hdvd_qps : qps ^ (M + 1) ∣
        (TauCeti.qPochhammer qps qps j * TauCeti.qPochhammer qps qps (2 * N - j)) *
          (TauCeti.qPochhammer qps qps N * QAnalogue.qBinom qps (2 * N) j - 1) := by
      rw [hmul]; set P := TauCeti.qPochhammer qps qps M
      rw [show TauCeti.qPochhammer qps qps N * TauCeti.qPochhammer qps qps (2 * N) -
          TauCeti.qPochhammer qps qps j * TauCeti.qPochhammer qps qps (2 * N - j) =
          (TauCeti.qPochhammer qps qps N - P) * TauCeti.qPochhammer qps qps (2 * N) +
            P * (TauCeti.qPochhammer qps qps (2 * N) - P) -
          (TauCeti.qPochhammer qps qps j - P) * TauCeti.qPochhammer qps qps (2 * N - j) -
          P * (TauCeti.qPochhammer qps qps (2 * N - j) - P) by ring]
      exact dvd_sub (dvd_sub (dvd_add
        (dvd_mul_of_dvd_left (hdvd_self hMN) _)
        (dvd_mul_of_dvd_right (hdvd_self (by omega : M ≤ 2 * N)) _))
        (dvd_mul_of_dvd_left (hdvd_self hMj) _))
        (dvd_mul_of_dvd_right (hdvd_self hMj') _)
    have hcc : ∀ m : ℕ, PowerSeries.constantCoeff (TauCeti.qPochhammer qps qps m) = 1 := fun m ↦ by
      rw [TauCeti.qPochhammer_def, map_prod]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [map_sub, map_one, map_mul, hqps0, zero_mul, sub_zero]
    obtain ⟨u, hu⟩ : IsUnit (TauCeti.qPochhammer qps qps j *
        TauCeti.qPochhammer qps qps (2 * N - j)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
    rw [← hu] at hdvd_qps
    have hdvd_X := (pow_dvd_pow_of_dvd hX_qps (M + 1)).trans hdvd_qps
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      dvd_mul_of_dvd_right hdvd_X (↑u⁻¹ : R⟦X⟧)
  have hmap_qb : ∀ m k : ℕ, ((QAnalogue.qBinom qps m k : R⟦X⟧) : R⸨X⸩) = QAnalogue.qBinom q m k :=
    fun m k ↦ by
      have h := QAnalogue.map_qBinom (ofPowerSeries ℤ R) qps m k
      change ((QAnalogue.qBinom qps m k : R⟦X⟧) : R⸨X⸩) =
        QAnalogue.qBinom (ofPowerSeries ℤ R qps) m k at h
      rwa [show ofPowerSeries ℤ R qps = ((qps : R⟦X⟧) : R⸨X⸩) from rfl,
        toPowerSeries_coe hq.le] at h
  have hmap_poch : ∀ m : ℕ, ((TauCeti.qPochhammer qps qps m : R⟦X⟧) : R⸨X⸩) =
      TauCeti.qPochhammer q q m := fun m ↦ by
    have h := TauCeti.map_qPochhammer (ofPowerSeries ℤ R) qps qps m
    change ((TauCeti.qPochhammer qps qps m : R⟦X⟧) : R⸨X⸩) =
      TauCeti.qPochhammer (ofPowerSeries ℤ R qps) (ofPowerSeries ℤ R qps) m at h
    rwa [show ofPowerSeries ℤ R qps = ((qps : R⟦X⟧) : R⸨X⸩) from rfl,
      toPowerSeries_coe hq.le] at h
  rw [← hmap_poch N, ← hmap_qb (2 * N) j, ← PowerSeries.coe_mul, ← PowerSeries.coe_one,
    ← PowerSeries.coe_sub, le_orderTop_iff_forall]
  intro d hd
  have hdlt : d < ((M + 1 : ℕ) : ℤ) := WithTop.coe_lt_coe.mp hd
  rw [PowerSeries.coeff_coe]
  split_ifs with hd0
  · rfl
  · exact PowerSeries.X_pow_dvd_iff.mp hdvd d.natAbs (by omega)

private lemma exists_orderTop_ge_qPochhammer {R : Type*} [CommRing R] (c : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) :
    ∃ m : ℤ, ∀ N : ℕ, (m : WithTop ℤ) ≤ (TauCeti.qPochhammer c q N).orderTop := by
  by_cases hR : Subsingleton R; · exact ⟨0, fun _ ↦ by simp⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  obtain ⟨K, hK⟩ := exists_orderTop_pos_mul_pow c hq
  have htail_nn : ∀ d : ℕ, 0 ≤ (TauCeti.qPochhammer (c * q ^ K) q d).orderTop := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [TauCeti.qPochhammer_succ]
      have hqd : 0 ≤ (q ^ d).orderTop := (nsmul_nonneg hq.le d).trans orderTop_nsmul_le_orderTop_pow
      have hm_neg : 0 ≤ (-(c * q ^ K * q ^ d)).orderTop := by
        rw [orderTop_neg]; exact (add_nonneg hK.le hqd).trans orderTop_add_le_mul
      have hterm : 0 ≤ (1 - c * q ^ K * q ^ d).orderTop := by
        rw [sub_eq_add_neg]; exact le_trans (le_min (by simp) hm_neg) min_orderTop_le_orderTop_add
      exact (add_nonneg ih hterm).trans orderTop_add_le_mul
  have hbound_le : ∀ n : ℕ, ∃ m : ℤ, m ≤ 0 ∧ ∀ k ≤ n, (m : WithTop ℤ) ≤
      (TauCeti.qPochhammer c q k).orderTop := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp
    | succ n ih =>
      obtain ⟨m₀, hm0_le, hm₀⟩ := ih
      by_cases h0 : TauCeti.qPochhammer c q (n + 1) = 0
      · exact ⟨m₀, hm0_le, fun k hk ↦ by
          rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · simp [h0]
          · exact hm₀ k (Nat.lt_succ_iff.mp hlt)⟩
      · refine ⟨min m₀ (TauCeti.qPochhammer c q (n + 1)).order,
          (min_le_left _ _).trans hm0_le, fun k hk ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe]; exact min_le_right _ _
        · exact (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hm₀ k (Nat.lt_succ_iff.mp hlt))
  obtain ⟨m, _, hm⟩ := hbound_le K
  refine ⟨m, fun N ↦ ?_⟩
  rcases le_or_gt N K with hNK | hKN
  · exact hm N hNK
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKN.le
    rw [TauCeti.qPochhammer_add, ← add_zero (m : WithTop ℤ)]
    exact (add_le_add (hm K le_rfl) (htail_nn d)).trans orderTop_add_le_mul

private lemma orderTop_qBinom_nonneg {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (m k : ℕ) : 0 ≤ (QAnalogue.qBinom q m k).orderTop := by
  by_cases hR : Subsingleton R; · simp
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  induction m generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ m ih =>
    rcases k with _ | k
    · simp
    · rw [QAnalogue.qBinom_succ_succ]
      have hqk : 0 ≤ (q ^ (k + 1)).orderTop :=
        (nsmul_nonneg hq.le _).trans orderTop_nsmul_le_orderTop_pow
      have hprod : 0 ≤ (q ^ (k + 1) * QAnalogue.qBinom q m (k + 1)).orderTop :=
        (add_nonneg hqk (ih (k + 1))).trans orderTop_add_le_mul
      exact le_trans (le_min hprod (ih k)) min_orderTop_le_orderTop_add


/-- **Bilateral Jacobi Triple Product Identity (generalized pair form)**: for `0 < Q.orderTop`,
`A * B = Q`, and any summable family `S` whose `k`-th term is `QAnalogue.jacobiTerm (-A) (-B) k`,
`qPochInf Q Q * qPochInf A Q * qPochInf B Q = S.hsum`. -/
theorem jtp_laurent_pair {R : Type*} [CommRing R] {Q A B : R⸨X⸩}
    (hQ : 0 < Q.orderTop) (hAB : A * B = Q)
    (S : HahnSeries.SummableFamily ℤ R ℤ)
    (hS : ∀ k : ℤ, S k = QAnalogue.jacobiTerm (-A) (-B) k)
    (hord : ∀ d : ℤ, ∃ M₀ : ℕ, ∀ k : ℤ, k ∉ Finset.Icc (-(M₀ : ℤ)) M₀ →
      ((d + 1 : ℤ) : WithTop ℤ) ≤ (S k).orderTop) :
    qPochInf Q Q * (qPochInf A Q * qPochInf B Q) = S.hsum := by
  by_cases hR : Subsingleton R; · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  ext d
  obtain ⟨M₀, hM₀⟩ := hord d
  have hRHS_trunc : S.hsum.coeff d = (∑ k ∈ Finset.Icc (-(M₀ : ℤ)) M₀, S k).coeff d := by
    rw [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_sum]
    exact Int.finsum_eq_sum_Icc (a := -(M₀ : ℤ)) (b := M₀) fun k hk ↦
      coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le (hM₀ k hk))
  have hord_ge : ∀ x : R⸨X⸩, ((min 0 x.order : ℤ) : WithTop ℤ) ≤ x.orderTop := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    rw [← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]; exact min_le_right _ _
  obtain ⟨m_Q, hm_Q⟩ := exists_orderTop_ge_qPochhammer Q hQ
  obtain ⟨m_A, hm_A⟩ := exists_orderTop_ge_qPochhammer A hQ
  obtain ⟨m_B, hm_B⟩ := exists_orderTop_ge_qPochhammer B hQ
  set P_Q := qPochInf Q Q; set P_A := qPochInf A Q; set P_B := qPochInf B Q
  set m₀ : ℤ := min 0 (min (min (min 0 P_Q.order) (min (min 0 P_A.order) (min 0 P_B.order)))
    (min m_Q (min m_A m_B)))
  obtain ⟨B1, hB1⟩ := orderTop_sub_prod_range_qPochInf Q hQ (d + 1 - 2 * m₀)
  obtain ⟨B2, hB2⟩ := orderTop_sub_prod_range_qPochInf A hQ (d + 1 - 2 * m₀)
  obtain ⟨B3, hB3⟩ := orderTop_sub_prod_range_qPochInf B hQ (d + 1 - 2 * m₀)
  have hfin_min : ∃ L : ℤ, L ≤ 0 ∧
      ∀ k ∈ Finset.Icc (-(M₀ : ℤ)) M₀, (L : WithTop ℤ) ≤ (S k).orderTop := by
    have hstep : ∀ s : Finset ℤ, ∃ L : ℤ, L ≤ 0 ∧ ∀ k ∈ s, (L : WithTop ℤ) ≤ (S k).orderTop := by
      intro s; induction s using Finset.cons_induction with
      | empty => exact ⟨0, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | cons x t hx ih =>
        obtain ⟨L₀, hL0, hL⟩ := ih
        refine ⟨min L₀ (min 0 (S x).order), (min_le_left _ _).trans hL0, fun k hk ↦ ?_⟩
        rcases Finset.mem_cons.mp hk with rfl | hkt
        · exact (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (hord_ge (S k))
        · exact (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hL k hkt)
    exact hstep _
  obtain ⟨L, hL0, hL⟩ := hfin_min
  set M₁ : ℕ := (d + 1 - L).toNat + 1
  set N : ℕ := max (max B1 B2) (max B3 (M₀ + M₁))
  set Q_Q := TauCeti.qPochhammer Q Q N
  set Q_A := TauCeti.qPochhammer A Q N
  set Q_B := TauCeti.qPochhammer B Q N
  have hm_PQ : (m₀ : WithTop ℤ) ≤ P_Q.orderTop :=
    (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _)))).trans (hord_ge P_Q)
  have hm_PA : (m₀ : WithTop ℤ) ≤ P_A.orderTop :=
    (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans (hord_ge P_A)
  have hm_PB : (m₀ : WithTop ℤ) ≤ P_B.orderTop :=
    (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).trans (hord_ge P_B)
  have hm_QQ : (m₀ : WithTop ℤ) ≤ Q_Q.orderTop :=
    (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))).trans (hm_Q N)
  have hm_QA : (m₀ : WithTop ℤ) ≤ Q_A.orderTop :=
    (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans (hm_A N)
  have ht3 : ∀ {x y z : R⸨X⸩}, ((d + 1 - 2 * m₀ : ℤ) : WithTop ℤ) ≤ x.orderTop →
      (m₀ : WithTop ℤ) ≤ y.orderTop → (m₀ : WithTop ℤ) ≤ z.orderTop →
      ((d + 1 : ℤ) : WithTop ℤ) ≤ (x * y * z).orderTop := fun {x y z} hx hy hz ↦
    calc ((d + 1 : ℤ) : WithTop ℤ)
        = ((d + 1 - 2 * m₀ : ℤ) : WithTop ℤ) + (m₀ : WithTop ℤ) + (m₀ : WithTop ℤ) := by
          rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; ring
      _ ≤ x.orderTop + y.orderTop + z.orderTop := add_le_add (add_le_add hx hy) hz
      _ ≤ (x * y * z).orderTop := (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul
  have hLHS_err : ((d + 1 : ℤ) : WithTop ℤ) ≤ (P_Q * (P_A * P_B) - Q_Q * (Q_A * Q_B)).orderTop := by
    rw [show P_Q * (P_A * P_B) - Q_Q * (Q_A * Q_B) =
      ((P_Q - Q_Q) * P_A * P_B + (P_A - Q_A) * Q_Q * P_B) + (P_B - Q_B) * Q_Q * Q_A by ring]
    have e1 := ht3 (hB1 N (le_trans (le_max_left _ _) (le_max_left _ _))) hm_PA hm_PB
    have e2 := ht3 (hB2 N (le_trans (le_max_right _ _) (le_max_left _ _))) hm_QQ hm_PB
    have e3 := ht3 (hB3 N (le_trans (le_max_left _ _) (le_max_right _ _))) hm_QQ hm_QA
    exact le_trans (le_min (le_trans (le_min e1 e2) min_orderTop_le_orderTop_add) e3)
      min_orderTop_le_orderTop_add
  have hLHS_eq : (P_Q * (P_A * P_B)).coeff d = (Q_Q * Q_A * Q_B).coeff d := by
    rw [show Q_Q * Q_A * Q_B = Q_Q * (Q_A * Q_B) by ring]
    have h0 := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hLHS_err)
    rwa [coeff_sub, sub_eq_zero] at h0
  have hab : (-A) * (-B) = Q := by rw [neg_mul_neg, hAB]
  have hfin_jac : Q_Q * Q_A * Q_B =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (Q_Q * QAnalogue.qBinom Q (2 * N) (N + k).toNat) * S k := by
    have hprod : Q_A * Q_B =
        ∏ i ∈ Finset.range N, (1 + (-A) * Q ^ i) * (1 + (-B) * Q ^ i) := by
      dsimp only [Q_A, Q_B]
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [neg_mul, ← sub_eq_add_neg]
    rw [mul_assoc, hprod, ← hab, QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc, hab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS k]; ring
  have hN_M : M₀ + M₁ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hfin_err : ((d + 1 : ℤ) : WithTop ℤ) ≤
      ((Q_Q * Q_A * Q_B) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, S k).orderTop := by
    rw [hfin_jac, ← Finset.sum_sub_distrib]
    have hsum_ord : ∀ (s : Finset ℤ) (g : ℤ → R⸨X⸩),
        (∀ k ∈ s, ((d + 1 : ℤ) : WithTop ℤ) ≤ (g k).orderTop) →
        ((d + 1 : ℤ) : WithTop ℤ) ≤ (∑ k ∈ s, g k).orderTop := by
      intro s g hs; induction s using Finset.cons_induction with
      | empty => simp
      | cons x t hx ih =>
        rw [Finset.sum_cons]
        exact le_trans (le_min (hs x (Finset.mem_cons_self x t))
          (ih fun y hy ↦ hs y (Finset.mem_cons_of_mem hy))) min_orderTop_le_orderTop_add
    refine hsum_ord _ _ fun k hk ↦ ?_
    rw [← sub_one_mul]
    by_cases hkm : k ∈ Finset.Icc (-(M₀ : ℤ)) M₀
    · set j : ℕ := (N + k).toNat
      have hM1_N : M₁ ≤ N := by omega
      have hM1_j : M₁ ≤ j := by rw [Finset.mem_Icc] at hkm; omega
      have hM1_j' : M₁ ≤ 2 * N - j := by rw [Finset.mem_Icc] at hkm; omega
      have hj_le : j ≤ 2 * N := by rw [Finset.mem_Icc] at hk; omega
      have hqb_ord := orderTop_qPochhammer_mul_qBinom_sub_one hQ hM1_N hM1_j hM1_j' hj_le
      have hM1_ge : d + 1 ≤ ((M₁ + 1 : ℕ) : ℤ) + L := by
        have h1 : d + 1 - L ≤ ((d + 1 - L).toNat : ℤ) := by omega
        have h2 : ((M₁ + 1 : ℕ) : ℤ) = ((d + 1 - L).toNat : ℤ) + 2 := by simp [M₁]; ring
        linarith
      calc ((d + 1 : ℤ) : WithTop ℤ)
          ≤ ((((M₁ + 1 : ℕ) : ℤ) + L : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr hM1_ge
        _ = (((M₁ + 1 : ℕ) : ℤ) : WithTop ℤ) + (L : WithTop ℤ) := WithTop.coe_add _ _
        _ ≤ _ := (add_le_add hqb_ord (hL k hkm)).trans orderTop_add_le_mul
    · have hcoeff_nn : (0 : WithTop ℤ) ≤
          (Q_Q * QAnalogue.qBinom Q (2 * N) (N + k).toNat - 1).orderTop := by
        have hQQ_nn : 0 ≤ Q_Q.orderTop := by
          dsimp [Q_Q]; induction N with
          | zero => simp
          | succ n ih =>
            rw [TauCeti.qPochhammer_succ]
            have hqn : 0 ≤ (-(Q * Q ^ n)).orderTop := by
              rw [orderTop_neg, ← pow_succ']
              exact (nsmul_nonneg hQ.le _).trans orderTop_nsmul_le_orderTop_pow
            have hterm : 0 ≤ (1 - Q * Q ^ n).orderTop := by
              rw [sub_eq_add_neg]
              exact le_trans (le_min (by simp) hqn) min_orderTop_le_orderTop_add
            exact (add_nonneg ih hterm).trans orderTop_add_le_mul
        rw [sub_eq_add_neg]
        exact le_trans (le_min ((add_nonneg hQQ_nn (orderTop_qBinom_nonneg hQ _ _)).trans
          orderTop_add_le_mul) (by simp)) min_orderTop_le_orderTop_add
      rw [← zero_add ((d + 1 : ℤ) : WithTop ℤ)]
      exact (add_le_add hcoeff_nn (hM₀ k hkm)).trans orderTop_add_le_mul
  have hmid_eq : (Q_Q * Q_A * Q_B).coeff d =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, S k).coeff d := by
    have h0 := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hfin_err)
    rwa [coeff_sub, sub_eq_zero] at h0
  rw [hLHS_eq, hmid_eq, hRHS_trunc, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le (hM₀ k hk))).symm


/-- **Bilateral Jacobi Triple Product Identity** in `R⸨X⸩` over any commutative ring `R`: for
`0 < q.orderTop` and any unit `a : (R⸨X⸩)ˣ`,
`(q; q)_\infty [a; q]_\infty = \sum_{n \in \mathbb{Z}} (-1)^n q^{n(n-1)/2} a^n`. -/
theorem jtp_laurent {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop) (a : (R⸨X⸩)ˣ) :
    qPochInf q q * qBracketUnit a q = (jtpFamily a q).hsum := by
  rw [qBracketUnit_def]
  have hAB : (a : R⸨X⸩) * (q * (↑a⁻¹ : R⸨X⸩)) = q := by
    calc (a : R⸨X⸩) * (q * (↑a⁻¹ : R⸨X⸩)) = q * ((a : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) := by ring
      _ = q := by rw [a.mul_inv, mul_one]
  refine jtp_laurent_pair hq hAB (jtpFamily a q) (fun k ↦ ?_) (fun d ↦ ?_)
  · rw [jtpFamily_apply a hq, jacobiTerm_eq_jtpFamily_val]
  · have hfin : {k : ℤ | ¬ ((d + 1 : ℤ) : WithTop ℤ) ≤ (jtpFamily a q k).orderTop}.Finite := by
      simpa only [jtpFamily_apply a hq] using finite_jtp_term a q hq (d + 1)
    refine ⟨hfin.toFinset.sup Int.natAbs, fun k hk ↦ ?_⟩
    by_contra hlt
    have hle : k.natAbs ≤ hfin.toFinset.sup Int.natAbs :=
      Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hlt)
    exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Cofinite order bound for Schröter's even theta component `q^{r(r-1)} t^{2r}`. -/
theorem finite_schroterV0_term {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {r : ℤ | ¬ (D : WithTop ℤ) ≤
      (q ^ (r * (r - 1)).natAbs * (((t ^ (2 * r) : (R⸨X⸩)ˣ) : R⸨X⸩))).orderTop}.Finite := by
  refine (finite_quad_unit_term t q hq (fun _ ↦ 1) (fun _ ↦ Or.inl Units.val_one)
    (fun r ↦ (r * (r - 1)).natAbs) ?_ ?_ 2 0 D).subset fun r hr ↦ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr
    have hge : (2 : ℤ) ≤ ((r * (r - 1)).natAbs : ℤ) := by
      rcases le_or_gt r (-2) with h1 | h1
      · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
      · have h2 : 2 ≤ r := by omega
        rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
    omega
  · intro r
    have hnn : 0 ≤ r * (r - 1) := by rcases le_or_gt r 0 with h | h <;> nlinarith
    have hna : ((r * (r - 1)).natAbs : ℤ) = r * (r - 1) := Int.natAbs_of_nonneg hnn
    have hr_ub : r ≤ (r.natAbs : ℤ) := by omega
    nlinarith
  · simpa using hr

/-- Cofinite order bound for Schröter's odd theta component `q^{r^2} t^{2r+1}`. -/
theorem finite_schroterV1_term {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {r : ℤ | ¬ (D : WithTop ℤ) ≤
      (q ^ (r.natAbs ^ 2) * (((t ^ (2 * r + 1) : (R⸨X⸩)ˣ) : R⸨X⸩))).orderTop}.Finite := by
  refine (finite_quad_unit_term t q hq (fun _ ↦ 1) (fun _ ↦ Or.inl Units.val_one)
    (fun r ↦ r.natAbs ^ 2) ?_ ?_ 2 1 D).subset fun r hr ↦ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr
    have hne : r.natAbs ≠ 0 := by omega
    exact Nat.pos_of_ne_zero (pow_ne_zero 2 hne)
  · intro r
    have hn2 : ((r.natAbs ^ 2 : ℕ) : ℤ) = r ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    have hra0 : 0 ≤ (r.natAbs : ℤ) := Nat.cast_nonneg _
    nlinarith
  · simpa using hr

/-- Even Schröter theta family `schroterV0Family t q r = q^{r(r-1)} t^{2r}` for `0 < q.orderTop`
(guarded to `0` when `¬ 0 < q.orderTop`). -/
noncomputable def schroterV0Family {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) (q : R⸨X⸩) :
    HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun r : ℤ ↦ q ^ (r * (r - 1)).natAbs * (((t ^ (2 * r) : (R⸨X⸩)ˣ) : R⸨X⸩)))
      (finite_schroterV0_term t q hq)
  else 0

/-- Defining evaluation of `LaurentSeries.schroterV0Family` when `0 < q.orderTop`. -/
theorem schroterV0Family_def {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (r : ℤ) :
    schroterV0Family t q r = q ^ (r * (r - 1)).natAbs * (((t ^ (2 * r) : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
  classical rw [schroterV0Family, dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

@[simp, grind =]
theorem schroterV0Family_apply {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (r : ℤ) :
    schroterV0Family t q r = q ^ (r * (r - 1)).natAbs * (((t ^ (2 * r) : (R⸨X⸩)ˣ) : R⸨X⸩)) :=
  schroterV0Family_def t hq r

/-- Odd Schröter theta family `schroterV1Family t q r = q^{r^2} t^{2r+1}` for `0 < q.orderTop`
(guarded to `0` when `¬ 0 < q.orderTop`). -/
noncomputable def schroterV1Family {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) (q : R⸨X⸩) :
    HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun r : ℤ ↦ q ^ (r.natAbs ^ 2) * (((t ^ (2 * r + 1) : (R⸨X⸩)ˣ) : R⸨X⸩)))
      (finite_schroterV1_term t q hq)
  else 0

/-- Defining evaluation of `LaurentSeries.schroterV1Family` when `0 < q.orderTop`. -/
theorem schroterV1Family_def {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (r : ℤ) :
    schroterV1Family t q r = q ^ (r.natAbs ^ 2) * (((t ^ (2 * r + 1) : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
  classical rw [schroterV1Family, dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

@[simp, grind =]
theorem schroterV1Family_apply {R : Type*} [CommRing R] (t : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (r : ℤ) :
    schroterV1Family t q r = q ^ (r.natAbs ^ 2) * (((t ^ (2 * r + 1) : (R⸨X⸩)ˣ) : R⸨X⸩)) :=
  schroterV1Family_def t hq r

private def paritySplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl p => (p.1 + p.2, p.1 - p.2)
    | Sum.inr p => (p.1 + p.2, p.1 - p.2 + 1)
  invFun p :=
    if (p.1 - p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 + 1) / 2)
  left_inv := by
    rintro (⟨r, s⟩ | ⟨r, s⟩)
    · dsimp only; rw [ite_eq_left (by omega)]
      congr 1; exact Prod.ext (by omega) (by omega)
    · dsimp only; rw [ite_eq_right (by omega)]
      congr 1; exact Prod.ext (by omega) (by omega)
  right_inv := fun ⟨n, m⟩ ↦ by
    dsimp only; split_ifs with h <;> (dsimp only; exact Prod.ext (by omega) (by omega))

/-- **Schröter's formula** in `R⸨X⸩` over any commutative ring `R`: for `0 < q.orderTop` and units
`a b : (R⸨X⸩)ˣ`,
`b * (q; q)_\infty^2 [a b; q]_\infty [a / b; q]_\infty = V_0(a) V_1(b) - V_1(a) V_0(b)`. -/
theorem schroter_laurent {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (a b : (R⸨X⸩)ˣ) :
    (b : R⸨X⸩) * (qPochInf q q) ^ 2 * qBracketUnit (a * b) q * qBracketUnit (a / b) q =
      (schroterV0Family a q).hsum * (schroterV1Family b q).hsum -
        (schroterV1Family a q).hsum * (schroterV0Family b q).hsum := by
  have hj1 := jtp_laurent hq (a * b)
  have hj2 := jtp_laurent hq (a / b)
  have hprod : (b : R⸨X⸩) * (qPochInf q q) ^ 2 * qBracketUnit (a * b) q *
      qBracketUnit (a / b) q =
      (b : R⸨X⸩) * (((jtpFamily (a * b) q).mul (jtpFamily (a / b) q)).hsum) := by
    rw [HahnSeries.SummableFamily.hsum_mul, ← hj1, ← hj2]; ring
  let eL : (ℤ × ℤ) ↪ (ℤ × ℤ) ⊕ (ℤ × ℤ) := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : (ℤ × ℤ) ↪ (ℤ × ℤ) ⊕ (ℤ × ℤ) := ⟨Sum.inr, Sum.inr_injective⟩
  rw [hprod, ← HahnSeries.SummableFamily.hsum_smul,
    ← HahnSeries.SummableFamily.hsum_mul, ← HahnSeries.SummableFamily.hsum_mul,
    ← HahnSeries.SummableFamily.hsum_embDomain
      ((schroterV0Family a q).mul (schroterV1Family b q)) eL,
    ← HahnSeries.SummableFamily.hsum_embDomain
      ((schroterV1Family a q).mul (schroterV0Family b q)) eR,
    ← HahnSeries.SummableFamily.hsum_sub,
    ← HahnSeries.SummableFamily.hsum_equiv paritySplitEquiv.symm]
  congr 1
  apply HahnSeries.SummableFamily.ext
  rintro (⟨r, s⟩ | ⟨r, s⟩)
  · have hL : (((schroterV0Family a q).mul (schroterV1Family b q)).embDomain eL)
        (Sum.inl (r, s)) = ((schroterV0Family a q).mul (schroterV1Family b q)) (r, s) :=
      HahnSeries.SummableFamily.embDomain_image _ eL
    have hR : (((schroterV1Family a q).mul (schroterV0Family b q)).embDomain eR)
        (Sum.inl (r, s)) = 0 :=
      HahnSeries.SummableFamily.embDomain_of_notMem_range _ eR (by rintro ⟨p, hp⟩; cases hp)
    rw [HahnSeries.SummableFamily.sub_apply, hL, hR, sub_zero,
      HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm, paritySplitEquiv,
      Equiv.coe_fn_mk, HahnSeries.SummableFamily.smul_apply, of_symm_smul_of_eq_mul,
      HahnSeries.SummableFamily.mul_toFun, HahnSeries.SummableFamily.mul_toFun,
      jtpFamily_apply _ hq, jtpFamily_apply _ hq, schroterV0Family_apply _ hq,
      schroterV1Family_apply _ hq]
    have hsign : (((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
        (((-1 : (R⸨X⸩)ˣ) ^ (r - s) : (R⸨X⸩)ˣ) : R⸨X⸩) = 1 := by
      rw [← Units.val_mul, ← zpow_add, show r + s + (r - s) = 2 * r by omega,
        zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, Units.val_one]
    have hexp_q : ((r + s) * (r + s - 1)).natAbs / 2 + ((r - s) * (r - s - 1)).natAbs / 2 =
        (r * (r - 1)).natAbs + s.natAbs ^ 2 := by
      have h1 := two_mul_tri_int (r + s)
      have h2 := two_mul_tri_int (r - s)
      have hr_nn : 0 ≤ r * (r - 1) := by rcases le_or_gt r 0 with h | h <;> nlinarith
      have h3 : ((r * (r - 1)).natAbs : ℤ) = r * (r - 1) := Int.natAbs_of_nonneg hr_nn
      have h4 : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      have hsum : (2 : ℤ) * ((((r + s) * (r + s - 1)).natAbs / 2 +
          ((r - s) * (r - s - 1)).natAbs / 2 : ℕ) : ℤ) =
        (2 : ℤ) * (((r * (r - 1)).natAbs + s.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, h1, h2, h3, h4]; ring
      omega
    have hab_pow : (b : R⸨X⸩) * ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        ((((a / b) ^ (r - s) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
        (((a ^ (2 * r) : (R⸨X⸩)ˣ)) : R⸨X⸩) * (((b ^ (2 * s + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      have hu_eq : b * (a * b) ^ (r + s) * (a / b) ^ (r - s) = a ^ (2 * r) * b ^ (2 * s + 1) := by
        rw [div_eq_mul_inv, mul_zpow, mul_zpow, inv_zpow]
        calc b * (a ^ (r + s) * b ^ (r + s)) * (a ^ (r - s) * (b ^ (r - s))⁻¹)
            = (a ^ (r + s) * a ^ (r - s)) * (b ^ (1 : ℤ) * b ^ (r + s) * b ^ (-(r - s))) := by
              rw [zpow_one, zpow_neg]; ac_rfl
          _ = a ^ (2 * r) * b ^ (2 * s + 1) := by
              rw [← zpow_add, ← zpow_add, ← zpow_add]
              congr 2 <;> omega
      simpa only [Units.val_mul] using congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) hu_eq
    calc (b : R⸨X⸩) * (((((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            q ^ (((r + s) * (r + s - 1)).natAbs / 2) *
            ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
          (((((-1 : (R⸨X⸩)ˣ) ^ (r - s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            q ^ (((r - s) * (r - s - 1)).natAbs / 2) *
            ((((a / b) ^ (r - s) : (R⸨X⸩)ˣ)) : R⸨X⸩))))
        = ((((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            (((-1 : (R⸨X⸩)ˣ) ^ (r - s) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          (q ^ (((r + s) * (r + s - 1)).natAbs / 2) *
            q ^ (((r - s) * (r - s - 1)).natAbs / 2)) *
          ((b : R⸨X⸩) * ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
            ((((a / b) ^ (r - s) : (R⸨X⸩)ˣ)) : R⸨X⸩)) := by ring
      _ = _ := by rw [hsign, one_mul, ← pow_add, hexp_q, pow_add, hab_pow]; ring
  · have hL : (((schroterV0Family a q).mul (schroterV1Family b q)).embDomain eL)
        (Sum.inr (r, s)) = 0 :=
      HahnSeries.SummableFamily.embDomain_of_notMem_range _ eL (by rintro ⟨p, hp⟩; cases hp)
    have hR : (((schroterV1Family a q).mul (schroterV0Family b q)).embDomain eR) (Sum.inr (r, s)) =
        ((schroterV1Family a q).mul (schroterV0Family b q)) (r, s) :=
      HahnSeries.SummableFamily.embDomain_image _ eR
    rw [HahnSeries.SummableFamily.sub_apply, hL, hR, zero_sub,
      HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm, paritySplitEquiv,
      Equiv.coe_fn_mk, HahnSeries.SummableFamily.smul_apply, of_symm_smul_of_eq_mul,
      HahnSeries.SummableFamily.mul_toFun, HahnSeries.SummableFamily.mul_toFun,
      jtpFamily_apply _ hq, jtpFamily_apply _ hq, schroterV1Family_apply _ hq,
      schroterV0Family_apply _ hq]
    have hsign : (((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
        (((-1 : (R⸨X⸩)ˣ) ^ (r - s + 1) : (R⸨X⸩)ˣ) : R⸨X⸩) = -1 := by
      rw [← Units.val_mul, ← zpow_add, show r + s + (r - s + 1) = 2 * r + 1 by omega,
        zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul, zpow_one,
        Units.val_neg, Units.val_one]
    have hexp_q : ((r + s) * (r + s - 1)).natAbs / 2 +
        ((r - s + 1) * (r - s + 1 - 1)).natAbs / 2 =
        r.natAbs ^ 2 + (s * (s - 1)).natAbs := by
      have h1 := two_mul_tri_int (r + s)
      have h2 := two_mul_tri_int (r - s + 1)
      have hs_nn : 0 ≤ s * (s - 1) := by rcases le_or_gt s 0 with h | h <;> nlinarith
      have h3 : ((s * (s - 1)).natAbs : ℤ) = s * (s - 1) := Int.natAbs_of_nonneg hs_nn
      have h4 : ((r.natAbs ^ 2 : ℕ) : ℤ) = r ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      have hsum : (2 : ℤ) * ((((r + s) * (r + s - 1)).natAbs / 2 +
          ((r - s + 1) * (r - s + 1 - 1)).natAbs / 2 : ℕ) : ℤ) =
        (2 : ℤ) * (((r.natAbs ^ 2 + (s * (s - 1)).natAbs : ℕ)) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, h1, h2, h3, h4]; ring
      omega
    have hab_pow : (b : R⸨X⸩) * ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        ((((a / b) ^ (r - s + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
        (((a ^ (2 * r + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩) * (((b ^ (2 * s) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      have hu_eq : b * (a * b) ^ (r + s) * (a / b) ^ (r - s + 1) =
          a ^ (2 * r + 1) * b ^ (2 * s) := by
        rw [div_eq_mul_inv, mul_zpow, mul_zpow, inv_zpow]
        calc b * (a ^ (r + s) * b ^ (r + s)) * (a ^ (r - s + 1) * (b ^ (r - s + 1))⁻¹)
            = (a ^ (r + s) * a ^ (r - s + 1)) *
                (b ^ (1 : ℤ) * b ^ (r + s) * b ^ (-(r - s + 1))) := by
              rw [zpow_one, zpow_neg]; ac_rfl
          _ = a ^ (2 * r + 1) * b ^ (2 * s) := by
              rw [← zpow_add, ← zpow_add, ← zpow_add]
              congr 2 <;> omega
      simpa only [Units.val_mul] using congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) hu_eq
    calc (b : R⸨X⸩) * (((((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            q ^ (((r + s) * (r + s - 1)).natAbs / 2) *
            ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
          (((((-1 : (R⸨X⸩)ˣ) ^ (r - s + 1) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            q ^ (((r - s + 1) * (r - s + 1 - 1)).natAbs / 2) *
            ((((a / b) ^ (r - s + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩))))
        = ((((-1 : (R⸨X⸩)ˣ) ^ (r + s) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            (((-1 : (R⸨X⸩)ˣ) ^ (r - s + 1) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          (q ^ (((r + s) * (r + s - 1)).natAbs / 2) *
            q ^ (((r - s + 1) * (r - s + 1 - 1)).natAbs / 2)) *
          ((b : R⸨X⸩) * ((((a * b) ^ (r + s) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
            ((((a / b) ^ (r - s + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩)) := by ring
      _ = _ := by rw [hsign, ← pow_add, hexp_q, pow_add, hab_pow]; ring

/-- **Weierstrass's three-term theta identity** (unit form) in `R⸨X⸩` over any commutative ring `R`:
for `0 < q.orderTop` and units `x y u v : (R⸨X⸩)ˣ`,
`y [x y; q]_\infty [x / y; q]_\infty [u v; q]_\infty [u / v; q]_\infty -
 y [x v; q]_\infty [x / v; q]_\infty [u y; q]_\infty [u / y; q]_\infty =
 u [x u; q]_\infty [x / u; q]_\infty [y v; q]_\infty [y / v; q]_\infty`. -/
theorem weierstrass_three_term_unit {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (x y u v : (R⸨X⸩)ˣ) :
    (y : R⸨X⸩) * qBracketUnit (x * y) q * qBracketUnit (x / y) q *
        qBracketUnit (u * v) q * qBracketUnit (u / v) q -
      (y : R⸨X⸩) * qBracketUnit (x * v) q * qBracketUnit (x / v) q *
        qBracketUnit (u * y) q * qBracketUnit (u / y) q =
      (u : R⸨X⸩) * qBracketUnit (x * u) q * qBracketUnit (x / u) q *
        qBracketUnit (y * v) q * qBracketUnit (y / v) q := by
  have hu_poch : IsUnit ((qPochInf q q) ^ 4 * (v : R⸨X⸩)) :=
    ((isUnit_qPochInf_of_orderTop_pos hq hq).pow 4).mul v.isUnit
  refine hu_poch.mul_left_cancel ?_
  have hs1 := schroter_laurent hq x y
  have hs2 := schroter_laurent hq u v
  have hs3 := schroter_laurent hq x v
  have hs4 := schroter_laurent hq u y
  have hs5 := schroter_laurent hq x u
  have hs6 := schroter_laurent hq y v
  linear_combination
    ((v : R⸨X⸩) * (qPochInf q q) ^ 2 * qBracketUnit (u * v) q * qBracketUnit (u / v) q) * hs1 +
    ((schroterV0Family x q).hsum * (schroterV1Family y q).hsum -
        (schroterV1Family x q).hsum * (schroterV0Family y q).hsum) * hs2 -
    ((y : R⸨X⸩) * (qPochInf q q) ^ 2 * qBracketUnit (u * y) q * qBracketUnit (u / y) q) * hs3 -
    ((schroterV0Family x q).hsum * (schroterV1Family v q).hsum -
        (schroterV1Family x q).hsum * (schroterV0Family v q).hsum) * hs4 -
    ((v : R⸨X⸩) * (qPochInf q q) ^ 2 * qBracketUnit (y * v) q * qBracketUnit (y / v) q) * hs5 -
    ((schroterV0Family x q).hsum * (schroterV1Family u q).hsum -
        (schroterV1Family x q).hsum * (schroterV0Family u q).hsum) * hs6

/-- **Weierstrass's three-term theta identity** over a field `K` for `0 < q.orderTop` and nonzero
`x y u v : K⸨X⸩`. -/
theorem weierstrass_three_term {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {x y u v : K⸨X⸩} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    y * qBracket (x * y) q * qBracket (x / y) q * qBracket (u * v) q * qBracket (u / v) q -
      y * qBracket (x * v) q * qBracket (x / v) q * qBracket (u * y) q * qBracket (u / y) q =
      u * qBracket (x * u) q * qBracket (x / u) q * qBracket (y * v) q * qBracket (y / v) q := by
  let ux := Units.mk0 x hx; let uy := Units.mk0 y hy
  let uu := Units.mk0 u hu; let uv := Units.mk0 v hv
  have h := weierstrass_three_term_unit hq ux uy uu uv
  have hbm : ∀ a b : (K⸨X⸩)ˣ, qBracketUnit (a * b) q = qBracket ((a : K⸨X⸩) * (b : K⸨X⸩)) q :=
    fun a b ↦ (qBracket_eq_qBracketUnit (a * b) q).symm
  have hbd : ∀ a b : (K⸨X⸩)ˣ, qBracketUnit (a / b) q = qBracket ((a : K⸨X⸩) / (b : K⸨X⸩)) q :=
    fun a b ↦ by rw [← qBracket_eq_qBracketUnit (a / b) q, Units.val_div_eq_div_val]
  rw [hbm, hbd, hbm, hbd, hbm, hbd, hbm, hbd, hbm, hbd, hbm, hbd] at h
  exact h

end ThetaIdentities

end LaurentSeries
