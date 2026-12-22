module

public import PaperLib.Combinatorics.Enumerative.FrobeniusPartition
public import PaperLib.NumberTheory.QSeries.BorweinCubicIdentities

/-!
# Constant-Term Identities for $\Theta(z, q)^9$ and $\mathrm{C}\Phi_9(q)$

This module evaluates the constant terms in $z$ of cubic monomials in Borwein's theta components
$S_0(z, q), S_1(z, q), S_2(z, q)$ and derives both the Cui--Gu--Tang and Chan--Wang--Yang exact
formulas for the $9$-colored generalized Frobenius partition generating function
$\mathrm{C}\Phi_9(q) = f_1(q)^{-9}\,\mathrm{CT}_z\bigl(\Theta(z, q)^9\bigr)$ over any commutative
ring $R$:

1. **Component constant terms**: $\mathrm{CT}_z(\Theta(z, q)^3) = a(q)$,
   $\mathrm{CT}_z(S_0^3) = a(q^3)$, $3\,\mathrm{CT}_z(S_0 S_1 S_2) = q\,c_0(q)$, and
   $\mathrm{CT}_z(S_1^3) = \mathrm{CT}_z(S_2^3) = q^2 c_0(q^3)$.
2. **Cui--Gu--Tang formula (`PowerSeries.CPhi_nine_eq_CGT`)**:
   $\mathrm{C}\Phi_9(q) = \frac{a(q)^3 a(q^3)}{f_1^9} + 54 q \frac{a(q) f_3^9}{f_1^{12}} +
   162 q^2 \frac{f_3^8 f_9^3}{f_1^{12}}$.
3. **Chan--Wang--Yang formula (`PowerSeries.CPhi_nine_eq_CWY`)**:
   $\mathrm{C}\Phi_9(q) = 324 q \frac{f_3^8}{f_1^9} + 19683 q^4 \frac{f_9^{12}}{f_1^9 f_3^4} -
   240 q \frac{f_9^3}{f_3^4} - 1458 q^2 \frac{f_9^6}{f_1^3 f_3^4} + \frac{f_1^3}{f_3^4}$.

## Main declarations

* `PowerSeries.constantTermZ_thetaZ_cube`, `PowerSeries.constantTermZ_borweinCubicS0_cube`,
  `PowerSeries.three_mul_constantTermZ_borweinCubicS_prod`,
  `PowerSeries.constantTermZ_borweinCubicS1_cube`,
  `PowerSeries.constantTermZ_borweinCubicS2_cube`.
* `PowerSeries.constantTermZ_thetaZ_pow_nine_cubic`,
  `PowerSeries.constantTermZ_thetaZ_pow_nine_CGT`, `PowerSeries.CPhi_nine_eq_CGT`,
  `PowerSeries.constantTermZ_thetaZ_pow_nine_CWY`, `PowerSeries.CPhi_nine_eq_CWY`.

## References

* Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$*, arXiv:2609.11813
  (2026) (source licensed under CC0 1.0).
-/

public section

namespace PowerSeries

section ComponentConstantTerms

private lemma laurent_coeff_finset_sum_fn {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma coeff_T_apply_fn {R : Type*} [Semiring R] (a b : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial R).coeff b = if a = b then 1 else 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private lemma laurent_coeff_mul_T_fn {R : Type*} [Semiring R] (p : LaurentPolynomial R)
    (c r : ℤ) : (p * LaurentPolynomial.T c).coeff r = p.coeff (r - c) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, AddMonoidAlgebra.coeff_add, hx, hy]
  | single a b =>
    have hT : (LaurentPolynomial.T c : LaurentPolynomial R) = AddMonoidAlgebra.single c 1 := rfl
    rw [hT, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : r = a + c ↔ r - c = a := by omega
    rw [if_congr hiff rfl rfl]

private lemma two_dvd_int_mul_succ_fn (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma int_tri_nonneg_fn (r : ℤ) : 0 ≤ r * (r + 1) / 2 := by
  rcases le_or_gt 0 r with hr | hr
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma two_dvd_s1_fn (k : ℤ) : 2 ∣ (3 * k + 2) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 1) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 5) * (j + 1), by ring⟩

private lemma two_dvd_s2_fn (k : ℤ) : 2 ∣ (3 * k + 4) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 2) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 7) * (j + 1), by ring⟩

private lemma int_s1_nonneg_fn (k : ℤ) : 0 ≤ (3 * k + 2) * (k + 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma int_s2_nonneg_fn (k : ℤ) : 0 ≤ (3 * k + 4) * (k + 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · have hk2 : k = -1 ∨ k ≤ -2 := by omega
    rcases hk2 with rfl | hk2
    · decide
    · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma mem_Icc_of_tri_le_fn {r : ℤ} {n : ℕ} (h : 3 * (r * (r + 1) / 2) ≤ (n : ℤ)) :
    r ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_fn r)
  have h0 := int_tri_nonneg_fn r
  have hmul : r * (r + 1) ≤ 2 * (n : ℤ) := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma mem_Icc_of_s1_le_fn {k : ℤ} {n : ℕ}
    (h : (3 * k + 2) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s1_fn k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma mem_Icc_of_s2_le_fn {k : ℤ} {n : ℕ}
    (h : (3 * k + 4) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s2_fn k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma borwein_shifted_bound_fn {m k : ℤ} {n : ℕ}
    (h : m ^ 2 + m * k + k ^ 2 + m + k ≤ (n : ℤ)) :
    m ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) ∧
      k ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) := by
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hid : (m + k + 1) ^ 2 + m ^ 2 + k ^ 2 ≤ 2 * (n : ℤ) + 1 := by linarith
  have hm_sq : m ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith
  have hk_sq : k ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith
  rw [Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma map_pentagonalSeries_fn {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp [coeff_pentagonalSeries_pentagonal]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma coeff_S0_sum_fn (m : ℕ) (r : ℤ) :
    (coeff m (borweinCubicS0 ℤ)).coeff r =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1),
        if 3 * k = r ∧ 3 * (k * (k + 1) / 2) = (m : ℤ) then 1 else 0 := by
  rw [coeff_coeff_borweinCubicS0]
  by_cases h : 3 ∣ (m : ℤ) ∧ 3 ∣ r ∧ (r / 3) * (r / 3 + 1) / 2 = (m : ℤ) / 3
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    set k : ℤ := r / 3
    have hkm : 3 * (k * (k + 1) / 2) = (m : ℤ) := by omega
    rw [Finset.sum_eq_single k]
    · exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hkm⟩)).symm
    · intro j _ hjk
      split_ifs with hj
      · exfalso; apply hjk; omega
      · rfl
    · intro hkmem; exact False.elim (hkmem (mem_Icc_of_tri_le_fn (le_of_eq hkm)))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · exfalso; apply h
      have hjr : r / 3 = j := by omega
      exact ⟨⟨(j * (j + 1) / 2), by omega⟩, ⟨j, by omega⟩, by rw [hjr]; omega⟩
    · rfl

private lemma coeff_S1_sum_fn (m : ℕ) (r : ℤ) :
    (coeff m (borweinCubicS1 ℤ)).coeff r =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1),
        if 3 * k + 1 = r ∧ (3 * k + 2) * (k + 1) / 2 = (m : ℤ) then 1 else 0 := by
  rw [coeff_coeff_borweinCubicS1]
  by_cases h : r % 3 = 1 ∧ (3 * ((r - 1) / 3) + 2) * ((r - 1) / 3 + 1) / 2 = (m : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    set k : ℤ := (r - 1) / 3
    rw [Finset.sum_eq_single k]
    · exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, h.2⟩)).symm
    · intro j _ hjk
      split_ifs with hj
      · exfalso; apply hjk; omega
      · rfl
    · intro hkmem; exact False.elim (hkmem (mem_Icc_of_s1_le_fn (le_of_eq h.2)))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · exfalso; apply h
      have hjr : (r - 1) / 3 = j := by omega
      exact ⟨by omega, by rw [hjr]; exact hj.2⟩
    · rfl

private lemma coeff_S2_sum_fn (m : ℕ) (r : ℤ) :
    (coeff m (borweinCubicS2 ℤ)).coeff r =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1),
        if 3 * k + 2 = r ∧ (3 * k + 4) * (k + 1) / 2 = (m : ℤ) then 1 else 0 := by
  rw [coeff_coeff_borweinCubicS2]
  by_cases h : r % 3 = 2 ∧ (3 * ((r - 2) / 3) + 4) * ((r - 2) / 3 + 1) / 2 = (m : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    set k : ℤ := (r - 2) / 3
    rw [Finset.sum_eq_single k]
    · exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, h.2⟩)).symm
    · intro j _ hjk
      split_ifs with hj
      · exfalso; apply hjk; omega
      · rfl
    · intro hkmem; exact False.elim (hkmem (mem_Icc_of_s2_le_fn (le_of_eq h.2)))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · exfalso; apply h
      have hjr : (r - 2) / 3 = j := by omega
      exact ⟨by omega, by rw [hjr]; exact hj.2⟩
    · rfl

private lemma coeff_eq_sum_T_of_coeff_fn (F : (LaurentPolynomial ℤ)⟦X⟧) (z q : ℤ → ℤ)
    (hF : ∀ m r, (coeff m F).coeff r =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z k = r ∧ q k = (m : ℤ) then 1 else 0)
    (m : ℕ) :
    coeff m F = ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1),
      if q k = (m : ℤ) then LaurentPolynomial.T (z k) else 0 := by
  apply LaurentPolynomial.ext; intro r
  rw [hF m r, laurent_coeff_finset_sum_fn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [coeff_T_apply_fn, ite_eq_left_of_eq_true _ _ (eq_true h1.1)]
  · exact False.elim (h2 h1.2)
  · rw [coeff_T_apply_fn, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 ⟨h, h2⟩)]
  · simp

private lemma coeff_coeff_two_prod_fn (F₁ F₂ : (LaurentPolynomial ℤ)⟦X⟧) (z₁ z₂ q₁ q₂ : ℤ → ℤ)
    (hq₁ : ∀ k, 0 ≤ q₁ k) (hq₂ : ∀ k, 0 ≤ q₂ k)
    (hb₁ : ∀ n : ℕ, ∀ k, q₁ k ≤ n → k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1))
    (hb₂ : ∀ n : ℕ, ∀ k, q₂ k ≤ n → k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1))
    (hF₁ : ∀ m r, (coeff m F₁).coeff r =
      ∑ a ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z₁ a = r ∧ q₁ a = (m : ℤ) then 1 else 0)
    (hF₂ : ∀ m r, (coeff m F₂).coeff r =
      ∑ b ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z₂ b = r ∧ q₂ b = (m : ℤ) then 1 else 0)
    (n : ℕ) (r : ℤ) :
    (coeff n (F₁ * F₂)).coeff r =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
        if z₁ a + z₂ b = r ∧ q₁ a + q₂ b = (n : ℤ) then 1 else 0 := by
  rw [coeff_mul, laurent_coeff_finset_sum_fn]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      (coeff x.1 F₁ * coeff x.2 F₂).coeff r =
        ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
          if z₁ a + z₂ b = r ∧ q₁ a = (x.1 : ℤ) ∧ q₂ b = (x.2 : ℤ) then 1 else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1
    rw [coeff_eq_sum_T_of_coeff_fn F₁ z₁ q₁ hF₁ x.1,
      coeff_eq_sum_T_of_coeff_fn F₂ z₂ q₂ hF₂ x.2, Finset.sum_mul, laurent_coeff_finset_sum_fn]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.1 : ℤ) - 2) (x.1 + 1) ⊆ Finset.Icc (-(n : ℤ) - 2) (n + 1))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, laurent_coeff_finset_sum_fn]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
          Finset.Icc (-(x.2 : ℤ) - 2) (x.2 + 1) ⊆ Finset.Icc (-(n : ℤ) - 2) (n + 1))]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : q₁ a = (x.1 : ℤ) <;> by_cases hb : q₂ b = (x.2 : ℤ)
        · simp only [ha, hb, ↓reduceIte, and_true]
          rw [← LaurentPolynomial.T_add, coeff_T_apply_fn]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      · intro b _ hb; split_ifs with h1
        · exact False.elim (hb (hb₂ x.2 b (le_of_eq h1.2.2)))
        · rfl
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h1
      · exact False.elim (ha (hb₁ x.1 a (le_of_eq h1.2.1)))
      · rfl
  rw [Finset.sum_congr rfl hwiden, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hsum : z₁ a + z₂ b = r ∧ q₁ a + q₂ b = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum)]
    have ha0 := hq₁ a; have hb0 := hq₂ b
    set u : ℕ := (q₁ a).toNat; set v : ℕ := (q₂ b).toNat
    have huv : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (u, v)]
    · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hsum.1, by omega, by omega⟩)
    · intro x _ hx; split_ifs with h1
      · exfalso; apply hx; ext <;> omega
      · rfl
    · intro hmem; exact False.elim (hmem huv)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    split_ifs with h1
    · exfalso; apply hsum
      have hxn := Finset.mem_antidiagonal.mp hx
      exact ⟨h1.1, by omega⟩
    · rfl

private lemma coeff_constantTermZ_three_prod_fn
    (F₁ F₂ F₃ : (LaurentPolynomial ℤ)⟦X⟧) (z₁ z₂ z₃ q₁ q₂ q₃ : ℤ → ℤ)
    (hq₁ : ∀ k, 0 ≤ q₁ k) (hq₂ : ∀ k, 0 ≤ q₂ k) (hq₃ : ∀ k, 0 ≤ q₃ k)
    (hb₁ : ∀ n : ℕ, ∀ k, q₁ k ≤ n → k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1))
    (hb₂ : ∀ n : ℕ, ∀ k, q₂ k ≤ n → k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1))
    (hb₃ : ∀ n : ℕ, ∀ k, q₃ k ≤ n → k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1))
    (hF₁ : ∀ m r, (coeff m F₁).coeff r =
      ∑ a ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z₁ a = r ∧ q₁ a = (m : ℤ) then 1 else 0)
    (hF₂ : ∀ m r, (coeff m F₂).coeff r =
      ∑ b ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z₂ b = r ∧ q₂ b = (m : ℤ) then 1 else 0)
    (hF₃ : ∀ m r, (coeff m F₃).coeff r =
      ∑ c ∈ Finset.Icc (-(m : ℤ) - 2) (m + 1), if z₃ c = r ∧ q₃ c = (m : ℤ) then 1 else 0)
    (n : ℕ) :
    coeff n (constantTermZ (F₁ * F₂ * F₃)) =
      (((Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ
        (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ Finset.Icc (-(n : ℤ) - 2) (n + 1))).filter
          fun p ↦ z₁ p.1 + z₂ p.2.1 + z₃ p.2.2 = 0 ∧
            q₁ p.1 + q₂ p.2.1 + q₃ p.2.2 = (n : ℤ)).card : ℤ) := by
  rw [coeff_coeffZ, coeff_mul, laurent_coeff_finset_sum_fn]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      (coeff x.1 (F₁ * F₂) * coeff x.2 F₃).coeff 0 =
        ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
            if z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b = (x.1 : ℤ) ∧ q₃ c = (x.2 : ℤ)
            then 1 else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1
    rw [coeff_eq_sum_T_of_coeff_fn F₃ z₃ q₃ hF₃ x.2, Finset.mul_sum, laurent_coeff_finset_sum_fn]
    have hswap : (∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
            if z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b = (x.1 : ℤ) ∧ q₃ c = (x.2 : ℤ)
            then (1 : ℤ) else 0) =
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
            ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
              if z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b = (x.1 : ℤ) ∧ q₃ c = (x.2 : ℤ)
              then (1 : ℤ) else 0 := by
      calc _ = ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
            ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
              ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), _ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.2 : ℤ) - 2) (x.2 + 1) ⊆ Finset.Icc (-(n : ℤ) - 2) (n + 1))]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : q₃ c = (x.2 : ℤ)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), laurent_coeff_mul_T_fn, zero_sub,
          coeff_coeff_two_prod_fn F₁ F₂ z₁ z₂ q₁ q₂ hq₁ hq₂ hb₁ hb₂ hF₁ hF₂]
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
            Finset.Icc (-(x.1 : ℤ) - 2) (x.1 + 1) ⊆ Finset.Icc (-(n : ℤ) - 2) (n + 1))]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
              Finset.Icc (-(x.1 : ℤ) - 2) (x.1 + 1) ⊆ Finset.Icc (-(n : ℤ) - 2) (n + 1))]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hiff : (z₁ a + z₂ b = -z₃ c ∧ q₁ a + q₂ b = (x.1 : ℤ)) ↔
                (z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b = (x.1 : ℤ) ∧ q₃ c = (x.2 : ℤ)) := by
              simp only [hc, and_true]; constructor <;> intro h <;> omega
            rw [if_congr hiff rfl rfl]
          · intro b _ hb; split_ifs with h1
            · exfalso; apply hb; exact hb₂ x.1 b (by have := hq₁ a; omega)
            · rfl
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with h1
          · exfalso; apply ha; exact hb₁ x.1 a (by have := hq₂ b; omega)
          · rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero,
          AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
        symm; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, _, h⟩; exact hc h))]
    · intro c _ hc; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h1
      · exact False.elim (hc (hb₃ x.2 c (le_of_eq h1.2.2)))
      · rfl
  rw [Finset.sum_congr rfl hwiden]
  have hsum : (∑ x ∈ Finset.antidiagonal n,
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
        ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
          if z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b = (x.1 : ℤ) ∧ q₃ c = (x.2 : ℤ)
          then (1 : ℤ) else 0) =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1), ∑ b ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
        ∑ c ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
          if z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b + q₃ c = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcond : z₁ a + z₂ b + z₃ c = 0 ∧ q₁ a + q₂ b + q₃ c = (n : ℤ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have h0a := hq₁ a; have h0b := hq₂ b; have h0c := hq₃ c
      set u : ℕ := (q₁ a + q₂ b).toNat; set v : ℕ := (q₃ c).toNat
      have huv : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
      rw [Finset.sum_eq_single (u, v)]
      · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond.1, by omega, by omega⟩)
      · intro x _ hx; split_ifs with h1
        · exfalso; apply hx; ext <;> omega
        · rfl
      · intro hmem; exact False.elim (hmem huv)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      split_ifs with h1
      · exfalso; apply hcond
        have hxn := Finset.mem_antidiagonal.mp hx
        exact ⟨h1.1, by omega⟩
      · rfl
  rw [hsum]; symm
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Constant term in $z$ of $\Theta(z, q)^3$ equals Borwein's cubic theta function $a(q)$. -/
theorem constantTermZ_thetaZ_cube (R : Type*) [CommRing R] :
    constantTermZ (thetaZ R ^ 3) = borweinCubicA R := by
  change laurentCoeffZ 0 (thetaZ R ^ 3) = borweinCubicA R
  rw [thetaZ_cube_eq, coeffZ_add, coeffZ_map_C_mul, coeffZ_map_C_mul, coeffZ_add]
  change borweinCubicA R * constantTermZ (borweinCubicS0 R) +
      borweinCubicCZero R *
        (constantTermZ (borweinCubicS1 R) + constantTermZ (borweinCubicS2 R)) =
    borweinCubicA R
  rw [constantTermZ_borweinCubicS0, constantTermZ_borweinCubicS1, constantTermZ_borweinCubicS2,
    add_zero, mul_zero, add_zero, mul_one]

/-- Constant term in $z$ of $S_0(z, q)^3$ equals $a(q^3)$. -/
theorem constantTermZ_borweinCubicS0_cube (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS0 R ^ 3) = expand 3 (NeZero.ne 3) (borweinCubicA R) := by
  rw [borweinCubicS0_def, ← map_pow, constantTermZ_map_laurentMulPow (by decide : (3 : ℤ) ≠ 0),
    ← map_pow]
  change laurentCoeffZ 0 (expand 3 (NeZero.ne 3) (thetaZ R ^ 3)) = _
  rw [coeffZ_expand]
  exact congrArg (expand 3 (NeZero.ne 3)) (constantTermZ_thetaZ_cube R)

private def sProdSet (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ
    (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ Finset.Icc (-(n : ℤ) - 2) (n + 1))).filter
    fun p ↦ 3 * p.1 + (3 * p.2.1 + 1) + (3 * p.2.2 + 2) = 0 ∧
      3 * (p.1 * (p.1 + 1) / 2) + (3 * p.2.1 + 2) * (p.2.1 + 1) / 2 +
        (3 * p.2.2 + 4) * (p.2.2 + 1) / 2 = (n : ℤ)

private def c0Set (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) ×ˢ
    Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1)).filter
    fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 + p.1 + p.2 = (n : ℤ)

private lemma coeff_borweinCubicCZero_eq_card_fn (n : ℕ) :
    coeff n (borweinCubicCZero ℤ) = ((c0Set n).card : ℤ) := by
  symm
  rw [c0Set, Finset.card_filter, Nat.cast_sum, Finset.sum_product, coeff_borweinCubicCZero]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sProd_sum_eq (a b : ℤ) :
    3 * (a * (a + 1) / 2) + (3 * b + 2) * (b + 1) / 2 +
        (3 * (-a - b - 1) + 4) * (-a - b - 1 + 1) / 2 =
      3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b + 1 := by
  have h1 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_fn a)
  have h2 := Int.mul_ediv_cancel' (two_dvd_s1_fn b)
  have h3 := Int.mul_ediv_cancel' (two_dvd_s2_fn (-a - b - 1))
  linarith [show 3 * (a * (a + 1)) + (3 * b + 2) * (b + 1) +
      (3 * (-a - b - 1) + 4) * (-a - b - 1 + 1) =
      2 * (3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b + 1) by ring]

private lemma sProd_quad_nonneg (a b : ℤ) :
    0 ≤ 3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b := by
  have hid : 12 * (3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b) =
      (6 * a + 3 * b + 1) ^ 2 + 3 * (3 * b + 1) ^ 2 - 4 := by ring
  have hsq1 : 0 ≤ (6 * a + 3 * b + 1) ^ 2 := sq_nonneg _
  have h1 : 1 ≤ 3 * b + 1 ∨ 3 * b + 1 ≤ -1 := by omega
  have hsq2 : 1 ≤ (3 * b + 1) ^ 2 := by rcases h1 with h1 | h1 <;> nlinarith
  omega

/-- Triple product constant term: $3\,\mathrm{CT}_z(S_0 S_1 S_2) = q\,c_0(q)$ over any
commutative ring $R$. -/
theorem three_mul_constantTermZ_borweinCubicS_prod (R : Type*) [CommRing R] :
    3 * constantTermZ (borweinCubicS0 R * borweinCubicS1 R * borweinCubicS2 R) =
      X * borweinCubicCZero R := by
  have hint : 3 * constantTermZ (borweinCubicS0 ℤ * borweinCubicS1 ℤ * borweinCubicS2 ℤ) =
      X * borweinCubicCZero ℤ := by
    ext n
    rw [← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 3, coeff_C_mul]
    have hct := coeff_constantTermZ_three_prod_fn
      (borweinCubicS0 ℤ) (borweinCubicS1 ℤ) (borweinCubicS2 ℤ)
      (fun k ↦ 3 * k) (fun k ↦ 3 * k + 1) (fun k ↦ 3 * k + 2)
      (fun k ↦ 3 * (k * (k + 1) / 2)) (fun k ↦ (3 * k + 2) * (k + 1) / 2)
      (fun k ↦ (3 * k + 4) * (k + 1) / 2)
      (fun k ↦ mul_nonneg (by decide) (int_tri_nonneg_fn k))
      int_s1_nonneg_fn int_s2_nonneg_fn
      (fun n k hk ↦ mem_Icc_of_tri_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s2_le_fn hk)
      coeff_S0_sum_fn coeff_S1_sum_fn coeff_S2_sum_fn n
    change coeff n (constantTermZ (borweinCubicS0 ℤ * borweinCubicS1 ℤ * borweinCubicS2 ℤ)) =
      ((sProdSet n).card : ℤ) at hct
    rw [hct]
    rcases n with _ | m
    · rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      have hempty : sProdSet 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [sProdSet, Finset.mem_filter] at hp
        have hpc : p.2.2 = -p.1 - p.2.1 - 1 := by omega
        have hsum := hp.2.2
        rw [hpc, sProd_sum_eq] at hsum
        have hnn := sProd_quad_nonneg p.1 p.2.1
        omega
      rw [hempty, Finset.card_empty]; simp
    · rw [coeff_succ_X_mul, coeff_borweinCubicCZero_eq_card_fn]
      have hbij : (sProdSet (m + 1)).card =
          ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 0).card := by
        refine Finset.card_nbij' (fun p ↦ (2 * p.1 + p.2.1, p.2.1 - p.1))
          (fun uv ↦ ((uv.1 - uv.2) / 3, (uv.1 + 2 * uv.2) / 3,
            -(uv.1 - uv.2) / 3 - (uv.1 + 2 * uv.2) / 3 - 1)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, sProdSet, Finset.mem_filter] at hp
          rw [Finset.mem_coe, Finset.mem_filter, c0Set, Finset.mem_filter, Finset.mem_product]
          have hpc : p.2.2 = -p.1 - p.2.1 - 1 := by omega
          have hsum := hp.2.2
          rw [hpc, sProd_sum_eq, Nat.cast_succ] at hsum
          have hq : (2 * p.1 + p.2.1) ^ 2 + (2 * p.1 + p.2.1) * (p.2.1 - p.1) +
              (p.2.1 - p.1) ^ 2 + (2 * p.1 + p.2.1) + (p.2.1 - p.1) = (m : ℤ) := by
            linarith [show (2 * p.1 + p.2.1) ^ 2 + (2 * p.1 + p.2.1) * (p.2.1 - p.1) +
              (p.2.1 - p.1) ^ 2 + (2 * p.1 + p.2.1) + (p.2.1 - p.1) =
              3 * p.1 ^ 2 + 3 * p.1 * p.2.1 + 3 * p.2.1 ^ 2 + p.1 + 2 * p.2.1 by ring]
          have hb := borwein_shifted_bound_fn (le_of_eq hq)
          exact ⟨⟨⟨hb.1, hb.2⟩, hq⟩, by dsimp only; omega⟩
        · intro uv huv
          rw [Finset.mem_coe, Finset.mem_filter, c0Set, Finset.mem_filter] at huv
          rw [Finset.mem_coe, sProdSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
          obtain ⟨⟨_, hq⟩, hmod⟩ := huv
          set a : ℤ := (uv.1 - uv.2) / 3
          set b : ℤ := (uv.1 + 2 * uv.2) / 3
          have hu : uv.1 = 2 * a + b := by omega
          have hv : uv.2 = b - a := by omega
          have hsum_ab : 3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b = (m : ℤ) := by
            have hid : uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2 + uv.1 + uv.2 =
                3 * a ^ 2 + 3 * a * b + 3 * b ^ 2 + a + 2 * b := by
              rw [hu, hv]; ring
            omega
          have hc_eq : -(uv.1 - uv.2) / 3 - (uv.1 + 2 * uv.2) / 3 - 1 = -a - b - 1 := by omega
          have hsum_ab1 : 3 * (a * (a + 1) / 2) + (3 * b + 2) * (b + 1) / 2 +
              (3 * (-a - b - 1) + 4) * (-a - b - 1 + 1) / 2 = ((m + 1 : ℕ) : ℤ) := by
            rw [sProd_sum_eq]; push_cast; omega
          have hsum_full : 3 * (a * (a + 1) / 2) + (3 * b + 2) * (b + 1) / 2 +
              (3 * (-(uv.1 - uv.2) / 3 - (uv.1 + 2 * uv.2) / 3 - 1) + 4) *
                (-(uv.1 - uv.2) / 3 - (uv.1 + 2 * uv.2) / 3 - 1 + 1) / 2 =
              ((m + 1 : ℕ) : ℤ) := by
            simpa only [hc_eq] using hsum_ab1
          have h0a : 0 ≤ 3 * (a * (a + 1) / 2) := mul_nonneg (by decide) (int_tri_nonneg_fn a)
          have h0b := int_s1_nonneg_fn b
          have h0c := int_s2_nonneg_fn (-a - b - 1)
          have ha_mem : a ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) - 2) ((m + 1 : ℕ) + 1) :=
            mem_Icc_of_tri_le_fn (by omega)
          have hb_mem : b ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) - 2) ((m + 1 : ℕ) + 1) :=
            mem_Icc_of_s1_le_fn (by omega)
          have hc_mem : (-a - b - 1) ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) - 2) ((m + 1 : ℕ) + 1) :=
            mem_Icc_of_s2_le_fn (by omega)
          have hzero : 3 * a + (3 * b + 1) + (3 * (-a - b - 1) + 2) = 0 := by omega
          refine ⟨⟨ha_mem, hb_mem, ?_⟩, ?_, hsum_full⟩
          · dsimp only; rw [hc_eq]; exact hc_mem
          · dsimp only; rw [hc_eq]; exact hzero
        · intro p hp
          rw [Finset.mem_coe, sProdSet, Finset.mem_filter] at hp
          ext <;> dsimp only <;> omega
        · intro uv huv
          rw [Finset.mem_coe, Finset.mem_filter] at huv
          ext <;> dsimp only <;> omega
      have hrot : ∀ r₀ r₁ : ℤ, (r₀ + 1) % 3 = r₁ % 3 →
          ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = r₀ % 3).card =
            ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = r₁ % 3).card := by
        intro r₀ r₁ hstep
        refine Finset.card_nbij' (fun p ↦ (p.2, -p.1 - p.2 - 1))
          (fun p ↦ (-p.1 - p.2 - 1, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter, c0Set, Finset.mem_filter] at hp ⊢
          obtain ⟨⟨_, hq⟩, hmod⟩ := hp
          have hq' : p.2 ^ 2 + p.2 * (-p.1 - p.2 - 1) + (-p.1 - p.2 - 1) ^ 2 + p.2 +
              (-p.1 - p.2 - 1) = (m : ℤ) := by linarith [show p.2 ^ 2 + p.2 * (-p.1 - p.2 - 1) +
            (-p.1 - p.2 - 1) ^ 2 + p.2 + (-p.1 - p.2 - 1) =
            p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 + p.1 + p.2 by ring]
          have hb := borwein_shifted_bound_fn (le_of_eq hq')
          rw [Finset.mem_product]
          exact ⟨⟨⟨hb.1, hb.2⟩, hq'⟩, by dsimp only; omega⟩
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter, c0Set, Finset.mem_filter] at hp ⊢
          obtain ⟨⟨_, hq⟩, hmod⟩ := hp
          have hq' : (-p.1 - p.2 - 1) ^ 2 + (-p.1 - p.2 - 1) * p.1 + p.1 ^ 2 +
              (-p.1 - p.2 - 1) + p.1 = (m : ℤ) := by linarith [show (-p.1 - p.2 - 1) ^ 2 +
            (-p.1 - p.2 - 1) * p.1 + p.1 ^ 2 + (-p.1 - p.2 - 1) + p.1 =
            p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 + p.1 + p.2 by ring]
          have hb := borwein_shifted_bound_fn (le_of_eq hq')
          rw [Finset.mem_product]
          exact ⟨⟨⟨hb.1, hb.2⟩, hq'⟩, by dsimp only; omega⟩
        · intro p _; exact Prod.ext (by dsimp only; ring) rfl
        · intro p _; exact Prod.ext rfl (by dsimp only; ring)
      have hc01 := hrot 0 1 (by decide)
      have hc12 := hrot 1 2 (by decide)
      simp only [show (0 : ℤ) % 3 = 0 by decide, show (1 : ℤ) % 3 = 1 by decide,
        show (2 : ℤ) % 3 = 2 by decide] at hc01 hc12
      have hpart : (c0Set m).card =
          ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 0).card +
          ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 1).card +
          ((c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 2).card := by
        have hs1 := (Finset.card_filter_add_card_filter_not (s := c0Set m)
          fun p ↦ (p.1 - p.2) % 3 = 0).symm
        have hs2 := (Finset.card_filter_add_card_filter_not
          (s := (c0Set m).filter fun p ↦ ¬ (p.1 - p.2) % 3 = 0)
          fun p ↦ (p.1 - p.2) % 3 = 1).symm
        rw [Finset.filter_filter, Finset.filter_filter] at hs2
        have hf1 : ((c0Set m).filter fun a ↦ ¬ (a.1 - a.2) % 3 = 0 ∧ (a.1 - a.2) % 3 = 1) =
            (c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 1 := by
          ext p; simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
        have hf2 : ((c0Set m).filter fun a ↦ ¬ (a.1 - a.2) % 3 = 0 ∧ ¬ (a.1 - a.2) % 3 = 1) =
            (c0Set m).filter fun p ↦ (p.1 - p.2) % 3 = 2 := by
          ext p; simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
        rw [hf1, hf2] at hs2
        omega
      rw [hbij, hpart, ← hc12, ← hc01]
      push_cast; ring
  have hmap := congrArg (map (Int.castRingHom R)) hint
  rw [map_mul, map_ofNat, ← coeffZ_map, map_mul, map_mul, map_borweinCubicS0, map_borweinCubicS1,
    map_borweinCubicS2, map_mul, map_X, map_borweinCubicCZero] at hmap
  exact hmap

private def s1CubeSet (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ
    (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ Finset.Icc (-(n : ℤ) - 2) (n + 1))).filter
    fun p ↦ (3 * p.1 + 1) + (3 * p.2.1 + 1) + (3 * p.2.2 + 1) = 0 ∧
      (3 * p.1 + 2) * (p.1 + 1) / 2 + (3 * p.2.1 + 2) * (p.2.1 + 1) / 2 +
        (3 * p.2.2 + 2) * (p.2.2 + 1) / 2 = (n : ℤ)

private def s2CubeSet (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ
    (Finset.Icc (-(n : ℤ) - 2) (n + 1) ×ˢ Finset.Icc (-(n : ℤ) - 2) (n + 1))).filter
    fun p ↦ (3 * p.1 + 2) + (3 * p.2.1 + 2) + (3 * p.2.2 + 2) = 0 ∧
      (3 * p.1 + 4) * (p.1 + 1) / 2 + (3 * p.2.1 + 4) * (p.2.1 + 1) / 2 +
        (3 * p.2.2 + 4) * (p.2.2 + 1) / 2 = (n : ℤ)

private lemma s1Cube_sum_eq (a b : ℤ) :
    (3 * a + 2) * (a + 1) / 2 + (3 * b + 2) * (b + 1) / 2 +
        (3 * (-a - b - 1) + 2) * (-a - b - 1 + 1) / 2 =
      3 * (a ^ 2 + a * b + b ^ 2 + a + b) + 2 := by
  have h1 := Int.mul_ediv_cancel' (two_dvd_s1_fn a)
  have h2 := Int.mul_ediv_cancel' (two_dvd_s1_fn b)
  have h3 := Int.mul_ediv_cancel' (two_dvd_s1_fn (-a - b - 1))
  linarith [show (3 * a + 2) * (a + 1) + (3 * b + 2) * (b + 1) +
      (3 * (-a - b - 1) + 2) * (-a - b - 1 + 1) =
      2 * (3 * (a ^ 2 + a * b + b ^ 2 + a + b) + 2) by ring]

/-- Constant term in $z$ of $S_1(z, q)^3$ equals $q^2 c_0(q^3)$. -/
theorem constantTermZ_borweinCubicS1_cube (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS1 R ^ 3) =
      X ^ 2 * expand 3 (NeZero.ne 3) (borweinCubicCZero R) := by
  have hint : constantTermZ (borweinCubicS1 ℤ ^ 3) =
      X ^ 2 * expand 3 (NeZero.ne 3) (borweinCubicCZero ℤ) := by
    ext n
    rw [show borweinCubicS1 ℤ ^ 3 = borweinCubicS1 ℤ * borweinCubicS1 ℤ * borweinCubicS1 ℤ
      by ring]
    have hct := coeff_constantTermZ_three_prod_fn
      (borweinCubicS1 ℤ) (borweinCubicS1 ℤ) (borweinCubicS1 ℤ)
      (fun k ↦ 3 * k + 1) (fun k ↦ 3 * k + 1) (fun k ↦ 3 * k + 1)
      (fun k ↦ (3 * k + 2) * (k + 1) / 2) (fun k ↦ (3 * k + 2) * (k + 1) / 2)
      (fun k ↦ (3 * k + 2) * (k + 1) / 2)
      int_s1_nonneg_fn int_s1_nonneg_fn int_s1_nonneg_fn
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      coeff_S1_sum_fn coeff_S1_sum_fn coeff_S1_sum_fn n
    change coeff n (constantTermZ (borweinCubicS1 ℤ * borweinCubicS1 ℤ * borweinCubicS1 ℤ)) =
      ((s1CubeSet n).card : ℤ) at hct
    rw [hct, coeff_X_pow_mul']
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hn0 | hn1 | hn2
    · have hempty : s1CubeSet n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [s1CubeSet, Finset.mem_filter] at hp
        have hpc : p.2.2 = -p.1 - p.2.1 - 1 := by omega
        have hsum := hp.2.2
        rw [hpc, s1Cube_sum_eq] at hsum; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      split_ifs with hle
      · symm; exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
      · rfl
    · have hempty : s1CubeSet n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [s1CubeSet, Finset.mem_filter] at hp
        have hpc : p.2.2 = -p.1 - p.2.1 - 1 := by omega
        have hsum := hp.2.2
        rw [hpc, s1Cube_sum_eq] at hsum; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      split_ifs with hle
      · symm; exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
      · rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
      have hle : 2 ≤ 3 * m + 2 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle),
        show 3 * m + 2 - 2 = 3 * m by omega, coeff_expand_mul, coeff_borweinCubicCZero_eq_card_fn]
      congr 1
      refine Finset.card_nbij' (fun p ↦ (p.1, p.2.1)) (fun ab ↦ (ab.1, ab.2, -ab.1 - ab.2 - 1))
        ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, s1CubeSet, Finset.mem_filter] at hp
        rw [Finset.mem_coe, c0Set, Finset.mem_filter, Finset.mem_product]
        have hpc : p.2.2 = -p.1 - p.2.1 - 1 := by omega
        have hsum := hp.2.2
        rw [hpc, s1Cube_sum_eq] at hsum
        have hq : p.1 ^ 2 + p.1 * p.2.1 + p.2.1 ^ 2 + p.1 + p.2.1 = (m : ℤ) := by omega
        have hb := borwein_shifted_bound_fn (le_of_eq hq)
        exact ⟨⟨hb.1, hb.2⟩, hq⟩
      · intro ab hab
        rw [Finset.mem_coe, c0Set, Finset.mem_filter] at hab
        rw [Finset.mem_coe, s1CubeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        obtain ⟨_, hq⟩ := hab
        have hsum : (3 * ab.1 + 2) * (ab.1 + 1) / 2 + (3 * ab.2 + 2) * (ab.2 + 1) / 2 +
            (3 * (-ab.1 - ab.2 - 1) + 2) * (-ab.1 - ab.2 - 1 + 1) / 2 =
            ((3 * m + 2 : ℕ) : ℤ) := by
          rw [s1Cube_sum_eq, hq]; push_cast; ring
        have h0a := int_s1_nonneg_fn ab.1; have h0b := int_s1_nonneg_fn ab.2
        have h0c := int_s1_nonneg_fn (-ab.1 - ab.2 - 1)
        dsimp only
        exact ⟨⟨mem_Icc_of_s1_le_fn (by omega), mem_Icc_of_s1_le_fn (by omega),
          mem_Icc_of_s1_le_fn (by omega)⟩, by omega, hsum⟩
      · intro p hp
        rw [Finset.mem_coe, s1CubeSet, Finset.mem_filter] at hp
        have hz := hp.2.1
        rcases p with ⟨a, b, c⟩
        ext
        · rfl
        · rfl
        · dsimp only at hz ⊢; omega
      · intro ab _; rfl
  have hmap := congrArg (map (Int.castRingHom R)) hint
  rw [← coeffZ_map, map_pow, map_borweinCubicS1, map_mul, map_pow, map_X, map_expand,
    map_borweinCubicCZero] at hmap
  exact hmap

/-- Constant term in $z$ of $S_2(z, q)^3$ equals
$\mathrm{CT}_z(S_1(z, q)^3) = q^2 c_0(q^3)$. -/
theorem constantTermZ_borweinCubicS2_cube (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS2 R ^ 3) =
      X ^ 2 * expand 3 (NeZero.ne 3) (borweinCubicCZero R) := by
  have hint : constantTermZ (borweinCubicS2 ℤ ^ 3) = constantTermZ (borweinCubicS1 ℤ ^ 3) := by
    ext n
    rw [show borweinCubicS2 ℤ ^ 3 = borweinCubicS2 ℤ * borweinCubicS2 ℤ * borweinCubicS2 ℤ
        by ring,
      show borweinCubicS1 ℤ ^ 3 = borweinCubicS1 ℤ * borweinCubicS1 ℤ * borweinCubicS1 ℤ
        by ring]
    have hct2 := coeff_constantTermZ_three_prod_fn
      (borweinCubicS2 ℤ) (borweinCubicS2 ℤ) (borweinCubicS2 ℤ)
      (fun k ↦ 3 * k + 2) (fun k ↦ 3 * k + 2) (fun k ↦ 3 * k + 2)
      (fun k ↦ (3 * k + 4) * (k + 1) / 2) (fun k ↦ (3 * k + 4) * (k + 1) / 2)
      (fun k ↦ (3 * k + 4) * (k + 1) / 2)
      int_s2_nonneg_fn int_s2_nonneg_fn int_s2_nonneg_fn
      (fun n k hk ↦ mem_Icc_of_s2_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s2_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s2_le_fn hk)
      coeff_S2_sum_fn coeff_S2_sum_fn coeff_S2_sum_fn n
    have hct1 := coeff_constantTermZ_three_prod_fn
      (borweinCubicS1 ℤ) (borweinCubicS1 ℤ) (borweinCubicS1 ℤ)
      (fun k ↦ 3 * k + 1) (fun k ↦ 3 * k + 1) (fun k ↦ 3 * k + 1)
      (fun k ↦ (3 * k + 2) * (k + 1) / 2) (fun k ↦ (3 * k + 2) * (k + 1) / 2)
      (fun k ↦ (3 * k + 2) * (k + 1) / 2)
      int_s1_nonneg_fn int_s1_nonneg_fn int_s1_nonneg_fn
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      (fun n k hk ↦ mem_Icc_of_s1_le_fn hk)
      coeff_S1_sum_fn coeff_S1_sum_fn coeff_S1_sum_fn n
    change coeff n (constantTermZ (borweinCubicS2 ℤ * borweinCubicS2 ℤ * borweinCubicS2 ℤ)) =
      ((s2CubeSet n).card : ℤ) at hct2
    change coeff n (constantTermZ (borweinCubicS1 ℤ * borweinCubicS1 ℤ * borweinCubicS1 ℤ)) =
      ((s1CubeSet n).card : ℤ) at hct1
    rw [hct2, hct1]; congr 1
    have hdiff : ∀ k : ℤ,
        (3 * (-k - 1) + 4) * (-k - 1 + 1) / 2 = (3 * k + 2) * (k + 1) / 2 - (3 * k + 1) := by
      intro k
      have ha := Int.mul_ediv_cancel' (two_dvd_s2_fn (-k - 1))
      have hb := Int.mul_ediv_cancel' (two_dvd_s1_fn k)
      linarith [show (3 * (-k - 1) + 4) * (-k - 1 + 1) =
        (3 * k + 2) * (k + 1) - 2 * (3 * k + 1) by ring]
    refine Finset.card_nbij' (fun p ↦ (-p.1 - 1, -p.2.1 - 1, -p.2.2 - 1))
      (fun p ↦ (-p.1 - 1, -p.2.1 - 1, -p.2.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, s2CubeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_coe, s1CubeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
      obtain ⟨⟨h1, h2, h3⟩, hz, hq⟩ := hp
      have h0a := int_s1_nonneg_fn (-p.1 - 1)
      have h0b := int_s1_nonneg_fn (-p.2.1 - 1)
      have h0c := int_s1_nonneg_fn (-p.2.2 - 1)
      have ha : (3 * (-p.1 - 1) + 2) * (-p.1 - 1 + 1) / 2 =
          (3 * p.1 + 4) * (p.1 + 1) / 2 + (3 * (-p.1 - 1) + 1) := by
        have h := hdiff (-p.1 - 1)
        rw [show -(-p.1 - 1) - 1 = p.1 by ring] at h
        linarith
      have hb : (3 * (-p.2.1 - 1) + 2) * (-p.2.1 - 1 + 1) / 2 =
          (3 * p.2.1 + 4) * (p.2.1 + 1) / 2 + (3 * (-p.2.1 - 1) + 1) := by
        have h := hdiff (-p.2.1 - 1)
        rw [show -(-p.2.1 - 1) - 1 = p.2.1 by ring] at h
        linarith
      have hc : (3 * (-p.2.2 - 1) + 2) * (-p.2.2 - 1 + 1) / 2 =
          (3 * p.2.2 + 4) * (p.2.2 + 1) / 2 + (3 * (-p.2.2 - 1) + 1) := by
        have h := hdiff (-p.2.2 - 1)
        rw [show -(-p.2.2 - 1) - 1 = p.2.2 by ring] at h
        linarith
      have hsum : (3 * (-p.1 - 1) + 2) * (-p.1 - 1 + 1) / 2 +
          (3 * (-p.2.1 - 1) + 2) * (-p.2.1 - 1 + 1) / 2 +
          (3 * (-p.2.2 - 1) + 2) * (-p.2.2 - 1 + 1) / 2 = (n : ℤ) := by omega
      dsimp only
      refine ⟨⟨Finset.mem_Icc.mp (mem_Icc_of_s1_le_fn (by omega)),
        Finset.mem_Icc.mp (mem_Icc_of_s1_le_fn (by omega)),
        Finset.mem_Icc.mp (mem_Icc_of_s1_le_fn (by omega))⟩, by omega, hsum⟩
    · intro p hp
      rw [Finset.mem_coe, s1CubeSet, Finset.mem_filter] at hp
      rw [Finset.mem_coe, s2CubeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      obtain ⟨_, hz, hq⟩ := hp
      have h0a := int_s2_nonneg_fn (-p.1 - 1)
      have h0b := int_s2_nonneg_fn (-p.2.1 - 1)
      have h0c := int_s2_nonneg_fn (-p.2.2 - 1)
      have hsum : (3 * (-p.1 - 1) + 4) * (-p.1 - 1 + 1) / 2 +
          (3 * (-p.2.1 - 1) + 4) * (-p.2.1 - 1 + 1) / 2 +
          (3 * (-p.2.2 - 1) + 4) * (-p.2.2 - 1 + 1) / 2 = (n : ℤ) := by
        rw [hdiff p.1, hdiff p.2.1, hdiff p.2.2]; omega
      dsimp only
      exact ⟨⟨mem_Icc_of_s2_le_fn (by omega), mem_Icc_of_s2_le_fn (by omega),
        mem_Icc_of_s2_le_fn (by omega)⟩, by omega, hsum⟩
    · intro p _; ext <;> dsimp only <;> ring
    · intro p _; ext <;> dsimp only <;> ring
  have hmap := congrArg (map (Int.castRingHom R)) hint
  rw [← coeffZ_map, ← coeffZ_map, map_pow, map_pow, map_borweinCubicS2, map_borweinCubicS1]
    at hmap
  change constantTermZ (borweinCubicS2 R ^ 3) = constantTermZ (borweinCubicS1 R ^ 3) at hmap
  rwa [constantTermZ_borweinCubicS1_cube] at hmap

end ComponentConstantTerms

/-! ### Exact Constant-Term Formulas for $\Theta^9$ and $\mathrm{C}\Phi_9(q)$ -/

section CPhiNine

open _root_.PaperLib.PowerSeries

private lemma constantTermZ_S0_sq_mul_S1 (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS0 R ^ 2 * borweinCubicS1 R) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 0 1 0 (by decide) ?_
    (fun n r hr ↦ coeff_borweinCubicS1_mod_three n r hr)
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS0 R) * coeff x.2 (borweinCubicS0 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu0 := coeff_borweinCubicS0_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv0 := coeff_borweinCubicS0_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

private lemma constantTermZ_S0_sq_mul_S2 (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS0 R ^ 2 * borweinCubicS2 R) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 0 2 0 (by decide) ?_
    (fun n r hr ↦ coeff_borweinCubicS2_mod_three n r hr)
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS0 R) * coeff x.2 (borweinCubicS0 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu0 := coeff_borweinCubicS0_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv0 := coeff_borweinCubicS0_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

private lemma constantTermZ_S0_mul_S1_sq (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS0 R * borweinCubicS1 R ^ 2) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 0 2 0 (by decide)
    (fun n r hr ↦ coeff_borweinCubicS0_mod_three n r hr) ?_
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS1 R) * coeff x.2 (borweinCubicS1 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu1 := coeff_borweinCubicS1_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv1 := coeff_borweinCubicS1_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

private lemma constantTermZ_S0_mul_S2_sq (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS0 R * borweinCubicS2 R ^ 2) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 0 1 0 (by decide)
    (fun n r hr ↦ coeff_borweinCubicS0_mod_three n r hr) ?_
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS2 R) * coeff x.2 (borweinCubicS2 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu2 := coeff_borweinCubicS2_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv2 := coeff_borweinCubicS2_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

private lemma constantTermZ_S1_sq_mul_S2 (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS1 R ^ 2 * borweinCubicS2 R) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 2 2 0 (by decide) ?_
    (fun n r hr ↦ coeff_borweinCubicS2_mod_three n r hr)
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS1 R) * coeff x.2 (borweinCubicS1 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu1 := coeff_borweinCubicS1_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv1 := coeff_borweinCubicS1_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

private lemma constantTermZ_S1_mul_S2_sq (R : Type*) [CommRing R] :
    constantTermZ (borweinCubicS1 R * borweinCubicS2 R ^ 2) = 0 := by
  refine coeffZ_mul_eq_zero_of_mod (m := 3) 1 1 0 (by decide)
    (fun n r hr ↦ coeff_borweinCubicS1_mod_three n r hr) ?_
  intro n r hr; rw [sq, coeff_mul, laurent_coeff_finset_sum_fn] at hr
  by_contra hmod
  apply hr; refine Finset.sum_eq_zero fun x _ ↦ ?_
  change (coeff x.1 (borweinCubicS2 R) * coeff x.2 (borweinCubicS2 R)).coeff r = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu2 := coeff_borweinCubicS2_mod_three x.1 u (Finsupp.mem_support_iff.mp hu)
  have hv2 := coeff_borweinCubicS2_mod_three x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ r := fun heq ↦ hmod (by omega)
  simp [hne]

/-- Constant term in $z$ of $\Theta(z, q)^9$ in terms of $a(q)$ and $c_0(q)$:
$\mathrm{CT}_z(\Theta^9) = a(q)^3 a(q^3) + 2 q\,a(q) c_0(q)^3 + 2 q^2 c_0(q)^3 c_0(q^3)$. -/
theorem constantTermZ_thetaZ_pow_nine_cubic (R : Type*) [CommRing R] :
    constantTermZ (thetaZ R ^ 9) =
      borweinCubicA R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA R) +
        2 * X * borweinCubicA R * borweinCubicCZero R ^ 3 +
        2 * X ^ 2 * borweinCubicCZero R ^ 3 *
          expand 3 (NeZero.ne 3) (borweinCubicCZero R) := by
  have hexp : thetaZ R ^ 9 =
      map LaurentPolynomial.C (borweinCubicA R ^ 3) * borweinCubicS0 R ^ 3 +
      map LaurentPolynomial.C (3 * borweinCubicA R ^ 2 * borweinCubicCZero R) *
        (borweinCubicS0 R ^ 2 * borweinCubicS1 R + borweinCubicS0 R ^ 2 * borweinCubicS2 R) +
      map LaurentPolynomial.C (3 * borweinCubicA R * borweinCubicCZero R ^ 2) *
        (borweinCubicS0 R * borweinCubicS1 R ^ 2 + borweinCubicS0 R * borweinCubicS2 R ^ 2 +
          2 * (borweinCubicS0 R * borweinCubicS1 R * borweinCubicS2 R)) +
      map LaurentPolynomial.C (borweinCubicCZero R ^ 3) *
        (borweinCubicS1 R ^ 3 + borweinCubicS2 R ^ 3 +
          3 * (borweinCubicS1 R ^ 2 * borweinCubicS2 R +
            borweinCubicS1 R * borweinCubicS2 R ^ 2)) := by
    rw [show thetaZ R ^ 9 = (thetaZ R ^ 3) ^ 3 by ring, thetaZ_cube_eq]
    simp only [map_pow, map_mul, map_ofNat]
    ring
  have h2 : laurentCoeffZ 0 (2 * (borweinCubicS0 R * borweinCubicS1 R * borweinCubicS2 R)) =
      2 * constantTermZ (borweinCubicS0 R * borweinCubicS1 R * borweinCubicS2 R) := by
    rw [two_mul, coeffZ_add, ← two_mul]
  have h3 : laurentCoeffZ 0 (3 * (borweinCubicS1 R ^ 2 * borweinCubicS2 R +
      borweinCubicS1 R * borweinCubicS2 R ^ 2)) = 0 := by
    have hmul3 : (3 : (LaurentPolynomial R)⟦X⟧) * (borweinCubicS1 R ^ 2 * borweinCubicS2 R +
        borweinCubicS1 R * borweinCubicS2 R ^ 2) =
        (borweinCubicS1 R ^ 2 * borweinCubicS2 R + borweinCubicS1 R * borweinCubicS2 R ^ 2) +
          (borweinCubicS1 R ^ 2 * borweinCubicS2 R + borweinCubicS1 R * borweinCubicS2 R ^ 2) +
          (borweinCubicS1 R ^ 2 * borweinCubicS2 R + borweinCubicS1 R * borweinCubicS2 R ^ 2) := by
      ring
    rw [hmul3, coeffZ_add, coeffZ_add]
    change (constantTermZ (borweinCubicS1 R ^ 2 * borweinCubicS2 R) +
        constantTermZ (borweinCubicS1 R * borweinCubicS2 R ^ 2)) +
      (constantTermZ (borweinCubicS1 R ^ 2 * borweinCubicS2 R) +
        constantTermZ (borweinCubicS1 R * borweinCubicS2 R ^ 2)) +
      (constantTermZ (borweinCubicS1 R ^ 2 * borweinCubicS2 R) +
        constantTermZ (borweinCubicS1 R * borweinCubicS2 R ^ 2)) = 0
    rw [constantTermZ_S1_sq_mul_S2, constantTermZ_S1_mul_S2_sq]; simp
  rw [hexp]
  change laurentCoeffZ 0 _ = _
  simp only [coeffZ_add, coeffZ_map_C_mul]
  rw [h2, h3]
  change borweinCubicA R ^ 3 * constantTermZ (borweinCubicS0 R ^ 3) +
      3 * borweinCubicA R ^ 2 * borweinCubicCZero R *
        (constantTermZ (borweinCubicS0 R ^ 2 * borweinCubicS1 R) +
          constantTermZ (borweinCubicS0 R ^ 2 * borweinCubicS2 R)) +
      3 * borweinCubicA R * borweinCubicCZero R ^ 2 *
        (constantTermZ (borweinCubicS0 R * borweinCubicS1 R ^ 2) +
          constantTermZ (borweinCubicS0 R * borweinCubicS2 R ^ 2) +
          2 * constantTermZ (borweinCubicS0 R * borweinCubicS1 R * borweinCubicS2 R)) +
      borweinCubicCZero R ^ 3 *
        (constantTermZ (borweinCubicS1 R ^ 3) + constantTermZ (borweinCubicS2 R ^ 3) + 0) = _
  rw [constantTermZ_borweinCubicS0_cube, constantTermZ_S0_sq_mul_S1, constantTermZ_S0_sq_mul_S2,
    constantTermZ_S0_mul_S1_sq, constantTermZ_S0_mul_S2_sq, constantTermZ_borweinCubicS1_cube,
    constantTermZ_borweinCubicS2_cube]
  have htriple := three_mul_constantTermZ_borweinCubicS_prod R
  linear_combination 2 * borweinCubicA R * borweinCubicCZero R ^ 2 * htriple

/-- Cui--Gu--Tang cleared-denominator constant-term identity:
$f_1(q)^3\,\mathrm{CT}_z\bigl(\Theta(z, q)^9\bigr) =
f_1(q)^3 a(q)^3 a(q^3) + 54 q\,a(q) f_3(q)^9 + 162 q^2 f_3(q)^8 f_9(q)^3$. -/
theorem constantTermZ_thetaZ_pow_nine_CGT (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 * constantTermZ (thetaZ R ^ 9) =
      pentagonalSeries R ^ 3 * borweinCubicA R ^ 3 *
          expand 3 (NeZero.ne 3) (borweinCubicA R) +
        54 * X * borweinCubicA R * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 +
        162 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  have hc1 := borweinCubicCZero_mul_pentagonalSeries R
  have hc3 : expand 3 (NeZero.ne 3) (borweinCubicCZero R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      3 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hc1
    rw [map_mul, map_mul, map_ofNat, map_pow,
      ← expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) (pentagonalSeries R)] at h
    exact h
  rw [constantTermZ_thetaZ_pow_nine_cubic, mul_add, mul_add]
  have t1 : pentagonalSeries R ^ 3 *
      (borweinCubicA R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA R)) =
      pentagonalSeries R ^ 3 * borweinCubicA R ^ 3 *
        expand 3 (NeZero.ne 3) (borweinCubicA R) := by ring
  have t2 : pentagonalSeries R ^ 3 * (2 * X * borweinCubicA R * borweinCubicCZero R ^ 3) =
      54 * X * borweinCubicA R * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 := by
    calc pentagonalSeries R ^ 3 * (2 * X * borweinCubicA R * borweinCubicCZero R ^ 3)
        = 2 * X * borweinCubicA R * (borweinCubicCZero R * pentagonalSeries R) ^ 3 := by ring
      _ = 2 * X * borweinCubicA R *
          (3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) ^ 3 := by rw [hc1]
      _ = 54 * X * borweinCubicA R * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 := by ring
  have t3 : pentagonalSeries R ^ 3 *
      (2 * X ^ 2 * borweinCubicCZero R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicCZero R)) =
      162 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
    have hb : (borweinCubicCZero R * pentagonalSeries R) ^ 3 =
        27 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 := by
      rw [hc1]; ring
    calc pentagonalSeries R ^ 3 *
          (2 * X ^ 2 * borweinCubicCZero R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicCZero R))
        = 2 * X ^ 2 * (borweinCubicCZero R * pentagonalSeries R) ^ 3 *
            expand 3 (NeZero.ne 3) (borweinCubicCZero R) := by ring
      _ = 2 * X ^ 2 * (27 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9) *
            expand 3 (NeZero.ne 3) (borweinCubicCZero R) := by rw [hb]
      _ = 54 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            (expand 3 (NeZero.ne 3) (borweinCubicCZero R) *
              expand 3 (NeZero.ne 3) (pentagonalSeries R)) := by ring
      _ = 54 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            (3 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3) := by rw [hc3]
      _ = 162 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by ring
  rw [t1, t2, t3]

/-- Cui--Gu--Tang exact formula for the $9$-colored generalized Frobenius partition generating
function $\mathrm{C}\Phi_9(q)$ over any commutative ring $R$. -/
theorem CPhi_nine_eq_CGT (R : Type*) [CommRing R] :
    CPhi R 9 =
      borweinCubicA R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA R) *
          invEtaFactor R 1 ^ 9 +
        54 * X * borweinCubicA R * etaFactor R 3 ^ 9 * invEtaFactor R 1 ^ 12 +
        162 * X ^ 2 * etaFactor R 3 ^ 8 * etaFactor R 9 ^ 3 * invEtaFactor R 1 ^ 12 := by
  have hcphi : CPhi R 9 = invEtaFactor R 1 ^ 9 * constantTermZ (thetaZ R ^ 9) := by
    rw [CPhi_eq_constantTermZ_jSeries_pow, jSeries_def, mul_pow, ← map_pow]
    change laurentCoeffZ 0 (map LaurentPolynomial.C (invEtaFactor R 1 ^ 9) * thetaZ R ^ 9) = _
    rw [coeffZ_map_C_mul]
  have h1 : etaFactor R 1 * invEtaFactor R 1 = 1 := etaFactor_mul_invEtaFactor 1
  have hmul : invEtaFactor R 1 ^ 9 =
      invEtaFactor R 1 ^ 12 * pentagonalSeries R ^ 3 := by
    calc invEtaFactor R 1 ^ 9
        = invEtaFactor R 1 ^ 9 * (etaFactor R 1 * invEtaFactor R 1) ^ 3 := by
            rw [h1, one_pow, mul_one]
      _ = invEtaFactor R 1 ^ 12 * etaFactor R 1 ^ 3 := by ring
      _ = invEtaFactor R 1 ^ 12 * pentagonalSeries R ^ 3 := by rw [etaFactor_one]
  rw [hcphi, hmul, mul_assoc, constantTermZ_thetaZ_pow_nine_CGT,
    ← etaFactor_eq_expand (R := R) (NeZero.ne 3),
    ← etaFactor_eq_expand (R := R) (NeZero.ne 9),
    ← etaFactor_one (R := R)]
  have u3 : invEtaFactor R 1 ^ 12 * etaFactor R 1 ^ 3 = invEtaFactor R 1 ^ 9 := by
    calc invEtaFactor R 1 ^ 12 * etaFactor R 1 ^ 3
        = invEtaFactor R 1 ^ 9 * (etaFactor R 1 * invEtaFactor R 1) ^ 3 := by ring
      _ = invEtaFactor R 1 ^ 9 := by rw [h1, one_pow, mul_one]
  calc invEtaFactor R 1 ^ 12 *
        (etaFactor R 1 ^ 3 * borweinCubicA R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA R) +
          54 * X * borweinCubicA R * etaFactor R 3 ^ 9 +
          162 * X ^ 2 * etaFactor R 3 ^ 8 * etaFactor R 9 ^ 3)
      = borweinCubicA R ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA R) *
          (invEtaFactor R 1 ^ 12 * etaFactor R 1 ^ 3) +
          54 * X * borweinCubicA R * etaFactor R 3 ^ 9 * invEtaFactor R 1 ^ 12 +
          162 * X ^ 2 * etaFactor R 3 ^ 8 * etaFactor R 9 ^ 3 * invEtaFactor R 1 ^ 12 := by ring
    _ = _ := by rw [u3]

/-- Chan--Wang--Yang cleared-denominator constant-term identity:
$f_3(q)^4\,\mathrm{CT}_z\bigl(\Theta(z, q)^9\bigr) =
324 q\,f_3(q)^{12} + 19683 q^4 f_9(q)^{12} - 240 q\,f_1(q)^9 f_9(q)^3 -
1458 q^2 f_1(q)^6 f_9(q)^6 + f_1(q)^{12}$. -/
theorem constantTermZ_thetaZ_pow_nine_CWY (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 * constantTermZ (thetaZ R ^ 9) =
      324 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 12 +
        19683 * X ^ 4 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 12 -
        240 * X * pentagonalSeries R ^ 9 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 -
        1458 * X ^ 2 * pentagonalSeries R ^ 6 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 +
        pentagonalSeries R ^ 12 := by
  have hint :
      expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 * constantTermZ (thetaZ ℤ ^ 9) =
        324 * X * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 12 +
          19683 * X ^ 4 * expand 9 (NeZero.ne 9) (pentagonalSeries ℤ) ^ 12 -
          240 * X * pentagonalSeries ℤ ^ 9 * expand 9 (NeZero.ne 9) (pentagonalSeries ℤ) ^ 3 -
          1458 * X ^ 2 * pentagonalSeries ℤ ^ 6 * expand 9 (NeZero.ne 9) (pentagonalSeries ℤ) ^ 6 +
          pentagonalSeries ℤ ^ 12 := by
    set f₁ := pentagonalSeries ℤ
    set f₃ := expand 3 (NeZero.ne 3) f₁
    set f₉ := expand 9 (NeZero.ne 9) f₁
    set a := borweinCubicA ℤ
    set a₃ := expand 3 (NeZero.ne 3) a
    set Y : ℤ⟦X⟧ := X * f₉ ^ 3
    have hf₁_nz : f₁ ^ 3 ≠ 0 := by
      intro h0
      have hcc := congrArg (constantCoeff (R := ℤ)) h0
      rw [map_pow, constantCoeff_pentagonalSeries, one_pow, map_zero] at hcc
      exact one_ne_zero hcc
    have ha₃ : a * f₃ = f₁ ^ 3 + 9 * Y := by
      simpa [f₁, f₃, f₉, a, Y, mul_assoc] using borweinCubicA_mul_expand_three_pentagonalSeries ℤ
    have ha₃' : a₃ * f₃ = f₁ ^ 3 + 3 * Y := by
      have h := pentagonalSeries_cube_eq_borweinCubicA ℤ
      change f₁ ^ 3 = a₃ * f₃ - 3 * X * f₉ ^ 3 at h
      linear_combination -h
    have h_borwein : 27 * X * f₃ ^ 12 = f₁ ^ 3 * ((f₁ ^ 3 + 9 * Y) ^ 3 - f₁ ^ 9) := by
      have h := borweinCubicA_cube_mul ℤ
      change a ^ 3 * f₁ ^ 3 * f₃ ^ 3 = f₁ ^ 12 + 27 * X * f₃ ^ 12 at h
      rw [show a ^ 3 * f₁ ^ 3 * f₃ ^ 3 = f₁ ^ 3 * (a * f₃) ^ 3 by ring, ha₃] at h
      linear_combination -h
    have hcgt := congrArg (f₃ ^ 4 * ·) (constantTermZ_thetaZ_pow_nine_CGT ℤ)
    change f₃ ^ 4 * (f₁ ^ 3 * constantTermZ (thetaZ ℤ ^ 9)) =
        f₃ ^ 4 * (f₁ ^ 3 * a ^ 3 * a₃ + 54 * X * a * f₃ ^ 9 + 162 * X ^ 2 * f₃ ^ 8 * f₉ ^ 3)
      at hcgt
    have hlhs : f₃ ^ 4 * (f₁ ^ 3 * constantTermZ (thetaZ ℤ ^ 9)) =
        f₁ ^ 3 * (f₃ ^ 4 * constantTermZ (thetaZ ℤ ^ 9)) := by ring
    have hrhs : f₃ ^ 4 * (f₁ ^ 3 * a ^ 3 * a₃ + 54 * X * a * f₃ ^ 9 +
          162 * X ^ 2 * f₃ ^ 8 * f₉ ^ 3) =
        f₁ ^ 3 * (f₁ ^ 3 + 9 * Y) ^ 3 * (f₁ ^ 3 + 3 * Y) +
          X * f₃ ^ 12 * (54 * (f₁ ^ 3 + 9 * Y) + 162 * Y) := by
      calc f₃ ^ 4 * (f₁ ^ 3 * a ^ 3 * a₃ + 54 * X * a * f₃ ^ 9 +
              162 * X ^ 2 * f₃ ^ 8 * f₉ ^ 3)
          = f₁ ^ 3 * (a * f₃) ^ 3 * (a₃ * f₃) + 54 * X * (a * f₃) * f₃ ^ 12 +
              162 * X * f₃ ^ 12 * Y := by dsimp only [Y]; ring
        _ = f₁ ^ 3 * (f₁ ^ 3 + 9 * Y) ^ 3 * (f₁ ^ 3 + 3 * Y) +
              X * f₃ ^ 12 * (54 * (f₁ ^ 3 + 9 * Y) + 162 * Y) := by rw [ha₃, ha₃']; ring
    rw [hlhs, hrhs] at hcgt
    refine mul_left_cancel₀ hf₁_nz ?_
    calc f₁ ^ 3 * (f₃ ^ 4 * constantTermZ (thetaZ ℤ ^ 9))
        = f₁ ^ 3 * (f₁ ^ 3 + 9 * Y) ^ 3 * (f₁ ^ 3 + 3 * Y) +
            X * f₃ ^ 12 * (54 * (f₁ ^ 3 + 9 * Y) + 162 * Y) := hcgt
      _ = f₁ ^ 3 * (324 * X * f₃ ^ 12 + 19683 * X ^ 4 * f₉ ^ 12 -
            240 * X * f₁ ^ 9 * f₉ ^ 3 - 1458 * X ^ 2 * f₁ ^ 6 * f₉ ^ 6 + f₁ ^ 12) := by
          dsimp only [Y]
          linear_combination (-10 * f₁ ^ 3 + 24 * X * f₉ ^ 3) * h_borwein
  have hmap := congrArg (map (Int.castRingHom R)) hint
  rw [map_mul, map_pow, map_expand, map_pentagonalSeries_fn, ← coeffZ_map, map_pow, map_thetaZ,
    map_add, map_sub, map_sub, map_add, map_mul, map_mul, map_ofNat, map_X, map_pow, map_expand,
    map_pentagonalSeries_fn, map_mul, map_mul, map_ofNat, map_pow, map_X, map_pow, map_expand,
    map_pentagonalSeries_fn, map_mul, map_mul, map_mul, map_ofNat, map_X, map_pow,
    map_pentagonalSeries_fn, map_pow, map_expand, map_pentagonalSeries_fn, map_mul, map_mul,
    map_mul, map_ofNat, map_pow, map_X, map_pow, map_pentagonalSeries_fn, map_pow, map_expand,
    map_pentagonalSeries_fn, map_pow, map_pentagonalSeries_fn] at hmap
  exact hmap

/-- Chan--Wang--Yang exact formula for $\mathrm{C}\Phi_9(q)$ over any commutative ring $R$. -/
theorem CPhi_nine_eq_CWY (R : Type*) [CommRing R] :
    CPhi R 9 =
      324 * X * etaFactor R 3 ^ 8 * invEtaFactor R 1 ^ 9 +
        19683 * X ^ 4 * etaFactor R 9 ^ 12 * invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 -
        240 * X * etaFactor R 9 ^ 3 * invEtaFactor R 3 ^ 4 -
        1458 * X ^ 2 * etaFactor R 9 ^ 6 * invEtaFactor R 1 ^ 3 * invEtaFactor R 3 ^ 4 +
        etaFactor R 1 ^ 3 * invEtaFactor R 3 ^ 4 := by
  have hcphi : CPhi R 9 = invEtaFactor R 1 ^ 9 * constantTermZ (thetaZ R ^ 9) := by
    rw [CPhi_eq_constantTermZ_jSeries_pow, jSeries_def, mul_pow, ← map_pow]
    change laurentCoeffZ 0 (map LaurentPolynomial.C (invEtaFactor R 1 ^ 9) * thetaZ R ^ 9) = _
    rw [coeffZ_map_C_mul]
  have h1 : etaFactor R 1 * invEtaFactor R 1 = 1 := etaFactor_mul_invEtaFactor 1
  have h3 : etaFactor R 3 * invEtaFactor R 3 = 1 := etaFactor_mul_invEtaFactor 3
  have hc := congrArg (fun t ↦ invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 * t)
    (constantTermZ_thetaZ_pow_nine_CWY R)
  rw [← etaFactor_eq_expand (R := R) (NeZero.ne 3),
    ← etaFactor_eq_expand (R := R) (NeZero.ne 9), ← etaFactor_one (R := R)] at hc
  have hlhs : invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 *
      (etaFactor R 3 ^ 4 * constantTermZ (thetaZ R ^ 9)) = CPhi R 9 := by
    calc invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 *
          (etaFactor R 3 ^ 4 * constantTermZ (thetaZ R ^ 9))
        = (etaFactor R 3 * invEtaFactor R 3) ^ 4 *
            (invEtaFactor R 1 ^ 9 * constantTermZ (thetaZ R ^ 9)) := by ring
      _ = CPhi R 9 := by rw [h3, one_pow, one_mul, hcphi]
  rw [hlhs] at hc
  calc CPhi R 9
      = invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 *
          (324 * X * etaFactor R 3 ^ 12 + 19683 * X ^ 4 * etaFactor R 9 ^ 12 -
            240 * X * etaFactor R 1 ^ 9 * etaFactor R 9 ^ 3 -
            1458 * X ^ 2 * etaFactor R 1 ^ 6 * etaFactor R 9 ^ 6 + etaFactor R 1 ^ 12) := hc
    _ = 324 * X * etaFactor R 3 ^ 8 * (etaFactor R 3 * invEtaFactor R 3) ^ 4 *
          invEtaFactor R 1 ^ 9 +
          19683 * X ^ 4 * etaFactor R 9 ^ 12 * invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 -
          240 * X * etaFactor R 9 ^ 3 * (etaFactor R 1 * invEtaFactor R 1) ^ 9 *
            invEtaFactor R 3 ^ 4 -
          1458 * X ^ 2 * etaFactor R 9 ^ 6 * (etaFactor R 1 * invEtaFactor R 1) ^ 6 *
            invEtaFactor R 1 ^ 3 * invEtaFactor R 3 ^ 4 +
          (etaFactor R 1 * invEtaFactor R 1) ^ 9 * etaFactor R 1 ^ 3 *
            invEtaFactor R 3 ^ 4 := by ring
    _ = _ := by rw [h1, h3, one_pow]; ring

end CPhiNine

end PowerSeries
