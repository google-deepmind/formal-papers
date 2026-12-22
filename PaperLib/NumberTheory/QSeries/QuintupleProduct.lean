module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Shifted Jacobi Triple Product and Watson's Quintuple Product Identity

This module establishes the shifted Jacobi triple product identity and Watson's quintuple product
identity in formal power series rings `R⟦X⟧` under `PowerSeries.WithPiTopology` over arbitrary
Hausdorff topological commutative rings `R`, together with specializations to Laurent polynomial
coefficient rings `(LaurentPolynomial S)⟦X⟧` at the canonical unit `T = LaurentPolynomial.T 1`:

1. **Shifted Jacobi Triple Product** (`PowerSeries.shiftedJacobiTerm`,
   `PowerSeries.hasSum_shiftedJacobiTerm`, `PowerSeries.hasProd_shifted_jacobi_triple_product`,
   `PowerSeries.shifted_jacobi_triple_product`,
   `PowerSeries.shifted_jacobi_triple_product_laurent`).
2. **Watson's Quintuple Product Identity** (`PowerSeries.quintupleTerm`,
   `PowerSeries.hasSum_quintupleTerm`, `PowerSeries.hasProd_quintupleProduct`,
   `PowerSeries.quintupleProduct`, `PowerSeries.quintupleProduct_laurent`) via the
   Carlitz--Subbarao product of two Jacobi triple products and residue-class shear cancellation
   modulo $3$, plus low-degree Laurent coefficient witnesses
   (`PowerSeries.coeff_zero_quintupleProduct_laurent_X`,
   `PowerSeries.coeff_one_quintupleProduct_laurent_X`).

## Main declarations

* `PowerSeries.shiftedJacobiTerm`, `PowerSeries.shiftedJacobiTerm_eq_jacobiTerm`,
  `PowerSeries.hasSum_shiftedJacobiTerm`, `PowerSeries.summable_shiftedJacobiTerm`,
  `PowerSeries.coeff_tsum_shiftedJacobiTerm`,
  `PowerSeries.hasProd_shifted_jacobi_triple_product`,
  `PowerSeries.shifted_jacobi_triple_product`,
  `PowerSeries.shifted_jacobi_triple_product_laurent`.
* `PowerSeries.quintupleTerm`, `PowerSeries.hasSum_quintupleTerm`,
  `PowerSeries.summable_quintupleTerm`, `PowerSeries.coeff_tsum_quintupleTerm`,
  `PowerSeries.hasProd_quintupleProduct`, `PowerSeries.quintupleProduct`,
  `PowerSeries.quintupleProduct_laurent`, `PowerSeries.coeff_zero_quintupleProduct_laurent_X`,
  `PowerSeries.coeff_one_quintupleProduct_laurent_X`.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Shifted Jacobi Triple Product -/

section ShiftedJacobiHelpers
variable {R : Type*} [CommRing R]

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

private lemma tri_eq_tri_pred_add (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  rcases n with _ | m
  · rfl
  · refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add 2, two_mul_tri_nat (m + 1), two_mul_tri_pred_nat (m + 1), Nat.add_sub_cancel]
    ring

private lemma tri_succ_eq_tri_add (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add 2, two_mul_tri_nat n, show n + 2 = (n + 1) + 1 from rfl, two_mul_tri_nat (n + 1)]
  ring

private lemma tri_add_tri_pred_eq_sq (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  rw [tri_eq_tri_pred_add]; rcases n with _ | m
  · rfl
  · refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add 2, Nat.mul_add 2, two_mul_tri_pred_nat (m + 1), Nat.add_sub_cancel]; ring

private lemma tri_add_tri_succ_eq_sq (n : ℕ) :
    n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by
  rw [tri_succ_eq_tri_add]; refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add 2, Nat.mul_add 2, two_mul_tri_nat n]; ring

private lemma two_mul_int_tri (k : ℤ) : 2 * ((k * (k + 1) / 2).natAbs : ℤ) = k * (k + 1) := by
  have hnn : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg
    (by rcases le_or_gt 0 k with h | h <;> [exact mul_nonneg h (by omega);
        exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]) (by decide)
  rw [Int.ofNat_natAbs_of_nonneg hnn]; refine Int.two_mul_ediv_two_of_even ?_
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma natAbs_tri_ofNat (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) + 1) / 2).natAbs = n * (n + 1) / 2 := by
  have h1 := two_mul_int_tri (n : ℤ)
  have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat n
  omega

private lemma natAbs_tri_negSucc (n : ℕ) :
    (Int.negSucc n * (Int.negSucc n + 1) / 2).natAbs = n * (n + 1) / 2 := by
  have h1 := two_mul_int_tri (Int.negSucc n)
  have hcast : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat n
  have h2 : (2 : ℤ) * ((Int.negSucc n * (Int.negSucc n + 1) / 2).natAbs : ℤ) =
      2 * ((n * (n + 1) / 2 : ℕ) : ℤ) := by rw [h1, Int.negSucc_eq]; linarith
  omega

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one (q : R⟦X⟧) {M N j : ℕ}
    (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have hdvd1 : ∀ (a : R⟦X⟧) (d : ℕ), a ∣ qPochhammer a q d - 1 := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
        (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
      exact dvd_sub ih (dvd_mul_right a _)
  have hself : ∀ {m : ℕ}, M ≤ m → q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M :=
    fun {m} hMm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
      rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
      exact dvd_mul_of_dvd_right (hdvd1 (q ^ (M + 1)) d) _
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (hself hMN) _)
    (dvd_mul_of_dvd_right (hself (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (hself hMj) _)) (dvd_mul_of_dvd_right (hself hMj') _)

/-- The $k$-th shifted Jacobi triple-product summand $u^k q^{k(k+1)/2}$ in `R⟦X⟧`. -/
noncomputable def shiftedJacobiTerm (u : Rˣ) (q : R⟦X⟧) (k : ℤ) : R⟦X⟧ :=
  C ((u ^ k : Rˣ) : R) * q ^ (k * (k + 1) / 2).natAbs

lemma shiftedJacobiTerm_def (u : Rˣ) (q : R⟦X⟧) (k : ℤ) :
    shiftedJacobiTerm u q k = C ((u ^ k : Rˣ) : R) * q ^ (k * (k + 1) / 2).natAbs := rfl

@[simp, grind =] lemma shiftedJacobiTerm_zero (u : Rˣ) (q : R⟦X⟧) :
    shiftedJacobiTerm u q 0 = 1 := by simp [shiftedJacobiTerm_def]

@[simp, grind =] lemma shiftedJacobiTerm_neg_one (u : Rˣ) (q : R⟦X⟧) :
    shiftedJacobiTerm u q (-1) = C ((u⁻¹ : Rˣ) : R) := by simp [shiftedJacobiTerm_def]

lemma shiftedJacobiTerm_natCast (u : Rˣ) (q : R⟦X⟧) (n : ℕ) :
    shiftedJacobiTerm u q (n : ℤ) = C ((u : R) ^ n) * q ^ (n * (n + 1) / 2) := by
  rw [shiftedJacobiTerm_def, zpow_natCast, Units.val_pow_eq_pow_val, natAbs_tri_ofNat]

lemma shiftedJacobiTerm_negSucc (u : Rˣ) (q : R⟦X⟧) (n : ℕ) :
    shiftedJacobiTerm u q (Int.negSucc n) =
      C (((u⁻¹ : Rˣ) : R) ^ (n + 1)) * q ^ (n * (n + 1) / 2) := by
  rw [shiftedJacobiTerm_def, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, natAbs_tri_negSucc]

/-- Identification of `shiftedJacobiTerm u q k` with `QAnalogue.jacobiTerm (C u * q) (C u⁻¹) k`. -/
theorem shiftedJacobiTerm_eq_jacobiTerm (u : Rˣ) (q : R⟦X⟧) (k : ℤ) :
    shiftedJacobiTerm u q k = jacobiTerm (C (u : R) * q) (C ((u⁻¹ : Rˣ) : R)) k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, shiftedJacobiTerm_natCast, jacobiTerm_natCast, mul_pow]
    have hu : (C (u : R) : R⟦X⟧) ^ (n * (n + 1) / 2) *
        (C ((u⁻¹ : Rˣ) : R)) ^ (n * (n - 1) / 2) = C ((u : R) ^ n) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1
      conv_lhs => rw [tri_eq_tri_pred_add n, pow_add]
      rw [mul_right_comm, ← mul_pow, u.mul_inv, one_pow, one_mul]
    rw [← hu]; ring
  | negSucc n =>
    rw [shiftedJacobiTerm_negSucc, jacobiTerm_negSucc, mul_pow]
    have hu : (C (u : R) : R⟦X⟧) ^ (n * (n + 1) / 2) *
        (C ((u⁻¹ : Rˣ) : R)) ^ ((n + 1) * (n + 2) / 2) = C (((u⁻¹ : Rˣ) : R) ^ (n + 1)) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1
      conv_lhs => rw [tri_succ_eq_tri_add n, pow_add]
      rw [← mul_assoc, ← mul_pow, u.mul_inv, one_pow, one_mul]
    rw [← hu]; ring

lemma map_shiftedJacobiTerm {S : Type*} [CommRing S] (φ : R →+* S) (u : Rˣ) (q : R⟦X⟧) (k : ℤ) :
    map φ (shiftedJacobiTerm u q k) =
      shiftedJacobiTerm (Units.map φ.toMonoidHom u) (map φ q) k := by
  rw [shiftedJacobiTerm_def, shiftedJacobiTerm_def, map_mul, map_C, map_pow]
  congr 2; rw [← map_zpow (Units.map φ.toMonoidHom) u k]; rfl

private lemma X_pow_succ_dvd_shiftedJacobiTerm_of_notMem (u : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) {n : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(n : ℤ) - 1) n) :
    X ^ (n + 1) ∣ shiftedJacobiTerm u q k := by
  rw [shiftedJacobiTerm_def]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) ?_).trans
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) _
  rw [Finset.mem_Icc] at hk; have h2 := two_mul_int_tri k
  have hle : (2 * (n + 1) : ℤ) ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h0 | h0
    · have : (n : ℤ) + 1 ≤ k := by omega
      nlinarith
    · have : k ≤ -(n : ℤ) - 2 := by omega
      nlinarith
  omega

private lemma coeff_finite_shifted_triple_product (u : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n ((∏ i ∈ Finset.range (2 * n + 2), (1 - q ^ (i + 1))) *
        (∏ i ∈ Finset.range (2 * n + 2), (1 + C (u : R) * q ^ (i + 1))) *
        (∏ i ∈ Finset.range (2 * n + 2), (1 + C ((u⁻¹ : Rˣ) : R) * q ^ i))) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n, shiftedJacobiTerm u q k) := by
  set a : R⟦X⟧ := C (u : R) * q; set b : R⟦X⟧ := C ((u⁻¹ : Rˣ) : R); set N : ℕ := 2 * n + 2
  have hab : a * b = q := by
    dsimp only [a, b]; rw [mul_right_comm, ← map_mul, u.mul_inv, map_one, one_mul]
  have hdvd : X ^ (n + 1) ∣
      (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 + C (u : R) * q ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 + C ((u⁻¹ : Rˣ) : R) * q ^ i)) -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, shiftedJacobiTerm u q k := by
    have hj := prod_one_add_mul_one_add_eq_sum_Icc a b N; rw [hab] at hj
    have ha_rew : (∏ i ∈ Finset.range N, (1 + C (u : R) * q ^ (i + 1))) =
        ∏ i ∈ Finset.range N, (1 + a * q ^ i) :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp only [a]; rw [pow_succ']; ring
    rw [ha_rew, mul_assoc, ← Finset.prod_mul_distrib, ← qPochhammer_self_eq_prod_range, hj,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [← shiftedJacobiTerm_eq_jacobiTerm, ← mul_assoc, ← sub_one_mul]
    by_cases hkn : k ∈ Finset.Icc (-(n : ℤ) - 1) n
    · set j : ℕ := (N + k).toNat
      have hk_mem := Finset.mem_Icc.mp hkn
      have hdvd_X := (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) (n + 1)).trans
        (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one q (by omega : n ≤ N)
          (by omega : n ≤ j) (by omega : n ≤ 2 * N - j) (by omega : j ≤ 2 * N))
      have hcc : ∀ m : ℕ, constantCoeff (qPochhammer q q m) = 1 := fun m ↦ by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq]
      obtain ⟨v, hv⟩ : IsUnit (qPochhammer q q j * qPochhammer q q (2 * N - j)) := by
        rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hv] at hdvd_X
      have hdiff : X ^ (n + 1) ∣ qPochhammer q q N * qBinom q (2 * N) j - 1 := by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (v⁻¹ : (R⟦X⟧)ˣ).val
      exact dvd_mul_of_dvd_left hdiff _
    · exact dvd_mul_of_dvd_right (X_pow_succ_dvd_shiftedJacobiTerm_of_notMem u hq hkn) _
  rw [coeff_eq_of_X_pow_dvd_sub hdvd, map_sum, map_sum]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    X_pow_dvd_iff.mp (X_pow_succ_dvd_shiftedJacobiTerm_of_notMem u hq hk) n
      (Nat.lt_succ_self n)).symm

private lemma dvd_one_add_mul_pow_ge (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0)
    (a b : ℕ) {d i : ℕ} (hi : d + 1 ≤ a * i + b) :
    X ^ (d + 1) ∣ (1 + c * q ^ (a * i + b)) - 1 := by
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) c

private lemma dvd_one_sub_mul_pow_ge (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0)
    (a b : ℕ) {d i : ℕ} (hi : d + 1 ≤ a * i + b) :
    X ^ (d + 1) ∣ (1 - c * q ^ (a * i + b)) - 1 := by
  simpa only [neg_mul, ← sub_eq_add_neg] using dvd_one_add_mul_pow_ge (-c) hq a b hi

private lemma mul_sub_one_dvd {u v : R⟦X⟧} {d : ℕ}
    (hu : X ^ (d + 1) ∣ u - 1) (hv : X ^ (d + 1) ∣ v - 1) : X ^ (d + 1) ∣ u * v - 1 := by
  rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

end ShiftedJacobiHelpers

section ShiftedJacobiTopological
variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Coefficientwise convergence of $\sum_{k \in \mathbb{Z}} u^k q^{k(k+1)/2}$ when
`constantCoeff q = 0`. -/
theorem hasSum_shiftedJacobiTerm (u : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasSum (shiftedJacobiTerm u q)
      (mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n, shiftedJacobiTerm u q k)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    X_pow_dvd_iff.mp (X_pow_succ_dvd_shiftedJacobiTerm_of_notMem u hq hk) n (Nat.lt_succ_self n)

/-- Summability of `shiftedJacobiTerm u q` over $\mathbb{Z}$ when `constantCoeff q = 0`. -/
theorem summable_shiftedJacobiTerm (u : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    Summable (shiftedJacobiTerm u q) := (hasSum_shiftedJacobiTerm u hq).summable

/-- Finite-cutoff coefficient formula for $\sum'_{k \in \mathbb{Z}} u^k q^{k(k+1)/2}$. -/
theorem coeff_tsum_shiftedJacobiTerm [T2Space R] (u : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (∑' k : ℤ, shiftedJacobiTerm u q k) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) n, shiftedJacobiTerm u q k) := by
  rw [(hasSum_shiftedJacobiTerm u hq).tsum_eq, coeff_mk]

/-- **Shifted Jacobi Triple Product Identity (single-product form)** in `R⟦X⟧` under
`PowerSeries.WithPiTopology` over any commutative ring `R` with a Hausdorff topology. -/
theorem hasProd_shifted_jacobi_triple_product [T2Space R] (u : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    HasProd
      (fun n : ℕ ↦ (1 - q ^ (n + 1)) * (1 + C (u : R) * q ^ (n + 1)) *
        (1 + C ((u⁻¹ : Rˣ) : R) * q ^ n))
      (∑' k : ℤ, C ((u ^ k : Rˣ) : R) * q ^ (k * (k + 1) / 2).natAbs) := by
  set g : ℕ → R⟦X⟧ := fun i ↦ (1 - q ^ (i + 1)) * (1 + C (u : R) * q ^ (i + 1)) *
    (1 + C ((u⁻¹ : Rˣ) : R) * q ^ i)
  have hg_dvd : ∀ n i, i ∉ Finset.range (2 * n + 2) → X ^ (n + 1) ∣ g i - 1 := fun n i hi ↦ by
    have hle : 2 * n + 2 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    have hd0 := dvd_one_sub_mul_pow_ge 1 hq 1 1 (d := n) (i := i) (by omega)
    have hd1 := dvd_one_add_mul_pow_ge (C (u : R)) hq 1 1 (d := n) (i := i) (by omega)
    have hd2 := dvd_one_add_mul_pow_ge (C ((u⁻¹ : Rˣ) : R)) hq 1 0 (d := n) (i := i) (by omega)
    rw [one_mul, one_mul] at hd0; rw [one_mul] at hd1; rw [one_mul, add_zero] at hd2
    exact mul_sub_one_dvd (mul_sub_one_dvd hd0 hd1) hd2
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (2 * n + 2))
    hg_dvd
  have hlim : (mk fun n ↦ coeff n (∏ i ∈ Finset.range (2 * n + 2), g i)) =
      ∑' k : ℤ, C ((u ^ k : Rˣ) : R) * q ^ (k * (k + 1) / 2).natAbs := by
    change _ = ∑' k : ℤ, shiftedJacobiTerm u q k
    ext n; rw [coeff_mk, coeff_tsum_shiftedJacobiTerm u hq]
    simpa only [g, Finset.prod_mul_distrib] using coeff_finite_shifted_triple_product u hq n
  rwa [hlim] at hprod

/-- **Shifted Jacobi Triple Product Identity** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over
any commutative ring `R` equipped with a Hausdorff topology. -/
theorem shifted_jacobi_triple_product [T2Space R] (u : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + C (u : R) * q ^ (n + 1))) *
        (∏' n : ℕ, (1 + C ((u⁻¹ : Rˣ) : R) * q ^ n)) =
      ∑' k : ℤ, C ((u ^ k : Rˣ) : R) * q ^ (k * (k + 1) / 2).natAbs := by
  have hd0 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - q ^ (i + 1)) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by simpa using dvd_one_sub_mul_pow_ge 1 hq 1 1 (by omega)⟩
  have hd1 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + C (u : R) * q ^ (i + 1)) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by simpa using dvd_one_add_mul_pow_ge (C (u : R)) hq 1 1 (by omega)⟩
  have hd2 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + C ((u⁻¹ : Rˣ) : R) * q ^ i) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      simpa using dvd_one_add_mul_pow_ge (C ((u⁻¹ : Rˣ) : R)) hq 1 0 (by omega)⟩
  have hd01 : ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣ (1 - q ^ (i + 1)) * (1 + C (u : R) * q ^ (i + 1)) - 1 := fun d ↦ by
    obtain ⟨B0, h0⟩ := hd0 d; obtain ⟨B1, h1⟩ := hd1 d
    exact ⟨max B0 B1, fun i hi ↦
      mul_sub_one_dvd (h0 i (le_of_max_le_left hi)) (h1 i (le_of_max_le_right hi))⟩
  rw [tprod_mul_tprod hd0 hd1, tprod_mul_tprod hd01 hd2]
  exact (hasProd_shifted_jacobi_triple_product u hq).tprod_eq

end ShiftedJacobiTopological

section ShiftedJacobiLaurent

private noncomputable def laurentUnitT (S : Type*) [CommSemiring S] : (LaurentPolynomial S)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

@[simp] private lemma laurentUnitT_val {S : Type*} [CommSemiring S] :
    ((laurentUnitT S : (LaurentPolynomial S)ˣ) : LaurentPolynomial S) =
      LaurentPolynomial.T 1 := rfl

@[simp] private lemma laurentUnitT_inv_val {S : Type*} [CommSemiring S] :
    (((laurentUnitT S)⁻¹ : (LaurentPolynomial S)ˣ) : LaurentPolynomial S) =
      LaurentPolynomial.T (-1) := rfl

private lemma laurentUnitT_zpow {S : Type*} [CommRing S] (k : ℤ) :
    (((laurentUnitT S) ^ k : (LaurentPolynomial S)ˣ) : LaurentPolynomial S) =
      LaurentPolynomial.T k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, laurentUnitT_val,
      LaurentPolynomial.T_pow, mul_one]
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, laurentUnitT_inv_val,
      LaurentPolynomial.T_pow]
    congr 1; rw [Int.negSucc_eq]; push_cast; ring

/-- Specialization of `PowerSeries.shifted_jacobi_triple_product` to `LaurentPolynomial S` at the
canonical unit `T = LaurentPolynomial.T 1` (including `S = ℤ`). -/
theorem shifted_jacobi_triple_product_laurent (S : Type*) [CommRing S]
    [TopologicalSpace (LaurentPolynomial S)] [T2Space (LaurentPolynomial S)]
    {q : (LaurentPolynomial S)⟦X⟧} (hq : constantCoeff q = 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + C (LaurentPolynomial.T 1) * q ^ (n + 1))) *
        (∏' n : ℕ, (1 + C (LaurentPolynomial.T (-1)) * q ^ n)) =
      ∑' k : ℤ, C (LaurentPolynomial.T k) * q ^ (k * (k + 1) / 2).natAbs := by
  have h := shifted_jacobi_triple_product (laurentUnitT S) hq
  rw [laurentUnitT_val, laurentUnitT_inv_val] at h
  exact h.trans (tsum_congr fun k ↦ by rw [laurentUnitT_zpow])

end ShiftedJacobiLaurent

/-! ### Part 2: Watson's Quintuple Product Identity -/

section QuintupleHelpers
variable {R : Type*} [CommRing R]

private lemma negOnePow_cast_eq_pow (k : ℤ) :
    ((k.negOnePow : ℤ) : R) = (-1 : R) ^ k.natAbs := by
  rw [Int.coe_negOnePow]

private lemma natAbs_pentagonal_neg (k : ℤ) :
    (k * (3 * k + 1) / 2).natAbs = pentagonal (-k) := by
  have h2 := two_mul_natCast_pentagonal_neg k
  rw [show k * (3 * k + 1) / 2 = (pentagonal (-k) : ℤ) by
    rw [← h2, Int.mul_ediv_cancel_left _ (by decide)], Int.natAbs_natCast]

private lemma le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h2 := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with hk | hk
  · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rcases eq_or_lt_of_le hk with rfl | hpos
    · simp
    · have : 2 * k ≤ k * (3 * k - 1) := by nlinarith
      omega
  · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk.le
    have : 2 * (-k) ≤ k * (3 * k - 1) := by nlinarith
    omega

/-- The $k$-th Watson quintuple-product summand $(z^{3k} - z^{-3k - 1}) q^{k(3k+1)/2}$ in `R⟦X⟧`.
-/
noncomputable def quintupleTerm (z : Rˣ) (q : R⟦X⟧) (k : ℤ) : R⟦X⟧ :=
  C (((z ^ (3 * k) : Rˣ) : R) - ((z ^ (-3 * k - 1) : Rˣ) : R)) *
    q ^ (k * (3 * k + 1) / 2).natAbs

lemma quintupleTerm_def (z : Rˣ) (q : R⟦X⟧) (k : ℤ) :
    quintupleTerm z q k =
      C (((z ^ (3 * k) : Rˣ) : R) - ((z ^ (-3 * k - 1) : Rˣ) : R)) *
        q ^ (k * (3 * k + 1) / 2).natAbs := rfl

@[simp, grind =] lemma quintupleTerm_zero (z : Rˣ) (q : R⟦X⟧) :
    quintupleTerm z q 0 = C (1 - ((z⁻¹ : Rˣ) : R)) := by simp [quintupleTerm_def]

lemma map_quintupleTerm {S : Type*} [CommRing S] (φ : R →+* S) (z : Rˣ) (q : R⟦X⟧) (k : ℤ) :
    map φ (quintupleTerm z q k) = quintupleTerm (Units.map φ.toMonoidHom z) (map φ q) k := by
  rw [quintupleTerm_def, quintupleTerm_def, map_mul, map_C, map_sub, map_pow]; congr 3
  · rw [← map_zpow (Units.map φ.toMonoidHom) z (3 * k)]; rfl
  · rw [← map_zpow (Units.map φ.toMonoidHom) z (-3 * k - 1)]; rfl

private lemma X_pow_succ_dvd_quintupleTerm_of_notMem (z : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) {n : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(n : ℤ)) n) :
    X ^ (n + 1) ∣ quintupleTerm z q k := by
  rw [quintupleTerm_def, natAbs_pentagonal_neg]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) ?_).trans
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) _
  rw [Finset.mem_Icc] at hk; have hle := le_pentagonal (-k); rw [Int.natAbs_neg] at hle; omega

private def modThreeShearEquiv : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (Sum.inl (k, s)) => (k - 2 * s, k + s)
    | Sum.inl (Sum.inr (k, s)) => (-k - 1 + 2 * s, -k - s)
    | Sum.inr (k, s) => (k + 1 - 2 * s, k + s)
  invFun p :=
    let N := p.1 + 2 * p.2
    if N % 3 = 0 then Sum.inl (Sum.inl (N / 3, p.2 - N / 3))
    else if N % 3 = 2 then
      let k := (-N - 1) / 3; Sum.inl (Sum.inr (k, -k - p.2))
    else Sum.inr ((N - 1) / 3, p.2 - (N - 1) / 3)
  left_inv x := by
    rcases x with (⟨⟨k, s⟩ | ⟨k, s⟩⟩ | ⟨k, s⟩) <;> dsimp only
    · simp only [show (k - 2 * s + 2 * (k + s)) % 3 = 0 by omega, ↓reduceIte,
        show (k - 2 * s + 2 * (k + s)) / 3 = k by omega, add_sub_cancel_left]
    · simp only [show (-k - 1 + 2 * s + 2 * (-k - s)) % 3 = 2 by omega, show (2 : ℤ) ≠ 0 by decide,
        ↓reduceIte, show (-(-k - 1 + 2 * s + 2 * (-k - s)) - 1) / 3 = k by omega,
        Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and]; omega
    · simp only [show ¬ ((k + 1 - 2 * s + 2 * (k + s)) % 3 = 0) by omega,
        show ¬ ((k + 1 - 2 * s + 2 * (k + s)) % 3 = 2) by omega, ↓reduceIte,
        show (k + 1 - 2 * s + 2 * (k + s) - 1) / 3 = k by omega, add_sub_cancel_left]
  right_inv p := by rcases p with ⟨m, r⟩; dsimp only; split_ifs <;> ext <;> dsimp only <;> omega

@[simp] private lemma modThreeShearEquiv_inl_inl (x : ℤ × ℤ) :
    modThreeShearEquiv (Sum.inl (Sum.inl x)) = (x.1 - 2 * x.2, x.1 + x.2) := rfl

@[simp] private lemma modThreeShearEquiv_inl_inr (x : ℤ × ℤ) :
    modThreeShearEquiv (Sum.inl (Sum.inr x)) = (-x.1 - 1 + 2 * x.2, -x.1 - x.2) := rfl

@[simp] private lemma modThreeShearEquiv_inr (x : ℤ × ℤ) :
    modThreeShearEquiv (Sum.inr x) = (x.1 + 1 - 2 * x.2, x.1 + x.2) := rfl

private lemma neg_unit_zpow_val (z : Rˣ) (m : ℤ) :
    (((-z : Rˣ) ^ m : Rˣ) : R) = ((m.negOnePow : ℤ) : R) * ((z ^ m : Rˣ) : R) := by
  rw [show (-z : Rˣ) = (-1 : Rˣ) * z by simp, mul_zpow, Units.val_mul, negOnePow_cast_eq_pow]
  congr 1; cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.natAbs_natCast]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, show (-1 : Rˣ)⁻¹ = -1 by ext; simp, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.natAbs_negSucc, Nat.succ_eq_add_one]

private lemma jacobiTerm_neg_sq_mul (z : Rˣ) (q : R⟦X⟧) (r : ℤ) :
    jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) r =
      C (((r.negOnePow : ℤ) : R) * ((z ^ (2 * r) : Rˣ) : R)) * q ^ (r.natAbs ^ 2) := by
  rw [neg_mul, neg_mul, jacobiTerm_neg_neg, negOnePow_cast_eq_pow]; cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast, mul_pow]
    have hz : (C ((z : R) ^ 2) : R⟦X⟧) ^ (n * (n + 1) / 2) *
        (C (((z⁻¹ : Rˣ) : R) ^ 2)) ^ (n * (n - 1) / 2) = C ((z ^ (2 * (n : ℤ)) : Rˣ) : R) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1
      conv_lhs => rw [tri_eq_tri_pred_add n, pow_add]
      rw [mul_right_comm, ← mul_pow, ← mul_pow, z.mul_inv, one_pow, one_pow, one_mul, ← pow_mul,
        show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hsign : (-1 : R⟦X⟧) ^ n = C ((-1 : R) ^ n) := by simp
    calc (-1 : R⟦X⟧) ^ n * (C ((z : R) ^ 2) ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2) *
          (C (((z⁻¹ : Rˣ) : R) ^ 2) ^ (n * (n - 1) / 2) * q ^ (n * (n - 1) / 2)))
        = (-1 : R⟦X⟧) ^ n * (C ((z : R) ^ 2) ^ (n * (n + 1) / 2) *
            C (((z⁻¹ : Rˣ) : R) ^ 2) ^ (n * (n - 1) / 2)) *
          (q ^ (n * (n + 1) / 2) * q ^ (n * (n - 1) / 2)) := by ring
      _ = _ := by rw [hsign, hz, ← map_mul, ← pow_add, tri_add_tri_pred_eq_sq]
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, jacobiTerm_negSucc, mul_pow]
    have hz : (C ((z : R) ^ 2) : R⟦X⟧) ^ (n * (n + 1) / 2) *
        (C (((z⁻¹ : Rˣ) : R) ^ 2)) ^ ((n + 1) * (n + 2) / 2) =
        C ((z ^ (2 * Int.negSucc n) : Rˣ) : R) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1
      conv_lhs => rw [tri_succ_eq_tri_add n, pow_add]
      rw [← mul_assoc, ← mul_pow, ← mul_pow, z.mul_inv, one_pow, one_pow, one_mul, ← pow_mul,
        show (2 * Int.negSucc n : ℤ) = -((2 * (n + 1) : ℕ) : ℤ) by
          rw [Int.negSucc_eq]; push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have hsign : (-1 : R⟦X⟧) ^ (n + 1) = C ((-1 : R) ^ (n + 1)) := by simp
    calc (-1 : R⟦X⟧) ^ (n + 1) * (C ((z : R) ^ 2) ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2) *
          (C (((z⁻¹ : Rˣ) : R) ^ 2) ^ ((n + 1) * (n + 2) / 2) * q ^ ((n + 1) * (n + 2) / 2)))
        = (-1 : R⟦X⟧) ^ (n + 1) * (C ((z : R) ^ 2) ^ (n * (n + 1) / 2) *
            C (((z⁻¹ : Rˣ) : R) ^ 2) ^ ((n + 1) * (n + 2) / 2)) *
          (q ^ (n * (n + 1) / 2) * q ^ ((n + 1) * (n + 2) / 2)) := by ring
      _ = _ := by rw [hsign, hz, ← map_mul, ← pow_add, tri_add_tri_succ_eq_sq]

private lemma carlitz_prod_term (z : Rˣ) (q : R⟦X⟧) (m r : ℤ) :
    shiftedJacobiTerm (-z) q m *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) r =
      C ((((m + r).negOnePow : ℤ) : R) * ((z ^ (m + 2 * r) : Rˣ) : R)) *
        q ^ ((m * (m + 1) / 2).natAbs + r.natAbs ^ 2) := by
  rw [shiftedJacobiTerm_def, neg_unit_zpow_val, jacobiTerm_neg_sq_mul]
  have hc : (C (((m.negOnePow : ℤ) : R) * ((z ^ m : Rˣ) : R)) : R⟦X⟧) *
      C (((r.negOnePow : ℤ) : R) * ((z ^ (2 * r) : Rˣ) : R)) =
      C ((((m + r).negOnePow : ℤ) : R) * ((z ^ (m + 2 * r) : Rˣ) : R)) := by
    rw [← map_mul]; congr 1
    rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, zpow_add, Units.val_mul]; ring
  rw [pow_add, ← hc]; ring

private lemma natAbs_sq_cast (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  rw [Nat.cast_pow, Int.natAbs_sq]

private lemma carlitz_case_zero (z : Rˣ) (q : R⟦X⟧) (k s : ℤ) :
    shiftedJacobiTerm (-z) q (k - 2 * s) *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) (k + s) =
      (C ((z ^ (3 * k) : Rˣ) : R) * q ^ pentagonal (-k)) *
        (C ((s.negOnePow : ℤ) : R) * (q ^ 2) ^ pentagonal s) := by
  rw [carlitz_prod_term]
  have hm2r : k - 2 * s + 2 * (k + s) = 3 * k := by ring
  have hmr : (k - 2 * s + (k + s)).negOnePow = s.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨k - s, by ring⟩
  have hexp : ((k - 2 * s) * (k - 2 * s + 1) / 2).natAbs + (k + s).natAbs ^ 2 =
      pentagonal (-k) + 2 * pentagonal s := by
    have ht := two_mul_int_tri (k - 2 * s); have hsq := natAbs_sq_cast (k + s)
    have hp1 := two_mul_natCast_pentagonal_neg k; have hp2 := two_mul_natCast_pentagonal s
    have : (2 : ℤ) * ((((k - 2 * s) * (k - 2 * s + 1) / 2).natAbs +
        (k + s).natAbs ^ 2 : ℕ) : ℤ) = 2 * ((pentagonal (-k) + 2 * pentagonal s : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsq]; linarith
    omega
  rw [hm2r, hmr, hexp, pow_add, pow_mul, mul_comm ((s.negOnePow : ℤ) : R), map_mul]; ring

private lemma carlitz_case_two (z : Rˣ) (q : R⟦X⟧) (k s : ℤ) :
    shiftedJacobiTerm (-z) q (-k - 1 + 2 * s) *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) (-k - s) =
      (-C ((z ^ (-3 * k - 1) : Rˣ) : R) * q ^ pentagonal (-k)) *
        (C ((s.negOnePow : ℤ) : R) * (q ^ 2) ^ pentagonal s) := by
  rw [carlitz_prod_term]
  have hm2r : -k - 1 + 2 * s + 2 * (-k - s) = -3 * k - 1 := by ring
  have hmr : (((-k - 1 + 2 * s + (-k - s)).negOnePow : ℤ) : R) = -((s.negOnePow : ℤ) : R) := by
    have hodd : ((-2 * k - 1 : ℤ).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd (-2 * k - 1 : ℤ) ⟨-k - 1, by ring⟩]; rfl
    rw [show -k - 1 + 2 * s + (-k - s) = s + (-2 * k - 1) by ring, Int.negOnePow_add,
      Units.val_mul, hodd]; push_cast; ring
  have hexp : ((-k - 1 + 2 * s) * (-k - 1 + 2 * s + 1) / 2).natAbs + (-k - s).natAbs ^ 2 =
      pentagonal (-k) + 2 * pentagonal s := by
    have ht := two_mul_int_tri (-k - 1 + 2 * s); have hsq := natAbs_sq_cast (-k - s)
    have hp1 := two_mul_natCast_pentagonal_neg k; have hp2 := two_mul_natCast_pentagonal s
    have : (2 : ℤ) * ((((-k - 1 + 2 * s) * (-k - 1 + 2 * s + 1) / 2).natAbs +
        (-k - s).natAbs ^ 2 : ℕ) : ℤ) = 2 * ((pentagonal (-k) + 2 * pentagonal s : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsq]; linarith
    omega
  rw [hm2r, hmr, hexp, pow_add, pow_mul, neg_mul, map_neg, map_mul]; ring

private lemma carlitz_case_one_cancel (z : Rˣ) (q : R⟦X⟧) (k s : ℤ) :
    shiftedJacobiTerm (-z) q (k + 1 - 2 * (1 - s)) *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) (k + (1 - s)) =
      -(shiftedJacobiTerm (-z) q (k + 1 - 2 * s) *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) (k + s)) := by
  rw [carlitz_prod_term, carlitz_prod_term]
  have hm2r : k + 1 - 2 * (1 - s) + 2 * (k + (1 - s)) = k + 1 - 2 * s + 2 * (k + s) := by ring
  have hmr : (((k + 1 - 2 * (1 - s) + (k + (1 - s))).negOnePow : ℤ) : R) =
      -(((k + 1 - 2 * s + (k + s)).negOnePow : ℤ) : R) := by
    have hodd : ((2 * s - 1 : ℤ).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd (2 * s - 1 : ℤ) ⟨s - 1, by ring⟩]; rfl
    rw [show k + 1 - 2 * (1 - s) + (k + (1 - s)) =
        (k + 1 - 2 * s + (k + s)) + (2 * s - 1) by ring,
      Int.negOnePow_add, Units.val_mul, hodd]; push_cast; ring
  have hexp : ((k + 1 - 2 * (1 - s)) * (k + 1 - 2 * (1 - s) + 1) / 2).natAbs +
      (k + (1 - s)).natAbs ^ 2 =
      ((k + 1 - 2 * s) * (k + 1 - 2 * s + 1) / 2).natAbs + (k + s).natAbs ^ 2 := by
    have ht1 := two_mul_int_tri (k + 1 - 2 * (1 - s)); have ht2 := two_mul_int_tri (k + 1 - 2 * s)
    have hsq1 := natAbs_sq_cast (k + (1 - s)); have hsq2 := natAbs_sq_cast (k + s)
    have : (2 : ℤ) * ((((k + 1 - 2 * (1 - s)) * (k + 1 - 2 * (1 - s) + 1) / 2).natAbs +
        (k + (1 - s)).natAbs ^ 2 : ℕ) : ℤ) =
        2 * ((((k + 1 - 2 * s) * (k + 1 - 2 * s + 1) / 2).natAbs +
          (k + s).natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, hsq1, hsq2]; linarith
    omega
  rw [hm2r, hmr, hexp, neg_mul, map_neg, neg_mul]

private lemma finsum_sum_split {α β M : Type*} [AddCommMonoid M] {h : α ⊕ β → M}
    (hf : (Function.support (fun a ↦ h (Sum.inl a))).Finite)
    (hg : (Function.support (fun b ↦ h (Sum.inr b))).Finite) :
    (∑ᶠ x : α ⊕ β, h x) = (∑ᶠ a : α, h (Sum.inl a)) + (∑ᶠ b : β, h (Sum.inr b)) := by
  classical
  set sa := hf.toFinset; set sb := hg.toFinset
  have hsa : Function.support (fun a ↦ h (Sum.inl a)) ⊆ ↑sa := fun a ha ↦ by simp [sa, ha]
  have hsb : Function.support (fun b ↦ h (Sum.inr b)) ⊆ ↑sb := fun b hb ↦ by simp [sb, hb]
  rw [finsum_eq_sum_of_support_subset _ hsa, finsum_eq_sum_of_support_subset _ hsb]
  refine (finsum_eq_sum_of_support_subset h (s := sa.disjSum sb) fun x hx ↦ ?_).trans
    (Finset.sum_disjSum sa sb h)
  rw [Finset.mem_coe, Finset.mem_disjSum]
  rcases x with a | b <;> [exact Or.inl ⟨a, hsa hx, rfl⟩; exact Or.inr ⟨b, hsb hx, rfl⟩]

private lemma finsum_carlitz_eq (z : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) (d : ℕ) :
    (∑ᶠ p : ℤ × ℤ, coeff d (shiftedJacobiTerm (-z) q p.1 *
        jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) p.2)) =
      ∑ᶠ p : ℤ × ℤ, coeff d (quintupleTerm z q p.1 *
        (C ((p.2.negOnePow : ℤ) : R) * (q ^ 2) ^ pentagonal p.2)) := by
  have hq2 : constantCoeff (q ^ 2) = 0 := by rw [map_pow, hq, zero_pow two_ne_zero]
  set f₁ : ℤ → R⟦X⟧ := shiftedJacobiTerm (-z) q
  set f₂ : ℤ → R⟦X⟧ := jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q)
  set g₁ : ℤ → R⟦X⟧ := quintupleTerm z q
  set g₂ : ℤ → R⟦X⟧ := fun s ↦ C ((s.negOnePow : ℤ) : R) * (q ^ 2) ^ pentagonal s
  have hf₁ : ∀ m, m ∉ Finset.Icc (-(d : ℤ) - 1) d → X ^ (d + 1) ∣ f₁ m :=
    fun _ hm ↦ X_pow_succ_dvd_shiftedJacobiTerm_of_notMem (-z) hq hm
  have hf₂ : ∀ r, r ∉ Finset.Icc (-(d : ℤ)) d → X ^ (d + 1) ∣ f₂ r := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr; have hgt : d < r.natAbs := by omega
    dsimp only [f₂]; rw [jacobiTerm_neg_sq_mul]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by nlinarith : d + 1 ≤ r.natAbs ^ 2)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) _
  have hg₂ : ∀ s, s ∉ Finset.Icc (-(d : ℤ)) d → X ^ (d + 1) ∣ g₂ s := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs; have := le_pentagonal s
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ pentagonal s)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq2) _)) _
  set Φ : ℤ × ℤ → R := fun p ↦ coeff d (f₁ p.1 * f₂ p.2)
  change (∑ᶠ p : ℤ × ℤ, Φ p) = ∑ᶠ p : ℤ × ℤ, coeff d (g₁ p.1 * g₂ p.2)
  have hΦ_supp : (Function.support Φ).Finite := by
    refine ((Finset.Icc (-(d : ℤ) - 1) d ×ˢ Finset.Icc (-(d : ℤ)) d).finite_toSet).subset
      fun p hp ↦ ?_
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe]
    by_contra hnot; apply hp
    rcases not_and_or.mp hnot with h1 | h2
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hf₁ p.1 h1) _) d (Nat.lt_succ_self d)
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hf₂ p.2 h2) _) d (Nat.lt_succ_self d)
  rw [← finsum_comp_equiv modThreeShearEquiv]
  have hcomp_supp : (Function.support fun x ↦ Φ (modThreeShearEquiv x)).Finite :=
    hΦ_supp.preimage modThreeShearEquiv.injective.injOn
  have hL_supp : (Function.support fun x : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
      Φ (modThreeShearEquiv (Sum.inl x))).Finite := hcomp_supp.preimage Sum.inl_injective.injOn
  have hR_supp : (Function.support fun x : ℤ × ℤ ↦
      Φ (modThreeShearEquiv (Sum.inr x))).Finite := hcomp_supp.preimage Sum.inr_injective.injOn
  have hLL_supp : (Function.support fun x : ℤ × ℤ ↦
      Φ (modThreeShearEquiv (Sum.inl (Sum.inl x)))).Finite :=
    hL_supp.preimage Sum.inl_injective.injOn
  have hLR_supp : (Function.support fun x : ℤ × ℤ ↦
      Φ (modThreeShearEquiv (Sum.inl (Sum.inr x)))).Finite :=
    hL_supp.preimage Sum.inr_injective.injOn
  rw [finsum_sum_split hL_supp hR_supp, finsum_sum_split hLL_supp hLR_supp]
  have hcancel_one : (∑ᶠ x : ℤ × ℤ, Φ (modThreeShearEquiv (Sum.inr x))) = 0 := by
    set ψ : ℤ × ℤ → R := fun x ↦ Φ (modThreeShearEquiv (Sum.inr x))
    have hψ_inv : ∀ k s : ℤ, ψ (k, 1 - s) = -ψ (k, s) := fun k s ↦ by
      simp only [ψ, modThreeShearEquiv_inr, Φ, f₁, f₂]; rw [carlitz_case_one_cancel, map_neg]
    classical
    set S0 := hR_supp.toFinset
    set B : ℕ := S0.sup fun p ↦ max p.1.natAbs p.2.natAbs
    set M : ℤ := (B : ℤ) + 1
    have hsub : Function.support ψ ⊆ ↑(Finset.Icc (-M) M ×ˢ Finset.Icc (1 - M) M) := by
      intro p hp
      have hpS : p ∈ S0 := by simp [S0, hp]
      have hsup := Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hpS
      have h1 : p.1.natAbs ≤ B := le_trans (le_max_left _ _) hsup
      have h2 : p.2.natAbs ≤ B := le_trans (le_max_right _ _) hsup
      rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
        Finset.mem_Icc, Finset.mem_Icc]
      have ha1 : -(B : ℤ) ≤ p.1 ∧ p.1 ≤ B := by rcases Int.natAbs_eq p.1 with h | h <;> omega
      have ha2 : -(B : ℤ) ≤ p.2 ∧ p.2 ≤ B := by rcases Int.natAbs_eq p.2 with h | h <;> omega
      dsimp only [M]; constructor <;> constructor <;> omega
    rw [finsum_eq_sum_of_support_subset ψ hsub, Finset.sum_product]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hunion : Finset.Icc (1 - M) M = Finset.Icc 1 M ∪ Finset.Icc (1 - M) 0 := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp only [M]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (1 - M) 0) := by
      rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hneg_sum : (∑ s ∈ Finset.Icc (1 - M) 0, ψ (k, s)) = -∑ s ∈ Finset.Icc 1 M, ψ (k, s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun s ↦ 1 - s) (fun s ↦ 1 - s)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) fun s _ ↦ by simpa using hψ_inv k (1 - s)
    rw [hneg_sum, add_neg_cancel]
  rw [hcancel_one, add_zero]
  set Box : Finset (ℤ × ℤ) := Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  have hbox_dvd : ∀ {k s : ℤ} (c : R⟦X⟧), (k, s) ∉ Box →
      coeff d ((c * q ^ pentagonal (-k)) * g₂ s) = 0 := fun {k s} c hnot ↦ by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hk | hs
    · have hle : d + 1 ≤ pentagonal (-k) := by
        have := le_pentagonal (-k); rw [Int.natAbs_neg] at this; omega
      exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((pow_dvd_pow (X : R⟦X⟧) hle).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) _) _)
        d (Nat.lt_succ_self d)
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hg₂ s (by rw [Finset.mem_Icc]; exact hs)) _)
        d (Nat.lt_succ_self d)
  have hsupp0 : Function.support (fun x ↦ Φ (modThreeShearEquiv (Sum.inl (Sum.inl x)))) ⊆ ↑Box := by
    intro ⟨k, s⟩ hx; rw [Finset.mem_coe]; by_contra hnot; apply hx
    simp only [modThreeShearEquiv_inl_inl, Φ, f₁, f₂]; rw [carlitz_case_zero]; exact hbox_dvd _ hnot
  have hsupp2 : Function.support (fun x ↦ Φ (modThreeShearEquiv (Sum.inl (Sum.inr x)))) ⊆ ↑Box := by
    intro ⟨k, s⟩ hx; rw [Finset.mem_coe]; by_contra hnot; apply hx
    simp only [modThreeShearEquiv_inl_inr, Φ, f₁, f₂]; rw [carlitz_case_two]; exact hbox_dvd _ hnot
  have hsupp_rhs : Function.support (fun p : ℤ × ℤ ↦ coeff d (g₁ p.1 * g₂ p.2)) ⊆ ↑Box := by
    intro ⟨k, s⟩ hx; rw [Finset.mem_coe]; by_contra hnot; apply hx
    dsimp only [g₁]; rw [quintupleTerm_def, natAbs_pentagonal_neg]; exact hbox_dvd _ hnot
  rw [finsum_eq_sum_of_support_subset _ hsupp0, finsum_eq_sum_of_support_subset _ hsupp2,
    finsum_eq_sum_of_support_subset _ hsupp_rhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨k, s⟩ _ ↦ ?_
  simp only [modThreeShearEquiv_inl_inl, modThreeShearEquiv_inl_inr, Φ, f₁, f₂, g₁, g₂]
  rw [carlitz_case_zero, carlitz_case_two, ← map_add, ← add_mul, quintupleTerm_def,
    natAbs_pentagonal_neg, map_sub]; congr 2; ring

end QuintupleHelpers

section QuintupleTopological
variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Coefficientwise convergence of $\sum_{k \in \mathbb{Z}} (z^{3k} - z^{-3k - 1}) q^{k(3k+1)/2}$
when `constantCoeff q = 0`. -/
theorem hasSum_quintupleTerm (z : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasSum (quintupleTerm z q)
      (mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, quintupleTerm z q k)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    X_pow_dvd_iff.mp (X_pow_succ_dvd_quintupleTerm_of_notMem z hq hk) n (Nat.lt_succ_self n)

/-- Summability of `quintupleTerm z q` over $\mathbb{Z}$ when `constantCoeff q = 0`. -/
theorem summable_quintupleTerm (z : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    Summable (quintupleTerm z q) := (hasSum_quintupleTerm z hq).summable

/-- Finite-cutoff coefficient formula for
$\sum'_{k \in \mathbb{Z}} \mathrm{quintupleTerm}(z, q, k)$. -/
theorem coeff_tsum_quintupleTerm [T2Space R] (z : Rˣ) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (∑' k : ℤ, quintupleTerm z q k) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, quintupleTerm z q k) := by
  rw [(hasSum_quintupleTerm z hq).tsum_eq, coeff_mk]

private lemma tprod_one_sub_pow_succ_eq_tsum_pentagonal [T2Space R] {Q : R⟦X⟧}
    (hQ : constantCoeff Q = 0) :
    (∏' n : ℕ, (1 - Q ^ (n + 1))) = ∑' s : ℤ, C ((s.negOnePow : ℤ) : R) * Q ^ pentagonal s := by
  have hj := jacobi_triple_product (a := -Q ^ 2) (b := -Q) (by simp [hQ]) (by simp [hQ])
  rw [show (-Q ^ 2 : R⟦X⟧) * (-Q) = Q ^ 3 by ring] at hj
  have hsplit := tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - Q ^ (i + 1)) fun d ↦ ⟨d, fun i hi ↦ by
      simpa using dvd_one_sub_mul_pow_ge 1 hQ 1 1 (by omega)⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hp0 : (∏' n : ℕ, (1 - Q ^ (3 * n + 1))) = ∏' n : ℕ, (1 + (-Q) * (Q ^ 3) ^ n) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
  have hp1 : (∏' n : ℕ, (1 - Q ^ (3 * n + 1 + 1))) = ∏' n : ℕ, (1 + (-Q ^ 2) * (Q ^ 3) ^ n) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 - Q ^ (3 * n + 2 + 1))) = ∏' n : ℕ, (1 - (Q ^ 3) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, show 3 * n + 2 + 1 = 3 * (n + 1) by omega]
  rw [show (∏' i : ℕ, (1 - Q ^ (i + 1))) = (∏' n : ℕ, (1 - (Q ^ 3) ^ (n + 1))) *
      (∏' n : ℕ, (1 + (-Q ^ 2) * (Q ^ 3) ^ n)) * (∏' n : ℕ, (1 + (-Q) * (Q ^ 3) ^ n)) by
      rw [hsplit, hp0, hp1, hp2]; ring, hj, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun s ↦ ?_
  change jacobiTerm (-Q ^ 2) (-Q) (-s) = _; rw [jacobiTerm_neg_neg, negOnePow_cast_eq_pow]
  cases s with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]; rcases n with _ | m
    · simp [pentagonal_def]
    · change (-1 : R⟦X⟧) ^ (m + 1) * jacobiTerm (Q ^ 2) Q (Int.negSucc m) = _
      rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      have h1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        exact_mod_cast two_mul_tri_nat m
      have h2 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
        exact_mod_cast two_mul_tri_nat (m + 1)
      have h3 := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ); rw [Nat.cast_add_one] at h3
      have hexp : 2 * (m * (m + 1) / 2) + (m + 1) * (m + 2) / 2 =
          pentagonal ((m + 1 : ℕ) : ℤ) := by
        have : (2 : ℤ) * ((2 * (m * (m + 1) / 2) + (m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
            2 * (pentagonal ((m + 1 : ℕ) : ℤ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one]; linarith
        omega
      rw [hexp]; simp
  | negSucc n =>
    rw [show -Int.negSucc n = ((n + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; omega, Int.natAbs_natCast,
      jacobiTerm_natCast, ← pow_mul, ← pow_add, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
    have h1 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_nat n
    have h2 : (2 : ℤ) * (((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * ((n : ℤ) + 2) := by exact_mod_cast two_mul_tri_nat (n + 1)
    have h3 : 2 * (pentagonal (Int.negSucc n) : ℤ) = -((n : ℤ) + 1) * (3 * (-(n : ℤ) - 1) - 1) := by
      rw [two_mul_natCast_pentagonal, Int.negSucc_eq]; ring
    have hexp : 2 * ((n + 1) * (n + 1 + 1) / 2) + n * (n + 1) / 2 =
        pentagonal (Int.negSucc n) := by
      have : (2 : ℤ) * ((2 * ((n + 1) * (n + 1 + 1) / 2) + n * (n + 1) / 2 : ℕ) : ℤ) =
          2 * (pentagonal (Int.negSucc n) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
      omega
    rw [hexp, Int.natAbs_negSucc, Nat.succ_eq_add_one]; simp

private lemma coeff_tsum_mul_tsum_eq_finsum [T2Space R]
    {f g : ℤ → R⟦X⟧} (s t : ℕ → Finset ℤ)
    (hf : ∀ d i, i ∉ s d → X ^ (d + 1) ∣ f i)
    (hg : ∀ d j, j ∉ t d → X ^ (d + 1) ∣ g j) (d : ℕ) :
    coeff d ((∑' i, f i) * (∑' j, g j)) = ∑ᶠ p : ℤ × ℤ, coeff d (f p.1 * g p.2) := by
  have hsf : HasSum f (mk fun n ↦ coeff n (∑ i ∈ s n, f i)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      X_pow_dvd_iff.mp (hf n i hi) n (Nat.lt_succ_self n)
  have hsg : HasSum g (mk fun n ↦ coeff n (∑ j ∈ t n, g j)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦
      X_pow_dvd_iff.mp (hg n j hj) n (Nat.lt_succ_self n)
  have hdvd_f : X ^ (d + 1) ∣ (∑' i, f i) - ∑ i ∈ s d, f i := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hsf.tsum_eq, coeff_mk, map_sum, map_sum, sub_eq_zero]
    have h0k : ∀ i, i ∉ s k ∩ s d → coeff k (f i) = 0 := fun i hi ↦ by
      rcases not_and_or.mp (Finset.mem_inter.not.mp hi) with h1 | h2
      · exact X_pow_dvd_iff.mp (hf k i h1) k (Nat.lt_succ_self k)
      · exact X_pow_dvd_iff.mp (hf d i h2) k hk
    rw [← Finset.sum_subset Finset.inter_subset_left (fun i _ hi ↦ h0k i hi),
      ← Finset.sum_subset Finset.inter_subset_right (fun i _ hi ↦ h0k i hi)]
  have hdvd_g : X ^ (d + 1) ∣ (∑' j, g j) - ∑ j ∈ t d, g j := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hsg.tsum_eq, coeff_mk, map_sum, map_sum, sub_eq_zero]
    have h0k : ∀ j, j ∉ t k ∩ t d → coeff k (g j) = 0 := fun j hj ↦ by
      rcases not_and_or.mp (Finset.mem_inter.not.mp hj) with h1 | h2
      · exact X_pow_dvd_iff.mp (hg k j h1) k (Nat.lt_succ_self k)
      · exact X_pow_dvd_iff.mp (hg d j h2) k hk
    rw [← Finset.sum_subset Finset.inter_subset_left (fun j _ hj ↦ h0k j hj),
      ← Finset.sum_subset Finset.inter_subset_right (fun j _ hj ↦ h0k j hj)]
  have hdvd_prod : X ^ (d + 1) ∣
      (∑' i, f i) * (∑' j, g j) - (∑ i ∈ s d, f i) * (∑ j ∈ t d, g j) := by
    rw [show (∑' i, f i) * (∑' j, g j) - (∑ i ∈ s d, f i) * (∑ j ∈ t d, g j) =
      ((∑' i, f i) - ∑ i ∈ s d, f i) * (∑' j, g j) +
      (∑ i ∈ s d, f i) * ((∑' j, g j) - ∑ j ∈ t d, g j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_f _) (dvd_mul_of_dvd_right hdvd_g _)
  rw [coeff_eq_of_X_pow_dvd_sub hdvd_prod, Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
  symm; refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_product]; by_contra hnot; apply hp
  rcases not_and_or.mp hnot with h1 | h2
  · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hf d p.1 h1) _) d (Nat.lt_succ_self d)
  · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hg d p.2 h2) _) d (Nat.lt_succ_self d)

/-- **Watson's Quintuple Product Identity** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over any
commutative ring `R` equipped with a Hausdorff topology. -/
theorem quintupleProduct [T2Space R] (z : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (z : R) * q ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * q ^ n)) *
        (∏' n : ℕ, (1 - C ((z : R) ^ 2) * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1))) =
      ∑' k : ℤ, C (((z ^ (3 * k) : Rˣ) : R) - ((z ^ (-3 * k - 1) : Rˣ) : R)) *
        q ^ (k * (3 * k + 1) / 2).natAbs := by
  change _ = ∑' k : ℤ, quintupleTerm z q k
  have hq2 : constantCoeff (q ^ 2) = 0 := by rw [map_pow, hq, zero_pow two_ne_zero]
  set U : R⟦X⟧ := ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))
  have hU_unit : IsUnit U := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]; dsimp only [U]
    rw [(hasProd_one_sub_pow_succ hq2).tprod_eq, coeff_mk]; simp
  refine hU_unit.mul_left_cancel ?_
  have hJ1 : (∏' n : ℕ, (1 - q ^ (n + 1))) *
      (∏' n : ℕ, (1 - C (z : R) * q ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * q ^ n)) =
      ∑' m : ℤ, shiftedJacobiTerm (-z) q m := by
    have hs := shifted_jacobi_triple_product (-z) hq
    have hinv : (((-z)⁻¹ : Rˣ) : R) = -((z⁻¹ : Rˣ) : R) := by
      rw [show (-z : Rˣ)⁻¹ = -z⁻¹ by ext; simp, Units.val_neg]
    simpa only [Units.val_neg, map_neg, neg_mul, ← sub_eq_add_neg, hinv, shiftedJacobiTerm_def]
      using hs
  have hJ2 : U * (∏' n : ℕ, (1 - C ((z : R) ^ 2) * q ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1))) =
      ∑' r : ℤ, jacobiTerm (-C ((z : R) ^ 2) * q) (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q) r := by
    set a : R⟦X⟧ := -C ((z : R) ^ 2) * q; set b : R⟦X⟧ := -C (((z⁻¹ : Rˣ) : R) ^ 2) * q
    have hj := jacobi_triple_product (a := a) (b := b) (by simp [a, hq]) (by simp [b, hq])
    have hab : a * b = q ^ 2 := by
      dsimp only [a, b]
      have hz2 : (C ((z : R) ^ 2) : R⟦X⟧) * C (((z⁻¹ : Rˣ) : R) ^ 2) = 1 := by
        rw [← map_mul, ← mul_pow, z.mul_inv, one_pow, map_one]
      calc -C ((z : R) ^ 2) * q * (-C (((z⁻¹ : Rˣ) : R) ^ 2) * q)
          = (C ((z : R) ^ 2) * C (((z⁻¹ : Rˣ) : R) ^ 2)) * q ^ 2 := by ring
        _ = q ^ 2 := by rw [hz2, one_mul]
    rw [hab, show (∏' n : ℕ, (1 + a * (q ^ 2) ^ n)) =
        ∏' n : ℕ, (1 - C ((z : R) ^ 2) * q ^ (2 * n + 1)) from tprod_congr fun n ↦ by
        dsimp only [a]; rw [← pow_mul, show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_one]; ring,
      show (∏' n : ℕ, (1 + b * (q ^ 2) ^ n)) =
        ∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1)) from tprod_congr fun n ↦ by
        dsimp only [b]; rw [← pow_mul, show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_one]; ring]
      at hj
    exact hj
  set P13 : R⟦X⟧ := (∏' n : ℕ, (1 - q ^ (n + 1))) *
    (∏' n : ℕ, (1 - C (z : R) * q ^ (n + 1))) * (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * q ^ n))
  set P4 : R⟦X⟧ := ∏' n : ℕ, (1 - C ((z : R) ^ 2) * q ^ (2 * n + 1))
  set P5 : R⟦X⟧ := ∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1))
  change U * (P13 * P4 * P5) = U * ∑' k : ℤ, quintupleTerm z q k
  rw [show U * (P13 * P4 * P5) = P13 * (U * P4 * P5) by ring, hJ1, hJ2, mul_comm U]
  dsimp only [U]; rw [tprod_one_sub_pow_succ_eq_tsum_pentagonal hq2]
  ext d
  rw [coeff_tsum_mul_tsum_eq_finsum (fun n ↦ Finset.Icc (-(n : ℤ) - 1) n)
      (fun n ↦ Finset.Icc (-(n : ℤ)) n)
      (fun (n : ℕ) (m : ℤ) hm ↦ X_pow_succ_dvd_shiftedJacobiTerm_of_notMem (-z) hq hm)
      (fun (n : ℕ) (r : ℤ) hr ↦ by
        rw [Finset.mem_Icc] at hr; have : n < r.natAbs := by omega
        rw [jacobiTerm_neg_sq_mul]
        exact dvd_mul_of_dvd_right
          ((pow_dvd_pow (X : R⟦X⟧) (by nlinarith : n + 1 ≤ r.natAbs ^ 2)).trans
            (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) _)) _) d,
    coeff_tsum_mul_tsum_eq_finsum (fun n ↦ Finset.Icc (-(n : ℤ)) n)
      (fun n ↦ Finset.Icc (-(n : ℤ)) n)
      (fun (n : ℕ) (k : ℤ) hk ↦ X_pow_succ_dvd_quintupleTerm_of_notMem z hq hk)
      (fun (n : ℕ) (s : ℤ) hs ↦ by
        rw [Finset.mem_Icc] at hs; have := le_pentagonal s
        exact dvd_mul_of_dvd_right
          ((pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ pentagonal s)).trans
            (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq2) _)) _) d]
  exact finsum_carlitz_eq z hq d

/-- **Watson's Quintuple Product Identity (single-product form)** in `R⟦X⟧` under
`PowerSeries.WithPiTopology` over any commutative ring `R` with a Hausdorff topology. -/
theorem hasProd_quintupleProduct [T2Space R] (z : Rˣ) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd
      (fun n : ℕ ↦ (1 - q ^ (n + 1)) * (1 - C (z : R) * q ^ (n + 1)) *
        (1 - C ((z⁻¹ : Rˣ) : R) * q ^ n) *
        (1 - C ((z : R) ^ 2) * q ^ (2 * n + 1)) *
        (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1)))
      (∑' k : ℤ, C (((z ^ (3 * k) : Rˣ) : R) - ((z ^ (-3 * k - 1) : Rˣ) : R)) *
        q ^ (k * (3 * k + 1) / 2).natAbs) := by
  set f0 : ℕ → R⟦X⟧ := fun n ↦ 1 - q ^ (n + 1)
  set f1 : ℕ → R⟦X⟧ := fun n ↦ 1 - C (z : R) * q ^ (n + 1)
  set f2 : ℕ → R⟦X⟧ := fun n ↦ 1 - C ((z⁻¹ : Rˣ) : R) * q ^ n
  set f3 : ℕ → R⟦X⟧ := fun n ↦ 1 - C ((z : R) ^ 2) * q ^ (2 * n + 1)
  set f4 : ℕ → R⟦X⟧ := fun n ↦ 1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * q ^ (2 * n + 1)
  have hd0 : ∀ d i, d + 1 ≤ i → X ^ (d + 1) ∣ f0 i - 1 := fun d i hi ↦ by
    simpa [f0] using dvd_one_sub_mul_pow_ge 1 hq 1 1 (d := d) (i := i) (by omega)
  have hd1 : ∀ d i, d + 1 ≤ i → X ^ (d + 1) ∣ f1 i - 1 := fun d i hi ↦ by
    simpa [f1] using dvd_one_sub_mul_pow_ge (C (z : R)) hq 1 1 (d := d) (i := i) (by omega)
  have hd2 : ∀ d i, d + 1 ≤ i → X ^ (d + 1) ∣ f2 i - 1 := fun d i hi ↦ by
    simpa [f2] using
      dvd_one_sub_mul_pow_ge (C ((z⁻¹ : Rˣ) : R)) hq 1 0 (d := d) (i := i) (by omega)
  have hd3 : ∀ d i, d + 1 ≤ i → X ^ (d + 1) ∣ f3 i - 1 := fun d i hi ↦
    dvd_one_sub_mul_pow_ge (C ((z : R) ^ 2)) hq 2 1 (d := d) (i := i) (by omega)
  have hd4 : ∀ d i, d + 1 ≤ i → X ^ (d + 1) ∣ f4 i - 1 := fun d i hi ↦
    dvd_one_sub_mul_pow_ge (C (((z⁻¹ : Rˣ) : R) ^ 2)) hq 2 1 (d := d) (i := i) (by omega)
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    (g := fun n ↦ f0 n * f1 n * f2 n * f3 n * f4 n) fun d i hi ↦ by
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact mul_sub_one_dvd (mul_sub_one_dvd (mul_sub_one_dvd (mul_sub_one_dvd
        (hd0 d i hle) (hd1 d i hle)) (hd2 d i hle)) (hd3 d i hle)) (hd4 d i hle)
  have hlim : (mk fun d ↦ coeff d (∏ i ∈ Finset.range (d + 1),
      (f0 i * f1 i * f2 i * f3 i * f4 i))) =
      ∑' k : ℤ, C (((z ^ (3 * k) : Rˣ) : R) - ((z ^ (-3 * k - 1) : Rˣ) : R)) *
        q ^ (k * (3 * k + 1) / 2).natAbs := by
    rw [← quintupleProduct z hq]
    change _ = (∏' n, f0 n) * (∏' n, f1 n) * (∏' n, f2 n) * (∏' n, f3 n) * (∏' n, f4 n)
    rw [tprod_mul_tprod (fun d ↦ ⟨d + 1, hd0 d⟩) (fun d ↦ ⟨d + 1, hd1 d⟩),
      tprod_mul_tprod (fun d ↦ ⟨d + 1, fun i hi ↦ mul_sub_one_dvd (hd0 d i hi) (hd1 d i hi)⟩)
        (fun d ↦ ⟨d + 1, hd2 d⟩),
      tprod_mul_tprod (fun d ↦ ⟨d + 1, fun i hi ↦ mul_sub_one_dvd
        (mul_sub_one_dvd (hd0 d i hi) (hd1 d i hi)) (hd2 d i hi)⟩) (fun d ↦ ⟨d + 1, hd3 d⟩),
      tprod_mul_tprod (fun d ↦ ⟨d + 1, fun i hi ↦ mul_sub_one_dvd (mul_sub_one_dvd
        (mul_sub_one_dvd (hd0 d i hi) (hd1 d i hi)) (hd2 d i hi)) (hd3 d i hi)⟩)
        (fun d ↦ ⟨d + 1, hd4 d⟩), hprod.tprod_eq]
  rwa [hlim] at hprod

end QuintupleTopological

section QuintupleLaurent

/-- Specialization of `PowerSeries.quintupleProduct` to `LaurentPolynomial S` at the canonical unit
`T = LaurentPolynomial.T 1` (including `S = ℤ`). -/
theorem quintupleProduct_laurent (S : Type*) [CommRing S]
    [TopologicalSpace (LaurentPolynomial S)] [T2Space (LaurentPolynomial S)]
    {q : (LaurentPolynomial S)⟦X⟧} (hq : constantCoeff q = 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 1) * q ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-1)) * q ^ n)) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 2) * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-2)) * q ^ (2 * n + 1))) =
      ∑' k : ℤ, C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1)) *
        q ^ (k * (3 * k + 1) / 2).natAbs := by
  have h := quintupleProduct (laurentUnitT S) hq
  have hT2 : (LaurentPolynomial.T 1 : LaurentPolynomial S) ^ 2 = LaurentPolynomial.T 2 := by
    rw [LaurentPolynomial.T_pow]; simp
  have hTm2 : (LaurentPolynomial.T (-1) : LaurentPolynomial S) ^ 2 = LaurentPolynomial.T (-2) := by
    rw [LaurentPolynomial.T_pow]; simp
  rw [laurentUnitT_val, laurentUnitT_inv_val, hT2, hTm2] at h
  exact h.trans (tsum_congr fun k ↦ by rw [laurentUnitT_zpow, laurentUnitT_zpow])

/-- Non-vacuity witness: constant coefficient $1 - T^{-1}$ of the Laurent quintuple product at
$q = X$. -/
theorem coeff_zero_quintupleProduct_laurent_X (S : Type*) [CommRing S]
    [TopologicalSpace (LaurentPolynomial S)] [T2Space (LaurentPolynomial S)] :
    coeff 0 ((∏' n : ℕ, (1 - (X : (LaurentPolynomial S)⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 1) * X ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-1)) * X ^ n)) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 2) * X ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-2)) * X ^ (2 * n + 1)))) =
      1 - LaurentPolynomial.T (-1) := by
  have hX : constantCoeff (X : (LaurentPolynomial S)⟦X⟧) = 0 := constantCoeff_X
  rw [quintupleProduct_laurent S hX]
  have hcongr : (∑' k : ℤ, C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1)) *
      (X : (LaurentPolynomial S)⟦X⟧) ^ (k * (3 * k + 1) / 2).natAbs) =
      ∑' k : ℤ, quintupleTerm (laurentUnitT S) X k :=
    tsum_congr fun k ↦ by rw [quintupleTerm_def, laurentUnitT_zpow, laurentUnitT_zpow]
  rw [hcongr, coeff_tsum_quintupleTerm (laurentUnitT S) hX 0]
  simp [laurentUnitT_inv_val]

/-- Non-vacuity witness: linear coefficient $T^{-3} - T^2$ of the Laurent quintuple product at
$q = X$. -/
theorem coeff_one_quintupleProduct_laurent_X (S : Type*) [CommRing S]
    [TopologicalSpace (LaurentPolynomial S)] [T2Space (LaurentPolynomial S)] :
    coeff 1 ((∏' n : ℕ, (1 - (X : (LaurentPolynomial S)⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 1) * X ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-1)) * X ^ n)) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T 2) * X ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-2)) * X ^ (2 * n + 1)))) =
      LaurentPolynomial.T (-3) - LaurentPolynomial.T 2 := by
  have hX : constantCoeff (X : (LaurentPolynomial S)⟦X⟧) = 0 := constantCoeff_X
  rw [quintupleProduct_laurent S hX]
  have hcongr : (∑' k : ℤ, C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1)) *
      (X : (LaurentPolynomial S)⟦X⟧) ^ (k * (3 * k + 1) / 2).natAbs) =
      ∑' k : ℤ, quintupleTerm (laurentUnitT S) X k :=
    tsum_congr fun k ↦ by rw [quintupleTerm_def, laurentUnitT_zpow, laurentUnitT_zpow]
  rw [hcongr, coeff_tsum_quintupleTerm (laurentUnitT S) hX 1]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [hIcc, map_sum]
  simp only [Finset.mem_insert, Finset.mem_singleton, show (-1 : ℤ) ≠ 0 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, or_self,
    Finset.sum_insert, Finset.sum_singleton, quintupleTerm_def, laurentUnitT_zpow,
    coeff_C_mul_X_pow]
  norm_num

end QuintupleLaurent

end PowerSeries
