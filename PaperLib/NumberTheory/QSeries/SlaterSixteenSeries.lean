module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import PaperLib.NumberTheory.QSeries.SlaterModSixteen

/-!
# Formal Power Series for Slater's Modulo-16 Rogers--Ramanujan Identities

Formal $q$-series development of L. J. Slater's two modulo-16 Rogers--Ramanujan identities over
arbitrary commutative rings $R$, lifting the analytic identities from
`PaperLib.NumberTheory.QSeries.SlaterModSixteen` to `R⟦X⟧`:

1. $\sum_{n=0}^{\infty} \frac{X^{2n^2}}{(X; X)_{2n}} \cdot (X; X)_\infty =
   (X^8; X^8)_\infty (X^7; X^8)_\infty (X; X^8)_\infty
   (X^6; X^{16})_\infty (X^{10}; X^{16})_\infty$,
2. $\sum_{n=0}^{\infty} \frac{X^{2n(n+1)}}{(X; X)_{2n+1}} \cdot (X; X)_\infty =
   (X^8; X^8)_\infty (X^5; X^8)_\infty (X^3; X^8)_\infty
   (X^2; X^{16})_\infty (X^{14}; X^{16})_\infty$.

## Main declarations

* Series definitions & algebraic APIs (`PowerSeries`):
  `slaterModSixteenEvenSeries`, `slaterModSixteenEvenSeries_def`,
  `coeff_slaterModSixteenEvenSeries`, `coeff_slaterModSixteenEvenSeries_eq_sum_range`,
  `coeff_slaterModSixteenEvenSeries_zero`, `constantCoeff_slaterModSixteenEvenSeries`,
  `isUnit_slaterModSixteenEvenSeries`, `map_slaterModSixteenEvenSeries`,
  `slaterModSixteenOddSeries`, `slaterModSixteenOddSeries_def`,
  `coeff_slaterModSixteenOddSeries`, `coeff_slaterModSixteenOddSeries_eq_sum_range`,
  `coeff_slaterModSixteenOddSeries_zero`, `constantCoeff_slaterModSixteenOddSeries`,
  `isUnit_slaterModSixteenOddSeries`, `map_slaterModSixteenOddSeries`.
* Topological expansions: `hasSum_slaterModSixteenEvenSeries`, `tsum_slaterModSixteenEvenSeries`,
  `hasSum_slaterModSixteenOddSeries`, `tsum_slaterModSixteenOddSeries`.
* Truncation & infinite-product identities:
  `trunc_slaterModSixteenEvenSeries_mul_pentagonalSeries`,
  `trunc_slaterModSixteenOddSeries_mul_pentagonalSeries`,
  `slaterModSixteenEvenSeries_mul_pentagonalSeries`,
  `slaterModSixteenOddSeries_mul_pentagonalSeries`.
* Initial coefficients over `ℤ`:
  `slaterModSixteenEvenSeries_low_coeffs`, `slaterModSixteenOddSeries_low_coeffs`.

## References

* Darlison Nyirenda, Molatelo Rapudi, *Some consequences of Glaisher's map and a generalization
  of Sylvester's theorem*, arXiv:2209.10274 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

/-! ### Formal series definitions and algebraic API -/

section SeriesDefinitions

private lemma constantCoeff_prod_one_sub_X_pow (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp

private lemma map_invOfUnit_prod_one_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) :
    map φ (invOfUnit (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) 1) =
      invOfUnit (∏ i ∈ Finset.range m, (1 - (X : S⟦X⟧) ^ (i + 1))) 1 := by
  set pR : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))
  set pS : S⟦X⟧ := ∏ i ∈ Finset.range m, (1 - (X : S⟦X⟧) ^ (i + 1))
  have hmap : map φ pR = pS := by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hS := invOfUnit_mul pS 1 (constantCoeff_prod_one_sub_X_pow S m)
  have hR := mul_invOfUnit pR 1 (constantCoeff_prod_one_sub_X_pow R m)
  calc map φ (invOfUnit pR 1)
      = (invOfUnit pS 1 * pS) * map φ (invOfUnit pR 1) := by rw [hS, one_mul]
    _ = invOfUnit pS 1 * (map φ pR * map φ (invOfUnit pR 1)) := by rw [hmap, mul_assoc]
    _ = invOfUnit pS 1 := by rw [← map_mul, hR, map_one, mul_one]

private lemma coeff_qSum_eq_sum_range (R : Type*) [CommRing R] (exp den : ℕ → ℕ) {k B : ℕ}
    (hkB : k + 1 ≤ B) (hexp : ∀ n, k + 1 ≤ n → k + 1 ≤ exp n) :
    coeff k (∑ n ∈ Finset.range (k + 1), (X : R⟦X⟧) ^ (exp n) *
        invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) =
      coeff k (∑ n ∈ Finset.range B, (X : R⟦X⟧) ^ (exp n) *
        invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by
  rw [map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono hkB) fun n _ hnk ↦ ?_
  rw [Finset.mem_range, not_lt] at hnk
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (hexp n hnk)) _) k
    (Nat.lt_succ_self k)

private lemma hasSum_qSum (R : Type*) [CommRing R] [TopologicalSpace R] (exp den : ℕ → ℕ)
    (F : R⟦X⟧) (hcoeff : ∀ k, coeff k F = coeff k (∑ n ∈ Finset.range (k + 1),
      (X : R⟦X⟧) ^ (exp n) *
        invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1))
    (hexp : ∀ k n, k + 1 ≤ n → k + 1 ≤ exp n) :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (exp n) *
      invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) F := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro k; rw [hcoeff k, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
    (pow_dvd_pow (X : R⟦X⟧) (hexp k n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn)))) _)
    k (Nat.lt_succ_self k)

/-- Formal power series for the left-hand side of Slater's first modulo-16 identity over `R`:
$\sum_{n = 0}^{\infty} \frac{X^{2n^2}}{(X; X)_{2n}} \in R\llbracket X \rrbracket$. -/
noncomputable def slaterModSixteenEvenSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1), (X : R⟦X⟧) ^ (2 * n ^ 2) *
    invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1)

/-- Defining formula for `PowerSeries.slaterModSixteenEvenSeries`. -/
theorem slaterModSixteenEvenSeries_def (R : Type*) [CommRing R] :
    slaterModSixteenEvenSeries R = mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1),
      (X : R⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by rfl

/-- Coefficient formula for `PowerSeries.slaterModSixteenEvenSeries`. -/
theorem coeff_slaterModSixteenEvenSeries (R : Type*) [CommRing R] (k : ℕ) :
    coeff k (slaterModSixteenEvenSeries R) = coeff k (∑ n ∈ Finset.range (k + 1),
      (X : R⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by
  rw [slaterModSixteenEvenSeries_def, coeff_mk]

/-- Any finite prefix of length `B ≥ k + 1` computes `coeff k (slaterModSixteenEvenSeries R)`. -/
theorem coeff_slaterModSixteenEvenSeries_eq_sum_range (R : Type*) [CommRing R] {k B : ℕ}
    (hkB : k + 1 ≤ B) :
    coeff k (slaterModSixteenEvenSeries R) = coeff k (∑ n ∈ Finset.range B,
      (X : R⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by
  rw [coeff_slaterModSixteenEvenSeries]
  exact coeff_qSum_eq_sum_range R (fun n ↦ 2 * n ^ 2) (fun n ↦ 2 * n) hkB fun n _ ↦ by nlinarith

/-- Constant coefficient (`coeff 0`) of `slaterModSixteenEvenSeries R` equals `1`. -/
theorem coeff_slaterModSixteenEvenSeries_zero (R : Type*) [CommRing R] :
    coeff 0 (slaterModSixteenEvenSeries R) = 1 := by
  rw [coeff_slaterModSixteenEvenSeries]; simp

/-- Constant coefficient of `slaterModSixteenEvenSeries R` equals `1`. -/
@[simp, grind =] theorem constantCoeff_slaterModSixteenEvenSeries (R : Type*) [CommRing R] :
    constantCoeff (slaterModSixteenEvenSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_slaterModSixteenEvenSeries_zero]

/-- `slaterModSixteenEvenSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_slaterModSixteenEvenSeries (R : Type*) [CommRing R] :
    IsUnit (slaterModSixteenEvenSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_slaterModSixteenEvenSeries]; exact isUnit_one

/-- Ring homomorphisms preserve `slaterModSixteenEvenSeries`. -/
@[simp] theorem map_slaterModSixteenEvenSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : map φ (slaterModSixteenEvenSeries R) = slaterModSixteenEvenSeries S := by
  ext k; rw [coeff_map, coeff_slaterModSixteenEvenSeries, coeff_slaterModSixteenEvenSeries,
    ← coeff_map, map_sum]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_mul, map_pow, map_X, map_invOfUnit_prod_one_sub]

/-- Formal power series for the left-hand side of Slater's second modulo-16 identity over `R`:
$\sum_{n = 0}^{\infty} \frac{X^{2n(n+1)}}{(X; X)_{2n+1}} \in R\llbracket X \rrbracket$. -/
noncomputable def slaterModSixteenOddSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1), (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1)

/-- Defining formula for `PowerSeries.slaterModSixteenOddSeries`. -/
theorem slaterModSixteenOddSeries_def (R : Type*) [CommRing R] :
    slaterModSixteenOddSeries R = mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1),
      (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by rfl

/-- Coefficient formula for `PowerSeries.slaterModSixteenOddSeries`. -/
theorem coeff_slaterModSixteenOddSeries (R : Type*) [CommRing R] (k : ℕ) :
    coeff k (slaterModSixteenOddSeries R) = coeff k (∑ n ∈ Finset.range (k + 1),
      (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by
  rw [slaterModSixteenOddSeries_def, coeff_mk]

/-- Any finite prefix of length `B ≥ k + 1` computes `coeff k (slaterModSixteenOddSeries R)`. -/
theorem coeff_slaterModSixteenOddSeries_eq_sum_range (R : Type*) [CommRing R] {k B : ℕ}
    (hkB : k + 1 ≤ B) :
    coeff k (slaterModSixteenOddSeries R) = coeff k (∑ n ∈ Finset.range B,
      (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) := by
  rw [coeff_slaterModSixteenOddSeries]
  exact coeff_qSum_eq_sum_range R (fun n ↦ 2 * n * (n + 1)) (fun n ↦ 2 * n + 1) hkB
    fun n _ ↦ by nlinarith

/-- Constant coefficient (`coeff 0`) of `slaterModSixteenOddSeries R` equals `1`. -/
theorem coeff_slaterModSixteenOddSeries_zero (R : Type*) [CommRing R] :
    coeff 0 (slaterModSixteenOddSeries R) = 1 := by
  rw [coeff_slaterModSixteenOddSeries]; simp

/-- Constant coefficient of `slaterModSixteenOddSeries R` equals `1`. -/
@[simp, grind =] theorem constantCoeff_slaterModSixteenOddSeries (R : Type*) [CommRing R] :
    constantCoeff (slaterModSixteenOddSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_slaterModSixteenOddSeries_zero]

/-- `slaterModSixteenOddSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_slaterModSixteenOddSeries (R : Type*) [CommRing R] :
    IsUnit (slaterModSixteenOddSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_slaterModSixteenOddSeries]; exact isUnit_one

/-- Ring homomorphisms preserve `slaterModSixteenOddSeries`. -/
@[simp] theorem map_slaterModSixteenOddSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : map φ (slaterModSixteenOddSeries R) = slaterModSixteenOddSeries S := by
  ext k; rw [coeff_map, coeff_slaterModSixteenOddSeries, coeff_slaterModSixteenOddSeries,
    ← coeff_map, map_sum]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_mul, map_pow, map_X, map_invOfUnit_prod_one_sub]

end SeriesDefinitions

/-! ### Coefficientwise topological series expansions -/

section TopologicalSeries

/-- Coefficientwise series convergence for `PowerSeries.slaterModSixteenEvenSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_slaterModSixteenEvenSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1)
      (slaterModSixteenEvenSeries R) :=
  hasSum_qSum R (fun n ↦ 2 * n ^ 2) (fun n ↦ 2 * n) (slaterModSixteenEvenSeries R)
    (coeff_slaterModSixteenEvenSeries R) fun _ _ _ ↦ by nlinarith

/-- Infinite `tsum` expansion of `PowerSeries.slaterModSixteenEvenSeries R` over Hausdorff
commutative rings. -/
theorem tsum_slaterModSixteenEvenSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) =
      slaterModSixteenEvenSeries R :=
  (hasSum_slaterModSixteenEvenSeries R).tsum_eq

/-- Coefficientwise series convergence for `PowerSeries.slaterModSixteenOddSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_slaterModSixteenOddSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1)
      (slaterModSixteenOddSeries R) :=
  hasSum_qSum R (fun n ↦ 2 * n * (n + 1)) (fun n ↦ 2 * n + 1) (slaterModSixteenOddSeries R)
    (coeff_slaterModSixteenOddSeries R) fun _ _ _ ↦ by nlinarith

/-- Infinite `tsum` expansion of `PowerSeries.slaterModSixteenOddSeries R` over Hausdorff
commutative rings. -/
theorem tsum_slaterModSixteenOddSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : R⟦X⟧) ^ (i + 1))) 1) =
      slaterModSixteenOddSeries R :=
  (hasSum_slaterModSixteenOddSeries R).tsum_eq

end TopologicalSeries

/-! ### Lifting from the analytic identities at $q = 1 / M$ to $\mathbb{Z}[X]$ -/

section AnalyticToPolynomialLift

private lemma prod_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_right ha0 hb1).trans ha1

private lemma apProdPoly_dvd_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c b : ℕ} (hc : c ≠ 0) (N : ℕ) :
    (X : R⟦X⟧) ^ (N + 1) ∣ (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c * n + b))) -
      ∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (c * n + b)) := by
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := R)
    (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (c * n + b)) (fun d ↦ Finset.range (d + 1))
    fun d n hn ↦ by
      rw [sub_sub_cancel_left]; have hn' := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ N + 1)) fun n hn ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))

private lemma apProdPoly_mem_sub {R : Type*} [CommRing R] {f₁ f₂ g₁ g₂ : R⟦X⟧} {d : ℕ}
    (hf : X ^ d ∣ f₁ - f₂) (hg : X ^ d ∣ g₁ - g₂) : X ^ d ∣ f₁ * g₁ - f₂ * g₂ := by
  rw [show f₁ * g₁ - f₂ * g₂ = (f₁ - f₂) * g₁ + f₂ * (g₁ - g₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)

private lemma X_pow_succ_dvd_pentagonal_sub_prod {R : Type*} [CommRing R] (N K : ℕ) (hNK : N ≤ K) :
    (X : R⟦X⟧) ^ (N + 1) ∣ pentagonalSeries R -
      ∏ i ∈ Finset.range K, (1 - (X : R⟦X⟧) ^ (i + 1)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [← WithPiTopology.tprod_one_sub_X_pow R]
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := R)
    (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1)) Finset.range fun d i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
        (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (by omega : k ≤ K))
    fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))).symm

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private noncomputable def apProdPoly (c b N : ℕ) : Polynomial ℤ :=
  ∏ n ∈ Finset.range (N + 1), (1 - Polynomial.X ^ (c * n + b))

private noncomputable def lhsPoly (exp den : ℕ → ℕ) (N : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (N + 1), Polynomial.X ^ (exp n) *
    ∏ i ∈ Finset.Ico (den n) (2 * N + 1), (1 - Polynomial.X ^ (i + 1))

private noncomputable def rhsFivePoly (b₁ b₂ b₃ b₄ b₅ N : ℕ) : Polynomial ℤ :=
  apProdPoly 8 b₁ N * apProdPoly 8 b₂ N * apProdPoly 8 b₃ N *
    apProdPoly 16 b₄ N * apProdPoly 16 b₅ N

private lemma coe_apProdPoly_map {R : Type*} [CommRing R] (c b N : ℕ) :
    ((Polynomial.map (Int.castRingHom R) (apProdPoly c b N) : Polynomial R) : R⟦X⟧) =
      ∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (c * n + b)) := by
  rw [apProdPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.map_prod, map_prod]
  exact Finset.prod_congr rfl fun n _ ↦ by simp [Polynomial.coeToPowerSeries.ringHom_apply]

private lemma lhsPoly_coe_eq (exp den : ℕ → ℕ) (N : ℕ)
    (hden : ∀ n ∈ Finset.range (N + 1), den n ≤ 2 * N + 1) :
    (∑ n ∈ Finset.range (N + 1), (X : ℤ⟦X⟧) ^ (exp n) *
        invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1) *
      (∏ i ∈ Finset.range (2 * N + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) =
      (lhsPoly exp den N : ℤ⟦X⟧) := by
  rw [Finset.sum_mul, lhsPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [map_mul, map_pow, map_prod, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hsub : ∀ i : ℕ, (Polynomial.coeToPowerSeries.ringHom
      (1 - Polynomial.X ^ (i + 1) : Polynomial ℤ)) = 1 - (X : ℤ⟦X⟧) ^ (i + 1) :=
    fun i ↦ by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  simp_rw [hsub, ← Finset.prod_range_mul_prod_Ico _ (hden n hn), mul_assoc]
  congr 1; rw [← mul_assoc, invOfUnit_mul _ 1 (constantCoeff_prod_one_sub_X_pow ℤ (den n)), one_mul]

private lemma qPochhammer_nonneg_and_le_one {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    0 ≤ TauCeti.qPochhammer a r m ∧ TauCeti.qPochhammer a r m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have h1 : 0 ≤ 1 - a * r ^ m :=
      sub_nonneg.mpr (prod_le_one_of_nonneg ha0 ha1 (pow_le_one₀ hr0 hr1))
    exact ⟨mul_nonneg ih.1 h1,
      prod_le_one_of_nonneg ih.1 ih.2 (sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hr0 m)))⟩

private lemma one_sub_qPochhammer_le {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : ℕ) : 1 - TauCeti.qPochhammer a r m ≤ 2 * a := by
  have hsum : ∀ k : ℕ, 1 - TauCeti.qPochhammer a r k ≤ a * ∑ j ∈ Finset.range k, r ^ j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, mul_add]
      have hP := qPochhammer_nonneg_and_le_one ha0 ha1 hr0 (hr1.trans (by norm_num)) k
      have hterm := mul_le_of_le_one_left (mul_nonneg ha0 (pow_nonneg hr0 k)) hP.2
      linarith
  have hgeom : ∑ j ∈ Finset.range m, r ^ j ≤ 2 := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) ↦ pow_le_pow_left₀ hr0 hr1 j
    have hmul : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j =
        1 - (1 / 2 : ℝ) ^ m := by rw [mul_comm, geom_sum_mul_neg]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  exact (hsum m).trans ((mul_le_mul_of_nonneg_left hgeom ha0).trans_eq (mul_comm a 2))

private lemma qPochhammerInf_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    0 ≤ TauCeti.qPochhammerInf a r ∧ TauCeti.qPochhammerInf a r ≤ 1 ∧
      1 - TauCeti.qPochhammerInf a r ≤ 2 * a := by
  have hrlt : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
  have ht := TauCeti.tendsto_qPochhammer hrlt a
  refine ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun m ↦
      (qPochhammer_nonneg_and_le_one ha0 ha1 hr0 (hr1.trans (by norm_num)) m).1),
    le_of_tendsto ht (Filter.Eventually.of_forall fun m ↦
      (qPochhammer_nonneg_and_le_one ha0 ha1 hr0 (hr1.trans (by norm_num)) m).2),
    le_of_tendsto (tendsto_const_nhds.sub ht) (Filter.Eventually.of_forall fun m ↦
      one_sub_qPochhammer_le ha0 ha1 hr0 hr1 m)⟩

private lemma abs_apProd_sub_qPochhammerInf_le {c b : ℕ} (hc : c ≠ 0) (N : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    |TauCeti.qPochhammerInf (q ^ b) (q ^ c) - Polynomial.aeval q (apProdPoly c b N)| ≤
      2 * q ^ (N + 1) := by
  have hq1_le : q ≤ 1 := hq1.trans (by norm_num)
  have hqc0 : 0 ≤ q ^ c := pow_nonneg hq0.le c
  have hqc1 : q ^ c ≤ 1 / 2 := (pow_le_of_le_one hq0.le hq1_le hc).trans hq1
  have hqclt : ‖q ^ c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hqc0]; linarith
  have hfin : Polynomial.aeval q (apProdPoly c b N) =
      TauCeti.qPochhammer (q ^ b) (q ^ c) (N + 1) := by
    simp only [apProdPoly, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X,
      TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun n _ ↦ by rw [← pow_mul, ← pow_add, add_comm b (c * n)]
  have hP := qPochhammer_nonneg_and_le_one (pow_nonneg hq0.le b) (pow_le_one₀ hq0.le hq1_le)
    hqc0 (hqc1.trans (by norm_num)) (N + 1)
  have htail := qPochhammerInf_bounds (a := q ^ b * (q ^ c) ^ (N + 1))
    (mul_nonneg (pow_nonneg hq0.le b) (pow_nonneg hqc0 (N + 1)))
    (prod_le_one_of_nonneg (pow_nonneg hq0.le b) (pow_le_one₀ hq0.le hq1_le)
      (pow_le_one₀ hqc0 (hqc1.trans (by norm_num)))) hqc0 hqc1
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
  have hpow : q ^ b * (q ^ c) ^ (N + 1) ≤ q ^ (N + 1) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1_le (by nlinarith)
  rw [hfin, TauCeti.qPochhammerInf_eq_qPochhammer_mul hqclt (q ^ b) (N + 1),
    show TauCeti.qPochhammer (q ^ b) (q ^ c) (N + 1) *
        TauCeti.qPochhammerInf (q ^ b * (q ^ c) ^ (N + 1)) (q ^ c) -
      TauCeti.qPochhammer (q ^ b) (q ^ c) (N + 1) =
      -(TauCeti.qPochhammer (q ^ b) (q ^ c) (N + 1) *
        (1 - TauCeti.qPochhammerInf (q ^ b * (q ^ c) ^ (N + 1)) (q ^ c))) by ring,
    abs_neg, abs_mul, abs_of_nonneg hP.1, abs_of_nonneg (sub_nonneg.mpr htail.2.1)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr htail.2.1) hP.2).trans
    (htail.2.2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two))

private lemma abs_mul_five_sub_le {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ ε : ℝ}
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (ha₃ : |a₃| ≤ 1) (ha₄ : |a₄| ≤ 1)
    (hb₂ : |b₂| ≤ 1) (hb₃ : |b₃| ≤ 1) (hb₄ : |b₄| ≤ 1) (hb₅ : |b₅| ≤ 1)
    (h₁ : |a₁ - b₁| ≤ ε) (h₂ : |a₂ - b₂| ≤ ε) (h₃ : |a₃ - b₃| ≤ ε)
    (h₄ : |a₄ - b₄| ≤ ε) (h₅ : |a₅ - b₅| ≤ ε) :
    |a₁ * a₂ * a₃ * a₄ * a₅ - b₁ * b₂ * b₃ * b₄ * b₅| ≤ 5 * ε := by
  have step : ∀ {x₁ x₂ y₁ y₂ e₁ e₂ : ℝ}, |x₁| ≤ 1 → |y₂| ≤ 1 → |x₁ - y₁| ≤ e₁ → |x₂ - y₂| ≤ e₂ →
      |x₁ * x₂ - y₁ * y₂| ≤ e₁ + e₂ := fun {x₁ x₂ y₁ y₂ e₁ e₂} hx hy h1 h2 ↦ by
    rw [show x₁ * x₂ - y₁ * y₂ = x₁ * (x₂ - y₂) + (x₁ - y₁) * y₂ by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (x₂ - y₂)),
      mul_le_mul_of_nonneg_left hy (abs_nonneg (x₁ - y₁))]
  have h45 := step ha₄ hb₅ h₄ h₅
  have h345 := step ha₃ (by rw [abs_mul]; exact prod_le_one_of_nonneg (abs_nonneg _) hb₄ hb₅) h₃ h45
  have h2345 := step ha₂ (by
    rw [abs_mul, abs_mul]
    exact prod_le_one_of_nonneg (abs_nonneg _) hb₃ (prod_le_one_of_nonneg (abs_nonneg _) hb₄ hb₅))
    h₂ h345
  have h12345 := step ha₁ (by
    rw [abs_mul, abs_mul, abs_mul]
    exact prod_le_one_of_nonneg (abs_nonneg _) hb₂
      (prod_le_one_of_nonneg (abs_nonneg _) hb₃ (prod_le_one_of_nonneg (abs_nonneg _) hb₄ hb₅)))
    h₁ h2345
  simpa only [mul_assoc] using h12345.trans (by linarith)

private lemma abs_lhsPoly_eval_sub_le (exp den : ℕ → ℕ) (N : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1 / 2) (hden : ∀ n ∈ Finset.range (N + 1), den n ≤ 2 * N + 1)
    (hexp_pre : ∀ n : ℕ, n ≤ exp n) (hexp_tail : ∀ i : ℕ, N + 1 + i ≤ exp (i + (N + 1)))
    (hsumm : Summable fun n : ℕ ↦ q ^ exp n / TauCeti.qPochhammer q q (den n)) :
    |TauCeti.qPochhammerInf q q * (∑' n : ℕ, q ^ exp n / TauCeti.qPochhammer q q (den n)) -
        Polynomial.aeval q (lhsPoly exp den N)| ≤ 6 * q ^ (N + 1) := by
  have hq1_le : q ≤ 1 := hq1.trans (by norm_num)
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; linarith
  have heval : Polynomial.aeval q (lhsPoly exp den N) = TauCeti.qPochhammer q q (2 * N + 1) *
      ∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n) := by
    simp only [lhsPoly, map_sum, map_mul, map_pow, map_prod, map_sub, map_one,
      Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hpos : 0 < TauCeti.qPochhammer q q (den n) :=
      TauCeti.qPochhammer_pos (by linarith) hq0.le hq1_le (den n)
    have hsplit : TauCeti.qPochhammer q q (2 * N + 1) = TauCeti.qPochhammer q q (den n) *
        ∏ i ∈ Finset.Ico (den n) (2 * N + 1), (1 - q ^ (i + 1)) := by
      simp_rw [TauCeti.qPochhammer_def, ← pow_succ']
      exact (Finset.prod_range_mul_prod_Ico (fun i ↦ 1 - q ^ (i + 1)) (hden n hn)).symm
    rw [hsplit]; field_simp [hpos.ne']
  rw [← hsumm.sum_add_tsum_nat_add (N + 1), mul_add, heval, add_sub_right_comm]
  have htailK := qPochhammerInf_bounds (a := q * q ^ (2 * N + 1))
    (mul_nonneg hq0.le (pow_nonneg hq0.le _))
    (prod_le_one_of_nonneg hq0.le hq1_le (pow_le_one₀ hq0.le hq1_le)) hq0.le hq1
  have hpart1 : |TauCeti.qPochhammerInf q q *
      (∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n)) -
      TauCeti.qPochhammer q q (2 * N + 1) *
        (∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n))| ≤
      4 * q ^ (N + 1) := by
    set S : ℝ := ∑ n ∈ Finset.range (N + 1),
      q ^ exp n * ∏ i ∈ Finset.Ico (den n) (2 * N + 1), (1 - q ^ (i + 1))
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hq0.le _)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1_le))
    have hS2 : S ≤ 2 := calc
      S ≤ ∑ n ∈ Finset.range (N + 1), q ^ exp n :=
          Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (pow_nonneg hq0.le _)
            (Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1_le))
              fun i _ ↦ sub_le_self 1 (pow_nonneg hq0.le _))
      _ ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n := Finset.sum_le_sum fun n _ ↦
          (pow_le_pow_of_le_one hq0.le hq1_le (hexp_pre n)).trans (pow_le_pow_left₀ hq0.le hq1 n)
      _ ≤ 2 := by
          have hmul : (1 - (1 / 2 : ℝ)) * ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n =
              1 - (1 / 2 : ℝ) ^ (N + 1) := by rw [mul_comm, geom_sum_mul_neg]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    have hfac_eq : TauCeti.qPochhammer q q (2 * N + 1) *
        (∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n)) = S := by
      rw [← heval]; simp only [lhsPoly, map_sum, map_mul, map_pow, map_prod, map_sub, map_one,
        Polynomial.aeval_X, S]
    have heq_sub : TauCeti.qPochhammerInf q q *
          (∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n)) -
          TauCeti.qPochhammer q q (2 * N + 1) *
            (∑ n ∈ Finset.range (N + 1), q ^ exp n / TauCeti.qPochhammer q q (den n)) =
        -(1 - TauCeti.qPochhammerInf (q * q ^ (2 * N + 1)) q) * S := by
      rw [← sub_mul, TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm q (2 * N + 1),
        show TauCeti.qPochhammer q q (2 * N + 1) *
            TauCeti.qPochhammerInf (q * q ^ (2 * N + 1)) q - TauCeti.qPochhammer q q (2 * N + 1) =
          -(1 - TauCeti.qPochhammerInf (q * q ^ (2 * N + 1)) q) *
            TauCeti.qPochhammer q q (2 * N + 1) by ring, mul_assoc, hfac_eq]
    rw [heq_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr htailK.2.1), abs_of_nonneg hS0]
    have hpowK : q * q ^ (2 * N + 1) ≤ q ^ (N + 1) := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one hq0.le hq1_le (by omega)
    calc (1 - TauCeti.qPochhammerInf (q * q ^ (2 * N + 1)) q) * S
        ≤ (2 * (q * q ^ (2 * N + 1))) * 2 := mul_le_mul htailK.2.2 hS2 hS0 (by positivity)
      _ ≤ (2 * q ^ (N + 1)) * 2 := by gcongr
      _ = 4 * q ^ (N + 1) := by ring
  have hpart2 : |TauCeti.qPochhammerInf q q *
      ∑' i : ℕ, q ^ exp (i + (N + 1)) / TauCeti.qPochhammer q q (den (i + (N + 1)))| ≤
      2 * q ^ (N + 1) := by
    have hsum_mul := (hsumm.comp_injective (add_left_injective (N + 1))).mul_left
      (TauCeti.qPochhammerInf q q)
    have hterm_le : ∀ i : ℕ, 0 ≤ TauCeti.qPochhammerInf q q *
          (q ^ exp (i + (N + 1)) / TauCeti.qPochhammer q q (den (i + (N + 1)))) ∧
        TauCeti.qPochhammerInf q q *
          (q ^ exp (i + (N + 1)) / TauCeti.qPochhammer q q (den (i + (N + 1)))) ≤
          q ^ (N + 1) * (1 / 2 : ℝ) ^ i := fun i ↦ by
      set m := den (i + (N + 1))
      have hpos : 0 < TauCeti.qPochhammer q q m :=
        TauCeti.qPochhammer_pos (by linarith) hq0.le hq1_le m
      have hbd := qPochhammerInf_bounds (a := q * q ^ m) (mul_nonneg hq0.le (pow_nonneg hq0.le m))
        (prod_le_one_of_nonneg hq0.le hq1_le (pow_le_one₀ hq0.le hq1_le)) hq0.le hq1
      have heq : TauCeti.qPochhammerInf q q *
          (q ^ exp (i + (N + 1)) / TauCeti.qPochhammer q q m) =
          TauCeti.qPochhammerInf (q * q ^ m) q * q ^ exp (i + (N + 1)) := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm q m]; field_simp [hpos.ne']
      rw [heq]; refine ⟨mul_nonneg hbd.1 (pow_nonneg hq0.le _), ?_⟩
      have hpow : q ^ exp (i + (N + 1)) ≤ q ^ (N + 1) * (1 / 2 : ℝ) ^ i := calc
        q ^ exp (i + (N + 1)) ≤ q ^ (N + 1 + i) := pow_le_pow_of_le_one hq0.le hq1_le (hexp_tail i)
        _ = q ^ (N + 1) * q ^ i := pow_add q (N + 1) i
        _ ≤ q ^ (N + 1) * (1 / 2 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq1 i) (pow_nonneg hq0.le _)
      exact (mul_le_of_le_one_left (pow_nonneg hq0.le _) hbd.2.1).trans hpow
    rw [← tsum_mul_left, abs_of_nonneg (tsum_nonneg fun i ↦ (hterm_le i).1)]
    calc _ ≤ ∑' i : ℕ, q ^ (N + 1) * (1 / 2 : ℝ) ^ i :=
          hsum_mul.tsum_le_tsum (fun i ↦ (hterm_le i).2) (summable_geometric_two.mul_left _)
      _ = 2 * q ^ (N + 1) := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  exact (abs_add_le _ _).trans (by linarith)

private lemma eq_zero_of_eval_inv_le (p : Polynomial ℤ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ M : ℕ, 2 ≤ M → |Polynomial.aeval ((1 : ℝ) / M) p| ≤ C / (M : ℝ) ^ (N + 1)) :
    ∀ k ≤ N, p.coeff k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with | ind k ih =>
  by_cases hdeg : p.natDegree < k
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  · have hkle : k ≤ p.natDegree := not_lt.mp hdeg
    let B : ℝ := C + ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
    obtain ⟨M, hM⟩ := exists_nat_gt (max (2 : ℝ) B)
    have hM2 : 2 ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM).le
    have hMB : B < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    set q : ℝ := (1 : ℝ) / M; have hqpos : 0 < q := by positivity
    have hev : (M : ℝ) ^ k * Polynomial.aeval q p = (p.coeff k : ℝ) +
        ∑ i ∈ Finset.Ico (k + 1) (p.natDegree + 1), (p.coeff i : ℝ) * ((M : ℝ) ^ k * q ^ i) := by
      rw [Polynomial.aeval_eq_sum_range,
        ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ p.natDegree + 1)]
      have hpre : (∑ i ∈ Finset.range k, (p.coeff i : ℤ) • q ^ i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hk), zero_smul]
      rw [hpre, zero_add, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < p.natDegree + 1)]
      simp_rw [zsmul_eq_mul]; rw [mul_add, ← mul_assoc]
      have hk1 : (M : ℝ) ^ k * q ^ k = 1 := by
        simp only [q, one_div, inv_pow]; field_simp [hMpos.ne']
      rw [show (M : ℝ) ^ k * (p.coeff k : ℝ) * q ^ k = (p.coeff k : ℝ) by
        rw [mul_right_comm, hk1, one_mul], Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hbd_lhs : |(M : ℝ) ^ k * Polynomial.aeval q p| ≤ C / M := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hMpos.le k)]
      refine (mul_le_mul_of_nonneg_left (hp M hM2) (pow_nonneg hMpos.le k)).trans ?_
      have hsum : k + (N + 1 - k) = N + 1 := by omega
      have hpow_eq : (M : ℝ) ^ k * (C / (M : ℝ) ^ (N + 1)) = C / (M : ℝ) ^ (N + 1 - k) := by
        conv_lhs => rw [← hsum, pow_add, ← mul_div_assoc,
          mul_div_mul_left _ _ (pow_ne_zero k hMpos.ne')]
      rw [hpow_eq]; exact div_le_div_of_nonneg_left hC hMpos (le_self_pow₀ hM1 (by omega))
    have hbd_tail : |∑ i ∈ Finset.Ico (k + 1) (p.natDegree + 1),
        (p.coeff i : ℝ) * ((M : ℝ) ^ k * q ^ i)| ≤
        (∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|) / M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
        fun i _ _ ↦ div_nonneg (abs_nonneg _) hMpos.le)
      rw [Finset.mem_Ico] at hi
      have hpow : |(M : ℝ) ^ k * q ^ i| ≤ 1 / M := by
        have hi_split : k + (i - k) = i := by omega
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hMpos.le k) (pow_nonneg hqpos.le i)),
          ← hi_split, pow_add, ← mul_assoc,
          show (M : ℝ) ^ k * q ^ k = 1 by
            simp only [q, one_div, inv_pow]; field_simp [hMpos.ne'],
          one_mul, show q ^ (i - k) = 1 / (M : ℝ) ^ (i - k) by simp [q]]
        exact div_le_div_of_nonneg_left zero_le_one hMpos (le_self_pow₀ hM1 (by omega))
      rw [abs_mul, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    have hck : |(p.coeff k : ℝ)| ≤ B / M := by
      rw [eq_sub_of_add_eq hev.symm]; refine (abs_sub _ _).trans ?_
      simpa only [B, add_div] using add_le_add hbd_lhs hbd_tail
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hck.trans_lt ((div_lt_one hMpos).mpr hMB))

private lemma rhsFivePoly_eval_sub_le (b₁ b₂ b₃ b₄ b₅ N : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1 / 2) :
    |TauCeti.qPochhammerInf (q ^ b₁) (q ^ 8) * TauCeti.qPochhammerInf (q ^ b₂) (q ^ 8) *
        TauCeti.qPochhammerInf (q ^ b₃) (q ^ 8) * TauCeti.qPochhammerInf (q ^ b₄) (q ^ 16) *
        TauCeti.qPochhammerInf (q ^ b₅) (q ^ 16) -
        Polynomial.aeval q (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N)| ≤ 10 * q ^ (N + 1) := by
  have hq1_le : q ≤ 1 := hq1.trans (by norm_num)
  have hq8_0 : 0 ≤ q ^ 8 := pow_nonneg hq0.le 8
  have hq8_1 : q ^ 8 ≤ 1 / 2 := (pow_le_of_le_one hq0.le hq1_le (by decide : 8 ≠ 0)).trans hq1
  have hq16_0 : 0 ≤ q ^ 16 := pow_nonneg hq0.le 16
  have hq16_1 : q ^ 16 ≤ 1 / 2 := (pow_le_of_le_one hq0.le hq1_le (by decide : 16 ≠ 0)).trans hq1
  have hb : ∀ b c : ℕ, 0 ≤ q ^ c → q ^ c ≤ 1 / 2 →
      |TauCeti.qPochhammerInf (q ^ b) (q ^ c)| ≤ 1 := fun b c hc0 hc1 ↦ by
    have h := qPochhammerInf_bounds (pow_nonneg hq0.le b) (pow_le_one₀ hq0.le hq1_le) hc0 hc1
    rw [abs_of_nonneg h.1]; exact h.2.1
  have hap : ∀ c b : ℕ, |Polynomial.aeval q (apProdPoly c b N)| ≤ 1 := fun c b ↦ by
    simp only [apProdPoly, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X]
    rw [abs_of_nonneg (Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1_le))]
    exact Finset.prod_le_one₀ (fun n _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1_le))
      fun n _ ↦ sub_le_self 1 (pow_nonneg hq0.le _)
  simp only [rhsFivePoly, map_mul]
  refine (abs_mul_five_sub_le (hb b₁ 8 hq8_0 hq8_1) (hb b₂ 8 hq8_0 hq8_1)
    (hb b₃ 8 hq8_0 hq8_1) (hb b₄ 16 hq16_0 hq16_1) (hap 8 b₂) (hap 8 b₃) (hap 16 b₄) (hap 16 b₅)
    (abs_apProd_sub_qPochhammerInf_le (by decide) N hq0 hq1)
    (abs_apProd_sub_qPochhammerInf_le (by decide) N hq0 hq1)
    (abs_apProd_sub_qPochhammerInf_le (by decide) N hq0 hq1)
    (abs_apProd_sub_qPochhammerInf_le (by decide) N hq0 hq1)
    (abs_apProd_sub_qPochhammerInf_le (by decide) N hq0 hq1)).trans_eq (by ring)

private lemma X_pow_succ_dvd_mul_pentagonal_sub_rhs {exp den : ℕ → ℕ} (b₁ b₂ b₃ b₄ b₅ N : ℕ)
    (F : ℤ⟦X⟧)
    (hF : (X : ℤ⟦X⟧) ^ (N + 1) ∣ F - ∑ n ∈ Finset.range (N + 1),
      (X : ℤ⟦X⟧) ^ (exp n) *
        invOfUnit (∏ i ∈ Finset.range (den n), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1)
    (hden : ∀ n ∈ Finset.range (N + 1), den n ≤ 2 * N + 1)
    (hexp_pre : ∀ n : ℕ, n ≤ exp n) (hexp_tail : ∀ i : ℕ, N + 1 + i ≤ exp (i + (N + 1)))
    (hsumm : ∀ {q : ℝ}, ‖q‖ < 1 → Summable fun n : ℕ ↦ q ^ exp n / TauCeti.qPochhammer q q (den n))
    (hid : ∀ {q : ℝ}, ‖q‖ < 1 →
      (∑' n : ℕ, q ^ exp n / TauCeti.qPochhammer q q (den n)) =
        TauCeti.qPochhammerInf (q ^ b₁) (q ^ 8) * TauCeti.qPochhammerInf (q ^ b₂) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ b₃) (q ^ 8) * TauCeti.qPochhammerInf (q ^ b₄) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ b₅) (q ^ 16) / TauCeti.qPochhammerInf q q)
    (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ (N + 1) ∣ map (Int.castRingHom R) F * pentagonalSeries R -
      ((Polynomial.map (Int.castRingHom R)
        (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N) : Polynomial R) : R⟦X⟧) := by
  have hzero := eq_zero_of_eval_inv_le
    (lhsPoly exp den N - rhsFivePoly b₁ b₂ b₃ b₄ b₅ N) N 16 (by norm_num) fun M hM ↦ by
      have hMpos : (0 : ℝ) < M := by positivity
      have hq0 : 0 < (1 : ℝ) / M := by positivity
      have hq1 : (1 : ℝ) / M ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)
      have hqnorm : ‖(1 : ℝ) / M‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; linarith
      have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm
      set L := ∑' n : ℕ, ((1 : ℝ) / M) ^ exp n /
        TauCeti.qPochhammer ((1 : ℝ) / M) ((1 : ℝ) / M) (den n)
      have hmul : TauCeti.qPochhammerInf ((1 : ℝ) / M) ((1 : ℝ) / M) * L =
          TauCeti.qPochhammerInf (((1 : ℝ) / M) ^ b₁) (((1 : ℝ) / M) ^ 8) *
            TauCeti.qPochhammerInf (((1 : ℝ) / M) ^ b₂) (((1 : ℝ) / M) ^ 8) *
            TauCeti.qPochhammerInf (((1 : ℝ) / M) ^ b₃) (((1 : ℝ) / M) ^ 8) *
            TauCeti.qPochhammerInf (((1 : ℝ) / M) ^ b₄) (((1 : ℝ) / M) ^ 16) *
            TauCeti.qPochhammerInf (((1 : ℝ) / M) ^ b₅) (((1 : ℝ) / M) ^ 16) := by
        rw [show L = _ from hid hqnorm]; field_simp [hne]
      have hl : |Polynomial.aeval ((1 : ℝ) / M) (lhsPoly exp den N) -
          TauCeti.qPochhammerInf ((1 : ℝ) / M) ((1 : ℝ) / M) * L| ≤
          6 * ((1 : ℝ) / M) ^ (N + 1) := by
        rw [abs_sub_comm]
        exact abs_lhsPoly_eval_sub_le exp den N hq0 hq1 hden hexp_pre hexp_tail (hsumm hqnorm)
      have hr : |TauCeti.qPochhammerInf ((1 : ℝ) / M) ((1 : ℝ) / M) * L -
          Polynomial.aeval ((1 : ℝ) / M) (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N)| ≤
          10 * ((1 : ℝ) / M) ^ (N + 1) := by
        rw [hmul]; exact rhsFivePoly_eval_sub_le b₁ b₂ b₃ b₄ b₅ N hq0 hq1
      rw [map_sub]
      calc |Polynomial.aeval ((1 : ℝ) / M) (lhsPoly exp den N) -
              Polynomial.aeval ((1 : ℝ) / M) (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N)|
          ≤ _ + _ := abs_sub_le _ _ _
        _ ≤ 6 * ((1 : ℝ) / M) ^ (N + 1) + 10 * ((1 : ℝ) / M) ^ (N + 1) := add_le_add hl hr
        _ = 16 / (M : ℝ) ^ (N + 1) := by rw [one_div, inv_pow]; ring
  have hZ : (X : ℤ⟦X⟧) ^ (N + 1) ∣
      F * pentagonalSeries ℤ - (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N : ℤ⟦X⟧) := by
    have h1 := apProdPoly_mem_sub hF (X_pow_succ_dvd_pentagonal_sub_prod (R := ℤ) N (2 * N + 1)
      (by omega))
    rw [lhsPoly_coe_eq exp den N hden] at h1
    have h2 : (X : ℤ⟦X⟧) ^ (N + 1) ∣
        (lhsPoly exp den N : ℤ⟦X⟧) - (rhsFivePoly b₁ b₂ b₃ b₄ b₅ N : ℤ⟦X⟧) := by
      rw [X_pow_dvd_iff]; intro k hk
      have hk' := hzero k (Nat.lt_succ_iff.mp hk); rw [Polynomial.coeff_sub, sub_eq_zero] at hk'
      rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, hk', sub_self]
    simpa only [sub_add_sub_cancel] using dvd_add h1 h2
  simpa only [map_pow, map_X, map_sub, map_mul, map_pentagonalSeries,
    ← Polynomial.polynomial_map_coe] using map_dvd (map (Int.castRingHom R)) hZ

end AnalyticToPolynomialLift

/-! ### Truncation and infinite-product identities -/

section ProductIdentities

private lemma trunc_eq_of_X_pow_succ_dvd_sub {R : Type*} [CommRing R] {N : ℕ} {A B : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ (N + 1) ∣ A - B) : trunc (N + 1) A = trunc (N + 1) B := by
  ext k; simp only [coeff_trunc]
  split_ifs with hk
  · have h0 := X_pow_dvd_iff.mp h k hk; rwa [map_sub, sub_eq_zero] at h0
  · rfl

private lemma coe_rhsFivePoly_map {R : Type*} [CommRing R] (b₂ b₃ b₄ b₅ N : ℕ) :
    ((Polynomial.map (Int.castRingHom R) (rhsFivePoly 8 b₂ b₃ b₄ b₅ N) : Polynomial R) : R⟦X⟧) =
      (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + b₂))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + b₃))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + b₄))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + b₅))) := by
  rw [rhsFivePoly, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul]
  simp only [coe_apProdPoly_map]
  rw [Finset.prod_congr rfl fun n (_ : n ∈ Finset.range (N + 1)) ↦
    show (1 - (X : R⟦X⟧) ^ (8 * n + 8)) = 1 - (X : R⟦X⟧) ^ (8 * (n + 1)) by
      rw [show 8 * n + 8 = 8 * (n + 1) by omega]]

/-- Degree-`N` polynomial truncation of Slater's first modulo-16 identity over any commutative ring
`R`, requiring no topology on `R`. -/
theorem trunc_slaterModSixteenEvenSeries_mul_pentagonalSeries (R : Type*) [CommRing R] (N : ℕ) :
    trunc (N + 1) (slaterModSixteenEvenSeries R * pentagonalSeries R) =
      trunc (N + 1)
        ((∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + 10)))) := by
  refine trunc_eq_of_X_pow_succ_dvd_sub ?_
  rw [← coe_rhsFivePoly_map, ← map_slaterModSixteenEvenSeries (Int.castRingHom R)]
  refine X_pow_succ_dvd_mul_pentagonal_sub_rhs 8 7 1 6 10 N (slaterModSixteenEvenSeries ℤ) ?_
    (fun n hn ↦ by rw [Finset.mem_range] at hn; omega) (fun n ↦ by nlinarith)
    (fun i ↦ by nlinarith) (fun hq ↦ QCalculus.summable_slaterModSixteenEven hq)
    (fun {q} hq ↦ by simpa only [pow_one] using QCalculus.tsum_slaterModSixteenEven hq) R
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_slaterModSixteenEvenSeries_eq_sum_range ℤ hk, sub_self]

/-- Degree-`N` polynomial truncation of Slater's second modulo-16 identity over any commutative ring
`R`, requiring no topology on `R`. -/
theorem trunc_slaterModSixteenOddSeries_mul_pentagonalSeries (R : Type*) [CommRing R] (N : ℕ) :
    trunc (N + 1) (slaterModSixteenOddSeries R * pentagonalSeries R) =
      trunc (N + 1)
        ((∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
          (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + 14)))) := by
  refine trunc_eq_of_X_pow_succ_dvd_sub ?_
  rw [← coe_rhsFivePoly_map, ← map_slaterModSixteenOddSeries (Int.castRingHom R)]
  refine X_pow_succ_dvd_mul_pentagonal_sub_rhs 8 5 3 2 14 N (slaterModSixteenOddSeries ℤ) ?_
    (fun n hn ↦ by rw [Finset.mem_range] at hn; omega) (fun n ↦ by nlinarith)
    (fun i ↦ by nlinarith) (fun hq ↦ QCalculus.summable_slaterModSixteenOdd hq)
    (fun hq ↦ QCalculus.tsum_slaterModSixteenOdd hq) R
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_slaterModSixteenOddSeries_eq_sum_range ℤ hk, sub_self]

private lemma eq_expand_pentagonal_mul_four_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {F : R⟦X⟧} (b₂ b₃ b₄ b₅ : ℕ)
    (htrunc : ∀ N : ℕ, trunc (N + 1) F = trunc (N + 1)
      ((∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + b₂))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * n + b₃))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + b₄))) *
        (∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (16 * n + b₅))))) :
    F = expand 8 (by decide) (pentagonalSeries R) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + b₂))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + b₃))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + b₄))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + b₅))) := by
  ext N
  have h1 := congrArg (fun p : Polynomial R ↦ p.coeff N) (htrunc N)
  simp only [coeff_trunc, Nat.lt_succ_self, ↓reduceIte] at h1
  have h8 : (X : R⟦X⟧) ^ (N + 1) ∣ expand 8 (by decide) (pentagonalSeries R) -
      ∏ n ∈ Finset.range (N + 1), (1 - (X : R⟦X⟧) ^ (8 * (n + 1))) := by
    rw [expand_pentagonalSeries_eq_tprod]
    simpa only [mul_add, mul_one] using apProdPoly_dvd_tprod (R := R) (c := 8) (b := 8)
      (by decide) N
  have hprod := apProdPoly_mem_sub (apProdPoly_mem_sub (apProdPoly_mem_sub (apProdPoly_mem_sub h8
    (apProdPoly_dvd_tprod (R := R) (c := 8) (b := b₂) (by decide) N))
    (apProdPoly_dvd_tprod (R := R) (c := 8) (b := b₃) (by decide) N))
    (apProdPoly_dvd_tprod (R := R) (c := 16) (b := b₄) (by decide) N))
    (apProdPoly_dvd_tprod (R := R) (c := 16) (b := b₅) (by decide) N)
  have h2 := X_pow_dvd_iff.mp hprod N (Nat.lt_succ_self N)
  rw [map_sub, sub_eq_zero] at h2; exact h1.trans h2.symm

/-- **Slater's first modulo-16 Rogers--Ramanujan identity** in `R⟦X⟧` over any Hausdorff
commutative ring `R`:
$\left(\sum_{n=0}^{\infty} \frac{X^{2n^2}}{(X; X)_{2n}}\right) (X; X)_\infty
= (X^8; X^8)_\infty (X^7; X^8)_\infty (X; X^8)_\infty
  (X^6; X^{16})_\infty (X^{10}; X^{16})_\infty$. -/
theorem slaterModSixteenEvenSeries_mul_pentagonalSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    slaterModSixteenEvenSeries R * pentagonalSeries R =
      expand 8 (by decide) (pentagonalSeries R) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) :=
  eq_expand_pentagonal_mul_four_tprod 7 1 6 10
    (trunc_slaterModSixteenEvenSeries_mul_pentagonalSeries R)

/-- **Slater's second modulo-16 Rogers--Ramanujan identity** in `R⟦X⟧` over any Hausdorff
commutative ring `R`:
$\left(\sum_{n=0}^{\infty} \frac{X^{2n(n+1)}}{(X; X)_{2n+1}}\right) (X; X)_\infty
= (X^8; X^8)_\infty (X^5; X^8)_\infty (X^3; X^8)_\infty
  (X^2; X^{16})_\infty (X^{14}; X^{16})_\infty$. -/
theorem slaterModSixteenOddSeries_mul_pentagonalSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    slaterModSixteenOddSeries R * pentagonalSeries R =
      expand 8 (by decide) (pentagonalSeries R) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) :=
  eq_expand_pentagonal_mul_four_tprod 5 3 2 14
    (trunc_slaterModSixteenOddSeries_mul_pentagonalSeries R)

end ProductIdentities

/-! ### Initial coefficients over `ℤ` -/

section InitialCoefficients

/-- The initial coefficients `0..4` of `PowerSeries.slaterModSixteenEvenSeries ℤ` are
`1, 0, 1, 1, 2`. -/
theorem slaterModSixteenEvenSeries_low_coeffs :
    coeff 0 (slaterModSixteenEvenSeries ℤ) = 1 ∧
      coeff 1 (slaterModSixteenEvenSeries ℤ) = 0 ∧
      coeff 2 (slaterModSixteenEvenSeries ℤ) = 1 ∧
      coeff 3 (slaterModSixteenEvenSeries ℤ) = 1 ∧
      coeff 4 (slaterModSixteenEvenSeries ℤ) = 2 := by
  set P2 : ℤ⟦X⟧ := invOfUnit (∏ i ∈ Finset.range 2, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1
  have hprod : (∏ i ∈ Finset.range 2, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = 1 - X - X ^ 2 + X ^ 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
  have hP2_mul : (1 - (X : ℤ⟦X⟧) - X ^ 2 + X ^ 3) * P2 = 1 := by
    simpa only [← hprod] using mul_invOfUnit _ 1 (constantCoeff_prod_one_sub_X_pow ℤ 2)
  have hP2_rec : P2 = 1 + (X * P2 + X ^ 2 * P2 - X ^ 3 * P2) := by
    calc P2 = P2 - ((1 - (X : ℤ⟦X⟧) - X ^ 2 + X ^ 3) * P2 - 1) := by
          rw [hP2_mul, sub_self, sub_zero]
      _ = 1 + (X * P2 + X ^ 2 * P2 - X ^ 3 * P2) := by ring
  have hc0 : coeff 0 P2 = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact (constantCoeff_invOfUnit _ 1).trans (by simp)
  have hc1 : coeff 1 P2 = 1 := by
    conv_lhs => rw [hP2_rec]
    rw [map_add, map_sub, map_add, coeff_one, ite_eq_right_iff.mpr (by decide), zero_add,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow_mul']; simp [hc0]
  have hc2 : coeff 2 P2 = 2 := by
    conv_lhs => rw [hP2_rec]
    rw [map_add, map_sub, map_add, coeff_one, ite_eq_right_iff.mpr (by decide), zero_add,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow_mul']; simp [hc0, hc1]
  have heq : ∀ k ≤ 4, coeff k (slaterModSixteenEvenSeries ℤ) =
      coeff k (1 + X ^ 2 * P2 : ℤ⟦X⟧) := fun k hk ↦ by
    rw [coeff_slaterModSixteenEvenSeries_eq_sum_range ℤ (B := 5) (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (X : ℤ⟦X⟧) ^ (2 * 0 ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * 0), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1 = 1 := by
      simpa using mul_invOfUnit (1 : ℤ⟦X⟧) 1 (map_one _)
    have h1 : (X : ℤ⟦X⟧) ^ (2 * 1 ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1 = X ^ 2 * P2 := rfl
    have hz : ∀ n, 2 ≤ n → coeff k ((X : ℤ⟦X⟧) ^ (2 * n ^ 2) *
        invOfUnit (∏ i ∈ Finset.range (2 * n), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1) = 0 :=
      fun n hn ↦ X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧)
        (show k + 1 ≤ 2 * n ^ 2 by nlinarith)) _) k (Nat.lt_succ_self k)
    rw [h0, h1, map_add, map_add, map_add, hz 2 (by omega), hz 3 (by omega), hz 4 (by omega),
      add_zero, add_zero, add_zero]
  refine ⟨coeff_slaterModSixteenEvenSeries_zero ℤ, ?_, ?_, ?_, ?_⟩
  · rw [heq 1 (by omega), map_add, coeff_X_pow_mul']; simp
  · rw [heq 2 (by omega), map_add, coeff_X_pow_mul']; simp [hc0]
  · rw [heq 3 (by omega), map_add, coeff_X_pow_mul']; simp [hc1]
  · rw [heq 4 (by omega), map_add, coeff_X_pow_mul']; simp [hc2]

/-- The initial coefficients `0..4` of `PowerSeries.slaterModSixteenOddSeries ℤ` are
`1, 1, 1, 1, 2`. -/
theorem slaterModSixteenOddSeries_low_coeffs :
    coeff 0 (slaterModSixteenOddSeries ℤ) = 1 ∧
      coeff 1 (slaterModSixteenOddSeries ℤ) = 1 ∧
      coeff 2 (slaterModSixteenOddSeries ℤ) = 1 ∧
      coeff 3 (slaterModSixteenOddSeries ℤ) = 1 ∧
      coeff 4 (slaterModSixteenOddSeries ℤ) = 2 := by
  set P1 : ℤ⟦X⟧ := invOfUnit (∏ i ∈ Finset.range 1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1
  set P3 : ℤ⟦X⟧ := invOfUnit (∏ i ∈ Finset.range 3, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1
  have hprod1 : (∏ i ∈ Finset.range 1, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = 1 - X := by
    rw [Finset.prod_range_one, zero_add, pow_one]
  have hP1_mul : (1 - (X : ℤ⟦X⟧)) * P1 = 1 := by
    simpa only [← hprod1] using mul_invOfUnit _ 1 (constantCoeff_prod_one_sub_X_pow ℤ 1)
  have hP1_rec : P1 = 1 + X * P1 := by
    calc P1 = P1 - ((1 - (X : ℤ⟦X⟧)) * P1 - 1) := by rw [hP1_mul, sub_self, sub_zero]
      _ = 1 + X * P1 := by ring
  have hP1_coeff : ∀ m : ℕ, coeff m P1 = 1 := fun m ↦ by
    induction m with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply]; exact (constantCoeff_invOfUnit _ 1).trans (by simp)
    | succ m ih =>
      conv_lhs => rw [hP1_rec]
      rw [map_add, coeff_succ_X_mul, coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), zero_add, ih]
  have hP3_0 : coeff 0 P3 = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact (constantCoeff_invOfUnit _ 1).trans (by simp)
  have heq : ∀ k ≤ 4, coeff k (slaterModSixteenOddSeries ℤ) =
      coeff k (P1 + X ^ 4 * P3 : ℤ⟦X⟧) := fun k hk ↦ by
    rw [coeff_slaterModSixteenOddSeries_eq_sum_range ℤ (B := 5) (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (X : ℤ⟦X⟧) ^ (2 * 0 * (0 + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * 0 + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1 = P1 := by
      rw [mul_zero, zero_mul, pow_zero, one_mul]
    have h1 : (X : ℤ⟦X⟧) ^ (2 * 1 * (1 + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * 1 + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1 =
        X ^ 4 * P3 := rfl
    have hz : ∀ n, 2 ≤ n → coeff k ((X : ℤ⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (∏ i ∈ Finset.range (2 * n + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1) = 0 :=
      fun n hn ↦ X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧)
        (show k + 1 ≤ 2 * n * (n + 1) by nlinarith)) _) k (Nat.lt_succ_self k)
    rw [h0, h1, map_add, map_add, map_add, hz 2 (by omega), hz 3 (by omega), hz 4 (by omega),
      add_zero, add_zero, add_zero]
  refine ⟨coeff_slaterModSixteenOddSeries_zero ℤ, ?_, ?_, ?_, ?_⟩
  · rw [heq 1 (by omega), map_add, hP1_coeff 1, coeff_X_pow_mul']; simp
  · rw [heq 2 (by omega), map_add, hP1_coeff 2, coeff_X_pow_mul']; simp
  · rw [heq 3 (by omega), map_add, hP1_coeff 3, coeff_X_pow_mul']; simp
  · rw [heq 4 (by omega), map_add, hP1_coeff 4, coeff_X_pow_mul']; simp [hP3_0]

end InitialCoefficients

end PowerSeries
