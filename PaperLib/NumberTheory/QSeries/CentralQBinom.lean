module

public import PaperLib.NumberTheory.QSeries.CyclotomicQBinom
public import Mathlib.RingTheory.Localization.LocalizationLocalization

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# Pentagonal Congruence and Liu's Central $q$-Binomial Congruence

This module establishes two cyclotomic congruence results over $\mathbb{Z}[X]$, $\mathbb{Q}[X]$,
and the localization $\mathbb{Q}[X]_{(\Phi_n(X))} \subset \mathbb{Q}(X)$:

1. **Pentagonal congruence modulo $\Phi_n(X)$**
   (`QAnalogue.cyclotomic_dvd_polyPentagonalR_sub_one`): $R_n(X) \equiv 1 \pmod{\Phi_n(X)}$
   in $\mathbb{Z}[X]$ (and over any commutative ring $R$) for every $n \ge 1$.
2. **Liu's central $q$-binomial congruence modulo $\Phi_n(X)$**: both sides of
   \[
     \sum_{k = 1}^{\lfloor n / 2 \rfloor} \frac{X^{-k(k-1)}}{[2k]_X} \binom{2k}{k}_X
     \equiv \frac{(1 - X)(1 - R_n(X))}{1 - X^n} \pmod{\Phi_n(X)}
   \]
   belong canonically to the localization $\mathbb{Q}[X]_{(\Phi_n(X))} \subset \mathbb{Q}(X)$
   via `QAnalogue.localizationAtPrimeToRatFunc`, and their difference lies in the maximal ideal
   $\Phi_n(X)\,\mathbb{Q}[X]_{(\Phi_n(X))}$
   (`QAnalogue.centralQBinomSum_sub_mem_maximalIdeal_atPrime`). An explicit cleared-denominator
   polynomial divisibility (`QAnalogue.cyclotomic_dvd_centralQBinomSum_sub_cleared`) is also
   provided.

## Main declarations

- `QAnalogue.cyclotomic_dvd_polyPentagonalR_sub_one_int`,
  `QAnalogue.cyclotomic_dvd_polyPentagonalR_sub_one`: $R_n(X) \equiv 1 \pmod{\Phi_n(X)}$ for
  $n \ge 1$.
- `QAnalogue.cyclotomicIdeal`, `QAnalogue.mem_cyclotomicIdeal_iff`,
  `QAnalogue.isPrime_cyclotomicIdeal`, `QAnalogue.instIsPrimeCyclotomicIdeal`: the prime ideal
  $(\Phi_n(X)) \subset \mathbb{Q}[X]$ for $n \ge 1$.
- `QAnalogue.localizationAtPrimeToRatFunc`, `QAnalogue.localizationAtPrimeToRatFunc_mk'`,
  `QAnalogue.localizationAtPrimeToRatFunc_algebraMap`,
  `QAnalogue.localizationAtPrimeToRatFunc_injective`: canonical injective $\mathbb{Q}[X]$-algebra
  map $\mathbb{Q}[X]_{(\Phi_n(X))} \to \mathbb{Q}(X)$.
- `QAnalogue.centralQBinomSum`, `QAnalogue.centralQBinomSum_zero`,
  `QAnalogue.centralQBinomSum_one`, `QAnalogue.pentagonalQuotRatFunc`,
  `QAnalogue.pentagonalQuotRatFunc_one`: the left- and right-hand sides of Liu's central
  $q$-binomial congruence in $\mathbb{Q}(X)$ and their base evaluations.
- `QAnalogue.centralQBinomSum_mem_localization_atPrime`,
  `QAnalogue.pentagonalQuotRatFunc_mem_localization_atPrime`,
  `QAnalogue.centralQBinomSum_sub_mem_map_cyclotomicIdeal`,
  `QAnalogue.centralQBinomSum_sub_mem_maximalIdeal_atPrime`: membership in
  $\mathbb{Q}[X]_{(\Phi_n(X))}$ and congruence modulo
  $\Phi_n(X)\,\mathbb{Q}[X]_{(\Phi_n(X))}$.
- `QAnalogue.cyclotomic_dvd_centralQBinomSum_sub_cleared`: cleared-denominator form over
  $\mathbb{Q}[X]$.

## References

* Yifan Chen, Chang Xu, Xiaoxia Wang, *Some new results about $q$-trinomial coefficients*,
  arXiv:2202.09781 (2022) (source licensed under CC BY 4.0).
-/

namespace QAnalogue

open scoped Polynomial

section PentagonalMod

/-- Over $\mathbb{Z}[X]$, Liu's pentagonal polynomial satisfies $R_n(X) \equiv 1 \pmod{\Phi_n(X)}$
for every $n \ge 1$. -/
public theorem cyclotomic_dvd_polyPentagonalR_sub_one_int {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.cyclotomic n ℤ ∣ polyPentagonalR ℤ n - 1 := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, Polynomial.map_sub,
    Polynomial.map_one, map_polyPentagonalR, map_sub, map_one, aeval_polyPentagonalR]
  have hid := pentagonalR_eq_sum_qBinom_sub ζ hn
  have hzero :
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : CyclotomicField n ℚ) ^ k * ζ ^ (k * (k - 1) / 2) *
          (qBinom ζ (n - k) k + ζ ^ (n - k) * qBinom ζ (n - k - 1) (k - 1))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpoly :
        (1 - Polynomial.X ^ (n - k) : ℤ[X]) *
            (polyQBinom ℤ (n - k) k + Polynomial.X ^ (n - k) * polyQBinom ℤ (n - k - 1) (k - 1)) =
          (1 - Polynomial.X ^ n) * polyQBinom ℤ (n - k) k := by
      have habs : (1 - Polynomial.X ^ k : ℤ[X]) * polyQBinom ℤ (n - k) k =
          (1 - Polynomial.X ^ (n - k)) * polyQBinom ℤ (n - k - 1) (k - 1) := by
        have hmul := congrArg ((1 - Polynomial.X : ℤ[X]) * ·)
          (qBinom_succ_mul_qInt (Polynomial.X : ℤ[X]) (n - k - 1) (k - 1))
        have hd : n - k - 1 + 1 = n - k := by omega
        have hk' : k - 1 + 1 = k := by omega
        rw [hd, hk'] at hmul
        calc
          (1 - Polynomial.X ^ k : ℤ[X]) * polyQBinom ℤ (n - k) k
            = ((1 - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) k) *
                qBinom (Polynomial.X : ℤ[X]) (n - k) k := by
              rw [one_sub_mul_qInt, polyQBinom_def]
          _ = (1 - Polynomial.X) *
                (qBinom (Polynomial.X : ℤ[X]) (n - k) k * qInt (Polynomial.X : ℤ[X]) k) := by
              ring
          _ = (1 - Polynomial.X) *
                (qInt (Polynomial.X : ℤ[X]) (n - k) *
                  qBinom (Polynomial.X : ℤ[X]) (n - k - 1) (k - 1)) := hmul
          _ = ((1 - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) (n - k)) *
                qBinom (Polynomial.X : ℤ[X]) (n - k - 1) (k - 1) := by ring
          _ = (1 - Polynomial.X ^ (n - k)) * polyQBinom ℤ (n - k - 1) (k - 1) := by
              rw [one_sub_mul_qInt, polyQBinom_def]
      have hpow_n : (Polynomial.X : ℤ[X]) ^ (n - k) * Polynomial.X ^ k = Polynomial.X ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        (1 - Polynomial.X ^ (n - k) : ℤ[X]) *
            (polyQBinom ℤ (n - k) k + Polynomial.X ^ (n - k) * polyQBinom ℤ (n - k - 1) (k - 1))
          = (1 - Polynomial.X ^ (n - k)) * polyQBinom ℤ (n - k) k +
              Polynomial.X ^ (n - k) *
                ((1 - Polynomial.X ^ (n - k)) * polyQBinom ℤ (n - k - 1) (k - 1)) := by ring
        _ = (1 - Polynomial.X ^ (n - k)) * polyQBinom ℤ (n - k) k +
              Polynomial.X ^ (n - k) * ((1 - Polynomial.X ^ k) * polyQBinom ℤ (n - k) k) := by
            rw [habs]
        _ = (1 - Polynomial.X ^ (n - k) * Polynomial.X ^ k) * polyQBinom ℤ (n - k) k := by ring
        _ = (1 - Polynomial.X ^ n) * polyQBinom ℤ (n - k) k := by rw [hpow_n]
    have haev := congrArg (Polynomial.aeval ζ) hpoly
    simp only [map_mul, map_sub, map_add, map_one, map_pow, Polynomial.aeval_X, aeval_polyQBinom,
      hζ.pow_eq_one, sub_self, zero_mul] at haev
    have hnk_ne : (1 : CyclotomicField n ℚ) - ζ ^ (n - k) ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    rw [(mul_eq_zero.mp haev).resolve_left hnk_ne, mul_zero]
  rw [hid, hzero, add_zero, sub_self]

/-- Over any commutative ring `R`, Liu's pentagonal polynomial satisfies
$R_n(X) \equiv 1 \pmod{\Phi_n(X)}$ for every $n \ge 1$. -/
public theorem cyclotomic_dvd_polyPentagonalR_sub_one (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.cyclotomic n R ∣ polyPentagonalR R n - 1 := by
  have hmap := Polynomial.map_dvd (Int.castRingHom R)
    (cyclotomic_dvd_polyPentagonalR_sub_one_int hn)
  simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_one,
    map_polyPentagonalR] using hmap

end PentagonalMod

section LiuCentralQBinom

/-- The principal ideal generated by $\Phi_n(X)$ in $\mathbb{Q}[X]$. -/
@[expose] public noncomputable def cyclotomicIdeal (n : ℕ) : Ideal ℚ[X] :=
  Ideal.span {Polynomial.cyclotomic n ℚ}

/-- Explicit unfolding of `QAnalogue.cyclotomicIdeal`. -/
public lemma cyclotomicIdeal_def (n : ℕ) :
    cyclotomicIdeal n = Ideal.span {Polynomial.cyclotomic n ℚ} := rfl

/-- Membership in `QAnalogue.cyclotomicIdeal n` is divisibility by $\Phi_n(X)$ in
$\mathbb{Q}[X]$. -/
@[simp, grind =]
public lemma mem_cyclotomicIdeal_iff (n : ℕ) (p : ℚ[X]) :
    p ∈ cyclotomicIdeal n ↔ Polynomial.cyclotomic n ℚ ∣ p := by
  rw [cyclotomicIdeal_def, Ideal.mem_span_singleton]

/-- For $n \ge 1$, the cyclotomic ideal $(\Phi_n(X)) \subset \mathbb{Q}[X]$ is prime. -/
public lemma isPrime_cyclotomicIdeal {n : ℕ} (hn : 1 ≤ n) : (cyclotomicIdeal n).IsPrime := by
  rw [cyclotomicIdeal_def,
    Ideal.span_singleton_prime (Polynomial.cyclotomic_ne_zero n ℚ)]
  exact (Polynomial.cyclotomic.irreducible_rat hn).prime

/-- Prime-ideal instance on `QAnalogue.cyclotomicIdeal n` for `[NeZero n]`. -/
public instance instIsPrimeCyclotomicIdeal {n : ℕ} [NeZero n] : (cyclotomicIdeal n).IsPrime :=
  isPrime_cyclotomicIdeal (Nat.pos_of_ne_zero (NeZero.ne n))

/-- The canonical $\mathbb{Q}[X]$-algebra homomorphism
$\mathbb{Q}[X]_{(\Phi_n(X))} \to \mathbb{Q}(X)$ for `[NeZero n]`. -/
@[expose] public noncomputable def localizationAtPrimeToRatFunc (n : ℕ) [NeZero n] :
    Localization.AtPrime (cyclotomicIdeal n) →ₐ[ℚ[X]] RatFunc ℚ :=
  (FractionRing.algEquiv ℚ[X] (RatFunc ℚ)).toAlgHom.comp
    (IsScalarTower.toAlgHom ℚ[X] (Localization.AtPrime (cyclotomicIdeal n)) (FractionRing ℚ[X]))

/-- Evaluation of `localizationAtPrimeToRatFunc` on `IsLocalization.mk'` fractions. -/
@[simp]
public lemma localizationAtPrimeToRatFunc_mk' (n : ℕ) [NeZero n] (p : ℚ[X])
    (s : (cyclotomicIdeal n).primeCompl) :
    localizationAtPrimeToRatFunc n
        (IsLocalization.mk' (Localization.AtPrime (cyclotomicIdeal n)) p s) =
      algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) (s : ℚ[X]) := by
  let A := Localization.AtPrime (cyclotomicIdeal n)
  have hs_nzd : (s : ℚ[X]) ∈ nonZeroDivisors ℚ[X] :=
    (cyclotomicIdeal n).primeCompl_le_nonZeroDivisors s.property
  have hs0 : algebraMap ℚ[X] (FractionRing ℚ[X]) (s : ℚ[X]) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs_nzd
  have hspec : algebraMap A (FractionRing ℚ[X]) (IsLocalization.mk' A p s) *
      algebraMap ℚ[X] (FractionRing ℚ[X]) (s : ℚ[X]) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) p := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] A (FractionRing ℚ[X]) (s : ℚ[X]), ← map_mul,
      IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply ℚ[X] A (FractionRing ℚ[X]) p]
  have hfrac : algebraMap A (FractionRing ℚ[X]) (IsLocalization.mk' A p s) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) p / algebraMap ℚ[X] (FractionRing ℚ[X]) (s : ℚ[X]) :=
    eq_div_of_mul_eq hs0 hspec
  rw [localizationAtPrimeToRatFunc, AlgHom.comp_apply]
  change (FractionRing.algEquiv ℚ[X] (RatFunc ℚ))
      (algebraMap A (FractionRing ℚ[X]) (IsLocalization.mk' A p s)) = _
  rw [hfrac, map_div₀]
  simp only [AlgEquiv.commutes]

/-- Compatibility of `localizationAtPrimeToRatFunc` with `algebraMap ℚ[X]`. -/
public lemma localizationAtPrimeToRatFunc_algebraMap (n : ℕ) [NeZero n] (p : ℚ[X]) :
    localizationAtPrimeToRatFunc n
        (algebraMap ℚ[X] (Localization.AtPrime (cyclotomicIdeal n)) p) =
      algebraMap ℚ[X] (RatFunc ℚ) p :=
  (localizationAtPrimeToRatFunc n).commutes p

/-- The canonical map `localizationAtPrimeToRatFunc n` is injective. -/
public theorem localizationAtPrimeToRatFunc_injective (n : ℕ) [NeZero n] :
    Function.Injective (localizationAtPrimeToRatFunc n) := by
  intro x y hxy
  obtain ⟨⟨p₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (cyclotomicIdeal n).primeCompl x
  obtain ⟨⟨p₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (cyclotomicIdeal n).primeCompl y
  rw [localizationAtPrimeToRatFunc_mk', localizationAtPrimeToRatFunc_mk'] at hxy
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) (s₁ : ℚ[X]) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp
      ((cyclotomicIdeal n).primeCompl_le_nonZeroDivisors s₁.property))
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) (s₂ : ℚ[X]) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp
      ((cyclotomicIdeal n).primeCompl_le_nonZeroDivisors s₂.property))
  have hcross : algebraMap ℚ[X] (RatFunc ℚ) (p₁ * (s₂ : ℚ[X])) =
      algebraMap ℚ[X] (RatFunc ℚ) (p₂ * (s₁ : ℚ[X])) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h1 h2).mp hxy
  have hpoly : (s₂ : ℚ[X]) * p₁ = (s₁ : ℚ[X]) * p₂ := by
    have hp := RatFunc.algebraMap_injective ℚ hcross
    linear_combination hp
  exact IsLocalization.mk'_eq_of_eq hpoly.symm

/-- Left-hand side of Liu's central $q$-binomial congruence in $\mathbb{Q}(X)$:
$\sum_{k = 1}^{\lfloor n / 2 \rfloor} \frac{X^{-k(k-1)}}{[2k]_X} \binom{2k}{k}_X$. -/
@[expose] public noncomputable def centralQBinomSum (n : ℕ) : RatFunc ℚ :=
  ∑ k ∈ Finset.Icc 1 (n / 2),
    ((RatFunc.X : RatFunc ℚ) ^ (k * (k - 1)))⁻¹ / qInt (RatFunc.X : RatFunc ℚ) (2 * k) *
      qBinom (RatFunc.X : RatFunc ℚ) (2 * k) k

/-- Explicit unfolding of `QAnalogue.centralQBinomSum`. -/
public lemma centralQBinomSum_def (n : ℕ) :
    centralQBinomSum n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        ((RatFunc.X : RatFunc ℚ) ^ (k * (k - 1)))⁻¹ / qInt (RatFunc.X : RatFunc ℚ) (2 * k) *
          qBinom (RatFunc.X : RatFunc ℚ) (2 * k) k := rfl

/-- Base case $n = 0$ of `QAnalogue.centralQBinomSum`. -/
@[simp, grind =]
public lemma centralQBinomSum_zero : centralQBinomSum 0 = 0 := by
  simp [centralQBinomSum_def]

/-- Base case $n = 1$ of `QAnalogue.centralQBinomSum`. -/
@[simp, grind =]
public lemma centralQBinomSum_one : centralQBinomSum 1 = 0 := by
  simp [centralQBinomSum_def]

/-- Right-hand side of Liu's central $q$-binomial congruence in $\mathbb{Q}(X)$:
$\frac{(1 - X)(1 - R_n(X))}{1 - X^n}$. -/
@[expose] public noncomputable def pentagonalQuotRatFunc (n : ℕ) : RatFunc ℚ :=
  (1 - (RatFunc.X : RatFunc ℚ)) * (1 - pentagonalR (RatFunc.X : RatFunc ℚ) n) /
    (1 - (RatFunc.X : RatFunc ℚ) ^ n)

/-- Explicit unfolding of `QAnalogue.pentagonalQuotRatFunc`. -/
public lemma pentagonalQuotRatFunc_def (n : ℕ) :
    pentagonalQuotRatFunc n =
      (1 - (RatFunc.X : RatFunc ℚ)) * (1 - pentagonalR (RatFunc.X : RatFunc ℚ) n) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ n) := rfl

/-- Base case $n = 1$ of `QAnalogue.pentagonalQuotRatFunc`. -/
@[simp, grind =]
public lemma pentagonalQuotRatFunc_one : pentagonalQuotRatFunc 1 = 0 := by
  simp [pentagonalQuotRatFunc_def]

private lemma ratFunc_X_pow_ne_one {m : ℕ} (hm : 1 ≤ m) :
    (RatFunc.X : RatFunc ℚ) ^ m ≠ 1 := by
  intro hpow
  have hpoly : (Polynomial.X : ℚ[X]) ^ m = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa only [map_pow, map_one, RatFunc.algebraMap_X] using hpow
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

private lemma qInt_ratFunc_X_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    qInt (RatFunc.X : RatFunc ℚ) m ≠ 0 := by
  intro h0
  have hmul := congrArg ((1 - (RatFunc.X : RatFunc ℚ)) * ·) h0
  rw [one_sub_mul_qInt, mul_zero, sub_eq_zero] at hmul
  exact ratFunc_X_pow_ne_one hm hmul.symm

private lemma algebraMap_polyQInt_ratFunc (m : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ m) = qInt (RatFunc.X : RatFunc ℚ) m := by
  rw [polyQInt_def, map_qInt, RatFunc.algebraMap_X]

private lemma algebraMap_polyQBinom_ratFunc (m r : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ m r) = qBinom (RatFunc.X : RatFunc ℚ) m r := by
  rw [polyQBinom_def, map_qBinom, RatFunc.algebraMap_X]

private lemma not_cyclotomic_dvd_X_pow_mul_polyQInt {n : ℕ} (hn : 1 ≤ n)
    (e : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    ¬ Polynomial.cyclotomic n ℚ ∣ Polynomial.X ^ e * polyQInt ℚ k := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, map_mul, map_pow, Polynomial.aeval_X,
    aeval_polyQInt]
  have hζ0 : ζ ^ e ≠ 0 := pow_ne_zero e (hζ.ne_zero (by omega))
  have hq0 : qInt ζ k ≠ 0 := by
    intro h0
    have hmul := congrArg ((1 - ζ) * ·) h0
    rw [one_sub_mul_qInt, mul_zero, sub_eq_zero] at hmul
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hk2 hmul.symm
  exact mul_ne_zero hζ0 hq0

private lemma centralQBinomSum_eq_sum_absorbed (n : ℕ) :
    centralQBinomSum n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ (2 * k - 1) (k - 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ (k * (k - 1)) * polyQInt ℚ k) := by
  rw [centralQBinomSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : 1 ≤ k := hk.1
  have habs :
      qBinom (RatFunc.X : RatFunc ℚ) (2 * k) k * qInt (RatFunc.X : RatFunc ℚ) k =
        qInt (RatFunc.X : RatFunc ℚ) (2 * k) *
          qBinom (RatFunc.X : RatFunc ℚ) (2 * k - 1) (k - 1) := by
    have h := qBinom_succ_mul_qInt (RatFunc.X : RatFunc ℚ) (2 * k - 1) (k - 1)
    rwa [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h
  have hq2k : qInt (RatFunc.X : RatFunc ℚ) (2 * k) ≠ 0 := qInt_ratFunc_X_ne_zero (by omega)
  have hqk : qInt (RatFunc.X : RatFunc ℚ) k ≠ 0 := qInt_ratFunc_X_ne_zero hk_pos
  have hXpow : (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1)) ≠ 0 :=
    pow_ne_zero _ RatFunc.X_ne_zero
  rw [map_mul, map_pow, RatFunc.algebraMap_X, algebraMap_polyQInt_ratFunc,
    algebraMap_polyQBinom_ratFunc]
  field_simp [hq2k, hqk, hXpow]
  rw [habs]

private lemma pentagonalQuotRatFunc_eq_sum_absorbed {n : ℕ} (hn : 1 ≤ n) :
    pentagonalQuotRatFunc n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        algebraMap ℚ[X] (RatFunc ℚ)
            ((-1 : ℚ[X]) ^ (k - 1) * Polynomial.X ^ (k * (k - 1) / 2) *
              polyQBinom ℚ (n - k - 1) (k - 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ k) := by
  rw [pentagonalQuotRatFunc_def]
  have h1mn : 1 - (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 :=
    sub_ne_zero.mpr (ratFunc_X_pow_ne_one hn).symm
  have hsum_clear :
      (1 - (RatFunc.X : RatFunc ℚ) ^ n) *
          ∑ k ∈ Finset.Icc 1 (n / 2),
            algebraMap ℚ[X] (RatFunc ℚ)
                ((-1 : ℚ[X]) ^ (k - 1) * Polynomial.X ^ (k * (k - 1) / 2) *
                  polyQBinom ℚ (n - k - 1) (k - 1)) /
              algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ k) =
        (1 - (RatFunc.X : RatFunc ℚ)) * (1 - pentagonalR (RatFunc.X : RatFunc ℚ) n) := by
    have hpent := pentagonalR_eq_sum_qBinom_sub (RatFunc.X : RatFunc ℚ) hn
    have hone_sub : (1 : RatFunc ℚ) - pentagonalR (RatFunc.X : RatFunc ℚ) n =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : RatFunc ℚ) ^ (k - 1) * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) *
            (qBinom (RatFunc.X : RatFunc ℚ) (n - k) k +
              (RatFunc.X : RatFunc ℚ) ^ (n - k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)) := by
      rw [hpent, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow_neg : -((-1 : RatFunc ℚ) ^ k) = (-1 : RatFunc ℚ) ^ (k - 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        rw [pow_succ, mul_neg_one, neg_neg]
      rw [← neg_mul, ← neg_mul, hpow_neg]
    rw [hone_sub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : 1 ≤ k := hk.1
    have hqk : qInt (RatFunc.X : RatFunc ℚ) k ≠ 0 := qInt_ratFunc_X_ne_zero hk_pos
    have habs :
        qBinom (RatFunc.X : RatFunc ℚ) (n - k) k * qInt (RatFunc.X : RatFunc ℚ) k =
          qInt (RatFunc.X : RatFunc ℚ) (n - k) *
            qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) := by
      have h := qBinom_succ_mul_qInt (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)
      rwa [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at h
    have hnum_poly :
        (1 - (RatFunc.X : RatFunc ℚ) ^ n) * qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) =
          (1 - (RatFunc.X : RatFunc ℚ)) *
            (qBinom (RatFunc.X : RatFunc ℚ) (n - k) k +
              (RatFunc.X : RatFunc ℚ) ^ (n - k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)) *
            qInt (RatFunc.X : RatFunc ℚ) k := by
      have hpow_n : (RatFunc.X : RatFunc ℚ) ^ (n - k) * (RatFunc.X : RatFunc ℚ) ^ k =
          (RatFunc.X : RatFunc ℚ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hlhs :
          (1 - (RatFunc.X : RatFunc ℚ) ^ n) * qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) =
            (1 - (RatFunc.X : RatFunc ℚ) ^ (n - k)) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) +
              (RatFunc.X : RatFunc ℚ) ^ (n - k) * (1 - (RatFunc.X : RatFunc ℚ) ^ k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) := by
        rw [← hpow_n]; ring
      rw [hlhs, ← one_sub_mul_qInt (RatFunc.X : RatFunc ℚ) (n - k),
        ← one_sub_mul_qInt (RatFunc.X : RatFunc ℚ) k]
      calc
        (1 - (RatFunc.X : RatFunc ℚ)) * qInt (RatFunc.X : RatFunc ℚ) (n - k) *
              qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) +
            (RatFunc.X : RatFunc ℚ) ^ (n - k) *
              ((1 - (RatFunc.X : RatFunc ℚ)) * qInt (RatFunc.X : RatFunc ℚ) k) *
              qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)
          = (1 - (RatFunc.X : RatFunc ℚ)) *
              (qInt (RatFunc.X : RatFunc ℚ) (n - k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)) +
            (1 - (RatFunc.X : RatFunc ℚ)) *
              ((RatFunc.X : RatFunc ℚ) ^ (n - k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) *
                qInt (RatFunc.X : RatFunc ℚ) k) := by ring
        _ = (1 - (RatFunc.X : RatFunc ℚ)) *
              (qBinom (RatFunc.X : RatFunc ℚ) (n - k) k * qInt (RatFunc.X : RatFunc ℚ) k) +
            (1 - (RatFunc.X : RatFunc ℚ)) *
              ((RatFunc.X : RatFunc ℚ) ^ (n - k) *
                qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1) *
                qInt (RatFunc.X : RatFunc ℚ) k) := by rw [← habs]
        _ = (1 - (RatFunc.X : RatFunc ℚ)) *
              (qBinom (RatFunc.X : RatFunc ℚ) (n - k) k +
                (RatFunc.X : RatFunc ℚ) ^ (n - k) *
                  qBinom (RatFunc.X : RatFunc ℚ) (n - k - 1) (k - 1)) *
              qInt (RatFunc.X : RatFunc ℚ) k := by ring
    simp only [map_mul, map_pow, map_neg, map_one, RatFunc.algebraMap_X,
      algebraMap_polyQBinom_ratFunc, algebraMap_polyQInt_ratFunc]
    rw [mul_div_assoc', div_eq_iff hqk]
    linear_combination ((-1 : RatFunc ℚ) ^ (k - 1) *
      (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2)) * hnum_poly
  exact ((eq_div_iff h1mn).mpr (by rw [mul_comm, hsum_clear])).symm

private lemma central_term_congr_mod_cyclotomic {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    Polynomial.cyclotomic n ℚ ∣
      polyQBinom ℚ (2 * k - 1) (k - 1) -
        (-1 : ℚ[X]) ^ (k - 1) * Polynomial.X ^ (k * (k - 1) + k * (k - 1) / 2) *
          polyQBinom ℚ (n - k - 1) (k - 1) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, map_sub, map_mul, map_mul,
    map_pow, map_neg, map_one, map_pow, Polynomial.aeval_X, aeval_polyQBinom, aeval_polyQBinom,
    sub_eq_zero]
  have hqkm1 : qPochhammer ζ ζ (k - 1) ≠ 0 := by
    rw [qPochhammer_self_eq_prod_Icc]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have h1 : qBinom ζ (2 * k - 1) (k - 1) * qPochhammer ζ ζ (k - 1) =
      ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + j)) := by
    have hmul := qBinom_mul_qPochhammer_mul_qPochhammer ζ (n := 2 * k - 1) (k := k - 1) (by omega)
    have hsplit : qPochhammer ζ ζ (2 * k - 1) =
        qPochhammer ζ ζ (2 * k - 1 - (k - 1)) *
          ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + j)) := by
      rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
      have hIcc : Finset.Icc 1 (2 * k - 1) =
          Finset.Icc 1 (2 * k - 1 - (k - 1)) ∪
            (Finset.Icc 1 (k - 1)).map ⟨(k + ·), add_right_injective _⟩ := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          by_cases hle : x ≤ k
          · exact Or.inl ⟨hx.1, by omega⟩
          · right; exact ⟨x - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
      rw [hIcc, Finset.prod_union]
      · congr 1
        rw [Finset.prod_map]; rfl
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx2 with ⟨y, _, rfl⟩; omega
    have hreg : qPochhammer ζ ζ (2 * k - 1 - (k - 1)) ≠ 0 := by
      rw [qPochhammer_self_eq_prod_Icc]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    rw [hsplit] at hmul
    exact mul_right_cancel₀ hreg (by linear_combination hmul)
  have h2 : qBinom ζ (n - k - 1) (k - 1) * qPochhammer ζ ζ (k - 1) =
      ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (n - 2 * k + j)) := by
    have hle : k - 1 ≤ n - k - 1 := by omega
    have hmul := qBinom_mul_qPochhammer_mul_qPochhammer ζ (n := n - k - 1) (k := k - 1) hle
    have hsplit : qPochhammer ζ ζ (n - k - 1) =
        qPochhammer ζ ζ (n - k - 1 - (k - 1)) *
          ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (n - 2 * k + j)) := by
      rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
      have hIcc : Finset.Icc 1 (n - k - 1) =
          Finset.Icc 1 (n - k - 1 - (k - 1)) ∪
            (Finset.Icc 1 (k - 1)).map ⟨(n - 2 * k + ·), add_right_injective _⟩ := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          by_cases hle' : x ≤ n - 2 * k
          · exact Or.inl ⟨hx.1, by omega⟩
          · right; exact ⟨x - (n - 2 * k), ⟨by omega, by omega⟩, by omega⟩
        · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
      rw [hIcc, Finset.prod_union]
      · congr 1
        rw [Finset.prod_map]; rfl
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx2 with ⟨y, _, rfl⟩; omega
    have hreg : qPochhammer ζ ζ (n - k - 1 - (k - 1)) ≠ 0 := by
      rw [qPochhammer_self_eq_prod_Icc]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    rw [hsplit] at hmul
    exact mul_right_cancel₀ hreg (by linear_combination hmul)
  have hrev :
      (∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (n - 2 * k + j))) =
        ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (n - (k + i))) := by
    refine Finset.prod_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨k - i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 2; omega
  have hterm : ∀ i ∈ Finset.Icc 1 (k - 1),
      (1 - ζ ^ (n - (k + i))) =
        (-1 : CyclotomicField n ℚ) * (ζ ^ (k + i))⁻¹ * (1 - ζ ^ (k + i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hζ0 : ζ ^ (k + i) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
    have hmul_eq : ζ ^ (n - (k + i)) * ζ ^ (k + i) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), hζ.pow_eq_one]
    have hinv : ζ ^ (n - (k + i)) = (ζ ^ (k + i))⁻¹ := eq_inv_of_mul_eq_one_left hmul_eq
    rw [hinv]
    field_simp [hζ0]
    ring
  have hprod_rel :
      (∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (n - 2 * k + j))) =
        (-1 : CyclotomicField n ℚ) ^ (k - 1) *
          (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹ *
          ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + i)) := by
    rw [hrev, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hpow_sum :
        (∏ i ∈ Finset.Icc 1 (k - 1), (ζ ^ (k + i))⁻¹) =
          (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsum_i : (∑ i ∈ Finset.Icc 1 (k - 1), i) = k * (k - 1) / 2 := by
        have htri := Finset.sum_range_id k
        have hbi : ∑ i ∈ Finset.Icc 1 (k - 1), i = ∑ j ∈ Finset.range (k - 1), (j + 1) := by
          refine Finset.sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro i hi; rw [Finset.mem_Icc] at hi; omega
          · intro j _; omega
          · intro i hi; rw [Finset.mem_Icc] at hi; omega
        have htri' : ∑ j ∈ Finset.range (k - 1), (j + 1) = ∑ i ∈ Finset.range k, i := by
          nth_rw 2 [show k = (k - 1) + 1 by omega]
          rw [Finset.sum_range_succ']
          simp only [add_zero]
        rw [hbi, htri', htri, Nat.mul_comm k (k - 1)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
        hsum_i, Nat.mul_comm (k - 1) k]
    rw [hpow_sum]
  have hζexp0 : ζ ^ (k * (k - 1) + k * (k - 1) / 2) ≠ 0 :=
    pow_ne_zero _ (hζ.ne_zero (by omega))
  apply mul_right_cancel₀ hqkm1
  rw [h1, mul_assoc, h2, hprod_rel]
  have hcancel :
      (-1 : CyclotomicField n ℚ) ^ (k - 1) * ζ ^ (k * (k - 1) + k * (k - 1) / 2) *
          ((-1 : CyclotomicField n ℚ) ^ (k - 1) * (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹) =
        1 := by
    calc
      (-1 : CyclotomicField n ℚ) ^ (k - 1) * ζ ^ (k * (k - 1) + k * (k - 1) / 2) *
          ((-1 : CyclotomicField n ℚ) ^ (k - 1) * (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹)
        = ((-1 : CyclotomicField n ℚ) ^ (k - 1) * (-1 : CyclotomicField n ℚ) ^ (k - 1)) *
            (ζ ^ (k * (k - 1) + k * (k - 1) / 2) *
              (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹) := by ring
      _ = ((-1 : CyclotomicField n ℚ) ^ (k - 1)) ^ 2 * 1 := by
          rw [← sq, mul_inv_cancel₀ hζexp0]
      _ = ((-1 : CyclotomicField n ℚ) ^ 2) ^ (k - 1) * 1 := by
          rw [← pow_mul, mul_comm (k - 1) 2, pow_mul]
      _ = 1 := by norm_num
  calc
    ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + j))
      = 1 * ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + j)) := (one_mul _).symm
    _ = (-1 : CyclotomicField n ℚ) ^ (k - 1) * ζ ^ (k * (k - 1) + k * (k - 1) / 2) *
          ((-1 : CyclotomicField n ℚ) ^ (k - 1) * (ζ ^ (k * (k - 1) + k * (k - 1) / 2))⁻¹ *
            ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ζ ^ (k + i))) := by
        rw [← mul_assoc, hcancel, one_mul]

private lemma denom_central_mem_primeCompl {n : ℕ} [NeZero n] (hn : 1 ≤ n) (e : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) :
    Polynomial.X ^ e * polyQInt ℚ k ∈ (cyclotomicIdeal n).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, mem_cyclotomicIdeal_iff]
  exact not_cyclotomic_dvd_X_pow_mul_polyQInt hn e hk1 hk2

private lemma polyQInt_mem_primeCompl {n : ℕ} [NeZero n] (hn : 1 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) :
    polyQInt ℚ k ∈ (cyclotomicIdeal n).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, mem_cyclotomicIdeal_iff]
  simpa using not_cyclotomic_dvd_X_pow_mul_polyQInt hn 0 hk1 hk2

/-- The left-hand side `centralQBinomSum n` of Liu's central $q$-binomial congruence belongs to
the localization subalgebra $\mathbb{Q}[X]_{(\Phi_n(X))} \subset \mathbb{Q}(X)$ for `[NeZero n]`. -/
public theorem centralQBinomSum_mem_localization_atPrime (n : ℕ) [NeZero n] :
    ∃ z : Localization.AtPrime (cyclotomicIdeal n),
      localizationAtPrimeToRatFunc n z = centralQBinomSum n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨∑ k ∈ (Finset.Icc 1 (n / 2)).attach,
    IsLocalization.mk' (Localization.AtPrime (cyclotomicIdeal n))
      (polyQBinom ℚ (2 * k.val - 1) (k.val - 1))
      ⟨Polynomial.X ^ (k.val * (k.val - 1)) * polyQInt ℚ k.val,
        denom_central_mem_primeCompl hn _ (Finset.mem_Icc.mp k.property).1
          (by have := (Finset.mem_Icc.mp k.property).2; omega)⟩, ?_⟩
  rw [map_sum]
  simp_rw [localizationAtPrimeToRatFunc_mk']
  rw [Finset.sum_attach (Finset.Icc 1 (n / 2)) fun m ↦
    algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ (2 * m - 1) (m - 1)) /
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ (m * (m - 1)) * polyQInt ℚ m),
    centralQBinomSum_eq_sum_absorbed]

/-- The right-hand side `pentagonalQuotRatFunc n` of Liu's central $q$-binomial congruence belongs
to the localization subalgebra $\mathbb{Q}[X]_{(\Phi_n(X))} \subset \mathbb{Q}(X)$ for
`[NeZero n]`. -/
public theorem pentagonalQuotRatFunc_mem_localization_atPrime (n : ℕ) [NeZero n] :
    ∃ z : Localization.AtPrime (cyclotomicIdeal n),
      localizationAtPrimeToRatFunc n z = pentagonalQuotRatFunc n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨∑ k ∈ (Finset.Icc 1 (n / 2)).attach,
    IsLocalization.mk' (Localization.AtPrime (cyclotomicIdeal n))
      ((-1 : ℚ[X]) ^ (k.val - 1) * Polynomial.X ^ (k.val * (k.val - 1) / 2) *
        polyQBinom ℚ (n - k.val - 1) (k.val - 1))
      ⟨polyQInt ℚ k.val,
        polyQInt_mem_primeCompl hn (Finset.mem_Icc.mp k.property).1
          (by have := (Finset.mem_Icc.mp k.property).2; omega)⟩, ?_⟩
  rw [map_sum]
  simp_rw [localizationAtPrimeToRatFunc_mk']
  rw [Finset.sum_attach (Finset.Icc 1 (n / 2)) fun m ↦
    algebraMap ℚ[X] (RatFunc ℚ)
        ((-1 : ℚ[X]) ^ (m - 1) * Polynomial.X ^ (m * (m - 1) / 2) *
          polyQBinom ℚ (n - m - 1) (m - 1)) /
      algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ m),
    pentagonalQuotRatFunc_eq_sum_absorbed hn]

/-- **Liu's central $q$-binomial congruence modulo $\Phi_n(X)$** in the local ring
$\mathbb{Q}[X]_{(\Phi_n(X))} \subset \mathbb{Q}(X)$: for `[NeZero n]`, the difference between
`centralQBinomSum n` and `pentagonalQuotRatFunc n` is the image of an element in
$\Phi_n(X)\,\mathbb{Q}[X]_{(\Phi_n(X))}$. -/
public theorem centralQBinomSum_sub_mem_map_cyclotomicIdeal (n : ℕ) [NeZero n] :
    ∃ z ∈ Ideal.map (algebraMap ℚ[X] (Localization.AtPrime (cyclotomicIdeal n)))
        (cyclotomicIdeal n),
      localizationAtPrimeToRatFunc n z = centralQBinomSum n - pentagonalQuotRatFunc n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  let A := Localization.AtPrime (cyclotomicIdeal n)
  let termDiff : {k // k ∈ Finset.Icc 1 (n / 2)} → A := fun k ↦
    IsLocalization.mk' A
      (polyQBinom ℚ (2 * k.val - 1) (k.val - 1) -
        (-1 : ℚ[X]) ^ (k.val - 1) * Polynomial.X ^ (k.val * (k.val - 1) + k.val * (k.val - 1) / 2) *
          polyQBinom ℚ (n - k.val - 1) (k.val - 1))
      ⟨Polynomial.X ^ (k.val * (k.val - 1)) * polyQInt ℚ k.val,
        denom_central_mem_primeCompl hn _ (Finset.mem_Icc.mp k.property).1
          (by have := (Finset.mem_Icc.mp k.property).2; omega)⟩
  refine ⟨∑ k ∈ (Finset.Icc 1 (n / 2)).attach, termDiff k, ?_, ?_⟩
  · refine Ideal.sum_mem _ fun k _ ↦ ?_
    have hk := Finset.mem_Icc.mp k.property
    rw [Localization.AtPrime.map_eq_maximalIdeal]
    dsimp only [termDiff]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff A (cyclotomicIdeal n), mem_cyclotomicIdeal_iff]
    exact central_term_congr_mod_cyclotomic hn hk.1 hk.2
  · rw [map_sum, centralQBinomSum_eq_sum_absorbed, pentagonalQuotRatFunc_eq_sum_absorbed hn,
      ← Finset.sum_sub_distrib]
    have heq : ∀ k : {k // k ∈ Finset.Icc 1 (n / 2)},
        localizationAtPrimeToRatFunc n (termDiff k) =
          algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ (2 * k.val - 1) (k.val - 1)) /
              algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ (k.val * (k.val -
                  1)) * polyQInt ℚ k.val) -
            algebraMap ℚ[X] (RatFunc ℚ)
                ((-1 : ℚ[X]) ^ (k.val - 1) * Polynomial.X ^ (k.val * (k.val - 1) / 2) *
                  polyQBinom ℚ (n - k.val - 1) (k.val - 1)) /
              algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ k.val) := by
      intro k
      have hk := Finset.mem_Icc.mp k.property
      dsimp only [termDiff]
      rw [localizationAtPrimeToRatFunc_mk']
      have hX0 : (RatFunc.X : RatFunc ℚ) ^ (k.val * (k.val - 1)) ≠ 0 :=
        pow_ne_zero _ RatFunc.X_ne_zero
      have hqk : qInt (RatFunc.X : RatFunc ℚ) k.val ≠ 0 := qInt_ratFunc_X_ne_zero hk.1
      have hden1 : algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.X ^ (k.val * (k.val - 1)) * polyQInt ℚ k.val) ≠ 0 := by
        rw [map_mul, map_pow, RatFunc.algebraMap_X, algebraMap_polyQInt_ratFunc]
        exact mul_ne_zero hX0 hqk
      have hden2 : algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ k.val) ≠ 0 := by
        rw [algebraMap_polyQInt_ratFunc]
        exact hqk
      rw [div_sub_div _ _ hden1 hden2]
      apply (div_eq_div_iff hden1 (mul_ne_zero hden1 hden2)).mpr
      rw [pow_add]
      push_cast
      ring
    simp_rw [heq]
    exact Finset.sum_attach (Finset.Icc 1 (n / 2)) fun m ↦
      algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ (2 * m - 1) (m - 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ (m * (m - 1)) * polyQInt ℚ m) -
        algebraMap ℚ[X] (RatFunc ℚ)
            ((-1 : ℚ[X]) ^ (m - 1) * Polynomial.X ^ (m * (m - 1) / 2) *
              polyQBinom ℚ (n - m - 1) (m - 1)) /
          algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ m)

/-- **Liu's central $q$-binomial congruence modulo $\Phi_n(X)$** phrased via
`IsLocalRing.maximalIdeal`: for `[NeZero n]`, the difference lies in
`IsLocalRing.maximalIdeal (Localization.AtPrime (cyclotomicIdeal n))`. -/
public theorem centralQBinomSum_sub_mem_maximalIdeal_atPrime (n : ℕ) [NeZero n] :
    ∃ z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (cyclotomicIdeal n)),
      localizationAtPrimeToRatFunc n z = centralQBinomSum n - pentagonalQuotRatFunc n := by
  obtain ⟨z, hz, hz_eq⟩ := centralQBinomSum_sub_mem_map_cyclotomicIdeal n
  rw [Localization.AtPrime.map_eq_maximalIdeal] at hz
  exact ⟨z, hz, hz_eq⟩

/-- Cleared-denominator polynomial form of Liu's central $q$-binomial congruence in $\mathbb{Q}[X]$:
for $n \ge 1$, there exist $D, P \in \mathbb{Q}[X]$ with $\Phi_n(X) \nmid D$ such that
`centralQBinomSum n - pentagonalQuotRatFunc n = P / D` in $\mathbb{Q}(X)$ and $\Phi_n(X) \mid P$. -/
public theorem cyclotomic_dvd_centralQBinomSum_sub_cleared {n : ℕ} (hn : 1 ≤ n) :
    ∃ (D P : ℚ[X]), ¬ Polynomial.cyclotomic n ℚ ∣ D ∧
      centralQBinomSum n - pentagonalQuotRatFunc n =
        algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) D ∧
      Polynomial.cyclotomic n ℚ ∣ P := by
  have hnz : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz, hz_eq⟩ := centralQBinomSum_sub_mem_maximalIdeal_atPrime n
  obtain ⟨⟨P, D⟩, hz_mk⟩ := IsLocalization.mk'_surjective (cyclotomicIdeal n).primeCompl z
  have hD_ndvd : ¬ Polynomial.cyclotomic n ℚ ∣ (D : ℚ[X]) := by
    have hnot := Ideal.mem_primeCompl_iff.mp D.property
    rwa [mem_cyclotomicIdeal_iff] at hnot
  have hP_dvd : Polynomial.cyclotomic n ℚ ∣ P := by
    rw [← hz_mk, IsLocalization.AtPrime.mk'_mem_maximal_iff
      (Localization.AtPrime (cyclotomicIdeal n)) (cyclotomicIdeal n),
      mem_cyclotomicIdeal_iff] at hz
    exact hz
  have hfrac : localizationAtPrimeToRatFunc n z =
      algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) (D : ℚ[X]) := by
    rw [← hz_mk, localizationAtPrimeToRatFunc_mk']
  exact ⟨(D : ℚ[X]), P, hD_ndvd, hz_eq.symm.trans hfrac, hP_dvd⟩

end LiuCentralQBinom

end QAnalogue
