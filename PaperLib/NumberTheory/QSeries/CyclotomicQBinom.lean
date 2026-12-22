module

public import PaperLib.NumberTheory.QSeries.QTrinomial
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# Cyclotomic $q$-Binomial Congruences

This module develops cyclotomic congruences for Gaussian $q$-binomial coefficients over
$\mathbb{Z}[X]$, $\mathbb{Q}[X]$, and arbitrary commutative rings:

1. **Monic descent and cyclotomic root evaluations**: descent of divisibility by a monic integer
   polynomial from $\mathbb{Q}[X]$ to $\mathbb{Z}[X]$, evaluation criteria for
   $\Phi_n(X) \mid P$ via primitive $n$-th roots of unity $\zeta$, and coprimality transfer.
2. **The $q$-Lucas theorem modulo $\Phi_n(X)$** (`QAnalogue.cyclotomic_dvd_polyQBinom_sub`):
   $\binom{an + r}{bn + s}_X \equiv \binom{a}{b} \binom{r}{s}_X \pmod{\Phi_n(X)}$ for $n \ge 1$
   and $0 \le r, s < n$, together with its block-vanishing specialization for $r < s < n$.
3. **The quadratic $q$-Lucas supercongruence modulo $\Phi_n(X)^2$**
   (`QAnalogue.cyclotomic_sq_dvd_polyQBinom_sub_comp`,
   `QAnalogue.cyclotomic_sq_dvd_polyQBinom_sub`):
   $\binom{an}{bn}_X \equiv \binom{a}{b}_{X^{n^2}} \equiv \binom{a}{b} -
   n \cdot \frac{b(a - b)}{2} \binom{a}{b} (1 - X^n) \pmod{\Phi_n(X)^2}$
   in $\mathbb{Z}[X]$ and any commutative ring `R`, with explicit specializations at $b = 1, 2$.

## Main declarations

- `QAnalogue.cyclotomic_dvd_int_iff_rat`, `QAnalogue.cyclotomic_sq_dvd_int_iff_rat`:
  descent of $\Phi_n(X)$- and $\Phi_n(X)^2$-divisibility from $\mathbb{Q}[X]$ to $\mathbb{Z}[X]$.
- `QAnalogue.cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot`,
  `QAnalogue.cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot`:
  cyclotomic divisibility via vanishing at any primitive $n$-th root of unity in characteristic $0$.
- `QAnalogue.isCoprime_cyclotomic_pow_of_not_dvd`,
  `QAnalogue.cyclotomic_pow_dvd_of_dvd_mul_of_not_dvd`:
  coprime denominator cancellation modulo $\Phi_n(X)^k$ in $\mathbb{Q}[X]$.
- `QAnalogue.cyclotomic_dvd_polyQBinom_sub`, `QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub`,
  `QAnalogue.cyclotomic_dvd_polyQBinom_of_lt`: the $q$-Lucas theorem modulo $\Phi_n(X)$ and
  block-vanishing specialization.
- `QAnalogue.even_mul_sub_mul_choose`, `QAnalogue.cyclotomic_sq_dvd_polyQBinom_sub_comp`,
  `QAnalogue.cyclotomic_sq_dvd_polyQBinom_comp_sub`, `QAnalogue.cyclotomic_sq_dvd_polyQBinom_sub`,
  `QAnalogue.cyclotomic_sq_dvd_polyQBinom_one`, `QAnalogue.cyclotomic_sq_dvd_polyQBinom_two`:
  the quadratic $q$-Lucas supercongruence modulo $\Phi_n(X)^2$ and its $b = 1, 2$ specializations.

## References

* Yifan Chen, Chang Xu, Xiaoxia Wang, *Some new results about $q$-trinomial coefficients*,
  arXiv:2202.09781 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

open scoped Polynomial

section CyclotomicDescent

/-- Divisibility by a monic polynomial `M : ℤ[X]` descends from `ℚ[X]` to `ℤ[X]`. -/
lemma monic_dvd_int_iff_rat {M F : ℤ[X]} (hM : M.Monic) :
    M.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) ↔ M ∣ F := by
  refine ⟨fun hQ ↦ ?_, fun hZ ↦ Polynomial.map_dvd (Int.castRingHom ℚ) hZ⟩
  have hmodZ : (F %ₘ M).map (Int.castRingHom ℚ) =
      (F.map (Int.castRingHom ℚ)) %ₘ (M.map (Int.castRingHom ℚ)) :=
    Polynomial.map_modByMonic (Int.castRingHom ℚ) hM
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hM.map (Int.castRingHom ℚ))).mpr hQ] at hmodZ
  have hzero : F %ₘ M = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmodZ)
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp hzero

/-- Divisibility by `Polynomial.cyclotomic n ℤ` descends from `ℚ[X]` to `ℤ[X]`. -/
theorem cyclotomic_dvd_int_iff_rat (n : ℕ) (F : ℤ[X]) :
    Polynomial.cyclotomic n ℚ ∣ F.map (Int.castRingHom ℚ) ↔ Polynomial.cyclotomic n ℤ ∣ F := by
  simpa only [Polynomial.map_cyclotomic_int] using
    monic_dvd_int_iff_rat (Polynomial.cyclotomic.monic n ℤ) (F := F)

/-- Divisibility by `(Polynomial.cyclotomic n ℤ) ^ 2` descends from `ℚ[X]` to `ℤ[X]`. -/
theorem cyclotomic_sq_dvd_int_iff_rat (n : ℕ) (F : ℤ[X]) :
    Polynomial.cyclotomic n ℚ ^ 2 ∣ F.map (Int.castRingHom ℚ) ↔
      Polynomial.cyclotomic n ℤ ^ 2 ∣ F := by
  have hM : (Polynomial.cyclotomic n ℤ ^ 2).Monic := (Polynomial.cyclotomic.monic n ℤ).pow 2
  simpa only [Polynomial.map_pow, Polynomial.map_cyclotomic_int] using
    monic_dvd_int_iff_rat hM (F := F)

private lemma dvd_map_intCast {R : Type*} [CommRing R] {M F : ℤ[X]} (h : M ∣ F) :
    M.map (Int.castRingHom R) ∣ F.map (Int.castRingHom R) :=
  Polynomial.map_dvd (Int.castRingHom R) h

/-- Existence of a primitive `n`-th root of unity in `CyclotomicField n ℚ` for `n ≥ 1`. -/
lemma exists_isPrimitiveRoot_cyclotomicField {n : ℕ} (hn : 1 ≤ n) :
    ∃ ζ : CyclotomicField n ℚ, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨by omega⟩
  exact (CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
    (ha := Set.mem_singleton n) (ha' := by omega)

/-- For `n ≥ 1` and a primitive `n`-th root of unity `ζ` in characteristic `0`,
`Φ_n(X) ∣ P` in `ℚ[X]` iff `Polynomial.aeval ζ P = 0`. -/
lemma cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (P : ℚ[X]) :
    Polynomial.cyclotomic n ℚ ∣ P ↔ Polynomial.aeval ζ P = 0 := by
  have hmin : Polynomial.cyclotomic n ℚ = minpoly ℚ ζ :=
    Polynomial.cyclotomic_eq_minpoly_rat hζ hn
  rw [hmin]
  exact ⟨fun ⟨Q, hQ⟩ ↦ by rw [hQ, map_mul, minpoly.aeval, zero_mul], fun hP ↦ minpoly.dvd ℚ _ hP⟩

/-- For `n ≥ 1` and a primitive `n`-th root of unity `ζ` in characteristic `0`,
`Φ_n(X) ∣ F` in `ℤ[X]` iff `F` vanishes at `ζ`. -/
lemma cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (F : ℤ[X]) :
    Polynomial.cyclotomic n ℤ ∣ F ↔ Polynomial.aeval ζ (F.map (Int.castRingHom ℚ)) = 0 := by
  rw [← cyclotomic_dvd_int_iff_rat n F, cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ]

/-- In any commutative ring `R`, `Φ_n(X) ∣ 1 - X ^ (k * n)`. -/
lemma cyclotomic_dvd_one_sub_X_pow_mul (R : Type*) [CommRing R] (n k : ℕ) :
    Polynomial.cyclotomic n R ∣ 1 - Polynomial.X ^ (k * n) := by
  have hdvd : (Polynomial.X ^ n - 1 : R[X]) ∣ Polynomial.X ^ (k * n) - 1 := by
    refine ⟨qInt (Polynomial.X ^ n : R[X]) k, ?_⟩
    rw [mul_comm k n, pow_sub_one_eq_mul_qInt (Polynomial.X : R[X]) n k]
  have h1 : Polynomial.cyclotomic n R ∣ Polynomial.X ^ (k * n) - 1 :=
    dvd_trans (Polynomial.cyclotomic.dvd_X_pow_sub_one n R) hdvd
  rw [← neg_sub (Polynomial.X ^ (k * n) : R[X]) 1]
  exact dvd_neg.mpr h1

/-- If `Φ_n(X) ∤ D` in `ℚ[X]` for `n ≥ 1`, then `Φ_n(X) ^ k` and `D` are coprime in `ℚ[X]`. -/
lemma isCoprime_cyclotomic_pow_of_not_dvd {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {D : ℚ[X]}
    (hD : ¬ Polynomial.cyclotomic n ℚ ∣ D) : IsCoprime (Polynomial.cyclotomic n ℚ ^ k) D :=
  ((Polynomial.cyclotomic.irreducible_rat hn).coprime_iff_not_dvd.mpr hD).pow_left

/-- Cancellation of a factor `D` not divisible by `Φ_n(X)` from `Φ_n(X) ^ k ∣ P * D` in `ℚ[X]`. -/
lemma cyclotomic_pow_dvd_of_dvd_mul_of_not_dvd {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {P D : ℚ[X]}
    (hD : ¬ Polynomial.cyclotomic n ℚ ∣ D) (hdvd : Polynomial.cyclotomic n ℚ ^ k ∣ P * D) :
    Polynomial.cyclotomic n ℚ ^ k ∣ P :=
  (isCoprime_cyclotomic_pow_of_not_dvd hn k hD).dvd_of_dvd_mul_right hdvd

end CyclotomicDescent

section QLucas

private lemma zeta_pow_mul_add {K : Type*} [CommMonoid K] {n : ℕ} {ζ : K}
    (hζ : ζ ^ n = 1) (a j : ℕ) : ζ ^ (a * n + j) = ζ ^ j := by
  rw [pow_add, mul_comm a n, pow_mul, hζ, one_pow, one_mul]

private lemma prod_one_add_mul_pow_zeta_block {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 ≤ n) (a r : ℕ) :
    (∏ i ∈ Finset.range (a * n + r), ((1 : K[X]) + Polynomial.C (ζ ^ i) * Polynomial.X)) =
      (1 + (-1 : K[X]) ^ (n - 1) * Polynomial.X ^ n) ^ a *
        ∏ j ∈ Finset.range r, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  have hblock :
      (∏ j ∈ Finset.range n, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X)) =
        1 + (-1 : K[X]) ^ (n - 1) * Polynomial.X ^ n := by
    have hζP : IsPrimitiveRoot (Polynomial.C ζ : K[X]) n :=
      hζ.map_of_injective Polynomial.C_injective
    have hprod := hζP.pow_sub_pow_eq_prod_sub_mul (1 : K[X]) (-Polynomial.X : K[X]) hn
    have hset : Polynomial.nthRootsFinset n (1 : K[X]) =
        Finset.image (fun j ↦ (Polynomial.C ζ : K[X]) ^ j) (Finset.range n) := by
      ext μ
      rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_image]
      constructor
      · intro hμ
        obtain ⟨j, hj, rfl⟩ := hζP.eq_pow_of_pow_eq_one hμ
        exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · rintro ⟨j, _, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hζP.pow_eq_one, one_pow]
    rw [hset, Finset.prod_image (fun i hi j hj hij ↦
        hζP.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij), one_pow] at hprod
    have hlhs :
        (∏ j ∈ Finset.range n, ((1 : K[X]) - (Polynomial.C ζ : K[X]) ^ j * (-Polynomial.X))) =
          ∏ j ∈ Finset.range n, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← map_pow, mul_neg, sub_neg_eq_add]
    rw [hlhs] at hprod
    rw [← hprod]
    by_cases heven : Even n
    · obtain ⟨d, hd⟩ := heven
      have hnegpow : (-Polynomial.X : K[X]) ^ n = Polynomial.X ^ n := by
        rw [hd, ← two_mul, pow_mul, neg_sq, ← pow_mul]
      have hne1 : (-1 : K[X]) ^ (n - 1) = -1 := by
        obtain ⟨k, hk⟩ : ∃ k, n = 2 * (k + 1) := ⟨d - 1, by omega⟩
        rw [hk, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul]
      rw [hnegpow, hne1, neg_one_mul, ← sub_eq_add_neg]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      have hnegpow : (-Polynomial.X : K[X]) ^ n = -(Polynomial.X ^ n) := hodd.neg_pow _
      have hne1 : (-1 : K[X]) ^ (n - 1) = 1 := by
        have heven1 : Even (n - 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
        exact heven1.neg_one_pow
      rw [hnegpow, sub_neg_eq_add, hne1, one_mul]
  have hprefix : ∀ m : ℕ,
      (∏ i ∈ Finset.range (m * n), ((1 : K[X]) + Polynomial.C (ζ ^ i) * Polynomial.X)) =
        (1 + (-1 : K[X]) ^ (n - 1) * Polynomial.X ^ n) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, Finset.prod_range_add, ihm, pow_succ]
      congr 1
      rw [← hblock]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [zeta_pow_mul_add hζn]
  rw [Finset.prod_range_add, hprefix]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [zeta_pow_mul_add hζn]

private lemma zeta_pow_mul_tri_eq {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 ≤ n) (b s : ℕ) :
    ζ ^ ((b * n + s) * (b * n + s - 1) / 2) =
      (-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2) := by
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  have hexp :
      (b * n + s) * (b * n + s - 1) / 2 =
        b * n * s + b * n * (b * n - 1) / 2 + s * (s - 1) / 2 := by
    have hd1 : 2 ∣ (b * n + s) * (b * n + s - 1) := (Nat.even_mul_pred_self _).two_dvd
    have hd2 : 2 ∣ b * n * (b * n - 1) := (Nat.even_mul_pred_self _).two_dvd
    have hd3 : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self _).two_dvd
    have hlin : (b * n + s) * (b * n + s - 1) =
        2 * (b * n * s) + b * n * (b * n - 1) + s * (s - 1) := by
      cases hs : s with
      | zero => simp
      | succ s' =>
        cases hbn : b * n with
        | zero => simp
        | succ m' =>
          zify [(by omega : 1 ≤ m' + 1 + (s' + 1)), (by omega : 1 ≤ m' + 1),
            (by omega : 1 ≤ s' + 1)]
          ring
    obtain ⟨t1, ht1⟩ := hd1
    obtain ⟨t2, ht2⟩ := hd2
    obtain ⟨t3, ht3⟩ := hd3
    rw [ht1, ht2, ht3] at hlin
    have hq : t1 = b * n * s + t2 + t3 := by omega
    rw [ht1, ht2, ht3, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
      Nat.mul_div_right _ (by decide), hq]
  rw [hexp, pow_add, pow_add]
  have h1 : ζ ^ (b * n * s) = 1 := by
    rw [show b * n * s = n * (b * s) by ring, pow_mul, hζn, one_pow]
  have h2 : ζ ^ (b * n * (b * n - 1) / 2) = (-1 : K) ^ ((n - 1) * b) := by
    by_cases heven : Even n
    · obtain ⟨d, hd⟩ := heven
      have hdpos : 1 ≤ d := by omega
      have hdiv : b * n * (b * n - 1) / 2 = d * (b * (2 * b * d - 1)) := by
        cases hb : b with
        | zero => simp
        | succ b' =>
          have hmul : (b' + 1) * n * ((b' + 1) * n - 1) =
              2 * (d * ((b' + 1) * (2 * (b' + 1) * d - 1))) := by
            rw [hd, ← two_mul]
            have hp1 : 1 ≤ (b' + 1) * (2 * d) := Nat.mul_pos (Nat.succ_pos _) (by omega)
            have hp2 : 1 ≤ 2 * (b' + 1) * d :=
              Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hdpos
            zify [hp1, hp2]
            ring
          rw [hmul, Nat.mul_div_right _ (by decide)]
      have hζd : ζ ^ d = -1 := by
        have hsq : (ζ ^ d) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, two_mul, ← hd, hζn]
        have hne1 : ζ ^ d ≠ 1 := fun h1 ↦ by
          have hdvd := hζ.dvd_of_pow_eq_one d h1
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact (sq_eq_one_iff.mp hsq).resolve_left hne1
      have hneg1 : (-1 : K) ^ ((n - 1) * b) = (-1 : K) ^ b := by
        have hodd : Odd (n - 1) := by rw [hd]; exact ⟨d - 1, by omega⟩
        rw [pow_mul, hodd.neg_one_pow]
      have hneg2 : (-1 : K) ^ (b * (2 * b * d - 1)) = (-1 : K) ^ b := by
        cases hb : b with
        | zero => simp
        | succ b' =>
          set p := (b' + 1) * d
          have hp : 1 ≤ p := Nat.mul_pos (Nat.succ_pos _) hdpos
          have hodd : Odd (2 * (b' + 1) * d - 1) := by
            rw [mul_assoc]
            exact ⟨p - 1, by omega⟩
          rw [mul_comm (b' + 1) _, pow_mul, hodd.neg_one_pow]
      rw [hdiv, pow_mul, hζd, hneg2, hneg1]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      have heven1 : Even (n - 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      have hdvd : n ∣ b * n * (b * n - 1) / 2 := by
        have heven_bn : Even (b * (b * n - 1)) := by
          rcases Nat.even_or_odd b with hb | hb
          · exact hb.mul_right _
          · have hodd_prod : Odd (b * n) := hb.mul hodd
            have hev_pred : Even (b * n - 1) := by
              rcases hodd_prod with ⟨k, hk⟩
              exact ⟨k, by omega⟩
            exact hev_pred.mul_left _
        obtain ⟨t, ht⟩ := heven_bn
        refine ⟨t, ?_⟩
        have hmul : b * n * (b * n - 1) = 2 * (n * t) := by
          calc
            b * n * (b * n - 1) = n * (b * (b * n - 1)) := by ring
            _ = n * (t + t) := by rw [ht]
            _ = 2 * (n * t) := by ring
        omega
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hζn, one_pow, pow_mul, heven1.neg_one_pow, one_pow]
  rw [h1, one_mul, h2]

/-- **$q$-Lucas Theorem modulo $\Phi_n(X)$** in $\mathbb{Z}[X]$: for $n \ge 1$ and $r, s < n$,
$\binom{an + r}{bn + s}_X \equiv \binom{a}{b} \binom{r}{s}_X \pmod{\Phi_n(X)}$. -/
theorem cyclotomic_dvd_polyQBinom_sub_int {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) {r s : ℕ}
    (hr : r < n) (hs : s < n) :
    Polynomial.cyclotomic n ℤ ∣
      polyQBinom ℤ (a * n + r) (b * n + s) -
        (Nat.choose a b : ℤ[X]) * polyQBinom ℤ r s := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot hn hζ]
  have haev_lhs :
      Polynomial.aeval ζ ((polyQBinom ℤ (a * n + r) (b * n + s)).map (Int.castRingHom ℚ)) =
        qBinom ζ (a * n + r) (b * n + s) := by
    rw [map_polyQBinom, aeval_polyQBinom]
  have haev_rhs :
      Polynomial.aeval ζ
          (((Nat.choose a b : ℤ[X]) * polyQBinom ℤ r s).map (Int.castRingHom ℚ)) =
        (Nat.choose a b : CyclotomicField n ℚ) * qBinom ζ r s := by
    rw [Polynomial.map_mul, Polynomial.map_natCast, map_mul, map_natCast,
      map_polyQBinom, aeval_polyQBinom]
  rw [Polynomial.map_sub, map_sub, haev_lhs, haev_rhs, sub_eq_zero]
  let K := CyclotomicField n ℚ
  have hpolyL :
      (∏ i ∈ Finset.range (a * n + r), ((1 : K[X]) + Polynomial.C (ζ ^ i) * Polynomial.X)) =
        ∑ k ∈ Finset.range (a * n + r + 1),
          Polynomial.C (qBinom ζ (a * n + r) k * ζ ^ (k * (k - 1) / 2)) * Polynomial.X ^ k := by
    have hp := prod_one_add_mul_pow (q := Polynomial.C ζ) (z := Polynomial.X) (n := a * n + r)
    have hL : (∏ i ∈ Finset.range (a * n + r), ((1 : K[X]) + Polynomial.X * (Polynomial.C ζ) ^ i)) =
        ∏ i ∈ Finset.range (a * n + r), ((1 : K[X]) + Polynomial.C (ζ ^ i) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← map_pow, mul_comm]
    rw [← hL, hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqb : qBinom (Polynomial.C ζ : K[X]) (a * n + r) k =
        Polynomial.C (qBinom ζ (a * n + r) k) := by
      rw [← map_qBinom (Polynomial.C : K →+* K[X]) ζ]
    rw [hqb, ← map_pow, ← map_mul]
  have hpolyR :
      (1 + (-1 : K[X]) ^ (n - 1) * Polynomial.X ^ n) ^ a *
          (∏ j ∈ Finset.range r, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X)) =
        (∑ b' ∈ Finset.range (a + 1),
            Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
              Polynomial.X ^ (b' * n)) *
          (∑ s' ∈ Finset.range (r + 1),
            Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) * Polynomial.X ^ s') := by
    have h1 :
        (1 + (-1 : K[X]) ^ (n - 1) * Polynomial.X ^ n) ^ a =
          ∑ b' ∈ Finset.range (a + 1),
            Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
              Polynomial.X ^ (b' * n) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, ← pow_mul, ← pow_mul, map_mul, map_natCast, map_pow,
        map_neg, map_one, mul_comm n b', ← Polynomial.C_eq_natCast]
      ring
    have h2 :
        (∏ j ∈ Finset.range r, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X)) =
          ∑ s' ∈ Finset.range (r + 1),
            Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) * Polynomial.X ^ s' := by
      have hp := prod_one_add_mul_pow (q := Polynomial.C ζ) (z := Polynomial.X) (n := r)
      have hL : (∏ j ∈ Finset.range r, ((1 : K[X]) + Polynomial.X * (Polynomial.C ζ) ^ j)) =
          ∏ j ∈ Finset.range r, ((1 : K[X]) + Polynomial.C (ζ ^ j) * Polynomial.X) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← map_pow, mul_comm]
      rw [← hL, hp]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      have hqb : qBinom (Polynomial.C ζ : K[X]) r s' = Polynomial.C (qBinom ζ r s') := by
        rw [← map_qBinom (Polynomial.C : K →+* K[X]) ζ]
      rw [hqb, ← map_pow, ← map_mul]
    rw [h1, h2]
  have heq_poly := prod_one_add_mul_pow_zeta_block hζ hn a r
  rw [hpolyL, hpolyR] at heq_poly
  have hcoeff := congrArg (fun P : K[X] ↦ P.coeff (b * n + s)) heq_poly
  have hcoeffL :
      (∑ k ∈ Finset.range (a * n + r + 1),
          Polynomial.C (qBinom ζ (a * n + r) k * ζ ^ (k * (k - 1) / 2)) *
            Polynomial.X ^ k).coeff (b * n + s) =
        qBinom ζ (a * n + r) (b * n + s) * ζ ^ ((b * n + s) * (b * n + s - 1) / 2) := by
    have hsum_coeff :
        (∑ k ∈ Finset.range (a * n + r + 1),
            Polynomial.C (qBinom ζ (a * n + r) k * ζ ^ (k * (k - 1) / 2)) *
              Polynomial.X ^ k).coeff (b * n + s) =
          ∑ k ∈ Finset.range (a * n + r + 1),
            if k = b * n + s then qBinom ζ (a * n + r) k * ζ ^ (k * (k - 1) / 2) else 0 := by
      simp only [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    rw [hsum_coeff, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_range] at hmem
      have hlt : a * n + r < b * n + s := by omega
      rw [qBinom_eq_zero_of_lt ζ hlt, zero_mul]
  have hcoeffR :
      ((∑ b' ∈ Finset.range (a + 1),
            Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
              Polynomial.X ^ (b' * n)) *
          (∑ s' ∈ Finset.range (r + 1),
            Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) *
              Polynomial.X ^ s')).coeff (b * n + s) =
        ((Nat.choose a b : K) * (-1 : K) ^ ((n - 1) * b)) *
          (qBinom ζ r s * ζ ^ (s * (s - 1) / 2)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    have hdist :
        (∑ b' ∈ Finset.range (a + 1),
            ∑ s' ∈ Finset.range (r + 1),
              Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
                Polynomial.X ^ (b' * n) *
                (Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) *
                  Polynomial.X ^ s')).coeff (b * n + s) =
          ∑ b' ∈ Finset.range (a + 1),
            ∑ s' ∈ Finset.range (r + 1),
              if b' * n + s' = b * n + s then
                (Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b') *
                  (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2))
              else 0 := by
      simp only [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      have hid :
          Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
              Polynomial.X ^ (b' * n) *
              (Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) * Polynomial.X ^ s') =
            Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b') *
              (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2))) * Polynomial.X ^ (b' * n + s') := by
        calc
          Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
              Polynomial.X ^ (b' * n) *
              (Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2)) * Polynomial.X ^ s')
            = (Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b')) *
                Polynomial.C (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2))) *
                (Polynomial.X ^ (b' * n) * Polynomial.X ^ s') := by ring
          _ = Polynomial.C ((Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b') *
                (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2))) * Polynomial.X ^ (b' * n + s') := by
              rw [← map_mul, ← pow_add]
      rw [hid, Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    rw [hdist]
    have hinner : ∀ b' ∈ Finset.range (a + 1),
        (∑ s' ∈ Finset.range (r + 1),
          if b' * n + s' = b * n + s then
            (Nat.choose a b' : K) * (-1 : K) ^ ((n - 1) * b') *
              (qBinom ζ r s' * ζ ^ (s' * (s' - 1) / 2))
          else 0) =
          if b' = b then
            (Nat.choose a b : K) * (-1 : K) ^ ((n - 1) * b) *
              (if s ≤ r then qBinom ζ r s * ζ ^ (s * (s - 1) / 2) else 0)
          else 0 := by
      intro b' _
      by_cases hbb' : b' = b
      · subst hbb'
        simp only [ite_true]
        have hcond : ∀ s' : ℕ, (b' * n + s' = b' * n + s) ↔ s' = s := fun s' ↦ by omega
        simp_rw [hcond]
        rw [Finset.sum_ite_eq']
        split_ifs with hmem hle
        · rfl
        · rw [Finset.mem_range] at hmem; omega
        · rw [Finset.mem_range] at hmem; omega
        · rw [mul_zero]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hbb')]
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        rw [Finset.mem_range] at hs'
        have hne : b' * n + s' ≠ b * n + s := by
          intro heq
          have hdiv : b' = b := by
            have hq := congrArg (· / n) heq
            rw [add_comm (b * n) s, add_comm (b' * n) s',
              Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
              Nat.div_eq_of_lt hs, Nat.div_eq_of_lt (by omega : s' < n), zero_add, zero_add]
              at hq
            exact hq
          exact hbb' hdiv
        simp [hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    split_ifs with hmem hle
    · rfl
    · rw [qBinom_eq_zero_of_lt ζ (by omega : r < s), zero_mul, mul_zero]
    · rw [Finset.mem_range] at hmem
      rw [Nat.choose_eq_zero_of_lt (by omega : a < b), Nat.cast_zero, zero_mul, zero_mul]
  rw [hcoeffL, hcoeffR, zeta_pow_mul_tri_eq hζ hn b s] at hcoeff
  have hunit : (-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (hζ.ne_zero (by omega)))
  have hfinal :
      qBinom ζ (a * n + r) (b * n + s) *
          ((-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2)) =
        ((Nat.choose a b : K) * qBinom ζ r s) *
          ((-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2)) := by
    calc
      qBinom ζ (a * n + r) (b * n + s) *
          ((-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2)) =
        ((Nat.choose a b : K) * (-1 : K) ^ ((n - 1) * b)) *
          (qBinom ζ r s * ζ ^ (s * (s - 1) / 2)) := hcoeff
      _ = ((Nat.choose a b : K) * qBinom ζ r s) *
          ((-1 : K) ^ ((n - 1) * b) * ζ ^ (s * (s - 1) / 2)) := by ring
  exact mul_right_cancel₀ hunit hfinal

/-- **$q$-Lucas Theorem modulo $\Phi_n(X)$** over any commutative ring `R`: for $n \ge 1$ and
$r, s < n$, $\binom{an + r}{bn + s}_X \equiv \binom{a}{b} \binom{r}{s}_X \pmod{\Phi_n(X)}$ in
$R[X]$. -/
theorem cyclotomic_dvd_polyQBinom_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    {r s : ℕ} (hr : r < n) (hs : s < n) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (a * n + r) (b * n + s) - (Nat.choose a b : R[X]) * polyQBinom R r s := by
  have hmap := dvd_map_intCast (R := R) (cyclotomic_dvd_polyQBinom_sub_int hn a b hr hs)
  simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_natCast, map_polyQBinom] using hmap

/-- Congruence at zero remainders: $\Phi_n(X) \mid \binom{an}{bn}_X - \binom{a}{b}$ in $R[X]$ for
$n \ge 1$. -/
theorem cyclotomic_dvd_polyQBinom_mul_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a b : ℕ) :
    Polynomial.cyclotomic n R ∣ polyQBinom R (a * n) (b * n) - (Nat.choose a b : R[X]) := by
  simpa using cyclotomic_dvd_polyQBinom_sub R hn a b (r := 0) (s := 0) hn hn

/-- Block-vanishing corollary of $q$-Lucas: if $r < s < n$, then
$\Phi_n(X) \mid \binom{an + r}{bn + s}_X$ in $R[X]$. -/
theorem cyclotomic_dvd_polyQBinom_of_lt (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a b : ℕ)
    {r s : ℕ} (hrs : r < s) (hs : s < n) :
    Polynomial.cyclotomic n R ∣ polyQBinom R (a * n + r) (b * n + s) := by
  have h := cyclotomic_dvd_polyQBinom_sub R hn a b (lt_trans hrs hs) hs
  rw [polyQBinom_def R r s, qBinom_eq_zero_of_lt _ hrs, mul_zero, sub_zero] at h
  exact h

end QLucas

section QuadraticQLucas

/-- For all $a, b \in \mathbb{N}$, $2 \mid b (a - b) \binom{a}{b}$. -/
theorem even_mul_sub_mul_choose (a b : ℕ) : 2 ∣ b * (a - b) * Nat.choose a b := by
  rcases lt_or_ge a b with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero 2
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · simp
      · have h1 : Nat.choose a b * b = a * Nat.choose (a - 1) (b - 1) := by
          have ha_pos : 1 ≤ a := by omega
          have h := (Nat.add_one_mul_choose_eq (a - 1) (b - 1)).symm
          rw [Nat.sub_add_cancel hbpos, Nat.sub_add_cancel ha_pos] at h
          simpa [mul_comm] using h
        have h2 : Nat.choose (a - 1) (b - 1) * (a - b) =
            (a - 1) * Nat.choose (a - 2) (b - 1) := by
          have hsym1 : Nat.choose (a - 1) (b - 1) = Nat.choose (a - 1) (a - b) := by
            rw [show a - b = (a - 1) - (b - 1) by omega]; exact (Nat.choose_symm (by omega)).symm
          have hsym2 : Nat.choose (a - 2) (b - 1) = Nat.choose (a - 2) (a - b - 1) := by
            rw [show a - b - 1 = (a - 2) - (b - 1) by omega]
            exact (Nat.choose_symm (by omega)).symm
          rw [hsym1, hsym2]
          have h := (Nat.add_one_mul_choose_eq (a - 2) (a - b - 1)).symm
          rw [show a - 2 + 1 = a - 1 by omega,
            show a - b - 1 + 1 = a - b by omega] at h
          simpa [mul_comm] using h
        have hid : b * (a - b) * Nat.choose a b =
            a * (a - 1) * Nat.choose (a - 2) (b - 1) := by
          calc
            b * (a - b) * Nat.choose a b = (Nat.choose a b * b) * (a - b) := by ring
            _ = a * (Nat.choose (a - 1) (b - 1) * (a - b)) := by rw [h1]; ring
            _ = a * (a - 1) * Nat.choose (a - 2) (b - 1) := by rw [h2]; ring
        rw [hid]
        exact dvd_mul_of_dvd_left (Nat.even_mul_pred_self a).two_dvd _

private lemma one_sub_pow_sq_dvd_one_sub_mul {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (1 - u) ^ 2 ∣ (1 - u ^ m) - (m : R) * (1 - u) := by
  have hgeom : 1 - u ^ m = (1 - u) * ∑ i ∈ Finset.range m, u ^ i :=
    (mul_neg_geom_sum u m).symm
  have hsum : (∑ i ∈ Finset.range m, u ^ i) - (m : R) = ∑ i ∈ Finset.range m, (u ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  have hdvd : (1 - u) ∣ ∑ i ∈ Finset.range m, (u ^ i - 1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← geom_sum_mul u i, ← neg_sub 1 u]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_⟩
  calc
    (1 - u ^ m) - (m : R) * (1 - u) = (1 - u) * ((∑ i ∈ Finset.range m, u ^ i) - (m : R)) := by
      rw [hgeom, mul_comm (m : R) (1 - u), ← mul_sub]
    _ = (1 - u) * ((1 - u) * q) := by rw [hsum, hq]
    _ = (1 - u) ^ 2 * q := by ring

private lemma polyQBinom_sub_mod_X_sub_one_sq (a b : ℕ) :
    (Polynomial.X - 1 : ℤ[X]) ^ 2 ∣
      polyQBinom ℤ a b - (Nat.choose a b : ℤ[X]) -
        ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℤ[X]) * (Polynomial.X - 1) := by
  induction a generalizing b with
  | zero => cases b <;> simp
  | succ n ih =>
    cases b with
    | zero => simp
    | succ k =>
      have hpow : (Polynomial.X - 1 : ℤ[X]) ^ 2 ∣
          (Polynomial.X : ℤ[X]) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℤ[X]) * (Polynomial.X - 1) := by
        obtain ⟨q, hq⟩ := one_sub_pow_sq_dvd_one_sub_mul (Polynomial.X : ℤ[X]) (k + 1)
        refine ⟨-q, ?_⟩
        linear_combination -hq
      have hpasc : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
        rw [mul_comm (k + 1), Nat.choose_succ_right_eq, mul_comm]
      have hcoeff_sum :
          (k + 1) * Nat.choose n (k + 1) + (k + 1) * (n - (k + 1)) * Nat.choose n (k + 1) / 2 +
              k * (n - k) * Nat.choose n k / 2 =
            (k + 1) * (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) / 2 := by
        have hd1 := even_mul_sub_mul_choose n (k + 1)
        have hd2 := even_mul_sub_mul_choose n k
        have hd3 := even_mul_sub_mul_choose (n + 1) (k + 1)
        rw [Nat.choose_succ_succ] at hd3 ⊢
        have hlin :
            2 * ((k + 1) * Nat.choose n (k + 1)) +
                (k + 1) * (n - (k + 1)) * Nat.choose n (k + 1) +
                k * (n - k) * Nat.choose n k =
              (k + 1) * (n + 1 - (k + 1)) * (Nat.choose n k + Nat.choose n (k + 1)) := by
          rcases lt_or_ge n k with hlt | hle
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt hlt]; simp
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
            · rw [show n + 1 - (k + 1) = n - k by omega]
              zify [(by omega : k + 1 ≤ n), (by omega : k ≤ n)]
              have hpascZ : ((k : ℤ) + 1) * (Nat.choose n (k + 1) : ℤ) =
                  ((n : ℤ) - k) * (Nat.choose n k : ℤ) := by exact_mod_cast hpasc
              linear_combination hpascZ
        obtain ⟨d1, hd1'⟩ := hd1
        obtain ⟨d2, hd2'⟩ := hd2
        obtain ⟨d3, hd3'⟩ := hd3
        rw [hd1', hd2', hd3'] at hlin ⊢
        omega
      obtain ⟨q1, hq1⟩ := ih (k + 1)
      obtain ⟨q0, hq0⟩ := ih k
      obtain ⟨qp, hqp⟩ := hpow
      set d1 := ((k + 1) * (n - (k + 1)) * Nat.choose n (k + 1) / 2 : ℕ)
      set d0 := (k * (n - k) * Nat.choose n k / 2 : ℕ)
      set dsum := ((k + 1) * (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) / 2 : ℕ)
      have hP1 : polyQBinom ℤ n (k + 1) = (Nat.choose n (k + 1) : ℤ[X]) +
          (d1 : ℤ[X]) * (Polynomial.X - 1) + (Polynomial.X - 1) ^ 2 * q1 := by
        linear_combination hq1
      have hP0 : polyQBinom ℤ n k = (Nat.choose n k : ℤ[X]) +
          (d0 : ℤ[X]) * (Polynomial.X - 1) + (Polynomial.X - 1) ^ 2 * q0 := by
        linear_combination hq0
      have hXP : (Polynomial.X : ℤ[X]) ^ (k + 1) =
          1 + ((k + 1 : ℕ) : ℤ[X]) * (Polynomial.X - 1) + (Polynomial.X - 1) ^ 2 * qp := by
        linear_combination hqp
      have hdsum_cast : (dsum : ℤ[X]) =
          (((k + 1) * Nat.choose n (k + 1) : ℕ) : ℤ[X]) + (d1 : ℤ[X]) + (d0 : ℤ[X]) := by
        exact_mod_cast hcoeff_sum.symm
      change (Polynomial.X - 1 : ℤ[X]) ^ 2 ∣
        polyQBinom ℤ (n + 1) (k + 1) - (Nat.choose (n + 1) (k + 1) : ℤ[X]) -
          (dsum : ℤ[X]) * (Polynomial.X - 1)
      refine ⟨(Polynomial.X : ℤ[X]) ^ (k + 1) * q1 + q0 +
          qp * ((Nat.choose n (k + 1) : ℤ[X]) + (d1 : ℤ[X]) * (Polynomial.X - 1)) +
          ((k + 1 : ℕ) : ℤ[X]) * (d1 : ℤ[X]), ?_⟩
      rw [polyQBinom_succ_succ, hP1, hP0, hXP, hdsum_cast, Nat.choose_succ_succ]
      push_cast
      ring

/-- Over any commutative ring `R`,
$\binom{a}{b}_X \equiv \binom{a}{b} - \frac{b (a - b)}{2} \binom{a}{b} (1 - X) \pmod{(1 - X)^2}$
in $R[X]$. -/
lemma one_sub_X_sq_dvd_polyQBinom_sub (R : Type*) [CommRing R] (a b : ℕ) :
    (1 - Polynomial.X : R[X]) ^ 2 ∣
      polyQBinom R a b - ((Nat.choose a b : R[X]) -
        ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X]) * (1 - Polynomial.X)) := by
  have hmap := dvd_map_intCast (R := R) (polyQBinom_sub_mod_X_sub_one_sq a b)
  have h1 : ((Polynomial.X - 1 : ℤ[X]) ^ 2).map (Int.castRingHom R) =
      (1 - Polynomial.X : R[X]) ^ 2 := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, ← neg_sub,
      neg_sq]
  have h2 : (polyQBinom ℤ a b - (Nat.choose a b : ℤ[X]) -
        ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℤ[X]) * (Polynomial.X - 1)).map
          (Int.castRingHom R) =
      polyQBinom R a b - ((Nat.choose a b : R[X]) -
        ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X]) * (1 - Polynomial.X)) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, map_polyQBinom,
      Polynomial.map_X, Polynomial.map_one]
    ring
  rw [h1, h2] at hmap
  exact hmap

/-- Second congruence of `thm:qseries-qlucas-sq` over any commutative ring `R`:
$\binom{a}{b}_{X^{n^2}} \equiv \binom{a}{b} -
n \cdot \frac{b(a - b)}{2} \binom{a}{b} (1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_comp_sub (R : Type*) [CommRing R] (n a b : ℕ) :
    Polynomial.cyclotomic n R ^ 2 ∣
      (polyQBinom R a b).comp (Polynomial.X ^ (n ^ 2)) - ((Nat.choose a b : R[X]) -
        ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : R[X]) * (1 - Polynomial.X ^ n)) := by
  have hcomp := map_dvd (Polynomial.compRingHom (Polynomial.X ^ (n ^ 2) : R[X]))
    (one_sub_X_sq_dvd_polyQBinom_sub R a b)
  simp only [Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.one_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.natCast_comp] at hcomp
  have h1 : (1 - Polynomial.X ^ (n ^ 2) : R[X]) =
      (1 - Polynomial.X ^ n) * ∑ i ∈ Finset.range n, (Polynomial.X ^ n : R[X]) ^ i := by
    rw [pow_two, pow_mul]
    exact (mul_neg_geom_sum (Polynomial.X ^ n : R[X]) n).symm
  have h2 : (1 - Polynomial.X ^ n : R[X]) ^ 2 ∣
      (1 - Polynomial.X ^ (n ^ 2) : R[X]) - (n : R[X]) * (1 - Polynomial.X ^ n) := by
    simpa only [← pow_mul, ← pow_two] using
      one_sub_pow_sq_dvd_one_sub_mul (Polynomial.X ^ n : R[X]) n
  have hdvd_Xpow : (1 - Polynomial.X ^ n : R[X]) ^ 2 ∣
      (1 - Polynomial.X ^ (n ^ 2) : R[X]) ^ 2 := by
    rw [h1, mul_pow]
    exact dvd_mul_right _ _
  have hmod1 : (1 - Polynomial.X ^ n : R[X]) ^ 2 ∣
      (polyQBinom R a b).comp (Polynomial.X ^ (n ^ 2)) - ((Nat.choose a b : R[X]) -
        ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : R[X]) * (1 - Polynomial.X ^ n)) := by
    obtain ⟨q1, hq1⟩ := dvd_trans hdvd_Xpow hcomp
    obtain ⟨q2, hq2⟩ := dvd_mul_of_dvd_right h2 ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X])
    refine ⟨q1 - q2, ?_⟩
    push_cast
    calc
      (polyQBinom R a b).comp (Polynomial.X ^ (n ^ 2)) - ((Nat.choose a b : R[X]) -
          (n : R[X]) * ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X]) * (1 - Polynomial.X ^ n))
        = ((polyQBinom R a b).comp (Polynomial.X ^ (n ^ 2)) - ((Nat.choose a b : R[X]) -
            ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X]) * (1 - Polynomial.X ^ (n ^ 2)))) -
          ((b * (a - b) * Nat.choose a b / 2 : ℕ) : R[X]) *
            ((1 - Polynomial.X ^ (n ^ 2) : R[X]) - (n : R[X]) * (1 - Polynomial.X ^ n)) := by ring
      _ = (1 - Polynomial.X ^ n) ^ 2 * q1 - (1 - Polynomial.X ^ n) ^ 2 * q2 := by rw [hq1, hq2]
      _ = (1 - Polynomial.X ^ n) ^ 2 * (q1 - q2) := by ring
  have hcyc : Polynomial.cyclotomic n R ^ 2 ∣ (1 - Polynomial.X ^ n : R[X]) ^ 2 := by
    refine pow_dvd_pow_of_dvd ?_ 2
    rw [← neg_sub (Polynomial.X ^ n : R[X]) 1]
    exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n R)
  exact dvd_trans hcyc hmod1

private lemma cyclotomic_dvd_one_add_X_pow_half (R : Type*) [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    Polynomial.cyclotomic (2 * j) R ∣ 1 + Polynomial.X ^ j := by
  have hdvd : Polynomial.cyclotomic (2 * j) ℤ ∣ 1 + Polynomial.X ^ j := by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField (n := 2 * j) (by omega)
    rw [cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot (by omega) hζ]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      map_add, map_one, map_pow, Polynomial.aeval_X]
    have hsq : (ζ ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, hζ.pow_eq_one]
    have hne1 : ζ ^ j ≠ 1 := fun h1 ↦ by
      have hd := Nat.le_of_dvd hj (hζ.dvd_of_pow_eq_one j h1)
      omega
    rw [(sq_eq_one_iff.mp hsq).resolve_left hne1, add_neg_cancel]
  simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X] using dvd_map_intCast (R := R) hdvd

private lemma two_mul_Q_mod_cyclotomic (n : ℕ) (hn : 1 ≤ n) :
    let P₀ : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
    let Q : ℚ[X] := ∑ j ∈ Finset.Icc 1 (n - 1),
      Polynomial.X ^ j * ∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)
    Polynomial.cyclotomic n ℚ ∣ 2 * Q + ((n - 1 : ℕ) : ℚ[X]) * P₀ := by
  intro P₀ Q
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [P₀, Q]
  · have hP₀_eq : ∀ j ∈ Finset.Icc 1 (n - 1),
        (1 - Polynomial.X ^ j : ℚ[X]) *
          (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)) = P₀ :=
      fun j hj ↦ Finset.mul_prod_erase (Finset.Icc 1 (n - 1))
        (fun i : ℕ ↦ (1 - Polynomial.X ^ i : ℚ[X])) hj
    have hrev :
        Q = ∑ j ∈ Finset.Icc 1 (n - 1),
          Polynomial.X ^ (n - j) *
            ∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - j), (1 - Polynomial.X ^ i) := by
      refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨n - k, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [show n - (n - j) = j by omega]
    have htwoQ :
        2 * Q + ((n - 1 : ℕ) : ℚ[X]) * P₀ =
          ∑ j ∈ Finset.Icc 1 (n - 1),
            (Polynomial.X ^ j *
                (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)) +
              Polynomial.X ^ (n - j) *
                (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - j), (1 - Polynomial.X ^ i)) +
              P₀) := by
      rw [two_mul]
      nth_rw 2 [hrev]
      have hcard : ((n - 1 : ℕ) : ℚ[X]) * P₀ = ∑ _j ∈ Finset.Icc 1 (n - 1), P₀ := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [htwoQ]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hjj : j = n - j
    · have hhalf : Polynomial.cyclotomic n ℚ ∣ (1 + Polynomial.X ^ j : ℚ[X]) := by
        rw [show n = 2 * j by omega]; exact cyclotomic_dvd_one_add_X_pow_half ℚ hj.1
      have hterm :
          Polynomial.X ^ j *
              (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)) +
            Polynomial.X ^ (n - j) *
              (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - j), (1 - Polynomial.X ^ i)) +
            P₀ =
            (1 + Polynomial.X ^ j) *
              (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)) := by
        rw [← hjj, ← hP₀_eq j (Finset.mem_Icc.mpr hj)]
        ring
      rw [hterm]
      exact dvd_mul_of_dvd_left hhalf _
    · have hmem' : n - j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr (by omega)
      have herase : n - j ∈ (Finset.Icc 1 (n - 1)).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjj, hmem'⟩
      let R : ℚ[X] :=
        ∏ i ∈ ((Finset.Icc 1 (n - 1)).erase j).erase (n - j), (1 - Polynomial.X ^ i)
      have h1 :
          (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i : ℚ[X])) =
            (1 - Polynomial.X ^ (n - j)) * R :=
        (Finset.mul_prod_erase ((Finset.Icc 1 (n - 1)).erase j)
          (fun i : ℕ ↦ (1 - Polynomial.X ^ i : ℚ[X])) herase).symm
      have herase2 : j ∈ (Finset.Icc 1 (n - 1)).erase (n - j) :=
        Finset.mem_erase.mpr ⟨hjj, Finset.mem_Icc.mpr hj⟩
      have h2 :
          (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - j), (1 - Polynomial.X ^ i : ℚ[X])) =
            (1 - Polynomial.X ^ j) * R := by
        rw [← Finset.mul_prod_erase ((Finset.Icc 1 (n - 1)).erase (n - j))
          (fun i : ℕ ↦ (1 - Polynomial.X ^ i : ℚ[X])) herase2, Finset.erase_right_comm]
      have hP₀_R : P₀ = (1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ (n - j)) * R := by
        rw [← hP₀_eq j (Finset.mem_Icc.mpr hj), h1]
        ring
      have hid :
          Polynomial.X ^ j *
              (∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)) +
            Polynomial.X ^ (n - j) *
              (∏ i ∈ (Finset.Icc 1 (n - 1)).erase (n - j), (1 - Polynomial.X ^ i)) +
            P₀ = (1 - Polynomial.X ^ n) * R := by
        rw [h1, h2, hP₀_R]
        have hpow : (Polynomial.X : ℚ[X]) ^ j * (Polynomial.X : ℚ[X]) ^ (n - j) =
            Polynomial.X ^ n := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : j ≤ n)]
        have hid1 :
            Polynomial.X ^ j * ((1 - Polynomial.X ^ (n - j)) * R) +
                Polynomial.X ^ (n - j) * ((1 - Polynomial.X ^ j) * R) +
                (1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ (n - j)) * R =
              (1 - Polynomial.X ^ j * Polynomial.X ^ (n - j)) * R := by
          ring
        rw [hid1, hpow]
      rw [hid]
      refine dvd_mul_of_dvd_left ?_ R
      rw [← neg_sub (Polynomial.X ^ n : ℚ[X]) 1]
      exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)

private lemma quotient_prod_add_mul_sq_zero {R : Type*} [CommRing R] (s : Finset ℕ)
    (a b : ℕ → R) {c : R} (hc : c ^ 2 = 0) :
    (∏ j ∈ s, (a j + c * b j)) = (∏ j ∈ s, a j) + c * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.prod_insert hx, Finset.sum_insert hx,
      Finset.erase_insert hx]
    have hsum_er :
        (∑ j ∈ s, b j * ∏ i ∈ (insert x s).erase j, a i) =
          a x * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : x ≠ j := fun h ↦ hx (h ▸ hj)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hx])]
      ring
    rw [hsum_er]
    linear_combination (b x * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i) * hc

private lemma quotient_prod_one_sub_sq_zero {R : Type*} [CommRing R] (s : Finset ℕ)
    (a : ℕ → R) {c : R} (hc : c ^ 2 = 0) :
    (∏ m ∈ s, (1 - a m * c)) = 1 - (∑ m ∈ s, a m) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_insert hx]
    linear_combination (a x * ∑ m ∈ s, a m) * hc

private lemma prod_Icc_mul_one_sub_X_pow {n : ℕ} (hn : 1 ≤ n) (b k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (b * n), (1 - (Polynomial.X : ℚ[X]) ^ (k * n + i))) =
      (∏ r ∈ Finset.Icc 1 b, (1 - ((Polynomial.X : ℚ[X]) ^ n) ^ (k + r))) *
        ∏ m ∈ Finset.Ico k (k + b),
          ∏ j ∈ Finset.Icc 1 (n - 1), (1 - (Polynomial.X : ℚ[X]) ^ (m * n + j)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, show Finset.Icc 1 (b * n + n) =
        Finset.Icc 1 (b * n) ∪ (Finset.Icc 1 n).map ⟨(b * n + ·), add_right_injective _⟩ by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases hle : x ≤ b * n
        · exact Or.inl ⟨hx.1, hle⟩
        · right; exact ⟨x - b * n, ⟨by omega, by omega⟩, by omega⟩
      · rintro (hx | ⟨y, hy, rfl⟩) <;> omega]
    rw [Finset.prod_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx2 with ⟨y, _, rfl⟩; omega), Finset.prod_map, ih]
    have hlast :
        (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : ℚ[X]) ^ (k * n + (b * n + j)))) =
          (1 - ((Polynomial.X : ℚ[X]) ^ n) ^ (k + (b + 1))) *
            ∏ j ∈ Finset.Icc 1 (n - 1), (1 - (Polynomial.X : ℚ[X]) ^ ((k + b) * n + j)) := by
      have hn' : n = (n - 1) + 1 := by omega
      nth_rw 1 [hn']
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), mul_comm]
      congr 1
      · rw [← pow_mul]; congr 2; zify [hn]; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 2; ring
    have hIcc_b : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco_b : Finset.Ico k (k + (b + 1)) = insert (k + b) (Finset.Ico k (k + b)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    simp only [Function.Embedding.coeFn_mk]
    rw [hlast, hIcc_b, Finset.prod_insert (by simp), hIco_b, Finset.prod_insert (by simp)]
    ring

private lemma prod_Icc_one_sub_split (a b : ℕ) (hle : b ≤ a) (u : ℕ → ℚ[X]) :
    (∏ k ∈ Finset.Icc 1 a, u k) =
      (∏ k ∈ Finset.Icc 1 (a - b), u k) * ∏ r ∈ Finset.Icc 1 b, u (a - b + r) := by
  have hIcc : Finset.Icc 1 a =
      Finset.Icc 1 (a - b) ∪ (Finset.Icc 1 b).map ⟨(a - b + ·), add_right_injective _⟩ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hle' : x ≤ a - b
      · exact Or.inl ⟨hx.1, hle'⟩
      · right; exact ⟨x - (a - b), ⟨by omega, by omega⟩, by omega⟩
    · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
  rw [hIcc, Finset.prod_union]
  · congr 1; rw [Finset.prod_map]; rfl
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx2 with ⟨y, _, rfl⟩; omega

private lemma polyQBinom_block_clearing (n a b : ℕ) (hn : 1 ≤ n) (hle : b ≤ a) :
    let D : ℚ[X] := ∏ m ∈ Finset.range b,
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))
    let N : ℚ[X] := ∏ m ∈ Finset.Ico (a - b) a,
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))
    polyQBinom ℚ (a * n) (b * n) * D = (polyQBinom ℚ a b).comp (Polynomial.X ^ n) * N := by
  intro D N
  have hbig :
      polyQBinom ℚ (a * n) (b * n) * qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X (b * n) =
        ∏ k ∈ Finset.Icc 1 (b * n), (1 - Polynomial.X ^ ((a - b) * n + k)) := by
    have h1 := qBinom_mul_qPochhammer_mul_qPochhammer (Polynomial.X : ℚ[X])
      (n := a * n) (k := b * n) (Nat.mul_le_mul_right n hle)
    rw [← Nat.sub_mul] at h1
    have hsplit : qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X (a * n) =
        qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X ((a - b) * n) *
          ∏ k ∈ Finset.Icc 1 (b * n), (1 - Polynomial.X ^ ((a - b) * n + k)) := by
      rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
      have h := prod_Icc_one_sub_split (a * n) (b * n) (Nat.mul_le_mul_right n hle)
        fun k ↦ (1 - Polynomial.X ^ k)
      simpa only [← Nat.sub_mul] using h
    have hreg : qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X ((a - b) * n) ≠ 0 := by
      rw [← polyQPochhammer_def]
      exact (isRegular_polyQPochhammer ℚ ((a - b) * n)).ne_zero
    rw [hsplit] at h1
    apply mul_right_cancel₀ hreg
    rw [← polyQBinom_def] at h1
    linear_combination h1
  have hpoch_b :
      qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X (b * n) =
        qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) b * D := by
    have h := prod_Icc_mul_one_sub_X_pow hn b 0
    simp only [zero_mul, zero_add, Nat.Ico_zero_eq_range] at h
    rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
    exact h
  have hnum :
      (∏ k ∈ Finset.Icc 1 (b * n), (1 - Polynomial.X ^ ((a - b) * n + k))) =
        (∏ r ∈ Finset.Icc 1 b, (1 - (Polynomial.X ^ n) ^ (a - b + r))) * N := by
    simpa only [Nat.sub_add_cancel hle] using prod_Icc_mul_one_sub_X_pow hn b (a - b)
  have hcomp_q : ∀ m : ℕ,
      (qPochhammer (Polynomial.X : ℚ[X]) Polynomial.X m).comp (Polynomial.X ^ n) =
        qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) m := by
    intro m
    rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
    simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hpoch_a :
      (polyQBinom ℚ a b).comp (Polynomial.X ^ n) *
          qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) b =
        ∏ r ∈ Finset.Icc 1 b, (1 - (Polynomial.X ^ n) ^ (a - b + r)) := by
    have h1 := congrArg (Polynomial.comp · (Polynomial.X ^ n : ℚ[X]))
      (qBinom_mul_qPochhammer_mul_qPochhammer (Polynomial.X : ℚ[X]) hle)
    simp only [Polynomial.mul_comp, ← polyQBinom_def, hcomp_q] at h1
    have hsplit : qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) a =
        qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) (a - b) *
          ∏ r ∈ Finset.Icc 1 b, (1 - (Polynomial.X ^ n) ^ (a - b + r)) := by
      rw [qPochhammer_self_eq_prod_Icc, qPochhammer_self_eq_prod_Icc]
      exact prod_Icc_one_sub_split a b hle fun k ↦ (1 - (Polynomial.X ^ n) ^ k)
    have hreg : qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) (a - b) ≠ 0 := by
      intro h0
      have hdeg := congrArg (Polynomial.eval 0) h0
      rw [qPochhammer_self_eq_prod_Icc, Polynomial.eval_prod] at hdeg
      have hprod1 : (∏ x ∈ Finset.Icc 1 (a - b), (1 - (0 : ℚ) ^ (n * x))) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), sub_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        ← pow_mul] at hdeg
      rw [hprod1, Polynomial.eval_zero] at hdeg
      exact one_ne_zero hdeg
    rw [hsplit] at h1
    exact mul_right_cancel₀ hreg (by linear_combination h1)
  have hPoch_reg : qPochhammer (Polynomial.X ^ n : ℚ[X]) (Polynomial.X ^ n) b ≠ 0 := by
    intro h0
    have hdeg := congrArg (Polynomial.eval 0) h0
    rw [qPochhammer_self_eq_prod_Icc, Polynomial.eval_prod] at hdeg
    have hprod1 : (∏ x ∈ Finset.Icc 1 b, (1 - (0 : ℚ) ^ (n * x))) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), sub_zero]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      ← pow_mul] at hdeg
    rw [hprod1, Polynomial.eval_zero] at hdeg
    exact one_ne_zero hdeg
  rw [hpoch_b, hnum, ← hpoch_a] at hbig
  exact mul_right_cancel₀ hPoch_reg (by linear_combination hbig)

private lemma block_mod_cyclotomic_sq (n m : ℕ) (hn : 1 ≤ n) :
    let P₀ : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
    Polynomial.cyclotomic n ℚ ^ 2 ∣
      (∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))) -
        P₀ * (1 - Polynomial.C (1 / 2 : ℚ) * ((m * (n - 1) : ℕ) : ℚ[X]) *
          (1 - Polynomial.X ^ n)) := by
  intro P₀
  set Q : ℚ[X] := ∑ j ∈ Finset.Icc 1 (n - 1),
    Polynomial.X ^ j * ∏ i ∈ (Finset.Icc 1 (n - 1)).erase j, (1 - Polynomial.X ^ i)
  have h1 : (1 - Polynomial.X ^ n : ℚ[X]) ^ 2 ∣
      (∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))) -
        (P₀ + (m : ℚ[X]) * (1 - Polynomial.X ^ n) * Q) := by
    have hfac : ∀ j ∈ Finset.Icc 1 (n - 1),
        (1 - Polynomial.X ^ n : ℚ[X]) ^ 2 ∣
          (1 - Polynomial.X ^ (m * n + j)) -
            ((1 - Polynomial.X ^ j) + (m : ℚ[X]) * (1 - Polynomial.X ^ n) * Polynomial.X ^ j) := by
      intro j _
      have hmn : (1 - Polynomial.X ^ n : ℚ[X]) ^ 2 ∣
          (1 - Polynomial.X ^ (m * n)) - (m : ℚ[X]) * (1 - Polynomial.X ^ n) := by
        simpa only [← pow_mul, mul_comm n m] using
          one_sub_pow_sq_dvd_one_sub_mul (Polynomial.X ^ n : ℚ[X]) m
      have hid : (1 - Polynomial.X ^ (m * n + j) : ℚ[X]) -
            ((1 - Polynomial.X ^ j) + (m : ℚ[X]) * (1 - Polynomial.X ^ n) * Polynomial.X ^ j) =
          Polynomial.X ^ j *
            ((1 - Polynomial.X ^ (m * n)) - (m : ℚ[X]) * (1 - Polynomial.X ^ n)) := by
        rw [pow_add]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right hmn _
    let I : Ideal ℚ[X] := Ideal.span {(1 - Polynomial.X ^ n : ℚ[X]) ^ 2}
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
      map_prod]
    have hprod_q :
        (∏ j ∈ Finset.Icc 1 (n - 1), Ideal.Quotient.mk I (1 - Polynomial.X ^ (m * n + j))) =
          ∏ j ∈ Finset.Icc 1 (n - 1),
            (Ideal.Quotient.mk I (1 - Polynomial.X ^ j) +
              Ideal.Quotient.mk I ((m : ℚ[X]) * (1 - Polynomial.X ^ n)) *
                Ideal.Quotient.mk I (Polynomial.X ^ j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hq := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hfac j hj))
      rw [map_sub, sub_eq_zero] at hq
      simpa only [map_add, map_mul, mul_assoc] using hq
    have hsq0 : Ideal.Quotient.mk I ((m : ℚ[X]) * (1 - Polynomial.X ^ n)) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow]
      exact dvd_mul_left _ _
    rw [hprod_q, quotient_prod_add_mul_sq_zero _ _ _ hsq0]
    simp only [map_add, map_mul, map_prod, map_sum, P₀, Q, I]
  have hcyc : Polynomial.cyclotomic n ℚ ^ 2 ∣ (1 - Polynomial.X ^ n : ℚ[X]) ^ 2 := by
    refine pow_dvd_pow_of_dvd ?_ 2
    rw [← neg_sub (Polynomial.X ^ n : ℚ[X]) 1]
    exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
  have h1' := dvd_trans hcyc h1
  have h2Q := two_mul_Q_mod_cyclotomic n hn
  have hmul : Polynomial.cyclotomic n ℚ ^ 2 ∣
      (m : ℚ[X]) * (1 - Polynomial.X ^ n) *
        (Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀) := by
    have hd1 : Polynomial.cyclotomic n ℚ ∣ (m : ℚ[X]) * (1 - Polynomial.X ^ n) := by
      refine dvd_mul_of_dvd_right ?_ _
      rw [← neg_sub (Polynomial.X ^ n : ℚ[X]) 1]
      exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
    have hd2 : Polynomial.cyclotomic n ℚ ∣
        Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀ := by
      obtain ⟨q, hq⟩ := h2Q
      refine ⟨Polynomial.C (1 / 2 : ℚ) * q, ?_⟩
      have h2half : Polynomial.C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
        rw [← Polynomial.C_ofNat 2, ← map_mul]
        norm_num
      have hq' : (2 : ℚ[X]) * (Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀) =
          Polynomial.cyclotomic n ℚ * q := by
        calc
          (2 : ℚ[X]) * (Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀)
            = 2 * Q + (Polynomial.C (1 / 2 : ℚ) * (2 : ℚ[X])) * ((n - 1 : ℕ) : ℚ[X]) * P₀ := by
              ring
          _ = 2 * Q + ((n - 1 : ℕ) : ℚ[X]) * P₀ := by rw [h2half, one_mul]
          _ = Polynomial.cyclotomic n ℚ * q := hq
      calc
        Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀
          = Polynomial.C (1 / 2 : ℚ) *
              ((2 : ℚ[X]) * (Q + Polynomial.C (1 / 2 : ℚ) * ((n - 1 : ℕ) : ℚ[X]) * P₀)) := by
            rw [← mul_assoc, h2half, one_mul]
        _ = Polynomial.C (1 / 2 : ℚ) * (Polynomial.cyclotomic n ℚ * q) := by rw [hq']
        _ = Polynomial.cyclotomic n ℚ * (Polynomial.C (1 / 2 : ℚ) * q) := by ring
    rw [pow_two]
    exact mul_dvd_mul hd1 hd2
  have hcomb := dvd_add h1' hmul
  convert hcomb using 1
  push_cast
  ring

private lemma cyclotomic_sq_dvd_polyQBinom_rat_common {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    Polynomial.cyclotomic n ℚ ^ 2 ∣
      polyQBinom ℚ (a * n) (b * n) - ((Nat.choose a b : ℚ[X]) -
        ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : ℚ[X]) * (1 - Polynomial.X ^ n)) := by
  set R₀ : ℚ[X] := (Nat.choose a b : ℚ[X]) -
    ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : ℚ[X]) * (1 - Polynomial.X ^ n)
  rcases lt_or_ge a b with hlt | hle
  · have hlt' : a * n < b * n := Nat.mul_lt_mul_of_pos_right hlt hn
    rw [polyQBinom_def, qBinom_eq_zero_of_lt _ hlt']
    simp [R₀, Nat.choose_eq_zero_of_lt hlt]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [polyQBinom_def, qBinom_self]
      simp [R₀]
    · rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · simp [R₀]
      · set D : ℚ[X] := ∏ m ∈ Finset.range b,
          ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))
        set N : ℚ[X] := ∏ m ∈ Finset.Ico (a - b) a,
          ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))
        set P₀ : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
        have hDN_eq := polyQBinom_block_clearing n a b hn hle
        change polyQBinom ℚ (a * n) (b * n) * D =
          (polyQBinom ℚ a b).comp (Polynomial.X ^ n) * N at hDN_eq
        let J : Ideal ℚ[X] := Ideal.span {Polynomial.cyclotomic n ℚ ^ 2}
        let half : ℚ[X] ⧸ J := Ideal.Quotient.mk J (Polynomial.C (1 / 2 : ℚ))
        have hsq0 : Ideal.Quotient.mk J (1 - Polynomial.X ^ n) ^ 2 = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine pow_dvd_pow_of_dvd ?_ 2
          rw [← neg_sub (Polynomial.X ^ n : ℚ[X]) 1]
          exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
        have hmk_block : ∀ (s : Finset ℕ),
            Ideal.Quotient.mk J
                (∏ m ∈ s, ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))) =
              Ideal.Quotient.mk J P₀ ^ s.card *
                (1 - (s.sum fun m ↦ ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) *
                  Ideal.Quotient.mk J (1 - Polynomial.X ^ n)) := by
          intro s
          have heq : Ideal.Quotient.mk J
                (∏ m ∈ s, ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))) =
              ∏ m ∈ s, Ideal.Quotient.mk J P₀ *
                (1 - (((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) *
                  Ideal.Quotient.mk J (1 - Polynomial.X ^ n)) := by
            rw [map_prod]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            have hbm := Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr (block_mod_cyclotomic_sq n m hn))
            rw [map_sub, sub_eq_zero, map_mul, map_sub, map_one, map_mul, map_mul,
              map_natCast] at hbm
            rw [hbm]
            ring
          rw [heq, Finset.prod_mul_distrib, Finset.prod_const,
            quotient_prod_one_sub_sq_zero _ _ hsq0]
        have hmk_D := hmk_block (Finset.range b)
        rw [Finset.card_range] at hmk_D
        have hmk_N := hmk_block (Finset.Ico (a - b) a)
        rw [Nat.card_Ico, Nat.sub_sub_self hle] at hmk_N
        have hsum_diff :
            ((Finset.Ico (a - b) a).sum fun m ↦ m) - (Finset.range b).sum (fun m ↦ m) =
              b * (a - b) := by
          have hIco : (Finset.Ico (a - b) a).sum (fun m ↦ m) =
              ∑ i ∈ Finset.range b, ((a - b) + i) := by
            refine Finset.sum_nbij' (fun m ↦ m - (a - b)) (fun i ↦ (a - b) + i) ?_ ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
            · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
            · intro m hm; rw [Finset.mem_Ico] at hm; omega
            · intro i _; omega
            · intro m hm; rw [Finset.mem_Ico] at hm; omega
          rw [hIco, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            Nat.add_sub_cancel, mul_comm b (a - b)]
        have hIco_le :
            (Finset.range b).sum (fun m ↦ m) ≤ (Finset.Ico (a - b) a).sum (fun m ↦ m) := by
          have hIco : (Finset.Ico (a - b) a).sum (fun m ↦ m) =
              ∑ i ∈ Finset.range b, ((a - b) + i) := by
            refine Finset.sum_nbij' (fun m ↦ m - (a - b)) (fun i ↦ (a - b) + i) ?_ ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
            · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
            · intro m hm; rw [Finset.mem_Ico] at hm; omega
            · intro i _; omega
            · intro m hm; rw [Finset.mem_Ico] at hm; omega
          rw [hIco]
          exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left i (a - b)
        have hmk_N_D :
            Ideal.Quotient.mk J N = Ideal.Quotient.mk J D *
              (1 - ((b * (a - b) * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half *
                Ideal.Quotient.mk J (1 - Polynomial.X ^ n)) := by
          have hsumQ :
              (∑ m ∈ Finset.Ico (a - b) a, ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) =
                (∑ m ∈ Finset.range b, ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) +
                  ((b * (a - b) * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half := by
            have hN_nat : (∑ m ∈ Finset.Ico (a - b) a, m) =
                (∑ m ∈ Finset.range b, m) + b * (a - b) := by omega
            have h1 : (∑ m ∈ Finset.Ico (a - b) a, ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) =
                (((∑ m ∈ Finset.Ico (a - b) a, m) * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half := by
              rw [← Finset.sum_mul]
              congr 1
              push_cast
              rw [Finset.sum_mul]
            have h2 : (∑ m ∈ Finset.range b, ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half) =
                (((∑ m ∈ Finset.range b, m) * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half := by
              rw [← Finset.sum_mul]
              congr 1
              push_cast
              rw [Finset.sum_mul]
            rw [h1, h2, hN_nat, add_mul]
            push_cast
            ring
          change Ideal.Quotient.mk J
            (∏ m ∈ Finset.Ico (a - b) a,
              ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j))) = _
          rw [hmk_N, show D = ∏ m ∈ Finset.range b,
            ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ (m * n + j)) from rfl, hmk_D, hsumQ]
          set P := Ideal.Quotient.mk J P₀ ^ b
          set S₀ := ∑ m ∈ Finset.range b, ((m * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half
          set T₀ := ((b * (a - b) * (n - 1) : ℕ) : ℚ[X] ⧸ J) * half
          linear_combination -(P * S₀ * T₀) * hsq0
        have hcomp_one :
            Ideal.Quotient.mk J ((polyQBinom ℚ a b).comp (Polynomial.X ^ n)) =
              Ideal.Quotient.mk J ((Nat.choose a b : ℚ[X]) -
                ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X]) * (1 - Polynomial.X ^ n)) := by
          have hmap := map_dvd (Polynomial.compRingHom (Polynomial.X ^ n : ℚ[X]))
            (one_sub_X_sq_dvd_polyQBinom_sub ℚ a b)
          simp only [Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.pow_comp,
            Polynomial.one_comp, Polynomial.X_comp, Polynomial.mul_comp,
            Polynomial.natCast_comp] at hmap
          have hcyc : Polynomial.cyclotomic n ℚ ^ 2 ∣ (1 - Polynomial.X ^ n : ℚ[X]) ^ 2 := by
            refine pow_dvd_pow_of_dvd ?_ 2
            rw [← neg_sub (Polynomial.X ^ n : ℚ[X]) 1]
            exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
          have hm := Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_trans hcyc hmap))
          rwa [map_sub, sub_eq_zero] at hm
        have hprod_eq : Ideal.Quotient.mk J (polyQBinom ℚ (a * n) (b * n) * D) =
            Ideal.Quotient.mk J (R₀ * D) := by
          have heqDN := congrArg (Ideal.Quotient.mk J) hDN_eq
          rw [map_mul, map_mul, hcomp_one, hmk_N_D] at heqDN
          have h2half : (2 : ℚ[X] ⧸ J) * half = 1 := by
            rw [← map_ofNat (Ideal.Quotient.mk J), ← map_mul]
            have hpoly : (2 : ℚ[X]) * Polynomial.C (1 / 2 : ℚ) = 1 := by
              rw [← Polynomial.C_ofNat 2, ← map_mul]
              norm_num
            rw [hpoly, map_one]
          have hdvd2 := even_mul_sub_mul_choose a b
          have hhalf_eq : (((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J)) =
              ((b * (a - b) : ℕ) : ℚ[X] ⧸ J) * (Nat.choose a b : ℚ[X] ⧸ J) * half := by
            have : (2 : ℚ[X] ⧸ J) * ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J) =
                ((b * (a - b) : ℕ) : ℚ[X] ⧸ J) * (Nat.choose a b : ℚ[X] ⧸ J) := by
              have hnat : 2 * (b * (a - b) * Nat.choose a b / 2) = (b * (a - b)) * Nat.choose a b :=
                Nat.mul_div_cancel' hdvd2
              have hcast : ((2 * (b * (a - b) * Nat.choose a b / 2) : ℕ) : ℚ[X] ⧸ J) =
                  (((b * (a - b)) * Nat.choose a b : ℕ) : ℚ[X] ⧸ J) := by
                rw [hnat]
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hcast
              exact hcast
            calc
              ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J)
                = ((2 : ℚ[X] ⧸ J) * half) *
                    ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J) := by
                  rw [h2half, one_mul]
              _ = ((2 : ℚ[X] ⧸ J) * ((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J)) *
                    half := by ring
              _ = ((b * (a - b) : ℕ) : ℚ[X] ⧸ J) * (Nat.choose a b : ℚ[X] ⧸ J) * half := by
                  rw [this]
          have hhalf_n : (((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : ℚ[X] ⧸ J)) =
              (n : ℚ[X] ⧸ J) * (((b * (a - b) * Nat.choose a b / 2 : ℕ) : ℚ[X] ⧸ J)) := by
            push_cast; rfl
          have hR₀ : Ideal.Quotient.mk J R₀ = (Nat.choose a b : ℚ[X] ⧸ J) -
              (n : ℚ[X] ⧸ J) * ((b * (a - b) : ℕ) : ℚ[X] ⧸ J) * (Nat.choose a b : ℚ[X] ⧸ J) * half *
                Ideal.Quotient.mk J (1 - Polynomial.X ^ n) := by
            simp only [R₀, map_sub, map_mul, map_natCast]
            rw [hhalf_n, hhalf_eq]
            ring
          rw [map_mul, map_mul, heqDN, hR₀]
          simp only [map_sub, map_mul, map_natCast]
          rw [hhalf_eq]
          have hnm1 : ((b * (a - b) * (n - 1) : ℕ) : ℚ[X] ⧸ J) =
              ((b * (a - b) : ℕ) : ℚ[X] ⧸ J) * ((n : ℚ[X] ⧸ J) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
          rw [hnm1]
          set u := Ideal.Quotient.mk J (1 - Polynomial.X ^ n)
          set c := (Nat.choose a b : ℚ[X] ⧸ J)
          set k := ((b * (a - b) : ℕ) : ℚ[X] ⧸ J)
          set nq := (n : ℚ[X] ⧸ J)
          change (c - k * c * half * u) * (Ideal.Quotient.mk J D * (1 - k * (nq - 1) * half * u)) =
            (c - nq * k * c * half * u) * Ideal.Quotient.mk J D
          linear_combination
            (Ideal.Quotient.mk J D * (k * c * half) * (k * (nq - 1) * half)) * hsq0
        have hdvd_mul : Polynomial.cyclotomic n ℚ ^ 2 ∣
            (polyQBinom ℚ (a * n) (b * n) - R₀) * D := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
          change Ideal.Quotient.mk J ((polyQBinom ℚ (a * n) (b * n) - R₀) * D) = 0
          rw [map_mul, map_sub, sub_mul, ← map_mul, ← map_mul, hprod_eq, sub_self]
        have hD_ndvd : ¬ Polynomial.cyclotomic n ℚ ∣ D := by
          obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
          rw [cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ]
          simp only [D, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X]
          refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hpow' : ζ ^ (m * n) = 1 := by
            rw [mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow]
          rw [pow_add, hpow', one_mul]
          exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) (by omega)).symm
        exact cyclotomic_pow_dvd_of_dvd_mul_of_not_dvd hn 2 hD_ndvd hdvd_mul

/-- **Quadratic $q$-Lucas Supercongruence modulo $\Phi_n(X)^2$** over $\mathbb{Z}[X]$:
for $n \ge 1$ and $a, b \in \mathbb{N}$,
$\binom{an}{bn}_X \equiv \binom{a}{b}_{X^{n^2}} \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_sub_comp_int {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    Polynomial.cyclotomic n ℤ ^ 2 ∣
      polyQBinom ℤ (a * n) (b * n) - (polyQBinom ℤ a b).comp (Polynomial.X ^ (n ^ 2)) := by
  rw [← cyclotomic_sq_dvd_int_iff_rat]
  simp only [Polynomial.map_sub, map_polyQBinom, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_X]
  have h1 := cyclotomic_sq_dvd_polyQBinom_rat_common hn a b
  have h2 := cyclotomic_sq_dvd_polyQBinom_comp_sub ℚ n a b
  simpa using dvd_sub h1 h2

/-- Quadratic $q$-Lucas supercongruence over any commutative ring `R`:
$\binom{an}{bn}_X \equiv \binom{a}{b}_{X^{n^2}} \pmod{\Phi_n(X)^2}$ in $R[X]$. -/
theorem cyclotomic_sq_dvd_polyQBinom_sub_comp (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a b : ℕ) :
    Polynomial.cyclotomic n R ^ 2 ∣
      polyQBinom R (a * n) (b * n) - (polyQBinom R a b).comp (Polynomial.X ^ (n ^ 2)) := by
  have hmap := dvd_map_intCast (R := R) (cyclotomic_sq_dvd_polyQBinom_sub_comp_int hn a b)
  simpa only [Polynomial.map_pow, Polynomial.map_cyclotomic_int, Polynomial.map_sub,
    map_polyQBinom, Polynomial.map_comp, Polynomial.map_X] using hmap

/-- Explicit quadratic $q$-Lucas supercongruence over $\mathbb{Z}[X]$:
$\binom{an}{bn}_X \equiv \binom{a}{b} -
n \cdot \frac{b(a - b)}{2} \binom{a}{b} (1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_sub_int {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    Polynomial.cyclotomic n ℤ ^ 2 ∣
      polyQBinom ℤ (a * n) (b * n) - ((Nat.choose a b : ℤ[X]) -
        ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : ℤ[X]) * (1 - Polynomial.X ^ n)) := by
  rw [← cyclotomic_sq_dvd_int_iff_rat]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, map_polyQBinom,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X] using
    cyclotomic_sq_dvd_polyQBinom_rat_common hn a b

/-- Explicit quadratic $q$-Lucas supercongruence over any commutative ring `R`:
$\binom{an}{bn}_X \equiv \binom{a}{b} -
n \cdot \frac{b(a - b)}{2} \binom{a}{b} (1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a b : ℕ) :
    Polynomial.cyclotomic n R ^ 2 ∣
      polyQBinom R (a * n) (b * n) - ((Nat.choose a b : R[X]) -
        ((n * (b * (a - b) * Nat.choose a b / 2) : ℕ) : R[X]) * (1 - Polynomial.X ^ n)) := by
  have hmap := dvd_map_intCast (R := R) (cyclotomic_sq_dvd_polyQBinom_sub_int hn a b)
  simpa only [Polynomial.map_pow, Polynomial.map_cyclotomic_int, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_natCast, map_polyQBinom, Polynomial.map_one,
    Polynomial.map_X] using hmap

/-- Quadratic $q$-Lucas supercongruence at $b = 1$ over any commutative ring `R`:
$\binom{an}{n}_X \equiv a - n \binom{a}{2} (1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    Polynomial.cyclotomic n R ^ 2 ∣
      polyQBinom R (a * n) n -
        ((a : R[X]) - (n : R[X]) * (Nat.choose a 2 : R[X]) * (1 - Polynomial.X ^ n)) := by
  have h := cyclotomic_sq_dvd_polyQBinom_sub R hn a 1
  have hcoeff : 1 * (a - 1) * Nat.choose a 1 / 2 = Nat.choose a 2 := by
    rw [one_mul, Nat.choose_one_right, mul_comm, Nat.choose_two_right]
  rw [one_mul, hcoeff, Nat.choose_one_right] at h
  push_cast at h ⊢
  simpa only [mul_assoc] using h

/-- Quadratic $q$-Lucas supercongruence at $b = 2$ over any commutative ring `R`:
$\binom{an}{2n}_X \equiv \binom{a}{2} - n (a - 2) \binom{a}{2} (1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem cyclotomic_sq_dvd_polyQBinom_two (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a : ℕ) :
    Polynomial.cyclotomic n R ^ 2 ∣
      polyQBinom R (a * n) (2 * n) -
        ((Nat.choose a 2 : R[X]) -
          (n : R[X]) * ((a - 2 : ℕ) : R[X]) * (Nat.choose a 2 : R[X]) *
            (1 - Polynomial.X ^ n)) := by
  have h := cyclotomic_sq_dvd_polyQBinom_sub R hn a 2
  have hcoeff : 2 * (a - 2) * Nat.choose a 2 / 2 = (a - 2) * Nat.choose a 2 := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hcoeff] at h
  push_cast at h ⊢
  simpa only [mul_assoc] using h

end QuadraticQLucas

end QAnalogue
