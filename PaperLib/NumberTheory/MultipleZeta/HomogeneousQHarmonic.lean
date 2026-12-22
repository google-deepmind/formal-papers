module

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicSum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Homogeneous All-Twos Cyclotomic Multiple $q$-Harmonic Sums

This module establishes the exact closed binomial formula for the homogeneous all-twos cyclotomic
multiple $q$-harmonic sum $z_n(\{2\}^r; \zeta)$ over any characteristic-zero field $K$, together
with reusable rational-function tools over `RatFunc K`:
* the cyclotomic product identity
  $\prod_{k=1}^{n-1} (1 - u \zeta^k) = (1 - u^n) / (1 - u)$ for $u \in K(T) \setminus \{1\}$;
* injectivity of polynomial substitution $F \mapsto F(N / D)$ from $K[X]$ to `RatFunc K` whenever
  $D \ne 0$ and $\deg D < \deg N$;
* the recurrence proof of $Q_n(T) = (\sum_{j=0}^{n-1} T^j)^2$ for the auxiliary binomial
  polynomial with coefficients $a(n, r) = \binom{n+r+1}{2r+2} + \binom{n+r}{2r+2}$, yielding
  $z_n(\{2\}^r; \zeta) = \frac{(-1)^r}{n(r + 1)} \binom{n + r}{2r + 1} (1 - \zeta)^{2r}$;
* a concrete evaluation witness at $n = 3, r = 1$ over $\mathbb{C}$.

## Main declarations

- `MultipleZeta.prod_Icc_one_sub_mul_pow_eq_div`: cyclotomic root product $(1 - u^n) / (1 - u)$
  in `RatFunc K`
- `MultipleZeta.aeval_div_injective_of_natDegree_lt`: injectivity of polynomial evaluation at
  `N / D` in `RatFunc K` when `D ≠ 0` and `D.natDegree < N.natDegree`
- `MultipleZeta.cyclotomicQHarmonic_replicate_two`: exact closed form for $z_n(\{2\}^r; \zeta)$
- `MultipleZeta.cyclotomicQHarmonic_three_replicate_two_witness`: concrete witness for
  $z_3(\{2\}; e^{2\pi i/3})$ over $\mathbb{C}$

## References

* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Finset
open scoped Polynomial

section RationalFunctionTools

private lemma coeff_sum_C_mul_X_pow {K : Type*} [CommRing K] (n r : ℕ) (f : ℕ → K) :
    (∑ j ∈ Finset.range n, Polynomial.C (f j) * Polynomial.X ^ j).coeff r =
      if r < n then f r else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
  split_ifs with hr
  · rw [Finset.sum_eq_single r (fun j _ hjn ↦ by simp [Ne.symm hjn])
      (fun hrm ↦ absurd (Finset.mem_range.mpr hr) hrm)]; simp
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [show r ≠ j by rw [Finset.mem_range] at hj; omega]

private lemma one_sub_mul_prod_Icc_one_sub_mul_pow {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (u : RatFunc K) :
    (1 - u) * ∏ k ∈ Finset.Icc 1 (n - 1), (1 - u * algebraMap K (RatFunc K) (ζ ^ k)) =
      1 - u ^ n := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [hn.ne']
  · have hX : (Polynomial.X ^ n - 1 : K[X]) =
        ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
      simpa using X_pow_sub_C_eq_prod hζ hn (one_pow n)
    have hev := congrArg (Polynomial.aeval u⁻¹) hX
    simp only [map_sub, map_pow, map_one, map_prod, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero] at hev
    have hev' : u⁻¹ ^ n - 1 = (u⁻¹ - 1) * ∏ k ∈ Finset.Icc 1 (n - 1),
        (u⁻¹ - algebraMap K (RatFunc K) (ζ ^ k)) := by simpa only [map_pow] using hev
    have hmul : u ^ n * ((u⁻¹) ^ n - 1) = 1 - u ^ n := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hu0, one_pow]
    have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
    have hpow : u ^ n = u * u ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, add_comm, pow_add, pow_one]
    have hmul' : u * u ^ (n - 1) * ((u⁻¹ - 1) * ∏ k ∈ Finset.Icc 1 (n - 1),
        (u⁻¹ - algebraMap K (RatFunc K) (ζ ^ k))) = 1 - u ^ n := by
      rw [← hpow, ← hev']; exact hmul
    have hfac : u ^ (n - 1) * ∏ k ∈ Finset.Icc 1 (n - 1),
        (u⁻¹ - algebraMap K (RatFunc K) (ζ ^ k)) =
        ∏ k ∈ Finset.Icc 1 (n - 1), (1 - u * algebraMap K (RatFunc K) (ζ ^ k)) := by
      conv_lhs => arg 1; rw [← hcard, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_sub, mul_inv_cancel₀ hu0]
    calc (1 - u) * ∏ k ∈ Finset.Icc 1 (n - 1), (1 - u * algebraMap K (RatFunc K) (ζ ^ k))
      _ = (u * (u⁻¹ - 1)) * (u ^ (n - 1) * ∏ k ∈ Finset.Icc 1 (n - 1),
            (u⁻¹ - algebraMap K (RatFunc K) (ζ ^ k))) := by
            rw [hfac, mul_sub, mul_inv_cancel₀ hu0, mul_one]
      _ = u * u ^ (n - 1) * ((u⁻¹ - 1) * ∏ k ∈ Finset.Icc 1 (n - 1),
            (u⁻¹ - algebraMap K (RatFunc K) (ζ ^ k))) := by ring
      _ = 1 - u ^ n := hmul'

/-- Cyclotomic product identity over `RatFunc K`: for a primitive $n$-th root of unity
$\zeta \in K$ ($n > 0$) and any $u \in K(T)$ with $u \ne 1$,
$\prod_{k=1}^{n-1} (1 - u \zeta^k) = \frac{1 - u^n}{1 - u}$. -/
theorem prod_Icc_one_sub_mul_pow_eq_div {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {u : RatFunc K} (hu1 : u ≠ 1) :
    ∏ k ∈ Finset.Icc 1 (n - 1), (1 - u * algebraMap K (RatFunc K) (ζ ^ k)) =
      (1 - u ^ n) / (1 - u) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hu1.symm)
    (by rw [mul_comm, one_sub_mul_prod_Icc_one_sub_mul_pow hn hζ u])

/-- Injectivity of polynomial evaluation at a rational function $N / D \in K(T)$ whenever
$D \ne 0$ and $\deg D < \deg N$: the $K$-algebra homomorphism $F \mapsto F(N / D)$ from $K[X]$
to `RatFunc K` is injective. -/
theorem aeval_div_injective_of_natDegree_lt {K : Type*} [Field K] {N D : K[X]}
    (hD0 : D ≠ 0) (hdeg : D.natDegree < N.natDegree) :
    Function.Injective (Polynomial.aeval (R := K)
      (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D)) := by
  have hN0 : N ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg; exact Nat.not_lt_zero _ hdeg
  have hD_rf : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  rw [injective_iff_map_eq_zero]; intro F hF; by_contra hF0
  let d := F.natDegree
  let u : RatFunc K := algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D
  have hclear : (algebraMap K[X] (RatFunc K) D) ^ d * Polynomial.aeval u F =
      algebraMap K[X] (RatFunc K)
        (∑ r ∈ Finset.range (d + 1), Polynomial.C (F.coeff r) * N ^ r * D ^ (d - r)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow F, map_sum]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : (algebraMap K[X] (RatFunc K) D) ^ d =
        (algebraMap K[X] (RatFunc K) D) ^ r * (algebraMap K[X] (RatFunc K) D) ^ (d - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrd]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq, hpow,
      u, div_pow]
    field_simp [hD_rf]
  rw [hF, mul_zero, eq_comm, map_eq_zero_iff _ (RatFunc.algebraMap_injective K),
    Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
  have hlead : F.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hsum_neg : Polynomial.C (F.coeff d) * N ^ d =
      -(∑ r ∈ Finset.range d, Polynomial.C (F.coeff r) * N ^ r * D ^ (d - r)) :=
    eq_neg_of_add_eq_zero_right hclear
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, neg_zero] at hsum_neg
    exact hlead (Polynomial.C_eq_zero.mp (hd0 ▸ hsum_neg))
  · have hlt_deg :
        (∑ r ∈ Finset.range d, Polynomial.C (F.coeff r) * N ^ r * D ^ (d - r)).natDegree ≤
          d * N.natDegree - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      calc (Polynomial.C (F.coeff r) * N ^ r * D ^ (d - r)).natDegree
        _ ≤ (Polynomial.C (F.coeff r) * N ^ r).natDegree + (D ^ (d - r)).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ r * N.natDegree + (d - r) * D.natDegree := by
              rw [← Polynomial.natDegree_pow (p := N), ← Polynomial.natDegree_pow (p := D)]
              gcongr; exact Polynomial.natDegree_C_mul_le _ _
        _ ≤ d * N.natDegree - 1 := by
              have h1 : (d - r) * D.natDegree + 1 ≤ (d - r) * N.natDegree := by
                have hdr : 1 ≤ d - r := by omega
                calc (d - r) * D.natDegree + 1 ≤ (d - r) * D.natDegree + (d - r) := by omega
                  _ = (d - r) * (D.natDegree + 1) := by ring
                  _ ≤ (d - r) * N.natDegree := Nat.mul_le_mul_left _ hdeg
              have h2 : r * N.natDegree + (d - r) * N.natDegree = d * N.natDegree := by
                rw [← add_mul, Nat.add_sub_cancel' hr.le]
              omega
    have hdeg_eq := congrArg Polynomial.natDegree hsum_neg
    rw [Polynomial.natDegree_C_mul hlead, Polynomial.natDegree_pow, Polynomial.natDegree_neg]
      at hdeg_eq
    have hpos : 0 < d * N.natDegree := Nat.mul_pos (Nat.pos_of_ne_zero hd0) (by omega)
    omega

end RationalFunctionTools

section HomogeneousAllTwos

private def binomTwoAux (n r : ℕ) : ℕ :=
  (n + r + 1).choose (2 * r + 2) + (n + r).choose (2 * r + 2)

private lemma binomTwoAux_eq_zero_of_le {m r : ℕ} (h : m ≤ r) : binomTwoAux m r = 0 := by
  rw [binomTwoAux, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

private lemma binomTwoAux_mul_succ (n r : ℕ) :
    (r + 1) * binomTwoAux n r = n * (n + r).choose (2 * r + 1) := by
  have hpas : (n + r + 1).choose (2 * r + 2) =
      (n + r).choose (2 * r + 1) + (n + r).choose (2 * r + 2) := by
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
  have h1 : (2 * r + 2) * (n + r + 1).choose (2 * r + 2) =
      (n + r + 1) * (n + r).choose (2 * r + 1) := by
    rw [Nat.add_one_mul_choose_eq (n + r) (2 * r + 1)]; ring
  have hdef : binomTwoAux n r + (n + r).choose (2 * r + 1) =
      2 * (n + r + 1).choose (2 * r + 2) := by rw [binomTwoAux]; omega
  have h2 : 2 * ((r + 1) * binomTwoAux n r) + (2 * r + 2) * (n + r).choose (2 * r + 1) =
      2 * ((n + r + 1) * (n + r).choose (2 * r + 1)) := by
    calc 2 * ((r + 1) * binomTwoAux n r) + (2 * r + 2) * (n + r).choose (2 * r + 1)
      _ = (2 * r + 2) * (binomTwoAux n r + (n + r).choose (2 * r + 1)) := by ring
      _ = 2 * ((2 * r + 2) * (n + r + 1).choose (2 * r + 2)) := by rw [hdef]; ring
      _ = 2 * ((n + r + 1) * (n + r).choose (2 * r + 1)) := by rw [h1]
  have h2' : 2 * ((r + 1) * binomTwoAux n r) = 2 * (n * (n + r).choose (2 * r + 1)) := by
    nlinarith
  omega

private lemma choose_second_diff_aux (m r : ℕ) (hm : 1 ≤ m) :
    (m + r + 1).choose (2 * r + 2) + (m - 1 + r).choose (2 * r + 2) =
      2 * (m + r).choose (2 * r + 2) + (m - 1 + r).choose (2 * r) := by
  have hm1 : m + r = (m - 1 + r) + 1 := by omega
  have h1 : (m + r + 1).choose (2 * r + 2) =
      (m + r).choose (2 * r + 1) + (m + r).choose (2 * r + 2) := by
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
  have h2 : (m + r).choose (2 * r + 2) =
      (m - 1 + r).choose (2 * r + 1) + (m - 1 + r).choose (2 * r + 2) := by
    rw [hm1, show 2 * r + 2 = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
  have h3 : (m + r).choose (2 * r + 1) =
      (m - 1 + r).choose (2 * r) + (m - 1 + r).choose (2 * r + 1) := by
    rw [hm1, Nat.choose_succ_succ]
  omega

private lemma binomTwoAux_diff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    binomTwoAux (n + 1) r + binomTwoAux (n - 1) r =
      2 * binomTwoAux n r + binomTwoAux n (r - 1) := by
  have ha := choose_second_diff_aux (n + 1) r (by omega)
  have hb := choose_second_diff_aux n r hn
  have ha' : (n + r + 2).choose (2 * r + 2) + (n + r).choose (2 * r + 2) =
      2 * (n + r + 1).choose (2 * r + 2) + (n + r).choose (2 * r) := by
    simpa [show n + 1 + r + 1 = n + r + 2 by omega, show n + 1 - 1 + r = n + r by omega,
      show n + 1 + r = n + r + 1 by omega] using ha
  rw [binomTwoAux, binomTwoAux, binomTwoAux, binomTwoAux]
  rw [show 2 * (r - 1) + 2 = 2 * r by omega, show n + 1 + r + 1 = n + r + 2 by omega,
    show n + 1 + r = n + r + 1 by omega, show n - 1 + r + 1 = n + r by omega,
    show n + (r - 1) + 1 = n + r by omega, show n + (r - 1) = n - 1 + r by omega]
  omega

private noncomputable def polyQTwo (K : Type*) [Field K] (m : ℕ) : K[X] :=
  ∑ r ∈ Finset.range m,
    Polynomial.C (binomTwoAux m r : K) * Polynomial.X ^ (m - 1 - r) * (Polynomial.X - 1) ^ (2 * r)

private lemma polyQTwo_eq_geom_sum_sq {K : Type*} [Field K] (m : ℕ) :
    polyQTwo K m = (∑ j ∈ Finset.range m, (Polynomial.X : K[X]) ^ j) ^ 2 := by
  have hrec_Q : ∀ n : ℕ, 1 ≤ n →
      polyQTwo K (n + 1) = (Polynomial.X ^ 2 + 1) * polyQTwo K n -
        Polynomial.X ^ 2 * polyQTwo K (n - 1) + 2 * Polynomial.X ^ n := by
    intro n hn; apply eq_of_sub_eq_zero
    have hQ1 : polyQTwo K (n + 1) = ∑ r ∈ Finset.range (n + 1), Polynomial.C
        (binomTwoAux (n + 1) r : K) * Polynomial.X ^ (n - r) * (Polynomial.X - 1) ^ (2 * r) := by
      rw [polyQTwo]; exact Finset.sum_congr rfl fun r _ ↦ by simp
    have hQ2 : 2 * Polynomial.X * polyQTwo K n = ∑ r ∈ Finset.range (n + 1), Polynomial.C
        (2 * (binomTwoAux n r : K)) * Polynomial.X ^ (n - r) * (Polynomial.X - 1) ^ (2 * r) := by
      rw [Finset.sum_range_succ, binomTwoAux_eq_zero_of_le (le_refl n), Nat.cast_zero, mul_zero,
        map_zero, zero_mul, zero_mul, add_zero, polyQTwo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < n := Finset.mem_range.mp hr; rw [map_mul, map_ofNat]
      calc 2 * Polynomial.X * (Polynomial.C (binomTwoAux n r : K) *
            Polynomial.X ^ (n - 1 - r) * (Polynomial.X - 1) ^ (2 * r))
        _ = 2 * Polynomial.C (binomTwoAux n r : K) *
              (Polynomial.X ^ (n - 1 - r) * Polynomial.X) * (Polynomial.X - 1) ^ (2 * r) := by
              ring
        _ = 2 * Polynomial.C (binomTwoAux n r : K) * Polynomial.X ^ (n - r) *
              (Polynomial.X - 1) ^ (2 * r) := by
              rw [← pow_succ, show n - 1 - r + 1 = n - r by omega]
    have hQ3 : Polynomial.X ^ 2 * polyQTwo K (n - 1) = ∑ r ∈ Finset.range (n + 1), Polynomial.C
        (binomTwoAux (n - 1) r : K) * Polynomial.X ^ (n - r) * (Polynomial.X - 1) ^ (2 * r) := by
      rcases (Nat.succ_le_of_lt hn).eq_or_lt with hn1 | hn1
      · rw [← hn1, polyQTwo]; simp [binomTwoAux_eq_zero_of_le (Nat.zero_le _)]
      · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
        have hn_eq : n = p + 2 := by omega
        subst hn_eq
        rw [show p + 2 - 1 = p + 1 by rfl, Finset.sum_range_succ,
          binomTwoAux_eq_zero_of_le (by omega : p + 1 ≤ p + 2), Nat.cast_zero, map_zero,
          zero_mul, zero_mul, add_zero, Finset.sum_range_succ,
          binomTwoAux_eq_zero_of_le (by omega : p + 1 ≤ p + 1), Nat.cast_zero, map_zero,
          zero_mul, zero_mul, add_zero, polyQTwo, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r < p + 1 := Finset.mem_range.mp hr
        calc Polynomial.X ^ 2 * (Polynomial.C (binomTwoAux (p + 1) r : K) *
              Polynomial.X ^ (p + 1 - 1 - r) * (Polynomial.X - 1) ^ (2 * r))
          _ = Polynomial.C (binomTwoAux (p + 1) r : K) *
                (Polynomial.X ^ (p + 1 - 1 - r) * Polynomial.X ^ 2) *
                (Polynomial.X - 1) ^ (2 * r) := by ring
          _ = Polynomial.C (binomTwoAux (p + 1) r : K) * Polynomial.X ^ (p + 2 - r) *
                (Polynomial.X - 1) ^ (2 * r) := by
                rw [← pow_add, show p + 1 - 1 - r + 2 = p + 2 - r by omega]
    have hdiff : polyQTwo K (n + 1) - 2 * Polynomial.X * polyQTwo K n +
        Polynomial.X ^ 2 * polyQTwo K (n - 1) =
        (Polynomial.X - 1) ^ 2 * polyQTwo K n + 2 * Polynomial.X ^ n := by
      rw [hQ1, hQ2, hQ3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_range_succ', pow_zero, mul_one, mul_one, mul_one, Nat.sub_zero]
      have h0 : ∀ k : ℕ, (binomTwoAux k 0 : K) = (k : K) ^ 2 := fun k ↦ by
        have h := binomTwoAux_mul_succ k 0
        simp only [zero_add, one_mul, mul_zero, Nat.choose_one_right] at h
        have h' : binomTwoAux k 0 = k ^ 2 := by simpa [sq] using h
        rw [h', Nat.cast_pow]
      rw [h0 (n + 1), h0 n, h0 (n - 1)]
      have h0_eq : Polynomial.C (((n + 1 : ℕ) : K) ^ 2) * Polynomial.X ^ n -
          Polynomial.C (2 * ((n : K) ^ 2)) * Polynomial.X ^ n +
          Polynomial.C (((n - 1 : ℕ) : K) ^ 2) * Polynomial.X ^ n = 2 * Polynomial.X ^ n := by
        rw [← sub_mul, ← add_mul, ← map_sub, ← map_add]
        have hc : ((n + 1 : ℕ) : K) ^ 2 - 2 * (n : K) ^ 2 + ((n - 1 : ℕ) : K) ^ 2 = 2 := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one]; ring
        rw [hc, map_ofNat]
      have htail : (∑ r ∈ Finset.range n,
          (Polynomial.C (binomTwoAux (n + 1) (r + 1) : K) * Polynomial.X ^ (n - (r + 1)) *
              (Polynomial.X - 1) ^ (2 * (r + 1)) -
            Polynomial.C (2 * (binomTwoAux n (r + 1) : K)) * Polynomial.X ^ (n - (r + 1)) *
              (Polynomial.X - 1) ^ (2 * (r + 1)) +
            Polynomial.C (binomTwoAux (n - 1) (r + 1) : K) * Polynomial.X ^ (n - (r + 1)) *
              (Polynomial.X - 1) ^ (2 * (r + 1)))) =
          (Polynomial.X - 1) ^ 2 * polyQTwo K n := by
        rw [polyQTwo, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdiff_r := binomTwoAux_diff hn (by omega : 1 ≤ r + 1)
        rw [show r + 1 - 1 = r by omega] at hdiff_r
        have hcast : (binomTwoAux (n + 1) (r + 1) : K) - 2 * (binomTwoAux n (r + 1) : K) +
            (binomTwoAux (n - 1) (r + 1) : K) = (binomTwoAux n r : K) := by
          have hZ := congrArg (Nat.cast (R := K)) hdiff_r
          push_cast at hZ; linear_combination hZ
        rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add, show n - (r + 1) = n - 1 - r by omega,
          ← sub_mul, ← sub_mul, ← add_mul, ← add_mul, ← map_sub, ← map_add, hcast]; ring
      rw [h0_eq, htail, add_comm]
    linear_combination hdiff
  let B : ℕ → K[X] := fun k ↦ (∑ j ∈ Finset.range k, (Polynomial.X : K[X]) ^ j) ^ 2
  have hrec_B : ∀ n : ℕ, 1 ≤ n →
      B (n + 1) = (Polynomial.X ^ 2 + 1) * B n - Polynomial.X ^ 2 * B (n - 1) +
        2 * Polynomial.X ^ n := by
    intro n hn
    apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (1 : K)))
    have hB : ∀ k : ℕ, (Polynomial.X - Polynomial.C 1 : K[X]) ^ 2 * B k =
        (Polynomial.X ^ k - 1) ^ 2 := fun k ↦ by
      dsimp only [B]; rw [map_one, ← mul_pow, mul_geom_sum]
    rw [mul_add, mul_sub, mul_left_comm _ (Polynomial.X ^ 2 + 1),
      mul_left_comm _ (Polynomial.X ^ 2), hB (n + 1), hB n, hB (n - 1)]
    have hpow : (Polynomial.X : K[X]) ^ (n + 1) = Polynomial.X * Polynomial.X ^ n := pow_succ' _ n
    have hpow_prev : (Polynomial.X : K[X]) ^ n = Polynomial.X * Polynomial.X ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow, hpow_prev, map_one]; ring
  change polyQTwo K m = B m
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp [polyQTwo, B]
    | 1 => simp [polyQTwo, B, binomTwoAux]
    | n + 2 =>
      rw [hrec_Q (n + 1) (by omega), hrec_B (n + 1) (by omega), Nat.add_sub_cancel,
        ih (n + 1) (by omega), ih n (by omega)]

/-- Exact closed form for $z_n(\{2\}^r; \zeta)$ over any characteristic-zero field $K$
($n > 0$):
$z_n(\{2\}^r; \zeta) =
  \frac{(-1)^r}{n (r + 1)} \binom{n + r}{2r + 1} (1 - \zeta)^{2r}$. -/
theorem cyclotomicQHarmonic_replicate_two {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : ℕ) :
    cyclotomicQHarmonic n (List.replicate r 2) ζ =
      ((-1 : K) ^ r / ((n : K) * ((r + 1 : ℕ) : K))) *
        (((n + r).choose (2 * r + 1) : ℕ) : K) * (1 - ζ) ^ (2 * r) := by
  have hrel := cyclotomicQHarmonic_replicate_eq_coeff hn hζ 2 r (by decide)
  simp only [show (2 : ℕ) - 1 = 1 from rfl, mul_one] at hrel
  let P₂ : K[X] := ∏ k ∈ Finset.Icc 1 (n - 1),
    (Polynomial.C ((1 - ζ ^ k) ^ 2) + Polynomial.C (ζ ^ k) * Polynomial.X)
  let P₂' : K[X] := ∑ j ∈ Finset.range n,
    Polynomial.C ((-1 : K) ^ j * (binomTwoAux n j : K)) * Polynomial.X ^ j
  let T : RatFunc K := RatFunc.X
  let N₂ : K[X] := -(Polynomial.X - 1) ^ 2
  let D₂ : K[X] := Polynomial.X
  let U : RatFunc K := algebraMap K[X] (RatFunc K) N₂ / algebraMap K[X] (RatFunc K) D₂
  have hT0 : T ≠ 0 := RatFunc.X_ne_zero
  have hT1 : 1 - T ≠ 0 := fun h0 ↦ by
    have h3 : (Polynomial.X : K[X]) = 1 := RatFunc.algebraMap_injective K
      (by simpa [T, RatFunc.algebraMap_X] using (sub_eq_zero.mp h0).symm)
    simpa using congrArg Polynomial.natDegree h3
  have hU_lhs : T ^ (n - 1) * Polynomial.aeval U P₂ =
      algebraMap K[X] (RatFunc K) ((∑ j ∈ Finset.range n, (Polynomial.X : K[X]) ^ j) ^ 2) := by
    have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
    dsimp only [P₂]; rw [map_prod]; conv_lhs => arg 1; rw [← hcard, ← Finset.prod_const]
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ k ∈ Finset.Icc 1 (n - 1), T * (Polynomial.aeval U
        (Polynomial.C ((1 - ζ ^ k) ^ 2) + Polynomial.C (ζ ^ k) * Polynomial.X)) =
        (1 - T * algebraMap K (RatFunc K) (ζ ^ k)) * (T - algebraMap K (RatFunc K) (ζ ^ k)) :=
      fun k _ ↦ by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, U, N₂, D₂, T,
          RatFunc.algebraMap_X, map_neg, map_pow, map_sub, map_one]
        field_simp [RatFunc.X_ne_zero]; ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    have hgeom_alg := congrArg (algebraMap K[X] (RatFunc K))
      (prod_Icc_X_sub_pow_eq_geom_sum hn hζ)
    rw [map_prod, map_sum] at hgeom_alg
    have hprod1 : ∏ k ∈ Finset.Icc 1 (n - 1), (T - algebraMap K (RatFunc K) (ζ ^ k)) =
        ∑ j ∈ Finset.range n, T ^ j := by
      refine Eq.trans (Finset.prod_congr rfl fun k _ ↦ ?_) (hgeom_alg.trans ?_)
      · dsimp only [T]; rw [← RatFunc.algebraMap_X,
          IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq, ← map_sub]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [T, RatFunc.algebraMap_X]
    have hprod2 : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - T * algebraMap K (RatFunc K) (ζ ^ k)) =
        ∑ j ∈ Finset.range n, T ^ j := by
      apply mul_left_cancel₀ hT1
      rw [one_sub_mul_prod_Icc_one_sub_mul_pow hn hζ T, mul_comm (1 - T), geom_sum_mul_neg]
    rw [hprod1, hprod2, ← sq, map_pow, map_sum]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ by simp [T, RatFunc.algebraMap_X])
  have hU_rhs : T ^ (n - 1) * Polynomial.aeval U P₂' =
      algebraMap K[X] (RatFunc K) (polyQTwo K n) := by
    dsimp only [P₂']; rw [polyQTwo, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, U, N₂, D₂, T,
      RatFunc.algebraMap_X, map_neg, map_sub, map_one,
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
    have hpow : (RatFunc.X : RatFunc K) ^ (n - 1) = RatFunc.X ^ (n - 1 - j) * RatFunc.X ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have hneg : (-1 : RatFunc K) ^ j * (-1 : RatFunc K) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hpow, div_pow, neg_eq_neg_one_mul ((RatFunc.X - 1) ^ 2), mul_pow, ← pow_mul]
    calc RatFunc.X ^ (n - 1 - j) * RatFunc.X ^ j *
          ((-1 : RatFunc K) ^ j *
            algebraMap K[X] (RatFunc K) (Polynomial.C (binomTwoAux n j : K)) *
            ((-1 : RatFunc K) ^ j * (RatFunc.X - 1) ^ (2 * j) / RatFunc.X ^ j))
      _ = algebraMap K[X] (RatFunc K) (Polynomial.C (binomTwoAux n j : K)) *
            RatFunc.X ^ (n - 1 - j) * (RatFunc.X - 1) ^ (2 * j) *
            ((-1 : RatFunc K) ^ j * (-1 : RatFunc K) ^ j) := by field_simp [RatFunc.X_ne_zero]
      _ = algebraMap K[X] (RatFunc K) (Polynomial.C (binomTwoAux n j : K)) *
            RatFunc.X ^ (n - 1 - j) * (RatFunc.X - 1) ^ (2 * j) := by rw [hneg, mul_one]
  have hU_eq : Polynomial.aeval U P₂ = Polynomial.aeval U P₂' := by
    apply mul_left_cancel₀ (pow_ne_zero (n - 1) hT0); rw [hU_lhs, hU_rhs, polyQTwo_eq_geom_sum_sq]
  have hD2_deg : D₂.natDegree < N₂.natDegree := by
    have hdegN : N₂.natDegree = 2 := by
      rw [show N₂ = -(Polynomial.X - 1) ^ 2 from rfl, Polynomial.natDegree_neg,
        Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
    rw [show D₂ = Polynomial.X from rfl, Polynomial.natDegree_X, hdegN]; omega
  have hP_eq : P₂ = P₂' := aeval_div_injective_of_natDegree_lt Polynomial.X_ne_zero hD2_deg hU_eq
  have hcoeff : P₂.coeff r = (-1 : K) ^ r * (binomTwoAux n r : K) := by
    rw [hP_eq]; dsimp only [P₂']; rw [coeff_sum_C_mul_X_pow]; split_ifs with hr
    · rfl
    · rw [binomTwoAux_eq_zero_of_le (Nat.not_lt.mp hr), Nat.cast_zero, mul_zero]
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr_ne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hcast : ((r + 1 : ℕ) : K) * (binomTwoAux n r : K) =
      (n : K) * (((n + r).choose (2 * r + 1) : ℕ) : K) := by
    exact_mod_cast binomTwoAux_mul_succ n r
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn_ne) hr_ne)
  calc ((n : K) ^ 2 * ((r + 1 : ℕ) : K)) * cyclotomicQHarmonic n (List.replicate r 2) ζ
    _ = ((r + 1 : ℕ) : K) * ((n : K) ^ 2 * cyclotomicQHarmonic n (List.replicate r 2) ζ) := by
          ring
    _ = (-1 : K) ^ r * (((r + 1 : ℕ) : K) * (binomTwoAux n r : K)) * (1 - ζ) ^ (2 * r) := by
          rw [hrel, hcoeff]; ring
    _ = (-1 : K) ^ r * ((n : K) * (((n + r).choose (2 * r + 1) : ℕ) : K)) *
          (1 - ζ) ^ (2 * r) := by rw [hcast]
    _ = ((n : K) ^ 2 * ((r + 1 : ℕ) : K)) *
          (((-1 : K) ^ r / ((n : K) * ((r + 1 : ℕ) : K))) *
            (((n + r).choose (2 * r + 1) : ℕ) : K) * (1 - ζ) ^ (2 * r)) := by
          field_simp [hn_ne, hr_ne]

end HomogeneousAllTwos

section Witnesses

/-- Concrete $n = 3, r = 1$ witness for $\{2\}$ over $\mathbb{C}$:
at $\zeta_3 = e^{2\pi i / 3}$, $z_3(\{2\}; \zeta_3) = -\frac{2}{3}(1 - \zeta_3)^2$. -/
theorem cyclotomicQHarmonic_three_replicate_two_witness :
    cyclotomicQHarmonic 3 (List.replicate 1 2) (Complex.exp (2 * Real.pi * Complex.I / 3)) =
      -(2 / 3 : ℂ) * (1 - Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [cyclotomicQHarmonic_replicate_two (by decide : 0 < 3) hζ 1]; norm_num

end Witnesses

end MultipleZeta
