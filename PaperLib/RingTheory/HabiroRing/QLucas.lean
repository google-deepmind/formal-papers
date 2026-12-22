module

public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.RingTheory.HabiroRing.QFallingFactorial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The $q$-Lucas Theorem and Cyclotomic Divisibility of $q$-Binomial Coefficients

This module proves the characteristic-free $q$-Lucas congruence (Fray 1967, Olive 1965,
Désarménien 1982, Cai 2001, Hu–Sun 2001) for the universal polynomial Gaussian $q$-binomial
coefficients `QAnalogue.polyQBinom` modulo the $n$-th cyclotomic polynomial
`Polynomial.cyclotomic n R`, over an arbitrary commutative ring `R`:
\[
  \binom{a n + b}{c n + d}_X \equiv \binom{a}{c} \binom{b}{d}_X \pmod{\Phi_n(X)}
  \qquad (a, c \in \mathbb{N},\ 0 \le b, d < n).
\]
We first prove the evaluation identity at any primitive $n$-th root of unity $\zeta$ in a field
via the $q$-binomial theorem (`QAnalogue.qFallingFactorial_eq_sum_qBinom`), deduce divisibility
in $\mathbb{Z}[X]$ from $\Phi_n(X) = \mathrm{minpoly}_{\mathbb{Z}}(\zeta)$, and transfer to
every commutative ring $R$ by base change along $\mathbb{Z} \to R$.

We also extend `QAnalogue.polyQBinom` to arbitrary integer indices $m, k \in \mathbb{Z}$ as a
Laurent polynomial `QAnalogue.laurentQBinom R m k` in $R[T; T^{-1}]$ via upper negation, proving
the signed-integer $q$-Lucas congruence modulo $\Phi_n(T)$ for all $a, c \in \mathbb{Z}$ and
$0 \le b, d < n$, as well as the standard specialization congruences for $\binom{a n}{k}_X$,
$\binom{a n + 1}{k}_X$, $\binom{2 n + 1}{k}_X$, and $\binom{a n - 1}{j - 1}_X$, and the
$q$-ballot divisibility $[k]_X \mid [d]_X \binom{2 k}{k + d}_X$ in $R[X]$.

## Main declarations

- `QAnalogue.qBinom_mul_add_of_isPrimitiveRoot`: $q$-Lucas evaluation identity at any primitive
  $n$-th root of unity in a field.
- `QAnalogue.cyclotomic_dvd_polyQBinom_mul_add_sub`: characteristic-free $q$-Lucas congruence
  modulo $\Phi_n(X)$ in $R[X]$.
- `QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub_ite`,
  `QAnalogue.cyclotomic_dvd_polyQBinom_mul_add_one_sub`,
  `QAnalogue.cyclotomic_dvd_polyQBinom_two_mul_add_one_sub`,
  `QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub_one_mul`: cyclotomic congruences for
  $\binom{a n}{k}_X$, $\binom{a n + 1}{k}_X$, $\binom{2 n + 1}{k}_X$, and
  $\binom{a n - 1}{j - 1}_X$.
- `QAnalogue.laurentQBinom`: signed-upper-index Gaussian $q$-binomial coefficient in
  `LaurentPolynomial R`, with full API and
  `QAnalogue.cyclotomic_toLaurent_dvd_laurentQBinom_mul_add_sub`.
- `QAnalogue.polyQInt_dvd_polyQInt_mul_polyQBinom_two_mul`: $q$-ballot divisibility
  $[k]_X \mid [d]_X \binom{2 k}{k + d}_X$ in $R[X]$ for $1 \le d \le k$.

## References

* He-Xia Ni, *Some $q$-congruences involving central $q$-binomial coefficients*,
  arXiv:2110.10361 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace QAnalogue

open scoped Polynomial LaurentPolynomial

section PrimitiveRootLucas

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]

private lemma choose_two_add_mul (c n d : ℕ) :
    (c * n + d).choose 2 = (c * n).choose 2 + d.choose 2 + c * d * n := by
  have h2 : 2 * (c * n + d).choose 2 = 2 * ((c * n).choose 2 + d.choose 2 + c * d * n) := by
    rw [two_mul_choose_two, mul_add, mul_add, two_mul_choose_two, two_mul_choose_two]
    cases hcn : c * n with
    | zero =>
      have : c * d * n = 0 := by rw [mul_right_comm, hcn, zero_mul]
      simp [this]
    | succ k =>
      cases d with
      | zero => simp
      | succ d' =>
        have hcd : c * (d' + 1) * n = (k + 1) * (d' + 1) := by rw [mul_right_comm, hcn]
        rw [hcd]
        have hsub : k + 1 + (d' + 1) - 1 = k + d' + 1 := by omega
        rw [hsub]
        simp only [Nat.add_sub_cancel]
        ring
  omega

private lemma prod_range_one_add_pow_mul_X {K : Type*} [Field K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (∏ i ∈ Finset.range n, (1 + Polynomial.C (ζ ^ i) * Polynomial.X : K[X])) =
      1 - (-Polynomial.X : K[X]) ^ n := by
  classical
  have hpow : ∀ i : ℕ, (ζ ^ i) ^ n = 1 := fun i ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hroots : (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ i) : K[X])) =
      Polynomial.X ^ n - 1 := by
    have hinj : Set.InjOn (fun i : ℕ ↦ ζ ^ i) (Finset.range n : Set ℕ) :=
      hζ.injOn_pow
    have himage : (Finset.range n).image (fun i ↦ ζ ^ i) = Polynomial.nthRootsFinset n (1 : K) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Polynomial.mem_nthRootsFinset hn]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact hpow i
      · intro hx
        have : NeZero n := ⟨hn.ne'⟩
        obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
        exact ⟨i, hi, rfl⟩
    rw [Polynomial.X_pow_sub_one_eq_prod hn hζ, ← himage, Finset.prod_image hinj]
  have hL : Polynomial.toLaurent
      (∏ i ∈ Finset.range n, (1 + Polynomial.C (ζ ^ i) * Polynomial.X : K[X])) =
      Polynomial.toLaurent (1 - (-Polynomial.X : K[X]) ^ n) := by
    have hT : (-LaurentPolynomial.T (1 : ℤ) : K[T;T⁻¹]) *
        (-LaurentPolynomial.T (-1 : ℤ)) = 1 := by
      rw [neg_mul_neg, ← LaurentPolynomial.T_add]
      simp
    rw [map_prod]
    have hstep : ∀ i ∈ Finset.range n,
        Polynomial.toLaurent (1 + Polynomial.C (ζ ^ i) * Polynomial.X : K[X]) =
          (-LaurentPolynomial.T (1 : ℤ)) *
            (-LaurentPolynomial.T (-1 : ℤ) - LaurentPolynomial.C (ζ ^ i)) := by
      intro i _
      simp only [map_add, map_one, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      calc
        (1 : K[T;T⁻¹]) + LaurentPolynomial.C (ζ ^ i) * LaurentPolynomial.T 1
            = (-LaurentPolynomial.T 1) * (-LaurentPolynomial.T (-1)) +
                (-LaurentPolynomial.T 1) * (-LaurentPolynomial.C (ζ ^ i)) := by
              rw [hT]; ring
        _ = (-LaurentPolynomial.T 1) *
              (-LaurentPolynomial.T (-1) - LaurentPolynomial.C (ζ ^ i)) := by ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    have hmap : (∏ i ∈ Finset.range n,
        (-LaurentPolynomial.T (-1 : ℤ) - LaurentPolynomial.C (ζ ^ i) : K[T;T⁻¹])) =
        (Polynomial.aeval (-LaurentPolynomial.T (-1 : ℤ) : K[T;T⁻¹]))
          (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ i) : K[X])) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap]
    rw [hmap, hroots, map_sub, map_pow, map_one, Polynomial.aeval_X]
    simp only [map_sub, map_one, map_pow, map_neg, Polynomial.toLaurent_X]
    rw [mul_sub, mul_one, ← mul_pow, hT, one_pow]
  exact (Polynomial.toLaurent_inj _ _).mp hL

private lemma isPrimitiveRoot_pow_choose_two_mul {K : Type*} [Field K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (c : ℕ) :
    ζ ^ ((c * n).choose 2) = (-1 : K) ^ (c * (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 0 < m := by omega
    have hneg : ζ ^ m = -1 := by
      have hsq : (ζ ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_two]
        exact hζ.pow_eq_one
      have hne : ζ ^ m ≠ 1 := by
        intro h1
        have hdvd := hζ.dvd_of_pow_eq_one m h1
        have hle := Nat.le_of_dvd hm hdvd
        omega
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · exact absurd h1 hne
      · exact h2
    have hch : (c * (m + m)).choose 2 = m * (c * (c * (m + m) - 1)) := by
      rw [Nat.choose_two_right]
      have h2 : c * (m + m) = 2 * (m * c) := by ring
      rw [h2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
      ring
    rw [hch, pow_mul, hneg]
    have hpar : Even (c * (c * (m + m) - 1) + c * (m + m + 1)) := by
      cases c with
      | zero => simp
      | succ k =>
        have hpos : 1 ≤ (k + 1) * (m + m) := Nat.mul_pos (Nat.succ_pos k) hn
        have hsub : (k + 1) * (m + m) - 1 + (m + m + 1) = (k + 2) * (m + m) := by
          have : (k + 1) * (m + m) + (m + m) = (k + 2) * (m + m) := by ring
          omega
        have heq : (k + 1) * ((k + 1) * (m + m) - 1) + (k + 1) * (m + m + 1) =
            (k + 1) * ((k + 2) * (m + m)) := by
          rw [← mul_add, hsub]
        rw [heq]
        exact ⟨(k + 1) * ((k + 2) * m), by ring⟩
    obtain ⟨t, ht⟩ := hpar
    have hmod : (c * (c * (m + m) - 1)) % 2 = (c * (m + m + 1)) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two (n := c * (c * (m + m) - 1)), hmod,
      ← neg_one_pow_eq_pow_mod_two]
  · have hdvd : (2 * m + 1) ∣ (c * (2 * m + 1)).choose 2 := by
      rw [Nat.choose_two_right]
      rcases Nat.even_or_odd c with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · refine ⟨r * ((r + r) * (2 * m + 1) - 1), ?_⟩
        have h2 : (r + r) * (2 * m + 1) = 2 * (r * (2 * m + 1)) := by ring
        rw [h2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
        ring
      · refine ⟨(2 * r + 1) * (r * (2 * m + 1) + m), ?_⟩
        have hsub : (2 * r + 1) * (2 * m + 1) - 1 = 2 * (r * (2 * m + 1) + m) := by
          have : (2 * r + 1) * (2 * m + 1) = 2 * (r * (2 * m + 1) + m) + 1 := by ring
          omega
        rw [hsub, ← mul_assoc, mul_comm ((2 * r + 1) * (2 * m + 1)) 2, mul_assoc,
          Nat.mul_div_right _ (by decide : 0 < 2)]
        ring
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, hζ.pow_eq_one, one_pow]
    have hev : Even (c * (2 * m + 1 + 1)) := ⟨c * (m + 1), by ring⟩
    rw [hev.neg_one_pow]

/-- The $q$-Lucas theorem at a primitive $n$-th root of unity $\zeta$ in any field `K`:
for $a, c \in \mathbb{N}$ and $0 \le b, d < n$,
$\binom{a n + b}{c n + d}_\zeta = \binom{a}{c} \binom{b}{d}_\zeta$. -/
theorem qBinom_mul_add_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (a c : ℕ) {b d : ℕ} (hb : b < n) (hd : d < n) :
    qBinom ζ (a * n + b) (c * n + d) = (a.choose c : K) * qBinom ζ b d := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  let P : ℕ → K[X] := fun m ↦ ∏ i ∈ Finset.range m, (1 + Polynomial.C (ζ ^ i) * Polynomial.X)
  have hP_coeff : ∀ m k : ℕ, (P m).coeff k = ζ ^ (k.choose 2) * qBinom ζ m k := by
    intro m k
    have hfall : P m = qFallingFactorial (Polynomial.C ζ) 1 (-Polynomial.X) m := by
      rw [qFallingFactorial_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.C_pow]; ring
    rw [hfall, qFallingFactorial_eq_sum_qBinom]
    have hsum : (∑ j ∈ Finset.range (m + 1),
        (-1 : K[X]) ^ j * (Polynomial.C ζ) ^ j.choose 2 *
          qBinom (Polynomial.C ζ) m j * (1 : K[X]) ^ (m - j) * (-Polynomial.X : K[X]) ^ j) =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C (ζ ^ j.choose 2 * qBinom ζ m j) * Polynomial.X ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← Polynomial.C_pow, ← map_qBinom Polynomial.C ζ m j, map_mul,
        show (-Polynomial.X : K[X]) = (-1 : K[X]) * Polynomial.X by ring, mul_pow]
      have hsq : (-1 : K[X]) ^ j * (-1 : K[X]) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : K[X]) ^ j * Polynomial.C (ζ ^ j.choose 2) * Polynomial.C (qBinom ζ m j) *
            ((-1 : K[X]) ^ j * Polynomial.X ^ j)
            = ((-1 : K[X]) ^ j * (-1 : K[X]) ^ j) *
                (Polynomial.C (ζ ^ j.choose 2) * Polynomial.C (qBinom ζ m j) *
                  Polynomial.X ^ j) := by ring
        _ = Polynomial.C (ζ ^ j.choose 2) * Polynomial.C (qBinom ζ m j) *
              Polynomial.X ^ j := by rw [hsq, one_mul]
    rw [hsum]
    have hcoeff_sum : (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (ζ ^ j.choose 2 * qBinom ζ m j) * Polynomial.X ^ j).coeff k =
        ∑ j ∈ Finset.range (m + 1),
          (Polynomial.C (ζ ^ j.choose 2 * qBinom ζ m j) * Polynomial.X ^ j).coeff k :=
      map_sum (Polynomial.lcoeff K k) _ _
    rw [hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hk
    · rw [qBinom_eq_zero_of_lt ζ (Nat.lt_of_not_ge hkm), mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ k := by
        rw [Finset.mem_range] at hj
        omega
      simp [hjne.symm]
  have hP_add : ∀ m r : ℕ, P (m * n + r) = (1 - (-Polynomial.X : K[X]) ^ n) ^ m * P r := by
    intro m r
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have heq : (m + 1) * n + r = (m * n + r) + n := by ring
      rw [heq]
      have hsplit : P (m * n + r + n) =
          P (m * n + r) * ∏ i ∈ Finset.range n,
            (1 + Polynomial.C (ζ ^ (m * n + r + i)) * Polynomial.X : K[X]) :=
        Finset.prod_range_add _ (m * n + r) n
      rw [hsplit, ih]
      have hshift : (∏ i ∈ Finset.range n,
          (1 + Polynomial.C (ζ ^ (m * n + r + i)) * Polynomial.X : K[X])) =
          ∏ i ∈ Finset.range n, (1 + Polynomial.C (ζ ^ i) * Polynomial.X : K[X]) := by
        refine Finset.prod_bij (fun i _ ↦ (r + i) % n) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
        · intro i₁ hi₁ i₂ hi₂ hmod
          rw [Finset.mem_range] at hi₁ hi₂
          have h2 : i₁ % n = i₂ % n := Nat.ModEq.add_left_cancel' r hmod
          rw [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at h2
          exact h2
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨(j + n - r % n) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
          have hr : r % n < n := Nat.mod_lt r hn
          calc
            (r + (j + n - r % n) % n) % n
                = (r % n + (j + n - r % n) % n % n) % n := Nat.add_mod r _ n
            _ = (r % n + (j + n - r % n) % n) % n := by rw [Nat.mod_mod]
            _ = (r % n + (j + n - r % n)) % n := by rw [Nat.add_mod_mod]
            _ = (j + n) % n := by congr 1; omega
            _ = j % n := Nat.add_mod_right j n
            _ = j := Nat.mod_eq_of_lt hj
        · intro i _
          congr 2
          rw [show m * n + r + i = n * m + (r + i) by ring, pow_add, pow_mul, hζ.pow_eq_one,
            one_pow, one_mul]
          conv_lhs => rw [← Nat.div_add_mod (r + i) n]
          rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      rw [hshift, prod_range_one_add_pow_mul_X hζ hn]
      ring
  have hL := hP_coeff (a * n + b) (c * n + d)
  rw [hP_add a b] at hL
  have hbinom : (1 - (-Polynomial.X : K[X]) ^ n) ^ a =
      ∑ r ∈ Finset.range (a + 1),
        Polynomial.C ((-1 : K) ^ (r * (n + 1)) * (a.choose r : K)) * Polynomial.X ^ (r * n) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow_neg : (-((-Polynomial.X : K[X]) ^ n)) ^ r =
        (-1 : K[X]) ^ (r * (n + 1)) * Polynomial.X ^ (r * n) := by
      rw [show -((-Polynomial.X : K[X]) ^ n) =
            (-1 : K[X]) * ((-1 : K[X]) ^ n * Polynomial.X ^ n) by
          rw [show (-Polynomial.X : K[X]) = (-1 : K[X]) * Polynomial.X by ring, mul_pow]; ring]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
        show r + n * r = r * (n + 1) by ring, mul_comm n r]
    rw [one_pow, mul_one, hpow_neg]
    rw [show (-1 : K[X]) ^ (r * (n + 1)) = Polynomial.C ((-1 : K) ^ (r * (n + 1))) by
      rw [map_pow, map_neg, map_one]]
    rw [show (a.choose r : K[X]) = Polynomial.C (a.choose r : K) from
      (Polynomial.C_eq_natCast _).symm, map_mul]
    ring
  rw [hbinom, Finset.sum_mul] at hL
  have hcoeff_L : (∑ r ∈ Finset.range (a + 1),
      Polynomial.C ((-1 : K) ^ (r * (n + 1)) * (a.choose r : K)) *
        Polynomial.X ^ (r * n) * P b).coeff (c * n + d) =
      ∑ r ∈ Finset.range (a + 1),
        (Polynomial.C ((-1 : K) ^ (r * (n + 1)) * (a.choose r : K)) *
          Polynomial.X ^ (r * n) * P b).coeff (c * n + d) :=
    map_sum (Polynomial.lcoeff K (c * n + d)) _ _
  rw [hcoeff_L] at hL
  have hterm : ∀ r ∈ Finset.range (a + 1),
      (Polynomial.C ((-1 : K) ^ (r * (n + 1)) * (a.choose r : K)) *
        Polynomial.X ^ (r * n) * P b).coeff (c * n + d) =
        if r = c then
          (-1 : K) ^ (c * (n + 1)) * (a.choose c : K) * (ζ ^ d.choose 2 * qBinom ζ b d)
        else 0 := by
    intro r _
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · subst h2
      have hsub : r * n + d - r * n = d := Nat.add_sub_cancel_left (r * n) d
      rw [hsub, hP_coeff]
    · have hgt : b < c * n + d - r * n := by
        have hlt : r < c := by
          by_contra hge
          push Not at hge
          have hrc : c < r := lt_of_le_of_ne hge (Ne.symm h2)
          have : c * n + d < r * n := by nlinarith
          omega
        have : (c - r) * n ≥ n := Nat.le_mul_of_pos_left n (Nat.sub_pos_of_lt hlt)
        have hle : r * n ≤ c * n := Nat.mul_le_mul_right n (le_of_lt hlt)
        have hsub : c * n + d - r * n = (c - r) * n + d := by
          rw [Nat.sub_mul]
          omega
        omega
      rw [hP_coeff, qBinom_eq_zero_of_lt ζ hgt, mul_zero, mul_zero]
    · subst h2
      omega
    · simp
  rw [Finset.sum_congr rfl hterm] at hL
  have hrhs : (∑ r ∈ Finset.range (a + 1),
      if r = c then (-1 : K) ^ (c * (n + 1)) * (a.choose c : K) *
        (ζ ^ d.choose 2 * qBinom ζ b d) else 0) =
      (-1 : K) ^ (c * (n + 1)) * (a.choose c : K) * (ζ ^ d.choose 2 * qBinom ζ b d) := by
    by_cases hca : c ≤ a
    · rw [Finset.sum_ite_eq']
      simp [Nat.lt_succ_of_le hca]
    · rw [Finset.sum_ite_eq']
      have hnot : c ∉ Finset.range (a + 1) := by simp; omega
      simp [hnot, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hca)]
  rw [hrhs] at hL
  have hζ_choose : ζ ^ ((c * n + d).choose 2) = (-1 : K) ^ (c * (n + 1)) * ζ ^ (d.choose 2) := by
    rw [choose_two_add_mul, pow_add, pow_add, mul_comm (c * d) n, pow_mul, hζ.pow_eq_one,
      one_pow, mul_one, isPrimitiveRoot_pow_choose_two_mul hζ hn c]
  have hζ_ne : ζ ^ ((c * n + d).choose 2) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn.ne')
  rw [hζ_choose] at hL
  have hmul : ζ ^ ((c * n + d).choose 2) * qBinom ζ (a * n + b) (c * n + d) =
      ζ ^ ((c * n + d).choose 2) * ((a.choose c : K) * qBinom ζ b d) := by
    rw [hζ_choose]
    calc
      (-1 : K) ^ (c * (n + 1)) * ζ ^ d.choose 2 * qBinom ζ (a * n + b) (c * n + d)
          = (-1 : K) ^ (c * (n + 1)) * (a.choose c : K) *
              (ζ ^ d.choose 2 * qBinom ζ b d) := hL.symm
      _ = (-1 : K) ^ (c * (n + 1)) * ζ ^ d.choose 2 * ((a.choose c : K) * qBinom ζ b d) := by
            ring
  exact mul_left_cancel₀ hζ_ne hmul

end PrimitiveRootLucas

section PolynomialLucas

/-- Characteristic-free $q$-Lucas theorem over any commutative ring `R`:
for $a, c \in \mathbb{N}$ and $0 \le b, d < n$,
$\Phi_n(X) \mid \binom{a n + b}{c n + d}_X - \binom{a}{c} \binom{b}{d}_X$ in $R[X]$. -/
theorem cyclotomic_dvd_polyQBinom_mul_add_sub (R : Type*) [CommRing R] {n : ℕ}
    (a c : ℕ) {b d : ℕ} (hb : b < n) (hd : d < n) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (a * n + b) (c * n + d) - (a.choose c : R[X]) * polyQBinom R b d := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  suffices hZ : Polynomial.cyclotomic n ℤ ∣
      polyQBinom ℤ (a * n + b) (c * n + d) - (a.choose c : ℤ[X]) * polyQBinom ℤ b d by
    obtain ⟨g, hg⟩ := hZ
    refine ⟨g.map (Int.castRingHom R), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hg
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_cyclotomic, map_polyQBinom] using hmap
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
  refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) ?_
  simp only [map_sub, map_mul, map_natCast, aeval_polyQBinom]
  rw [qBinom_mul_add_of_isPrimitiveRoot hζ a c hb hd, sub_self]

/-- Specialization of the $q$-Lucas theorem to $\binom{a n}{k}_X$ modulo $\Phi_n(X)$:
for $n \ge 1$ and $a, k \in \mathbb{N}$, $\binom{a n}{k}_X \equiv \binom{a}{k / n}$ if $n \mid k$
and $0$ otherwise, modulo $\Phi_n(X)$ in $R[X]$. -/
theorem cyclotomic_dvd_polyQBinom_mul_sub_ite (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (a k : ℕ) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (a * n) k - if n ∣ k then ((a.choose (k / n) : ℕ) : R[X]) else 0 := by
  have hdiv : k = (k / n) * n + k % n := by rw [mul_comm]; exact (Nat.div_add_mod k n).symm
  have hrem : k % n < n := Nat.mod_lt k hn
  have hluc := cyclotomic_dvd_polyQBinom_mul_add_sub R a (k / n) hn hrem
  rw [add_zero, ← hdiv] at hluc
  by_cases hdvd : n ∣ k
  · have hmod : k % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simpa [hdvd, hmod] using hluc
  · have hmod : 0 < k % n := Nat.pos_of_ne_zero (fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
    have hzero : polyQBinom R 0 (k % n) = 0 := by
      rw [polyQBinom_def, qBinom_eq_zero_of_lt _ hmod]
    simpa [hdvd, hzero] using hluc

/-- Specialization of the $q$-Lucas theorem to $\binom{a n + 1}{k}_X$ modulo $\Phi_n(X)$ for
$n > 1$: for $a, k \in \mathbb{N}$, $\binom{a n + 1}{k}_X \equiv \binom{a}{k / n}$ if
$k \bmod n \le 1$ and $0$ otherwise, modulo $\Phi_n(X)$ in $R[X]$. -/
theorem cyclotomic_dvd_polyQBinom_mul_add_one_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 < n)
    (a k : ℕ) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (a * n + 1) k -
        if k % n ≤ 1 then ((a.choose (k / n) : ℕ) : R[X]) else 0 := by
  have hn0 : 0 < n := by omega
  have hdiv : k = (k / n) * n + k % n := by rw [mul_comm]; exact (Nat.div_add_mod k n).symm
  have hrem : k % n < n := Nat.mod_lt k hn0
  have hluc := cyclotomic_dvd_polyQBinom_mul_add_sub R a (k / n) hn hrem
  rw [← hdiv] at hluc
  have hq1 : ∀ r : ℕ, polyQBinom R 1 r = if r ≤ 1 then 1 else 0 := by
    intro r
    rcases r with _ | _ | r
    · simp
    · simp [polyQBinom_def]
    · simp [polyQBinom_def, qBinom_eq_zero_of_lt]
  rw [hq1] at hluc
  by_cases hr : k % n ≤ 1 <;> simpa [hr] using hluc

/-- Specialization of the $q$-Lucas theorem to $\binom{2 n + 1}{k}_X$ modulo $\Phi_n(X)$ for
$n > 1$: modulo $\Phi_n(X)$ in $R[X]$, $\binom{2 n + 1}{k}_X$ is congruent to $1$ for
$k \in \{0, 1, 2 n, 2 n + 1\}$, to $2$ for $k \in \{n, n + 1\}$, and to $0$ otherwise. -/
theorem cyclotomic_dvd_polyQBinom_two_mul_add_one_sub (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 < n) (k : ℕ) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (2 * n + 1) k -
        if k = 0 ∨ k = 1 ∨ k = 2 * n ∨ k = 2 * n + 1 then (1 : R[X])
        else if k = n ∨ k = n + 1 then (2 : R[X])
        else 0 := by
  have hn0 : 0 < n := by omega
  have hdiv : k = (k / n) * n + k % n := by rw [mul_comm]; exact (Nat.div_add_mod k n).symm
  have hluc := cyclotomic_dvd_polyQBinom_mul_add_one_sub R hn 2 k
  have hrhs : (if k % n ≤ 1 then (((2 : ℕ).choose (k / n) : ℕ) : R[X]) else 0) =
      if k = 0 ∨ k = 1 ∨ k = 2 * n ∨ k = 2 * n + 1 then (1 : R[X])
      else if k = n ∨ k = n + 1 then (2 : R[X])
      else 0 := by
    by_cases h01 : k = 0 ∨ k = 1 ∨ k = 2 * n ∨ k = 2 * n + 1
    · simp only [h01, ite_true]
      rcases h01 with rfl | rfl | rfl | rfl
      · simp
      · simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
      · simp [Nat.mul_div_left 2 hn0]
      · have hq : (2 * n + 1) / n = 2 := by
          rw [show 2 * n + 1 = 1 + 2 * n by ring, Nat.add_mul_div_right _ _ hn0,
            Nat.div_eq_of_lt hn, zero_add]
        have hr : (2 * n + 1) % n = 1 := by
          rw [show 2 * n + 1 = 1 + 2 * n by ring, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hn]
        simp [hq, hr]
    · simp only [h01, ite_false]
      by_cases hn1 : k = n ∨ k = n + 1
      · simp only [hn1, ite_true]
        rcases hn1 with rfl | rfl
        · simp [Nat.div_self hn0]
        · have hq : (n + 1) / n = 1 := by
            rw [show n + 1 = 1 + 1 * n by ring, Nat.add_mul_div_right _ _ hn0,
              Nat.div_eq_of_lt hn, zero_add]
          have hr : (n + 1) % n = 1 := by
            rw [show n + 1 = 1 + 1 * n by ring, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hn]
          simp [hq, hr]
      · simp only [hn1, ite_false]
        by_cases hr1 : k % n ≤ 1
        · have hge3 : 3 ≤ k / n := by
            by_contra hlt
            push Not at hlt
            interval_cases hq : k / n <;> interval_cases hr : k % n <;> omega
          have hch0 : (2 : ℕ).choose (k / n) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch0]
        · simp [hr1]
  rwa [hrhs] at hluc

private lemma qBinom_succ_right_mul_qInt {A : Type*} [CommSemiring A] (q : A) (N k : ℕ) :
    qBinom q N (k + 1) * qInt q (k + 1) = qInt q (N - k) * qBinom q N k := by
  cases N with
  | zero => simp
  | succ N =>
    have hA := qBinom_succ_mul_qInt q N k
    have hB := qBinom_mul_qInt_sub q N k
    rw [hA, mul_comm (qInt q (N + 1 - k)), hB]

private lemma isPrimitiveRoot_qInt_eq_zero {K : Type*} [Field K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) : qInt ζ n = 0 := by
  have h1 : (1 - ζ) * qInt ζ n = 0 := by
    rw [one_sub_mul_qInt, hζ.pow_eq_one, sub_self]
  have h1ne : 1 - ζ ≠ 0 := by
    intro h
    have hζ1 : ζ = 1 := (sub_eq_zero.mp h).symm
    have hdvd : n ∣ 1 := hζ.dvd_of_pow_eq_one 1 (by simpa using hζ1)
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  exact (mul_eq_zero.mp h1).resolve_left h1ne

/-- Modulo $\Phi_n(X)$ in $R[X]$, for $a \ge 1$ and $1 \le j \le n$,
$X^{\binom{j}{2}} \binom{a n - 1}{j - 1}_X \equiv (-1)^{j - 1} \pmod{\Phi_n(X)}$. -/
theorem cyclotomic_dvd_polyQBinom_mul_sub_one_mul (R : Type*) [CommRing R] {n a j : ℕ}
    (ha : 1 ≤ a) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Polynomial.cyclotomic n R ∣
      Polynomial.X ^ (j.choose 2) * polyQBinom R (a * n - 1) (j - 1) - (-1 : R[X]) ^ (j - 1) := by
  have hn : 0 < n := by omega
  suffices hZ : Polynomial.cyclotomic n ℤ ∣
      Polynomial.X ^ (j.choose 2) * polyQBinom ℤ (a * n - 1) (j - 1) - (-1 : ℤ[X]) ^ (j - 1) by
    obtain ⟨g, hg⟩ := hZ
    refine ⟨g.map (Int.castRingHom R), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hg
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_cyclotomic, map_polyQBinom] using hmap
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
  refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) ?_
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, aeval_polyQBinom]
  have han : a * n - 1 = (a - 1) * n + (n - 1) := by
    cases a with
    | zero => omega
    | succ a' => simp [Nat.succ_mul]; omega
  have hluc := qBinom_mul_add_of_isPrimitiveRoot hζ (a - 1) 0 (b := n - 1) (d := j - 1)
    (by omega) (by omega)
  rw [← han, zero_mul, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul] at hluc
  rw [hluc]
  suffices hind : ∀ m : ℕ, m < n → ζ ^ ((m + 1).choose 2) * qBinom ζ (n - 1) m = (-1 : ℂ) ^ m by
    have h := hind (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj1] at h
    rw [h, sub_self]
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hn1 : 1 < n := by omega
    have hm' : m < n := by omega
    have hrec : qBinom ζ (n - 1) (m + 1) * qInt ζ (m + 1) =
        qInt ζ (n - 1 - m) * qBinom ζ (n - 1) m :=
      qBinom_succ_right_mul_qInt ζ (n - 1) m
    have hqne : qInt ζ (m + 1) ≠ 0 := by
      intro h0
      have h1 : 1 - ζ ^ (m + 1) = 0 := by
        have := one_sub_mul_qInt ζ (m + 1)
        rw [h0, mul_zero] at this
        exact this.symm
      have hpow : ζ ^ (m + 1) = 1 := (sub_eq_zero.mp h1).symm
      have := Nat.le_of_dvd (Nat.succ_pos m) (hζ.dvd_of_pow_eq_one (m + 1) hpow)
      omega
    have hrel : ζ ^ (m + 1) * qInt ζ (n - 1 - m) = -qInt ζ (m + 1) := by
      have hadd := qInt_add ζ (m + 1) (n - 1 - m)
      have hsum : m + 1 + (n - 1 - m) = n := by omega
      rw [hsum, isPrimitiveRoot_qInt_eq_zero hζ hn1] at hadd
      exact eq_neg_of_add_eq_zero_right hadd.symm
    have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    apply mul_right_cancel₀ hqne
    calc
      ζ ^ (m + 2).choose 2 * qBinom ζ (n - 1) (m + 1) * qInt ζ (m + 1)
          = ζ ^ (m + 1).choose 2 *
              (ζ ^ (m + 1) * (qBinom ζ (n - 1) (m + 1) * qInt ζ (m + 1))) := by
            rw [hch, pow_add]; ring
      _ = ζ ^ (m + 1).choose 2 * (ζ ^ (m + 1) * qInt ζ (n - 1 - m) * qBinom ζ (n - 1) m) := by
            rw [hrec]; ring
      _ = -(ζ ^ (m + 1).choose 2 * qBinom ζ (n - 1) m) * qInt ζ (m + 1) := by
            rw [hrel]; ring
      _ = (-1 : ℂ) ^ (m + 1) * qInt ζ (m + 1) := by
            rw [ih hm', pow_succ]; ring

end PolynomialLucas

section LaurentQBinomial

/-- Upper-integer Gaussian $q$-binomial coefficient $\binom{m}{k}_T \in R[T; T^{-1}]$ for
arbitrary integers $m, k \in \mathbb{Z}$ over a commutative ring `R`. For $k < 0$ it vanishes; for
$m, k \ge 0$ it coincides with `(polyQBinom R m k).toLaurent`; and for $m < 0 \le k$ it is defined
by upper negation $(-1)^k T^{m k - \binom{k}{2}} \binom{k - m - 1}{k}_T$. -/
noncomputable def laurentQBinom (R : Type*) [CommRing R] (m k : ℤ) : R[T;T⁻¹] :=
  if 0 ≤ k then
    if 0 ≤ m then
      (polyQBinom R m.toNat k.toNat).toLaurent
    else
      (-1 : R[T;T⁻¹]) ^ k.toNat *
        LaurentPolynomial.T (m * k - (k.toNat.choose 2 : ℤ)) *
        (polyQBinom R (k - m - 1).toNat k.toNat).toLaurent
  else 0

/-- Explicit unfolding of `QAnalogue.laurentQBinom`. -/
theorem laurentQBinom_def (R : Type*) [CommRing R] (m k : ℤ) :
    laurentQBinom R m k =
      if 0 ≤ k then
        if 0 ≤ m then
          (polyQBinom R m.toNat k.toNat).toLaurent
        else
          (-1 : R[T;T⁻¹]) ^ k.toNat *
            LaurentPolynomial.T (m * k - (k.toNat.choose 2 : ℤ)) *
            (polyQBinom R (k - m - 1).toNat k.toNat).toLaurent
      else 0 := by
  unfold laurentQBinom
  rfl

/-- For nonnegative `m, k : ℕ`, `laurentQBinom R m k` equals `(polyQBinom R m k).toLaurent`. -/
@[simp, grind =] lemma laurentQBinom_natCast (R : Type*) [CommRing R] (m k : ℕ) :
    laurentQBinom R (m : ℤ) (k : ℤ) = (polyQBinom R m k).toLaurent := by
  simp [laurentQBinom_def]

/-- For negative lower index `k < 0`, `laurentQBinom R m k = 0`. -/
@[simp, grind =] lemma laurentQBinom_of_neg_right (R : Type*) [CommRing R] (m : ℤ) {k : ℤ}
    (hk : k < 0) : laurentQBinom R m k = 0 := by
  simp [laurentQBinom_def, not_le.mpr hk]

/-- For `k = 0`, `laurentQBinom R m 0 = 1`. -/
@[simp, grind =] lemma laurentQBinom_zero_right (R : Type*) [CommRing R] (m : ℤ) :
    laurentQBinom R m 0 = 1 := by
  rw [laurentQBinom_def]
  by_cases hm : 0 ≤ m <;> simp [hm]

/-- For negative upper index `m < 0` and nonnegative lower index `k : ℕ`, `laurentQBinom` satisfies
the upper-negation formula. -/
lemma laurentQBinom_of_neg_left (R : Type*) [CommRing R] {m : ℤ} (hm : m < 0) (k : ℕ) :
    laurentQBinom R m (k : ℤ) =
      (-1 : R[T;T⁻¹]) ^ k *
        LaurentPolynomial.T (m * (k : ℤ) - (k.choose 2 : ℤ)) *
        (polyQBinom R ((k : ℤ) - m - 1).toNat k).toLaurent := by
  rw [laurentQBinom_def]
  simp [not_le.mpr hm]

/-- At upper index `-1` and nonnegative lower index `k : ℕ`,
$\binom{-1}{k}_T = (-1)^k T^{-\binom{k + 1}{2}}$. -/
@[simp, grind =] lemma laurentQBinom_neg_one_left (R : Type*) [CommRing R] (k : ℕ) :
    laurentQBinom R (-1) (k : ℤ) =
      (-1 : R[T;T⁻¹]) ^ k * LaurentPolynomial.T (-((k + 1).choose 2 : ℤ)) := by
  rw [laurentQBinom_of_neg_left R (by decide : (-1 : ℤ) < 0) k]
  have h1 : ((k : ℤ) - (-1) - 1).toNat = k := by omega
  have h2 : (-1 : ℤ) * (k : ℤ) - (k.choose 2 : ℤ) = -((k + 1).choose 2 : ℤ) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring
  rw [h1, h2, polyQBinom_def, qBinom_self, map_one, mul_one]

private lemma ring_choose_neg_succ (a' c : ℕ) :
    (Ring.choose (-((a' + 1 : ℕ) : ℤ)) c : ℤ) = (-1 : ℤ) ^ c * ((c + a').choose c : ℤ) := by
  rw [Ring.choose_neg]
  have harg : ((a' + 1 : ℕ) : ℤ) + (c : ℤ) - 1 = ((c + a' : ℕ) : ℤ) := by push_cast; ring
  rw [harg, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul]
  congr 1

private lemma cyclotomic_dvd_polyQBinom_neg_shift (R : Type*) [CommRing R] {n b d : ℕ}
    (hb : b < n) (hd : d ≤ b) :
    Polynomial.cyclotomic n R ∣
      Polynomial.X ^ (b * d) * polyQBinom R (n - 1 + d - b) d -
        (-1 : R[X]) ^ d * Polynomial.X ^ (d.choose 2) * polyQBinom R b d := by
  have hn : 0 < n := by omega
  suffices hZ : Polynomial.cyclotomic n ℤ ∣
      Polynomial.X ^ (b * d) * polyQBinom ℤ (n - 1 + d - b) d -
        (-1 : ℤ[X]) ^ d * Polynomial.X ^ (d.choose 2) * polyQBinom ℤ b d by
    obtain ⟨g, hg⟩ := hZ
    refine ⟨g.map (Int.castRingHom R), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hg
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_cyclotomic, map_polyQBinom] using hmap
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
  refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) ?_
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, aeval_polyQBinom]
  suffices h : ζ ^ (b * d) * qBinom ζ (n - 1 + d - b) d =
      (-1 : ℂ) ^ d * ζ ^ (d.choose 2) * qBinom ζ b d by rw [h, sub_self]
  cases d with
  | zero => simp
  | succ d' =>
    have hn1 : 1 < n := by omega
    have hfac_ne : qFactorial ζ (d' + 1) ≠ 0 := by
      rw [qFactorial_def]
      refine Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦ ?_
      rw [Finset.mem_range] at hi
      have h1 : 1 - ζ ^ (i + 1) = 0 := by
        have := one_sub_mul_qInt ζ (i + 1)
        rw [h0, mul_zero] at this
        exact this.symm
      have hpow : ζ ^ (i + 1) = 1 := (sub_eq_zero.mp h1).symm
      have := Nat.le_of_dvd (Nat.succ_pos i) (hζ.dvd_of_pow_eq_one (i + 1) hpow)
      omega
    have hprod : ∀ (q : ℂ) (N k : ℕ), k ≤ N →
        qBinom q N k * qFactorial q k = ∏ i ∈ Finset.range k, qInt q (N - i) := by
      intro q N k hk
      induction k generalizing N with
      | zero => simp
      | succ k ih =>
        cases N with
        | zero => omega
        | succ N =>
          calc
            qBinom q (N + 1) (k + 1) * qFactorial q (k + 1)
                = qInt q (N + 1) * (qBinom q N k * qFactorial q k) := by
                  rw [qFactorial_succ, ← mul_assoc, mul_right_comm (qBinom q (N + 1) (k + 1)),
                    qBinom_succ_mul_qInt]
                  ring
            _ = qInt q (N + 1) * ∏ i ∈ Finset.range k, qInt q (N - i) := by rw [ih N (by omega)]
            _ = ∏ i ∈ Finset.range (k + 1), qInt q (N + 1 - i) := by
                  rw [Finset.prod_range_succ']
                  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
                  ring
    apply mul_right_cancel₀ hfac_ne
    rw [mul_assoc, hprod ζ (n - 1 + (d' + 1) - b) (d' + 1) (by omega), mul_assoc,
      hprod ζ b (d' + 1) hd]
    have hqn0 : qInt ζ n = 0 := isPrimitiveRoot_qInt_eq_zero hζ hn1
    have hterm : ∀ i ∈ Finset.range (d' + 1),
        ζ ^ (b + 1 + i - (d' + 1)) * qInt ζ (n - 1 + (d' + 1) - b - i) =
          -qInt ζ (b + 1 + i - (d' + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hadd := qInt_add ζ (b + 1 + i - (d' + 1)) (n - 1 + (d' + 1) - b - i)
      have hsum : b + 1 + i - (d' + 1) + (n - 1 + (d' + 1) - b - i) = n := by omega
      rw [hsum, hqn0] at hadd
      exact eq_neg_of_add_eq_zero_right hadd.symm
    have hsum_exp : (∑ i ∈ Finset.range (d' + 1), (b + 1 + i - (d' + 1))) + (d' + 1).choose 2 =
        b * (d' + 1) := by
      have h2 : 2 * ((∑ i ∈ Finset.range (d' + 1), (b + 1 + i - (d' + 1))) + (d' + 1).choose 2) =
          2 * (b * (d' + 1)) := by
        have hshift : ∀ i ∈ Finset.range (d' + 1), b + 1 + i - (d' + 1) = (b - d') + i := by
          intro i _; omega
        rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_add, mul_add, two_mul_choose_two]
        have hrange : 2 * ∑ i ∈ Finset.range (d' + 1), i = (d' + 1) * d' := by
          rw [mul_comm, Finset.sum_range_id_mul_two]; simp
        rw [hrange, Nat.add_sub_cancel]
        have hbd : d' ≤ b := by omega
        zify [hbd]
        ring
      omega
    have hrev : (∏ i ∈ Finset.range (d' + 1), qInt ζ (b + 1 + i - (d' + 1))) =
        ∏ i ∈ Finset.range (d' + 1), qInt ζ (b - i) := by
      refine Finset.prod_bij (fun i _ ↦ d' - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨d' - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        congr 1
        omega
    calc
      ζ ^ (b * (d' + 1)) * ∏ i ∈ Finset.range (d' + 1), qInt ζ (n - 1 + (d' + 1) - b - i)
          = ζ ^ ((d' + 1).choose 2) *
              ((∏ i ∈ Finset.range (d' + 1), ζ ^ (b + 1 + i - (d' + 1))) *
                ∏ i ∈ Finset.range (d' + 1), qInt ζ (n - 1 + (d' + 1) - b - i)) := by
            rw [Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
              add_comm ((d' + 1).choose 2), hsum_exp]
      _ = ζ ^ ((d' + 1).choose 2) *
            ∏ i ∈ Finset.range (d' + 1),
              (ζ ^ (b + 1 + i - (d' + 1)) * qInt ζ (n - 1 + (d' + 1) - b - i)) := by
            rw [Finset.prod_mul_distrib]
      _ = ζ ^ ((d' + 1).choose 2) *
            ∏ i ∈ Finset.range (d' + 1), (-qInt ζ (b + 1 + i - (d' + 1))) := by
            rw [Finset.prod_congr rfl hterm]
      _ = (-1 : ℂ) ^ (d' + 1) * ζ ^ ((d' + 1).choose 2) *
            ∏ i ∈ Finset.range (d' + 1), qInt ζ (b - i) := by
            rw [Finset.prod_neg, Finset.card_range, hrev]; ring

private lemma toLaurent_X_pow_eq_T (R : Type*) [CommRing R] (k : ℕ) :
    ((Polynomial.X : R[X]) ^ k).toLaurent = LaurentPolynomial.T (k : ℤ) := by
  rw [Polynomial.toLaurent_X_pow]

private lemma cyclotomic_toLaurent_dvd_T_pow_sub_one (R : Type*) [CommRing R] {n : ℕ}
    (hn : 0 < n) (k : ℤ) :
    (Polynomial.cyclotomic n R).toLaurent ∣ LaurentPolynomial.T (k * (n : ℤ)) - 1 := by
  have hdvd_poly : Polynomial.cyclotomic n R ∣ (Polynomial.X : R[X]) ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
  have hdvd_T : (Polynomial.cyclotomic n R).toLaurent ∣ LaurentPolynomial.T (n : ℤ) - 1 := by
    obtain ⟨g, hg⟩ := hdvd_poly
    refine ⟨g.toLaurent, ?_⟩
    have h := congrArg Polynomial.toLaurent hg
    simpa only [map_sub, map_one, map_mul, Polynomial.toLaurent_X_pow] using h
  have hunit : ∀ m : ℕ, (Polynomial.cyclotomic n R).toLaurent ∣
      LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) - 1 := by
    intro m
    have hpow : (LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) : R[T;T⁻¹]) - 1 =
        (LaurentPolynomial.T (n : ℤ) : R[T;T⁻¹]) ^ m - (1 : R[T;T⁻¹]) ^ m := by
      rw [LaurentPolynomial.T_pow, one_pow, mul_comm]
    rw [hpow]
    exact dvd_trans hdvd_T (sub_dvd_pow_sub_pow _ _ m)
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact hunit m
  · obtain ⟨g, hg⟩ := hunit m
    refine ⟨-LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) * g, ?_⟩
    calc
      (LaurentPolynomial.T (-(m : ℤ) * (n : ℤ)) : R[T;T⁻¹]) - 1
          = -LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) *
              (LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) - 1) := by
            rw [mul_sub, neg_mul, neg_mul, ← LaurentPolynomial.T_add, neg_mul]
            simp
            ring
      _ = (Polynomial.cyclotomic n R).toLaurent *
            (-LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) * g) := by
            rw [hg]; ring

private lemma cyclotomic_toLaurent_dvd_T_pow_choose_two_mul_sub (R : Type*) [CommRing R] {n : ℕ}
    (hn : 0 < n) (c : ℕ) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      LaurentPolynomial.T ((c * n).choose 2 : ℤ) - (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) := by
  have hdvd_poly : Polynomial.cyclotomic n R ∣
      (Polynomial.X : R[X]) ^ ((c * n).choose 2) - (-1 : R[X]) ^ (c * (n + 1)) := by
    suffices hZ : Polynomial.cyclotomic n ℤ ∣
        (Polynomial.X : ℤ[X]) ^ ((c * n).choose 2) - (-1 : ℤ[X]) ^ (c * (n + 1)) by
      obtain ⟨g, hg⟩ := hZ
      refine ⟨g.map (Int.castRingHom R), ?_⟩
      have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hg
      simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_cyclotomic] using hmap
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n hn.ne'
    rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
    refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) ?_
    simp only [map_sub, map_pow, map_neg, map_one, Polynomial.aeval_X]
    rw [isPrimitiveRoot_pow_choose_two_mul hζ hn c, sub_self]
  obtain ⟨g, hg⟩ := hdvd_poly
  refine ⟨g.toLaurent, ?_⟩
  have h := congrArg Polynomial.toLaurent hg
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one] using h

/-- Full signed-integer $q$-Lucas theorem in `LaurentPolynomial R` over any commutative ring `R`:
for all $a, c \in \mathbb{Z}$ and $0 \le b, d < n$,
\[
  \binom{a n + b}{c n + d}_T \equiv \binom{a}{c} \binom{b}{d}_T \pmod{\Phi_n(T)},
\]
where $\binom{a}{c}$ is `Ring.choose a c.toNat` for $c \ge 0$ and $0$ for $c < 0$. -/
theorem cyclotomic_toLaurent_dvd_laurentQBinom_mul_add_sub (R : Type*) [CommRing R] {n : ℕ}
    (a c : ℤ) {b d : ℕ} (hb : b < n) (hd : d < n) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      laurentQBinom R (a * (n : ℤ) + (b : ℤ)) (c * (n : ℤ) + (d : ℤ)) -
        ((if 0 ≤ c then Ring.choose a c.toNat else 0 : ℤ) : R[T;T⁻¹]) *
          (polyQBinom R b d).toLaurent := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  by_cases hc : 0 ≤ c
  · lift c to ℕ using hc
    simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    by_cases ha : 0 ≤ a
    · lift a to ℕ using ha
      have hm_eq : (a : ℤ) * (n : ℤ) + (b : ℤ) = ((a * n + b : ℕ) : ℤ) := by push_cast; ring
      have hk_eq : (c : ℤ) * (n : ℤ) + (d : ℤ) = ((c * n + d : ℕ) : ℤ) := by push_cast; ring
      rw [hm_eq, hk_eq, laurentQBinom_natCast, Ring.choose_natCast, Int.cast_natCast]
      obtain ⟨g, hg⟩ := cyclotomic_dvd_polyQBinom_mul_add_sub R a c hb hd
      refine ⟨g.toLaurent, ?_⟩
      have h := congrArg Polynomial.toLaurent hg
      simpa only [map_sub, map_mul, map_natCast] using h
    · push Not at ha
      obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = -((a' + 1 : ℕ) : ℤ) :=
        ⟨(-a - 1).toNat, by omega⟩
      have hm_neg : -((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ) < 0 := by
        have h1 : (1 : ℤ) ≤ ((a' + 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hk_eq : (c : ℤ) * (n : ℤ) + (d : ℤ) = ((c * n + d : ℕ) : ℤ) := by push_cast; ring
      rw [hk_eq, laurentQBinom_of_neg_left R hm_neg (c * n + d)]
      have hch_cast : ((Ring.choose (-((a' + 1 : ℕ) : ℤ)) c : ℤ) : R[T;T⁻¹]) =
          (-1 : R[T;T⁻¹]) ^ c * (((c + a').choose c : ℕ) : R[T;T⁻¹]) := by
        rw [ring_choose_neg_succ]; push_cast; rfl
      rw [hch_cast]
      by_cases hdb : b < d
      · have hbd0 : polyQBinom R b d = 0 := by
          rw [polyQBinom_def, qBinom_eq_zero_of_lt _ hdb]
        rw [hbd0, map_zero, mul_zero, sub_zero]
        have hup : (((c * n + d : ℕ) : ℤ) - (-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) - 1).toNat =
            (c + a' + 1) * n + (d - b - 1) := by
          have hsub : ((d - b - 1 : ℕ) : ℤ) = (d : ℤ) - (b : ℤ) - 1 := by omega
          have heq : ((c * n + d : ℕ) : ℤ) - (-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) - 1 =
              (((c + a' + 1) * n + (d - b - 1) : ℕ) : ℤ) := by
            push_cast; rw [hsub]; ring
          rw [heq, Int.toNat_natCast]
        rw [hup]
        have hluc := cyclotomic_dvd_polyQBinom_mul_add_sub R (c + a' + 1) c
          (b := d - b - 1) (d := d) (by omega) hd
        have hzero : polyQBinom R (d - b - 1) d = 0 := by
          rw [polyQBinom_def, qBinom_eq_zero_of_lt _ (by omega)]
        rw [hzero, mul_zero, sub_zero] at hluc
        obtain ⟨g, hg⟩ := hluc
        refine ⟨(-1 : R[T;T⁻¹]) ^ (c * n + d) *
          LaurentPolynomial.T
            ((-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) * ((c * n + d : ℕ) : ℤ) -
              ((c * n + d).choose 2 : ℤ)) * g.toLaurent, ?_⟩
        rw [hg, map_mul]; ring
      · push Not at hdb
        have hup : (((c * n + d : ℕ) : ℤ) - (-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) - 1).toNat =
            (c + a') * n + (n - 1 + d - b) := by
          have h2 : ((n - 1 + d - b : ℕ) : ℤ) = (n : ℤ) - 1 + (d : ℤ) - (b : ℤ) := by omega
          have h3 : ((c * n + d : ℕ) : ℤ) - (-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) - 1 =
              (((c + a') * n + (n - 1 + d - b) : ℕ) : ℤ) := by
            push_cast; rw [h2]; ring
          rw [h3, Int.toNat_natCast]
        rw [hup]
        set Φ := (Polynomial.cyclotomic n R).toLaurent
        set E : ℤ := (-((a' + 1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)) * ((c * n + d : ℕ) : ℤ) -
          ((c * n + d).choose 2 : ℤ)
        have h1 : Φ ∣ (polyQBinom R ((c + a') * n + (n - 1 + d - b)) (c * n + d)).toLaurent -
            (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R (n - 1 + d - b) d).toLaurent := by
          obtain ⟨g, hg⟩ := cyclotomic_dvd_polyQBinom_mul_add_sub R (c + a') c
            (b := n - 1 + d - b) (d := d) (by omega) hd
          exact ⟨g.toLaurent, by
            simpa only [map_sub, map_mul, map_natCast] using congrArg Polynomial.toLaurent hg⟩
        have h2 : Φ ∣ LaurentPolynomial.T ((b * d : ℕ) : ℤ) *
            (polyQBinom R (n - 1 + d - b) d).toLaurent -
            (-1 : R[T;T⁻¹]) ^ d * LaurentPolynomial.T (d.choose 2 : ℤ) *
              (polyQBinom R b d).toLaurent := by
          obtain ⟨g, hg⟩ := cyclotomic_dvd_polyQBinom_neg_shift R hb hdb
          exact ⟨g.toLaurent, by
            simpa only [map_sub, map_mul, map_pow, map_neg, map_one, Polynomial.toLaurent_X,
              LaurentPolynomial.T_pow, mul_one] using congrArg Polynomial.toLaurent hg⟩
        have hsplit : ((c * n + d).choose 2 : ℤ) =
            ((c * n).choose 2 : ℤ) + (d.choose 2 : ℤ) + (c * d * n : ℤ) := by
          exact_mod_cast choose_two_add_mul c n d
        set M : ℤ := -((a' + 1 : ℕ) : ℤ) * ((c * n + d : ℕ) : ℤ) + (b : ℤ) * (c : ℤ) -
          (c : ℤ) * (d : ℤ)
        have hE_eq : E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ) =
            M * (n : ℤ) - ((c * n).choose 2 : ℤ) := by
          dsimp only [E, M]; rw [hsplit]; push_cast; ring
        have h3 : Φ ∣ LaurentPolynomial.T (M * (n : ℤ)) - 1 :=
          cyclotomic_toLaurent_dvd_T_pow_sub_one R hn M
        have h4 : Φ ∣ LaurentPolynomial.T ((c * n).choose 2 : ℤ) -
            (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) :=
          cyclotomic_toLaurent_dvd_T_pow_choose_two_mul_sub R hn c
        have h4' : Φ ∣ LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) -
            (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) := by
          have hsign_sq : ((-1 : R[T;T⁻¹]) ^ (c * (n + 1))) *
              ((-1 : R[T;T⁻¹]) ^ (c * (n + 1))) = 1 := by
            rw [← mul_pow]; norm_num
          have hT1 : (LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) : R[T;T⁻¹]) *
              LaurentPolynomial.T ((c * n).choose 2 : ℤ) = 1 := by
            rw [← LaurentPolynomial.T_add]; simp
          have hrew : LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) -
              (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) =
              -(LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) * (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) *
                (LaurentPolynomial.T ((c * n).choose 2 : ℤ) - (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) := by
            calc
              LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) - (-1 : R[T;T⁻¹]) ^ (c * (n + 1))
                  = -(1 * (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) +
                      LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) * 1 := by ring
              _ = -((LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) *
                      LaurentPolynomial.T ((c * n).choose 2 : ℤ)) *
                      (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) +
                    LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) *
                      ((-1 : R[T;T⁻¹]) ^ (c * (n + 1)) * (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) := by
                    rw [hT1, hsign_sq]
              _ = -(LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) *
                      (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) *
                    (LaurentPolynomial.T ((c * n).choose 2 : ℤ) -
                      (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) := by ring
          rw [hrew]
          exact dvd_mul_of_dvd_right h4 _
        have h5 : Φ ∣ LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) -
            (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) := by
          rw [hE_eq, show M * (n : ℤ) - ((c * n).choose 2 : ℤ) =
            M * (n : ℤ) + -((c * n).choose 2 : ℤ) by ring, LaurentPolynomial.T_add]
          have hdecomp : LaurentPolynomial.T (M * (n : ℤ)) *
              LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) - (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) =
              (LaurentPolynomial.T (M * (n : ℤ)) - 1) *
                LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) +
              (LaurentPolynomial.T (-((c * n).choose 2 : ℤ)) -
                (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) := by ring
          rw [hdecomp]
          exact dvd_add (dvd_mul_of_dvd_left h3 _) h4'
        have hsign : (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
            (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) = (-1 : R[T;T⁻¹]) ^ c := by
          rw [← pow_add, ← pow_add]
          have hexp : c * n + d + d + c * (n + 1) = c + 2 * (c * n + d) := by ring
          rw [hexp, pow_add, pow_mul]
          norm_num
        set U := (-1 : R[T;T⁻¹]) ^ (c * n + d) * LaurentPolynomial.T E
        have hstep1 : Φ ∣
            U * (polyQBinom R ((c + a') * n + (n - 1 + d - b)) (c * n + d)).toLaurent -
            U * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
              (polyQBinom R (n - 1 + d - b) d).toLaurent := by
          have : U * (polyQBinom R ((c + a') * n + (n - 1 + d - b)) (c * n + d)).toLaurent -
              U * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
                (polyQBinom R (n - 1 + d - b) d).toLaurent =
              U * ((polyQBinom R ((c + a') * n + (n - 1 + d - b)) (c * n + d)).toLaurent -
                (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
                  (polyQBinom R (n - 1 + d - b) d).toLaurent) := by
            ring
          rw [this]
          exact dvd_mul_of_dvd_right h1 U
        have hstep2 : Φ ∣ U * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
            (polyQBinom R (n - 1 + d - b) d).toLaurent -
            (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
              LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) *
              (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent := by
          have hTsplit : (LaurentPolynomial.T E : R[T;T⁻¹]) =
              LaurentPolynomial.T (E - ((b * d : ℕ) : ℤ)) *
                LaurentPolynomial.T ((b * d : ℕ) : ℤ) := by
            rw [← LaurentPolynomial.T_add]; simp
          have hTsplit2 : (LaurentPolynomial.T (E - ((b * d : ℕ) : ℤ)) : R[T;T⁻¹]) *
              LaurentPolynomial.T (d.choose 2 : ℤ) =
              LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) := by
            rw [← LaurentPolynomial.T_add]; congr 1; ring
          have hrew : U * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
              (polyQBinom R (n - 1 + d - b) d).toLaurent -
              (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
                LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) *
                (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent =
              ((-1 : R[T;T⁻¹]) ^ (c * n + d) * LaurentPolynomial.T (E - ((b * d : ℕ) : ℤ)) *
                (((c + a').choose c : ℕ) : R[T;T⁻¹])) *
                (LaurentPolynomial.T ((b * d : ℕ) : ℤ) *
                  (polyQBinom R (n - 1 + d - b) d).toLaurent -
                  (-1 : R[T;T⁻¹]) ^ d * LaurentPolynomial.T (d.choose 2 : ℤ) *
                    (polyQBinom R b d).toLaurent) := by
            dsimp only [U]
            rw [mul_sub]
            congr 1
            · rw [hTsplit]; ring
            · rw [← hTsplit2]; ring
          rw [hrew]
          exact dvd_mul_of_dvd_right h2 _
        have hstep3 : Φ ∣ (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
            LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) *
            (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent -
            (-1 : R[T;T⁻¹]) ^ c * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
              (polyQBinom R b d).toLaurent := by
          have hrew : (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
              LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) *
              (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent -
              (-1 : R[T;T⁻¹]) ^ c * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
                (polyQBinom R b d).toLaurent =
              ((-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
                (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent) *
                (LaurentPolynomial.T (E + (d.choose 2 : ℤ) - ((b * d : ℕ) : ℤ)) -
                  (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) := by
            rw [mul_sub]
            congr 1
            · ring
            · calc
                (-1 : R[T;T⁻¹]) ^ c * (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
                    (polyQBinom R b d).toLaurent
                    = ((-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
                        (-1 : R[T;T⁻¹]) ^ (c * (n + 1))) *
                        (((c + a').choose c : ℕ) : R[T;T⁻¹]) *
                        (polyQBinom R b d).toLaurent := by rw [hsign]
                _ = (-1 : R[T;T⁻¹]) ^ (c * n + d) * (-1 : R[T;T⁻¹]) ^ d *
                      (((c + a').choose c : ℕ) : R[T;T⁻¹]) * (polyQBinom R b d).toLaurent *
                      (-1 : R[T;T⁻¹]) ^ (c * (n + 1)) := by ring
          rw [hrew]
          exact dvd_mul_of_dvd_right h5 _
        have htot := dvd_add (dvd_add hstep1 hstep2) hstep3
        convert htot using 1
        dsimp only [U, E]
        ring
  · simp only [hc, ite_false]
    have hk_neg : c * (n : ℤ) + (d : ℤ) < 0 := by
      have : c ≤ -1 := by omega
      nlinarith
    rw [laurentQBinom_of_neg_right R _ hk_neg]
    simp

end LaurentQBinomial

section QBallotDivisibility

/-- Characteristic-free $q$-ballot divisibility over any commutative ring `R`:
for $1 \le d \le k$, $[k]_X \mid [d]_X \binom{2 k}{k + d}_X$ in $R[X]$. -/
theorem polyQInt_dvd_polyQInt_mul_polyQBinom_two_mul (R : Type*) [CommRing R] {k d : ℕ}
    (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    polyQInt R k ∣ polyQInt R d * polyQBinom R (2 * k) (k + d) := by
  have hk : 0 < k := by omega
  suffices hZ : polyQInt ℤ k ∣ polyQInt ℤ d * polyQBinom ℤ (2 * k) (k + d) by
    obtain ⟨g, hg⟩ := hZ
    refine ⟨g.map (Int.castRingHom R), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hg
    simpa only [Polynomial.map_mul, map_polyQInt, map_polyQBinom] using hmap
  have hQ : polyQInt ℚ k ∣ polyQInt ℚ d * polyQBinom ℚ (2 * k) (k + d) := by
    rw [polyQInt_eq_prod_cyclotomic ℚ hk]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro m₁ _ m₂ _ hne
      exact Polynomial.cyclotomic.isCoprime_rat hne
    · intro m hm
      rw [Finset.mem_erase, Nat.mem_divisors] at hm
      obtain ⟨hm1, hmk, _⟩ := hm
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmk hk
      by_cases hmd : m ∣ d
      · exact dvd_mul_of_dvd_left (cyclotomic_dvd_polyQInt ℚ hmd hm1) _
      · obtain ⟨q, hq⟩ := hmk
        have hnotdvd : ¬ m ∣ k + d := by
          intro hkd
          rw [hq] at hkd
          exact hmd ((Nat.dvd_add_right ⟨q, rfl⟩).mp hkd)
        have hluc := cyclotomic_dvd_polyQBinom_mul_sub_ite ℚ hm_pos (2 * q) (k + d)
        simp only [hnotdvd, ite_false, sub_zero] at hluc
        rw [show 2 * q * m = 2 * k by rw [hq]; ring] at hluc
        exact dvd_mul_of_dvd_right hluc _
  have hmonic : (polyQInt ℤ k).Monic := monic_polyQInt ℤ hk
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonic]
  have hmap0 : ((polyQInt ℤ d * polyQBinom ℤ (2 * k) (k + d)) %ₘ polyQInt ℤ k).map
      (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmonic, Polynomial.map_mul,
      map_polyQInt, map_polyQBinom, map_polyQInt]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (monic_polyQInt ℚ hk)).mpr hQ
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap0)

end QBallotDivisibility

end QAnalogue
