module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.RingTheory.HabiroRing.QMultinomial

/-!
# Andrews–Baxter $q$-Trinomial Coefficients and Finite Pentagonal Identities

This module develops three foundational finite $q$-series topics over general semirings, rings,
and fields, complementing the formal power-series theory in `PaperLib.NumberTheory.QSeries`:

1. **Andrews–Baxter $q$-trinomial coefficients** `QAnalogue.qTrinom` and their universal polynomial
   specializations `QAnalogue.polyQTrinom`, together with boundary evaluations, vanishing outside
   $|j| \le n$, half-range truncation, symmetry $j \mapsto -j$, and specialization at $q = 1$ to
   the central/general Laurent coefficients of $(1 + T + T^{-1})^n$.
2. **The Ekhad–Zeilberger–Krattenthaler–Warnaar finite pentagonal identity**
   `QAnalogue.sum_neg_one_pow_mul_qBinom_sub`, proved via a coupled recurrence on shifted
   alternating $q$-binomial sums over any commutative ring.
3. **Liu's pentagonal boundary polynomial** `QAnalogue.pentagonalR` (`QAnalogue.polyPentagonalR`)
   and **Liu's finite pentagonal identity** in denominator-cleared commutative-ring form
   (`QAnalogue.pentagonalR_eq_sum_qBinom_sub`), field form
   (`QAnalogue.one_sub_pow_mul_sum_div_eq_pentagonalR`), and rational-function form over
   $\mathbb{Q}(X)$ (`QAnalogue.one_sub_X_pow_mul_sum_div_eq_pentagonalR`).

## Main declarations

- `QAnalogue.qTrinom`, `QAnalogue.polyQTrinom`: Andrews–Baxter $q$-trinomial coefficients
  $\sum_{k = 0}^n q^{k (k + j)} \binom{n}{k}_q \binom{n - k}{k + j}_q$ over a semiring and their
  universal polynomial specializations in $R[X]$.
- `QAnalogue.qTrinom_neg`, `QAnalogue.qTrinom_one_left_eq_coeff_laurent`: reflection symmetry
  $j \mapsto -j$ and the $q = 1$ Laurent-polynomial coefficient identity for $(1 + T + T^{-1})^n$.
- `QAnalogue.sum_neg_one_pow_mul_qBinom_sub`, `QAnalogue.sum_neg_one_pow_mul_qBinom_sub_div_two`:
  the Ekhad–Zeilberger–Krattenthaler–Warnaar finite pentagonal identity evaluating
  $\sum_k (-1)^k q^{k(k-1)/2} \binom{n - k}{k}_q$ via the Legendre symbol modulo $3$.
- `QAnalogue.pentagonalR`, `QAnalogue.polyPentagonalR`: Liu's pentagonal boundary polynomial
  $R_n(q)$ defined by cases modulo $3$.
- `QAnalogue.pentagonalR_eq_sum_qBinom_sub`, `QAnalogue.one_sub_pow_mul_sum_div_eq_pentagonalR`,
  `QAnalogue.one_sub_X_pow_mul_sum_div_eq_pentagonalR`: Liu's finite pentagonal identity in
  cleared-denominator, field, and rational-function forms.

## References

* Yifan Chen, Chang Xu, Xiaoxia Wang, *Some new results about $q$-trinomial coefficients*,
  arXiv:2202.09781 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section QTrinomial

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The Andrews–Baxter $q$-trinomial coefficient
$\sum_{k = 0}^n q^{k (k + j)} \binom{n}{k}_q \binom{n - k}{k + j}_q$ in a semiring `A`, where
terms with $k + j < 0$ are omitted. -/
def qTrinom (q : A) (n : ℕ) (j : ℤ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    if 0 ≤ (k : ℤ) + j then
      q ^ (k * ((k : ℤ) + j).toNat) * qBinom q n k * qBinom q (n - k) ((k : ℤ) + j).toNat
    else 0

/-- Explicit unfolding of `QAnalogue.qTrinom` as a finite sum over `Finset.range (n + 1)`. -/
lemma qTrinom_def (q : A) (n : ℕ) (j : ℤ) :
    qTrinom q n j =
      ∑ k ∈ Finset.range (n + 1),
        if 0 ≤ (k : ℤ) + j then
          q ^ (k * ((k : ℤ) + j).toNat) * qBinom q n k * qBinom q (n - k) ((k : ℤ) + j).toNat
        else 0 := rfl

/-- Evaluation of `QAnalogue.qTrinom` at a nonnegative integer shift $j \in \mathbb{N}$ in a
semiring `A`. -/
lemma qTrinom_natCast (q : A) (n j : ℕ) :
    qTrinom q n (j : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        q ^ (k * (k + j)) * qBinom q n k * qBinom q (n - k) (k + j) := by
  rw [qTrinom_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnonneg : 0 ≤ (k : ℤ) + (j : ℤ) := by positivity
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnonneg h), ← Int.natCast_add, Int.toNat_natCast]

/-- Truncated sum representation of `QAnalogue.qTrinom` at a nonnegative shift $j \le n$: all
summands with $k > \lfloor (n - j) / 2 \rfloor$ vanish. -/
lemma qTrinom_natCast_eq_sum_div_two (q : A) {n j : ℕ} (h : j ≤ n) :
    qTrinom q n (j : ℤ) =
      ∑ k ∈ Finset.range ((n - j) / 2 + 1),
        q ^ (k * (k + j)) * qBinom q n k * qBinom q (n - k) (k + j) := by
  rw [qTrinom_natCast]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hlt : n - k < k + j := by omega
  rw [qBinom_eq_zero_of_lt q hlt, mul_zero]

/-- Base case $n = 0$ for `QAnalogue.qTrinom` in a semiring `A`. -/
@[simp, grind =]
lemma qTrinom_zero_left (q : A) (j : ℤ) : qTrinom q 0 j = if j = 0 then 1 else 0 := by
  rw [qTrinom_def, Finset.sum_range_one]
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    split_ifs with h0
    · have hpos : 0 < j.toNat := by omega
      simp [qBinom_eq_zero_of_lt q hpos]
    · rfl

/-- Vanishing of `QAnalogue.qTrinom` whenever $|j| > n$ in a semiring `A`. -/
lemma qTrinom_eq_zero_of_lt (q : A) {n : ℕ} {j : ℤ} (h : (n : ℤ) < |j|) :
    qTrinom q n j = 0 := by
  rw [qTrinom_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  split_ifs with h0
  · have hlt : n - k < ((k : ℤ) + j).toNat := by
      rcases le_or_gt 0 j with hj | hj
      · rw [abs_of_nonneg hj] at h
        omega
      · rw [abs_of_neg hj] at h
        omega
    rw [qBinom_eq_zero_of_lt q hlt, mul_zero]
  · rfl

/-- Boundary evaluation $\binom{n; n}{q}_2 = 1$ of `QAnalogue.qTrinom` in a semiring `A`. -/
@[simp, grind =]
lemma qTrinom_self (q : A) (n : ℕ) : qTrinom q n (n : ℤ) = 1 := by
  rw [qTrinom_natCast_eq_sum_div_two q le_rfl]
  simp

/-- Every ring homomorphism between semirings preserves `QAnalogue.qTrinom`. -/
lemma map_qTrinom (f : A →+* B) (q : A) (n : ℕ) (j : ℤ) :
    f (qTrinom q n j) = qTrinom (f q) n j := by
  rw [qTrinom_def, qTrinom_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [map_qBinom]

private lemma qBinom_mul_qBinom_comm (q : A) (n a b : ℕ) :
    qBinom q n a * qBinom q (n - a) b = qBinom q n b * qBinom q (n - b) a := by
  by_cases hab : a + b ≤ n
  · set c := n - a - b
    have hperm := qMultinom_perm q (List.Perm.swap b a [c])
    rw [qMultinom_cons, qMultinom_pair, qMultinom_cons, qMultinom_pair] at hperm
    simp only [List.sum_cons, List.sum_nil, add_zero] at hperm
    rw [show b + c = n - a by omega, show a + c = n - b by omega,
      show a + (n - a) = n by omega, show b + (n - b) = n by omega] at hperm
    exact hperm
  · have hzero : ∀ x y : ℕ, n < x + y → qBinom q n x * qBinom q (n - x) y = 0 := by
      intro x y hxy
      rcases lt_or_ge n x with hx | hx
      · rw [qBinom_eq_zero_of_lt q hx, zero_mul]
      · have hy : n - x < y := by omega
        rw [qBinom_eq_zero_of_lt q hy, mul_zero]
    rw [hzero a b (by omega), hzero b a (by omega)]

/-- Reflection symmetry of Andrews–Baxter $q$-trinomial coefficients under $j \mapsto -j$ in any
semiring `A`. -/
theorem qTrinom_neg (q : A) (n : ℕ) (j : ℤ) : qTrinom q n (-j) = qTrinom q n j := by
  let S (r : ℤ) : Finset ℕ :=
    (Finset.range (n + 1)).filter fun k ↦ 0 ≤ (k : ℤ) + r ∧ ((k : ℤ) + r).toNat ≤ n - k
  have hS : ∀ r : ℤ,
      qTrinom q n r =
        ∑ k ∈ S r,
          q ^ (k * ((k : ℤ) + r).toNat) * qBinom q n k * qBinom q (n - k) ((k : ℤ) + r).toNat := by
    intro r
    rw [qTrinom_def]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ ?_
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk
      split_ifs with h0
      · have hgt : n - k < ((k : ℤ) + r).toNat := by
          by_contra hle
          exact hk.2 ⟨hk.1, h0, Nat.not_lt.mp hle⟩
        rw [qBinom_eq_zero_of_lt q hgt, mul_zero]
      · rfl
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.2.1 h)]
  rw [hS (-j), hS j]
  refine Finset.sum_nbij' (fun k ↦ ((k : ℤ) + (-j)).toNat) (fun m ↦ ((m : ℤ) + j).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨by omega, ?_, ?_⟩ <;> omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨by omega, ?_, ?_⟩ <;> omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    omega
  · intro m hm
    rw [Finset.mem_filter] at hm
    omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hback : ((((k : ℤ) + (-j)).toNat : ℤ) + j).toNat = k := by omega
    rw [hback, mul_assoc, mul_assoc, Nat.mul_comm k _, qBinom_mul_qBinom_comm]

/-- Specialization of `QAnalogue.qTrinom` at $q = 1$ in a semiring `A`. -/
lemma qTrinom_one_left (n : ℕ) (j : ℤ) :
    qTrinom (1 : A) n j =
      ∑ k ∈ Finset.range (n + 1),
        if 0 ≤ (k : ℤ) + j then
          (Nat.choose n k : A) * (Nat.choose (n - k) ((k : ℤ) + j).toNat : A)
        else 0 := by
  rw [qTrinom_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- At $q = 1$ over $\mathbb{Z}$, `QAnalogue.qTrinom` gives the coefficient of $T^j$ in the Laurent
polynomial $(1 + T + T^{-1})^n \in \mathbb{Z}[T, T^{-1}]$. -/
theorem qTrinom_one_left_eq_coeff_laurent (n : ℕ) (j : ℤ) :
    qTrinom (1 : ℤ) n j =
      ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial ℤ) ^ n).coeff j := by
  rw [qTrinom_one_left]
  have hpow :
      (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n - k + 1),
            LaurentPolynomial.C ((Nat.choose n k : ℤ) * (Nat.choose (n - k) m : ℤ)) *
              LaurentPolynomial.T ((m : ℤ) - (k : ℤ)) := by
    have hrewrite :
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
          LaurentPolynomial.T (-1) + (1 + LaurentPolynomial.T 1) := by
      abel
    rw [hrewrite, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow1 : (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ (n - k) =
        ∑ m ∈ Finset.range (n - k + 1),
          LaurentPolynomial.C ((Nat.choose (n - k) m : ℤ)) * LaurentPolynomial.T (m : ℤ) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [one_pow, mul_one, LaurentPolynomial.T_pow, mul_one, map_natCast, mul_comm]
    rw [hpow1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcast : (Nat.choose n k : LaurentPolynomial ℤ) =
        LaurentPolynomial.C (Nat.choose n k : ℤ) := by
      simp
    rw [hcast, LaurentPolynomial.T_pow, mul_neg_one, map_mul]
    have hT : (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T (m : ℤ) = LaurentPolynomial.T ((m : ℤ) - (k : ℤ)) := by
      rw [← LaurentPolynomial.T_add, ← sub_eq_neg_add]
    calc
      LaurentPolynomial.T (-(k : ℤ)) *
          (LaurentPolynomial.C (Nat.choose (n - k) m : ℤ) * LaurentPolynomial.T (m : ℤ)) *
          LaurentPolynomial.C (Nat.choose n k : ℤ)
        = LaurentPolynomial.C (Nat.choose n k : ℤ) *
            LaurentPolynomial.C (Nat.choose (n - k) m : ℤ) *
            (LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (m : ℤ)) := by ring
      _ = LaurentPolynomial.C (Nat.choose n k : ℤ) *
            LaurentPolynomial.C (Nat.choose (n - k) m : ℤ) *
            LaurentPolynomial.T ((m : ℤ) - (k : ℤ)) := by rw [hT]
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → LaurentPolynomial ℤ),
      (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [hpow, hcoeff_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hcoeff_sum]
  have hcoeff : ∀ m : ℕ,
      (LaurentPolynomial.C ((Nat.choose n k : ℤ) * (Nat.choose (n - k) m : ℤ)) *
          LaurentPolynomial.T ((m : ℤ) - (k : ℤ))).coeff j =
        if j = (m : ℤ) - (k : ℤ) then
          (Nat.choose n k : ℤ) * (Nat.choose (n - k) m : ℤ)
        else 0 := by
    intro m
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hcoeff]
  split_ifs with h0
  · set m₀ := ((k : ℤ) + j).toNat
    have hm₀_iff : ∀ m : ℕ, (j = (m : ℤ) - (k : ℤ)) ↔ m = m₀ := fun m ↦ by omega
    simp_rw [hm₀_iff]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_range] at hmem
      have hlt : n - k < m₀ := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [ite_eq_right_iff.mpr (by omega)]

end QTrinomial

section PolyQTrinomial

open scoped Polynomial

/-- The universal polynomial Andrews–Baxter $q$-trinomial coefficient in $R[X]$ over a
semiring `R`. -/
noncomputable def polyQTrinom (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) : R[X] :=
  qTrinom (Polynomial.X : R[X]) n j

/-- Explicit unfolding of `QAnalogue.polyQTrinom` in terms of `QAnalogue.qTrinom`. -/
lemma polyQTrinom_def (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) :
    polyQTrinom R n j = qTrinom (Polynomial.X : R[X]) n j := rfl

/-- Evaluation of `QAnalogue.polyQTrinom` at a nonnegative integer shift $j \in \mathbb{N}$ in
$R[X]$. -/
lemma polyQTrinom_natCast (R : Type*) [Semiring R] (n j : ℕ) :
    polyQTrinom R n (j : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.X ^ (k * (k + j)) * polyQBinom R n k * polyQBinom R (n - k) (k + j) :=
  qTrinom_natCast (Polynomial.X : R[X]) n j

/-- Evaluating `QAnalogue.polyQTrinom` at $q \in R$ recovers `QAnalogue.qTrinom` over a
commutative semiring `R`. -/
@[simp, grind =]
lemma eval_polyQTrinom {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).eval q = qTrinom q n j := by
  simpa [polyQTrinom_def] using map_qTrinom (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n j

/-- Mapping `QAnalogue.polyQTrinom` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQTrinom` over `S`. -/
@[simp, grind =]
lemma map_polyQTrinom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).map f = polyQTrinom S n j := by
  simpa [polyQTrinom_def] using map_qTrinom (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n j

/-- Algebra evaluation of `QAnalogue.polyQTrinom` at $q \in A$ recovers `QAnalogue.qTrinom` for
any `R`-algebra `A`. -/
@[simp, grind =]
lemma aeval_polyQTrinom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (n : ℕ) (j : ℤ) :
    Polynomial.aeval q (polyQTrinom R n j) = qTrinom q n j := by
  simpa [polyQTrinom_def] using
    map_qTrinom (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n j

/-- Specialization of `QAnalogue.polyQTrinom` at $X = 1$ in a commutative semiring `R`. -/
lemma polyQTrinom_eval_one {R : Type*} [CommSemiring R] (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).eval 1 =
      ∑ k ∈ Finset.range (n + 1),
        if 0 ≤ (k : ℤ) + j then
          (Nat.choose n k : R) * (Nat.choose (n - k) ((k : ℤ) + j).toNat : R)
        else 0 := by
  rw [eval_polyQTrinom, qTrinom_one_left]

/-- Reflection symmetry of `QAnalogue.polyQTrinom` under $j \mapsto -j$ in $R[X]$ over any
semiring `R`. -/
theorem polyQTrinom_neg (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) :
    polyQTrinom R n (-j) = polyQTrinom R n j :=
  qTrinom_neg (Polynomial.X : R[X]) n j

end PolyQTrinomial

section EkhadZeilberger

variable {A : Type*} [CommRing A]

private def ezS (q : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k

private def ezT (q : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (-1 : A) ^ k * q ^ (k * (k + 1) / 2) * qBinom q (n - k) k

private lemma ezS_add_two (q : A) (n : ℕ) : ezS q (n + 2) = ezT q (n + 1) - ezT q n := by
  have htop : (-1 : A) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1) / 2) *
      qBinom q (n + 2 - (n + 2)) (n + 2) = 0 := by
    rw [Nat.sub_self, qBinom_eq_zero_of_lt q (by omega), mul_zero]
  have hexpand : ezS q (n + 2) =
      1 + ∑ k ∈ Finset.range (n + 1),
        ((-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * qBinom q (n - k) (k + 1) +
          (-1 : A) ^ (k + 1) * q ^ ((k + 1) * k / 2) * qBinom q (n - k) k) := by
    rw [ezS, Finset.sum_range_succ, htop, add_zero, Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, Nat.sub_zero, qBinom_zero_right,
      add_comm _ (1 : A)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have hexp : (k + 1) * k / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      have hdvd : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have hmul : (k + 1) * k + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
      omega
    rw [hsub, Nat.add_sub_cancel, qBinom_succ_succ, mul_add]
    congr 1
    rw [mul_assoc, ← mul_assoc (q ^ _), ← pow_add, hexp, ← mul_assoc]
  have hT1 : ezT q (n + 1) =
      1 + ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * qBinom q (n - k) (k + 1) := by
    rw [ezT, Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, Nat.sub_zero, qBinom_zero_right,
      add_comm _ (1 : A)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - (k + 1) = n - k by omega]
  have hT0 : -ezT q n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (k + 1) * q ^ ((k + 1) * k / 2) * qBinom q (n - k) k := by
    rw [ezT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', neg_one_mul, neg_mul, neg_mul, Nat.mul_comm (k + 1) k]
  rw [hexpand, Finset.sum_add_distrib, ← add_assoc, ← hT1, ← hT0, sub_eq_add_neg]

private lemma ezT_add_two_sub (q : A) (n : ℕ) :
    ezT q (n + 2) - ezT q (n + 1) = -q ^ (n + 1) * ezS q n := by
  have htop : (-1 : A) ^ (n + 2) * q ^ ((n + 2) * (n + 2 + 1) / 2) *
      qBinom q (n + 2 - (n + 2)) (n + 2) = 0 := by
    rw [Nat.sub_self, qBinom_eq_zero_of_lt q (by omega), mul_zero]
  have hT1 : ezT q (n + 1) =
      1 + ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) * qBinom q (n - k) (k + 1) := by
    rw [ezT, Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, Nat.sub_zero, qBinom_zero_right,
      add_comm _ (1 : A)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - (k + 1) = n - k by omega]
  have hT2 : ezT q (n + 2) =
      ezT q (n + 1) + ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) *
          (q ^ (n - k - k) * qBinom q (n - k) k) := by
    rw [ezT, Finset.sum_range_succ, htop, add_zero, Finset.sum_range_succ', hT1]
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, Nat.sub_zero, qBinom_zero_right,
      add_comm _ (1 : A)]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
    rw [hsub, qBinom_succ_succ', mul_add]
  rw [hT2, add_sub_cancel_left, ezS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rcases le_or_gt k (n - k) with hle | hgt
  · have hexp : (k + 1) * (k + 2) / 2 + (n - k - k) = (n + 1) + k * (k - 1) / 2 := by
      cases k with
      | zero => omega
      | succ r =>
        have h1 : 2 * ((r + 2) * (r + 3) / 2) = (r + 2) * (r + 3) :=
          Nat.mul_div_cancel'
            (by simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (r + 2)).two_dvd)
        have h2 : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
        have hlin : (r + 2) * (r + 3) + 2 * (n - (r + 1) - (r + 1)) =
            2 * (n + 1) + (r + 1) * r := by
          zify [(by omega : r + 1 ≤ n), (by omega : r + 1 ≤ n - (r + 1))]
          ring
        change (r + 2) * (r + 3) / 2 + (n - (r + 1) - (r + 1)) = (n + 1) + (r + 1) * r / 2
        omega
    rw [pow_succ', neg_one_mul, neg_mul, neg_mul, neg_mul]
    congr 1
    calc
      (-1 : A) ^ k * q ^ ((k + 1) * (k + 2) / 2) * (q ^ (n - k - k) * qBinom q (n - k) k)
        = (-1 : A) ^ k * (q ^ ((k + 1) * (k + 2) / 2) * q ^ (n - k - k)) *
            qBinom q (n - k) k := by ring
      _ = (-1 : A) ^ k * q ^ ((n + 1) + k * (k - 1) / 2) * qBinom q (n - k) k := by
            rw [← pow_add, hexp]
      _ = q ^ (n + 1) * ((-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k) := by
            rw [pow_add]
            ring
  · rw [qBinom_eq_zero_of_lt q hgt, mul_zero, mul_zero, mul_zero, mul_zero]

private lemma ezS_add_three (q : A) (n : ℕ) : ezS q (n + 3) = -q ^ (n + 1) * ezS q n := by
  rw [ezS_add_two q (n + 1), ezT_add_two_sub q n]

private lemma legendreSym_three_two : legendreSym 3 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma legendreSym_three_three : legendreSym 3 3 = 0 :=
  (legendreSym.eq_zero_iff 3 3).mpr (by decide)

private lemma legendreSym_three_add_three (a : ℤ) : legendreSym 3 (a + 3) = legendreSym 3 a := by
  rw [legendreSym.mod 3 (a + 3), legendreSym.mod 3 a]
  simp

private lemma nat_mul_pred_div_six_add_three (n : ℕ) :
    (n + 3) * (n + 2) / 6 = n * (n - 1) / 6 + (n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    have heq : (m + 4) * (m + 3) = (m + 1) * m + 6 * (m + 2) := by ring
    rw [Nat.add_sub_cancel, show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
      heq, Nat.add_mul_div_left _ _ (by decide : 0 < 6)]

/-- The Ekhad–Zeilberger–Krattenthaler–Warnaar finite pentagonal identity over any commutative
ring `A`:
$\sum_{k = 0}^n (-1)^k q^{k(k-1)/2} \binom{n - k}{k}_q =
(-1)^n \left(\frac{n + 1}{3}\right) q^{n(n-1)/6}$. -/
theorem sum_neg_one_pow_mul_qBinom_sub (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
      (-1 : A) ^ n * (legendreSym 3 (n + 1 : ℤ) : A) * q ^ (n * (n - 1) / 6) := by
  change ezS q n = _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [ezS]
    | 1 =>
      rw [ezS, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [legendreSym_three_two]
    | 2 =>
      rw [ezS, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [legendreSym_three_three]
    | m + 3 =>
      rw [ezS_add_three, ih m (by omega)]
      have hcast : ((m + 3 : ℕ) : ℤ) + 1 = ((m : ℤ) + 1) + 3 := by omega
      rw [hcast, legendreSym_three_add_three, show m + 3 - 1 = m + 2 by omega,
        nat_mul_pred_div_six_add_three, pow_add, pow_add]
      ring

/-- Half-range form of the Ekhad–Zeilberger–Krattenthaler–Warnaar finite pentagonal identity over
any commutative ring `A`, summing over $0 \le k \le \lfloor n / 2 \rfloor$. -/
theorem sum_neg_one_pow_mul_qBinom_sub_div_two (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
      (-1 : A) ^ n * (legendreSym 3 (n + 1 : ℤ) : A) * q ^ (n * (n - 1) / 6) := by
  rw [← sum_neg_one_pow_mul_qBinom_sub]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hlt : n - k < k := by omega
  rw [qBinom_eq_zero_of_lt q hlt, mul_zero]

end EkhadZeilberger

section PentagonalR

open scoped Polynomial

variable {A B : Type*} [Ring A] [Ring B]

/-- Liu's pentagonal boundary polynomial $R_n(q)$ in a ring `A`, defined according to the residue
class of $n$ modulo $3$:
- $R_{3m}(q) = (-1)^m (1 + q^m) q^{m(3m - 1)/2}$,
- $R_{3m + 1}(q) = (-1)^m q^{m(3m + 1)/2}$,
- $R_{3m - 1}(q) = (-1)^m q^{m(3m - 1)/2}$ ($m \ge 1$). -/
def pentagonalR (q : A) (n : ℕ) : A :=
  if n % 3 = 0 then
    let m := n / 3
    (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2)
  else if n % 3 = 1 then
    let m := n / 3
    (-1 : A) ^ m * q ^ (m * (3 * m + 1) / 2)
  else
    let m := (n + 1) / 3
    (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2)

/-- Explicit unfolding of `QAnalogue.pentagonalR` by residue classes modulo $3$. -/
lemma pentagonalR_def (q : A) (n : ℕ) :
    pentagonalR q n =
      if n % 3 = 0 then
        let m := n / 3
        (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2)
      else if n % 3 = 1 then
        let m := n / 3
        (-1 : A) ^ m * q ^ (m * (3 * m + 1) / 2)
      else
        let m := (n + 1) / 3
        (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) := rfl

/-- Base case $R_0(q) = 2$ in a ring `A`. -/
@[simp, grind =]
lemma pentagonalR_zero (q : A) : pentagonalR q 0 = 2 := by
  simp [pentagonalR_def, one_add_one_eq_two]

/-- Base case $R_1(q) = 1$ in a ring `A`. -/
@[simp, grind =]
lemma pentagonalR_one (q : A) : pentagonalR q 1 = 1 := by
  simp [pentagonalR_def]

/-- Evaluation of `QAnalogue.pentagonalR` at multiples of $3$:
$R_{3m}(q) = (-1)^m (1 + q^m) q^{m(3m - 1)/2}$. -/
lemma pentagonalR_three_mul (q : A) (m : ℕ) :
    pentagonalR q (3 * m) = (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2) := by
  rw [pentagonalR_def, ite_eq_left_iff.mpr (by omega)]
  simp

/-- Evaluation of `QAnalogue.pentagonalR` at $3m + 1$:
$R_{3m + 1}(q) = (-1)^m q^{m(3m + 1)/2}$. -/
lemma pentagonalR_three_mul_add_one (q : A) (m : ℕ) :
    pentagonalR q (3 * m + 1) = (-1 : A) ^ m * q ^ (m * (3 * m + 1) / 2) := by
  rw [pentagonalR_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp [hdiv]

/-- Evaluation of `QAnalogue.pentagonalR` at $3m - 1$ for $m \ge 1$:
$R_{3m - 1}(q) = (-1)^m q^{m(3m - 1)/2}$. -/
lemma pentagonalR_three_mul_sub_one (q : A) {m : ℕ} (hm : 1 ≤ m) :
    pentagonalR q (3 * m - 1) = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) := by
  rw [pentagonalR_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hdiv : (3 * m - 1 + 1) / 3 = m := by omega
  simp [hdiv]

/-- Every ring homomorphism preserves `QAnalogue.pentagonalR`. -/
lemma map_pentagonalR (f : A →+* B) (q : A) (n : ℕ) :
    f (pentagonalR q n) = pentagonalR (f q) n := by
  rw [pentagonalR_def, pentagonalR_def]
  split_ifs <;> simp

end PentagonalR

section PolyPentagonalR

open scoped Polynomial

/-- The universal polynomial form $R_n(X) \in R[X]$ of Liu's pentagonal boundary polynomial over a
ring `R`. -/
noncomputable def polyPentagonalR (R : Type*) [Ring R] (n : ℕ) : R[X] :=
  pentagonalR (Polynomial.X : R[X]) n

/-- Explicit unfolding of `QAnalogue.polyPentagonalR` in terms of `QAnalogue.pentagonalR`. -/
lemma polyPentagonalR_def (R : Type*) [Ring R] (n : ℕ) :
    polyPentagonalR R n = pentagonalR (Polynomial.X : R[X]) n := rfl

/-- Evaluating `QAnalogue.polyPentagonalR` at $q \in R$ recovers `QAnalogue.pentagonalR` over a
commutative ring `R`. -/
@[simp, grind =]
lemma eval_polyPentagonalR {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (polyPentagonalR R n).eval q = pentagonalR q n := by
  simpa [polyPentagonalR_def] using
    map_pentagonalR (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n

/-- Mapping `QAnalogue.polyPentagonalR` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyPentagonalR` over `S`. -/
@[simp, grind =]
lemma map_polyPentagonalR {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (polyPentagonalR R n).map f = polyPentagonalR S n := by
  simpa [polyPentagonalR_def] using
    map_pentagonalR (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n

/-- Algebra evaluation of `QAnalogue.polyPentagonalR` at $q \in A$ recovers
`QAnalogue.pentagonalR` for any `R`-algebra `A`. -/
@[simp, grind =]
lemma aeval_polyPentagonalR {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (q : A) (n : ℕ) :
    Polynomial.aeval q (polyPentagonalR R n) = pentagonalR q n := by
  simpa [polyPentagonalR_def] using
    map_pentagonalR (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n

/-- Evaluation of `QAnalogue.polyPentagonalR` at multiples of $3$ in $R[X]$. -/
lemma polyPentagonalR_three_mul (R : Type*) [Ring R] (m : ℕ) :
    polyPentagonalR R (3 * m) =
      (-1 : R[X]) ^ m * (1 + Polynomial.X ^ m) * Polynomial.X ^ (m * (3 * m - 1) / 2) :=
  pentagonalR_three_mul (Polynomial.X : R[X]) m

/-- Evaluation of `QAnalogue.polyPentagonalR` at $3m + 1$ in $R[X]$. -/
lemma polyPentagonalR_three_mul_add_one (R : Type*) [Ring R] (m : ℕ) :
    polyPentagonalR R (3 * m + 1) =
      (-1 : R[X]) ^ m * Polynomial.X ^ (m * (3 * m + 1) / 2) :=
  pentagonalR_three_mul_add_one (Polynomial.X : R[X]) m

/-- Evaluation of `QAnalogue.polyPentagonalR` at $3m - 1$ for $m \ge 1$ in $R[X]$. -/
lemma polyPentagonalR_three_mul_sub_one (R : Type*) [Ring R] {m : ℕ} (hm : 1 ≤ m) :
    polyPentagonalR R (3 * m - 1) =
      (-1 : R[X]) ^ m * Polynomial.X ^ (m * (3 * m - 1) / 2) :=
  pentagonalR_three_mul_sub_one (Polynomial.X : R[X]) hm

end PolyPentagonalR

section LiuPentagonal

private lemma legendreSym_three_three_mul_add_one (m : ℕ) :
    legendreSym 3 (3 * (m : ℤ) + 1) = 1 := by
  rw [legendreSym.mod 3 (3 * (m : ℤ) + 1)]
  have hmod : (3 * (m : ℤ) + 1) % (3 : ℕ) = 1 := by omega
  rw [hmod, legendreSym.at_one]

private lemma legendreSym_three_three_mul_add_two (m : ℕ) :
    legendreSym 3 (3 * (m : ℤ) + 2) = -1 := by
  rw [legendreSym.mod 3 (3 * (m : ℤ) + 2)]
  have hmod : (3 * (m : ℤ) + 2) % (3 : ℕ) = 2 := by omega
  rw [hmod, legendreSym_three_two]

private lemma legendreSym_three_three_mul (m : ℕ) :
    legendreSym 3 (3 * (m : ℤ)) = 0 := by
  rw [legendreSym.mod 3 (3 * (m : ℤ))]
  have hmod : (3 * (m : ℤ)) % (3 : ℕ) = 0 := by omega
  rw [hmod, legendreSym.at_zero]

private lemma neg_one_pow_three_mul {A : Type*} [CommRing A] (m : ℕ) :
    (-1 : A) ^ (3 * m) = (-1 : A) ^ m := by
  rw [pow_mul]
  have hcube : (-1 : A) ^ 3 = -1 := by ring
  rw [hcube]

private lemma two_mul_pentagonal_div_two (m : ℕ) :
    2 * (m * (3 * m - 1) / 2) = m * (3 * m - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (3 * (t + t) - 1), by ring⟩
  · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
    have : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
    rw [this]
    ring

private lemma pentagonalR_eq_ezS_sub {A : Type*} [CommRing A] (q : A) {n : ℕ} (hn : 2 ≤ n) :
    pentagonalR q n =
      ((-1 : A) ^ n * (legendreSym 3 (n + 1 : ℤ) : A) * q ^ (n * (n - 1) / 6)) -
        q ^ (n - 1) *
          ((-1 : A) ^ (n - 2) * (legendreSym 3 ((n - 2 : ℕ) + 1 : ℤ) : A) *
            q ^ ((n - 2) * (n - 3) / 6)) := by
  have hmod := Nat.div_add_mod n 3
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
  · obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ n = 3 * m := ⟨n / 3, by omega, by omega⟩
    rw [pentagonalR_three_mul]
    have hleg1 : legendreSym 3 ((3 * m : ℕ) + 1 : ℤ) = 1 := by
      simpa [Nat.cast_mul] using legendreSym_three_three_mul_add_one m
    have hleg2 : legendreSym 3 (((3 * m - 2 : ℕ) : ℤ) + 1) = -1 := by
      rw [show ((3 * m - 2 : ℕ) : ℤ) + 1 = 3 * ((m - 1 : ℕ) : ℤ) + 2 by omega,
        legendreSym_three_three_mul_add_two]
    have hexp1 : 3 * m * (3 * m - 1) / 6 = m * (3 * m - 1) / 2 := by
      rw [mul_assoc, show (6 : ℕ) = 3 * 2 from rfl, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
    have hexp2 : (3 * m - 1) + (3 * m - 2) * (3 * m - 3) / 6 = m * (3 * m - 1) / 2 + m := by
      have hdvd := two_mul_pentagonal_div_two m
      have hdvd2 : 6 * ((3 * m - 2) * (3 * m - 3) / 6) = (3 * m - 2) * (3 * m - 3) := by
        apply Nat.mul_div_cancel'
        rw [show 3 * m - 3 = 3 * (m - 1) by omega]
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(3 * t - 1) * (2 * t - 1), by
            rw [show 3 * (t + t) - 2 = 2 * (3 * t - 1) by omega,
              show t + t - 1 = 2 * t - 1 by omega]; ring⟩
        · exact ⟨(6 * t + 1) * t, by
            rw [show 3 * (2 * t + 1) - 2 = 6 * t + 1 by omega,
              show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
      have hlin : 6 * (3 * m - 1) + (3 * m - 2) * (3 * m - 3) =
          3 * (m * (3 * m - 1)) + 6 * m := by
        zify [hm, (by omega : 1 ≤ 3 * m), (by omega : 2 ≤ 3 * m), (by omega : 3 ≤ 3 * m)]
        ring
      omega
    have hpow2 : (-1 : A) ^ (3 * m - 2) = (-1 : A) ^ m := by
      rw [show 3 * m - 2 = 3 * (m - 1) + 1 by omega, pow_succ, neg_one_pow_three_mul, ← pow_succ,
        Nat.sub_add_cancel hm]
    rw [hleg1, hleg2, Int.cast_one, Int.cast_neg, Int.cast_one, neg_one_pow_three_mul, hpow2,
      hexp1]
    have hqprod :
        q ^ (3 * m - 1) * q ^ ((3 * m - 2) * (3 * m - 3) / 6) =
          q ^ (m * (3 * m - 1) / 2) * q ^ m := by
      rw [← pow_add, hexp2, pow_add]
    calc
      (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2)
        = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) +
            (-1 : A) ^ m * (q ^ (m * (3 * m - 1) / 2) * q ^ m) := by ring
      _ = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) +
            (-1 : A) ^ m * (q ^ (3 * m - 1) * q ^ ((3 * m - 2) * (3 * m - 3) / 6)) := by
            rw [hqprod]
      _ = (-1 : A) ^ m * 1 * q ^ (m * (3 * m - 1) / 2) -
            q ^ (3 * m - 1) * ((-1 : A) ^ m * -1 * q ^ ((3 * m - 2) * (3 * m - 3) / 6)) := by
            ring
  · obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ n = 3 * m + 1 := ⟨n / 3, by omega, by omega⟩
    rw [pentagonalR_three_mul_add_one]
    have hleg1 : legendreSym 3 ((3 * m + 1 : ℕ) + 1 : ℤ) = -1 := by
      rw [show ((3 * m + 1 : ℕ) : ℤ) + 1 = 3 * (m : ℤ) + 2 by omega,
        legendreSym_three_three_mul_add_two]
    have hleg2 : legendreSym 3 (((3 * m + 1 - 2 : ℕ) : ℤ) + 1) = 0 := by
      rw [show ((3 * m + 1 - 2 : ℕ) : ℤ) + 1 = 3 * (m : ℤ) by omega, legendreSym_three_three_mul]
    have hexp1 : (3 * m + 1) * (3 * m + 1 - 1) / 6 = m * (3 * m + 1) / 2 := by
      rw [Nat.add_sub_cancel, mul_comm (3 * m + 1) (3 * m), mul_assoc,
        show (6 : ℕ) = 3 * 2 from rfl, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
    rw [hleg1, hleg2, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, mul_zero,
      sub_zero, pow_succ, neg_one_pow_three_mul, hexp1]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * (m + 1) - 1 := ⟨n / 3, by omega⟩
    rw [pentagonalR_three_mul_sub_one q (Nat.succ_pos m)]
    have hleg1 : legendreSym 3 ((3 * (m + 1) - 1 : ℕ) + 1 : ℤ) = 0 := by
      rw [show ((3 * (m + 1) - 1 : ℕ) : ℤ) + 1 = 3 * ((m + 1 : ℕ) : ℤ) by omega,
        legendreSym_three_three_mul]
    have hleg2 : legendreSym 3 (((3 * (m + 1) - 1 - 2 : ℕ) : ℤ) + 1) = 1 := by
      rw [show ((3 * (m + 1) - 1 - 2 : ℕ) : ℤ) + 1 = 3 * (m : ℤ) + 1 by omega,
        legendreSym_three_three_mul_add_one]
    have hexp : (3 * m + 1) + (3 * m) * (3 * m - 1) / 6 = (m + 1) * (3 * (m + 1) - 1) / 2 := by
      rw [mul_assoc 3 m, show (6 : ℕ) = 3 * 2 from rfl,
        Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
      have hdvd1 := two_mul_pentagonal_div_two m
      have hdvd2 := two_mul_pentagonal_div_two (m + 1)
      cases m with
      | zero => decide
      | succ t =>
        have hlin : 2 * (3 * (t + 1) + 1) + (t + 1) * (3 * (t + 1) - 1) =
            (t + 2) * (3 * (t + 2) - 1) := by
          zify [(by omega : 1 ≤ 3 * (t + 1)), (by omega : 1 ≤ 3 * (t + 2))]
          ring
        change 3 * (t + 1) + 1 + (t + 1) * (3 * (t + 1) - 1) / 2 =
          (t + 2) * (3 * (t + 2) - 1) / 2
        omega
    rw [hleg1, hleg2, Int.cast_zero, Int.cast_one, mul_zero, zero_mul, zero_sub,
      show 3 * (m + 1) - 1 - 2 = 3 * m by omega, show 3 * (m + 1) - 1 - 3 = 3 * m - 1 by omega,
      show 3 * (m + 1) - 1 - 1 = 3 * m + 1 by omega, neg_one_pow_three_mul, mul_one, ← mul_assoc,
      mul_comm (q ^ (3 * m + 1)) ((-1 : A) ^ m), mul_assoc, ← pow_add, hexp, pow_succ]
    ring

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j + 1) := by
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro j _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]

/-- Polynomial (cleared-denominator) form of Liu's finite pentagonal identity over any commutative
ring `A` for $n \ge 1$. -/
theorem pentagonalR_eq_sum_qBinom_sub {A : Type*} [CommRing A] (q : A) {n : ℕ} (hn : 1 ≤ n) :
    pentagonalR q n =
      1 + ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
          (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hge2 : 2 ≤ n := hn2
    have hsplit :
        1 + ∑ k ∈ Finset.Icc 1 (n / 2),
            (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
              (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
          (∑ k ∈ Finset.range (n / 2 + 1),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k) -
            q ^ (n - 1) *
              (∑ j ∈ Finset.range ((n - 2) / 2 + 1),
                (-1 : A) ^ j * q ^ (j * (j - 1) / 2) * qBinom q (n - 2 - j) j) := by
      have hfirst :
          1 + ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
            ∑ k ∈ Finset.range (n / 2 + 1),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k := by
        rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ']
        simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one, Nat.sub_zero, qBinom_zero_right,
          add_comm _ (1 : A)]
      have hsecond :
          ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
                (q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
            -(q ^ (n - 1) *
              ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
                (-1 : A) ^ j * q ^ (j * (j - 1) / 2) * qBinom q (n - 2 - j) j) := by
        rw [sum_Icc_one_eq_sum_range, show n / 2 = (n - 2) / 2 + 1 by omega, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hsub : n - (j + 1) - 1 = n - 2 - j := by omega
        have hexp : (j + 1) * j / 2 + (n - (j + 1)) = (n - 1) + j * (j - 1) / 2 := by
          cases j with
          | zero => simp
          | succ r =>
            have h1 : 2 * ((r + 2) * (r + 1) / 2) = (r + 2) * (r + 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 2)).two_dvd
            have h2 : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
            have hlin : (r + 2) * (r + 1) + 2 * (n - (r + 2)) =
                2 * (n - 1) + (r + 1) * r := by
              zify [(by omega : r + 2 ≤ n), (by omega : 1 ≤ n)]
              ring
            change (r + 2) * (r + 1) / 2 + (n - (r + 2)) = (n - 1) + (r + 1) * r / 2
            omega
        rw [Nat.add_sub_cancel, hsub, pow_succ, mul_neg_one, neg_mul, neg_mul]
        congr 1
        calc
          (-1 : A) ^ j * q ^ ((j + 1) * j / 2) * (q ^ (n - (j + 1)) * qBinom q (n - 2 - j) j)
            = (-1 : A) ^ j * (q ^ ((j + 1) * j / 2) * q ^ (n - (j + 1))) *
                qBinom q (n - 2 - j) j := by ring
          _ = (-1 : A) ^ j * q ^ ((n - 1) + j * (j - 1) / 2) * qBinom q (n - 2 - j) j := by
              rw [← pow_add, hexp]
          _ = q ^ (n - 1) * ((-1 : A) ^ j * q ^ (j * (j - 1) / 2) * qBinom q (n - 2 - j) j) := by
              rw [pow_add]
              ring
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← add_assoc, hfirst, hsecond, sub_eq_add_neg]
    rw [hsplit, sum_neg_one_pow_mul_qBinom_sub_div_two, sum_neg_one_pow_mul_qBinom_sub_div_two,
      show n - 2 - 1 = n - 3 by omega, pentagonalR_eq_ezS_sub q hge2]

/-- Field form of Liu's finite pentagonal identity for $n \ge 1$ and any $q \in K$ with
$q^m \ne 1$ for all $1 \le m \le n$. -/
theorem one_sub_pow_mul_sum_div_eq_pentagonalR {K : Type*} [Field K] (q : K) {n : ℕ}
    (hn : 1 ≤ n) (hq : ∀ m, 1 ≤ m → m ≤ n → q ^ m ≠ 1) :
    (1 - q ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : K) ^ k * q ^ (k * (k - 1) / 2) / (1 - q ^ (n - k)) * qBinom q (n - k) k =
      pentagonalR q n := by
  rw [pentagonalR_eq_sum_qBinom_sub q hn, sum_Icc_one_eq_sum_range, Finset.mul_sum,
    Finset.sum_range_succ']
  have h0ne : (1 : K) - q ^ n ≠ 0 := sub_ne_zero.mpr (hq n hn le_rfl).symm
  have hzero : (1 - q ^ n) *
      ((-1 : K) ^ 0 * q ^ (0 * (0 - 1) / 2) / (1 - q ^ (n - 0)) * qBinom q (n - 0) 0) = 1 := by
    simp [h0ne]
  rw [hzero, add_comm _ (1 : K)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  set k := j + 1
  have hnk_pos : 1 ≤ n - k := by omega
  have hnk_le : n - k ≤ n := Nat.sub_le n k
  have hne : (1 : K) - q ^ (n - k) ≠ 0 := sub_ne_zero.mpr (hq (n - k) hnk_pos hnk_le).symm
  have habs : (1 - q ^ k) * qBinom q (n - k) k =
      (1 - q ^ (n - k)) * qBinom q (n - k - 1) (k - 1) := by
    have hmul := congrArg ((1 - q) * ·)
      (qBinom_succ_mul_qInt q (n - k - 1) (k - 1))
    have hd : n - k - 1 + 1 = n - k := by omega
    have hk' : k - 1 + 1 = k := by omega
    rw [hd, hk'] at hmul
    calc
      (1 - q ^ k) * qBinom q (n - k) k
        = (1 - q) * qInt q k * qBinom q (n - k) k := by rw [one_sub_mul_qInt]
      _ = (1 - q) * (qBinom q (n - k) k * qInt q k) := by ring
      _ = (1 - q) * (qInt q (n - k) * qBinom q (n - k - 1) (k - 1)) := hmul
      _ = (1 - q) * qInt q (n - k) * qBinom q (n - k - 1) (k - 1) := by ring
      _ = (1 - q ^ (n - k)) * qBinom q (n - k - 1) (k - 1) := by rw [one_sub_mul_qInt]
  have hclear : (1 - q ^ n) * qBinom q (n - k) k =
      (1 - q ^ (n - k)) * (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
    have hpow_n : q ^ (n - k) * q ^ k = q ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc
      (1 - q ^ n) * qBinom q (n - k) k
        = (1 - q ^ (n - k)) * qBinom q (n - k) k +
            q ^ (n - k) * ((1 - q ^ k) * qBinom q (n - k) k) := by
          rw [← hpow_n]
          ring
      _ = (1 - q ^ (n - k)) * qBinom q (n - k) k +
            q ^ (n - k) * ((1 - q ^ (n - k)) * qBinom q (n - k - 1) (k - 1)) := by
          rw [habs]
      _ = (1 - q ^ (n - k)) *
            (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
          ring
  have hfrac : (1 - q ^ n) * qBinom q (n - k) k / (1 - q ^ (n - k)) =
      qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1) := by
    rw [hclear, mul_div_cancel_left₀ _ hne]
  calc
    (1 - q ^ n) *
        ((-1 : K) ^ k * q ^ (k * (k - 1) / 2) / (1 - q ^ (n - k)) * qBinom q (n - k) k)
      = (-1 : K) ^ k * q ^ (k * (k - 1) / 2) *
          ((1 - q ^ n) * qBinom q (n - k) k / (1 - q ^ (n - k))) := by ring
    _ = (-1 : K) ^ k * q ^ (k * (k - 1) / 2) *
          (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
        rw [hfrac]

/-- Rational-function form of Liu's finite pentagonal identity in $\mathbb{Q}(X)$ for $n \ge 1$. -/
theorem one_sub_X_pow_mul_sum_div_eq_pentagonalR {n : ℕ} (hn : 1 ≤ n) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (n - k)) *
            qBinom (RatFunc.X : RatFunc ℚ) (n - k) k =
      pentagonalR (RatFunc.X : RatFunc ℚ) n := by
  refine one_sub_pow_mul_sum_div_eq_pentagonalR (RatFunc.X : RatFunc ℚ) hn fun m hm _ hpow ↦ ?_
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ m = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa only [map_pow, map_one, RatFunc.algebraMap_X] using hpow
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

end LiuPentagonal

end QAnalogue
