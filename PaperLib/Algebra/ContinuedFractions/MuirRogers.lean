module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Muir–Rogers Theorem for Stieltjes Continued Fractions and Hankel Determinants

This module develops the algebraic theory relating formal Stieltjes continued fractions
(`S`-fractions) to Hankel determinants of formal power series, culminating in the classical
Muir–Rogers theorem:

1. **Hankel determinants (`GenContFract.hankelDetEven`, `GenContFract.hankelDetOdd`,
   `GenContFract.hankelDet`)**: defines the even and odd Hankel determinants
   $\alpha_{2m}(c) = \det (c_{i + j})_{0 \le i, j \le m}$ and
   $\alpha_{2m+1}(c) = \det (c_{i + j + 1})_{0 \le i, j \le m}$ over any commutative ring `R`,
   together with the interleaved sequence $\alpha_n(c)$.
2. **Muir–Rogers continued-fraction coefficients (`GenContFract.muirRogersCoeff`)**: defines the
   ratios $e_0 = \alpha_0$, $e_1 = \alpha_1 / \alpha_0$, $e_2 = \alpha_2 / (\alpha_1 \alpha_0)$,
   and $e_{n+3} = (\alpha_{n+3} \alpha_n) / (\alpha_{n+2} \alpha_{n+1})$ over a field `K`.
3. **Stieltjes continued fractions and polynomial continuants (`GenContFract.stieltjesCF`,
   `GenContFract.stieltjesNumPoly`, `GenContFract.stieltjesDenPoly`)**: constructs the formal
   `S`-fraction $e_0 / (1 - e_1 x / (1 - e_2 x / \cdots))$, identifies its evaluated continuants
   with the polynomial recurrences $A_k(X), B_k(X) \in R[X]$, establishes their degree bounds
   and constant-term normalization $B_k(0) = 1$, and proves the Euler–Wallis determinant identity
   $A_{k+1} B_k - A_k B_{k+1} = \bigl(\prod_{j=0}^{k} e_j\bigr) X^k$.
4. **Formal power series expansion and forward Hankel determinant formulas
   (`GenContFract.stieltjesPowerSeries`, `GenContFract.hankelDetEven_stieltjesPowerSeries`,
   `GenContFract.hankelDetOdd_stieltjesPowerSeries`)**: defines the formal power series limit
   $F_e(X) \in R\llbracket X \rrbracket$ of the `S`-fraction convergents $A_k / B_k$, proves the
   Padé order identities for $B_k F_e - A_k$, and derives the exact Hankel determinant formulas
   via unit lower-triangular row operations $L H_m$.
5. **Muir–Rogers theorem and uniqueness (`GenContFract.stieltjesPowerSeries_muirRogersCoeff`,
   `GenContFract.muirRogersCoeff_stieltjesPowerSeries`)**: proves that any sequence `c : ℕ → K`
   with nonvanishing Hankel determinants is the coefficient sequence of
   `stieltjesPowerSeries (muirRogersCoeff c)`, establishes the converse recovery of `e` from
   `stieltjesPowerSeries e` when all `e n ≠ 0`, and provides a non-vacuous rational witness via
   the Catalan sequence (`e ≡ 1`).

## Main declarations

- `GenContFract.hankelDetEven`, `GenContFract.hankelDetOdd`, `GenContFract.hankelDet`.
- `GenContFract.muirRogersCoeff`.
- `GenContFract.stieltjesCF`, `GenContFract.stieltjesNumPoly`, `GenContFract.stieltjesDenPoly`,
  `GenContFract.stieltjesCF_nums`, `GenContFract.stieltjesCF_dens`,
  `GenContFract.stieltjes_euler_wallis`.
- `GenContFract.stieltjesConvPS`, `GenContFract.stieltjesPowerSeries`,
  `GenContFract.stieltjesPowerSeries_pade_lt`, `GenContFract.stieltjesPowerSeries_pade_self`.
- `GenContFract.hankelDetEven_stieltjesPowerSeries`,
  `GenContFract.hankelDetOdd_stieltjesPowerSeries`,
  `GenContFract.stieltjesPowerSeries_muirRogersCoeff`,
  `GenContFract.hankelDet_stieltjesPowerSeries_ne_zero`,
  `GenContFract.muirRogersCoeff_stieltjesPowerSeries`,
  `GenContFract.exists_rat_seq_hankelDet_ne_zero`.

## References

* Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions*, arXiv:2601.08456
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace GenContFract

section HankelDet

variable {R : Type*} [CommRing R]

/-- The even Hankel determinant $\det (c_{i+j})_{0 \le i, j \le m}$ of a sequence `c : ℕ → R`. -/
def hankelDetEven (c : ℕ → R) (m : ℕ) : R :=
  Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val))

/-- The odd Hankel determinant $\det (c_{i+j+1})_{0 \le i, j \le m}$ of a sequence `c : ℕ → R`. -/
def hankelDetOdd (c : ℕ → R) (m : ℕ) : R :=
  Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + 1))

/-- The interleaved Hankel determinant sequence of `c : ℕ → R`, equal to
`hankelDetEven c m` at `2 * m` and `hankelDetOdd c m` at `2 * m + 1`. -/
def hankelDet (c : ℕ → R) (n : ℕ) : R :=
  if n % 2 = 0 then hankelDetEven c (n / 2) else hankelDetOdd c (n / 2)

theorem hankelDetEven_def (c : ℕ → R) (m : ℕ) :
    hankelDetEven c m = Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val)) := by
  rfl

theorem hankelDetOdd_def (c : ℕ → R) (m : ℕ) :
    hankelDetOdd c m = Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + 1)) := by
  rfl

theorem hankelDet_def (c : ℕ → R) (n : ℕ) :
    hankelDet c n = if n % 2 = 0 then hankelDetEven c (n / 2) else hankelDetOdd c (n / 2) := by
  rfl

@[simp]
theorem hankelDetEven_zero (c : ℕ → R) : hankelDetEven c 0 = c 0 := by
  simp [hankelDetEven]

@[simp]
theorem hankelDetEven_one (c : ℕ → R) : hankelDetEven c 1 = c 0 * c 2 - c 1 * c 1 := by
  simp [hankelDetEven, Matrix.det_fin_two]

@[simp]
theorem hankelDetOdd_zero (c : ℕ → R) : hankelDetOdd c 0 = c 1 := by
  simp [hankelDetOdd]

@[simp]
theorem hankelDetOdd_one (c : ℕ → R) : hankelDetOdd c 1 = c 1 * c 3 - c 2 * c 2 := by
  simp [hankelDetOdd, Matrix.det_fin_two]

@[simp]
theorem hankelDet_two_mul (c : ℕ → R) (m : ℕ) :
    hankelDet c (2 * m) = hankelDetEven c m := by
  simp [hankelDet]

@[simp]
theorem hankelDet_two_mul_add_one (c : ℕ → R) (m : ℕ) :
    hankelDet c (2 * m + 1) = hankelDetOdd c m := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hankelDet, hmod, hdiv]

@[simp]
theorem hankelDet_zero (c : ℕ → R) : hankelDet c 0 = c 0 := by
  simpa using hankelDet_two_mul c 0

@[simp]
theorem hankelDet_one (c : ℕ → R) : hankelDet c 1 = c 1 := by
  simpa using hankelDet_two_mul_add_one c 0

@[simp]
theorem hankelDet_two (c : ℕ → R) : hankelDet c 2 = c 0 * c 2 - c 1 * c 1 := by
  simpa using hankelDet_two_mul c 1

@[simp]
theorem hankelDet_three (c : ℕ → R) : hankelDet c 3 = c 1 * c 3 - c 2 * c 2 := by
  simpa using hankelDet_two_mul_add_one c 1

end HankelDet

section MuirRogersCoeff

variable {K : Type*} [Field K]

/-- The Muir–Rogers `S`-fraction coefficient sequence associated to `c : ℕ → K`,
given by $e_0 = \alpha_0$, $e_1 = \alpha_1 / \alpha_0$,
$e_2 = \alpha_2 / (\alpha_1 \alpha_0)$, and
$e_{n+3} = (\alpha_{n+3} \alpha_n) / (\alpha_{n+2} \alpha_{n+1})$. -/
def muirRogersCoeff (c : ℕ → K) : ℕ → K
  | 0 => hankelDet c 0
  | 1 => hankelDet c 1 / hankelDet c 0
  | 2 => hankelDet c 2 / (hankelDet c 1 * hankelDet c 0)
  | n + 3 =>
    (hankelDet c (n + 3) * hankelDet c n) / (hankelDet c (n + 2) * hankelDet c (n + 1))

@[simp]
theorem muirRogersCoeff_zero (c : ℕ → K) : muirRogersCoeff c 0 = c 0 := by
  simp [muirRogersCoeff]

@[simp]
theorem muirRogersCoeff_one (c : ℕ → K) : muirRogersCoeff c 1 = c 1 / c 0 := by
  simp [muirRogersCoeff]

@[simp]
theorem muirRogersCoeff_two (c : ℕ → K) :
    muirRogersCoeff c 2 = (c 0 * c 2 - c 1 * c 1) / (c 1 * c 0) := by
  simp [muirRogersCoeff]

@[simp]
theorem muirRogersCoeff_add_three (c : ℕ → K) (n : ℕ) :
    muirRogersCoeff c (n + 3) =
      (hankelDet c (n + 3) * hankelDet c n) / (hankelDet c (n + 2) * hankelDet c (n + 1)) := by
  rfl

private theorem prod_muirRogersCoeff_add_two (c : ℕ → K) (hc : ∀ n, hankelDet c n ≠ 0) :
    ∀ m : ℕ, ∏ j ∈ Finset.range (m + 3), muirRogersCoeff c j =
      hankelDet c (m + 2) / hankelDet c m
  | 0 => by
    have h0 : c 0 ≠ 0 := by simpa using hc 0
    have h1 : c 1 ≠ 0 := by simpa using hc 1
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [muirRogersCoeff_zero, muirRogersCoeff_one, muirRogersCoeff_two,
      Nat.zero_add, hankelDet_zero, hankelDet_two]
    field_simp [h0, h1]
  | m + 1 => by
    have ih := prod_muirRogersCoeff_add_two c hc m
    have hm : hankelDet c m ≠ 0 := hc m
    have hm1 : hankelDet c (m + 1) ≠ 0 := hc (m + 1)
    have hm2 : hankelDet c (m + 2) ≠ 0 := hc (m + 2)
    rw [Finset.prod_range_succ, ih, muirRogersCoeff_add_three]
    field_simp [hm, hm1, hm2]

private theorem prod_prod_muirRogersCoeff_even (c : ℕ → K) (hc : ∀ n, hankelDet c n ≠ 0) :
    ∀ m : ℕ,
      ∏ i ∈ Finset.range (m + 1), ∏ k ∈ Finset.range (2 * i + 1), muirRogersCoeff c k =
        hankelDetEven c m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_prod_muirRogersCoeff_even c hc m]
    have hstep := prod_muirRogersCoeff_add_two c hc (2 * m)
    have hEq1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hEq2 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [hEq1, hstep, hEq2, hankelDet_two_mul, hankelDet_two_mul]
    have hm : hankelDetEven c m ≠ 0 := by
      simpa [hankelDet_two_mul] using hc (2 * m)
    exact mul_div_cancel₀ _ hm

private theorem prod_prod_muirRogersCoeff_odd (c : ℕ → K) (hc : ∀ n, hankelDet c n ≠ 0) :
    ∀ m : ℕ,
      ∏ i ∈ Finset.range (m + 1), ∏ k ∈ Finset.range (2 * i + 2), muirRogersCoeff c k =
        hankelDetOdd c m
  | 0 => by
    have h0 : c 0 ≠ 0 := by simpa using hc 0
    simp [Finset.prod_range_succ, mul_div_cancel₀ _ h0]
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_prod_muirRogersCoeff_odd c hc m]
    have hstep := prod_muirRogersCoeff_add_two c hc (2 * m + 1)
    have hEq1 : 2 * (m + 1) + 2 = (2 * m + 1) + 3 := by omega
    have hEq2 : (2 * m + 1) + 2 = 2 * (m + 1) + 1 := by omega
    rw [hEq1, hstep, hEq2, hankelDet_two_mul_add_one, hankelDet_two_mul_add_one]
    have hm : hankelDetOdd c m ≠ 0 := by
      simpa [hankelDet_two_mul_add_one] using hc (2 * m + 1)
    exact mul_div_cancel₀ _ hm

end MuirRogersCoeff

section StieltjesPoly

variable {R : Type*} [CommRing R]

/-- The formal Stieltjes continued fraction (`S`-fraction)
$e_0 / (1 - e_1 x / (1 - e_2 x / \cdots))$ evaluated at `x : R`. -/
def stieltjesCF (e : ℕ → R) (x : R) : GenContFract R where
  h := 0
  s := Stream'.Seq.ofStream fun n ↦ if n = 0 then ⟨e 0, 1⟩ else ⟨-(e n * x), 1⟩

@[simp]
theorem stieltjesCF_h (e : ℕ → R) (x : R) : (stieltjesCF e x).h = 0 := by
  rfl

@[simp]
theorem stieltjesCF_s_get?_zero (e : ℕ → R) (x : R) :
    (stieltjesCF e x).s.get? 0 = some ⟨e 0, 1⟩ := by
  rfl

@[simp]
theorem stieltjesCF_s_get?_succ (e : ℕ → R) (x : R) (n : ℕ) :
    (stieltjesCF e x).s.get? (n + 1) = some ⟨-(e (n + 1) * x), 1⟩ := by
  rfl

/-- Numerator continuant polynomials $A_k(X) \in R[X]$ of the Stieltjes continued fraction
associated to `e : ℕ → R`, satisfying $A_0 = 0$, $A_1 = e_0$, and
$A_{k+2} = A_{k+1} - e_{k+1} X A_k$. -/
noncomputable def stieltjesNumPoly (e : ℕ → R) : ℕ → Polynomial R
  | 0 => 0
  | 1 => Polynomial.C (e 0)
  | k + 2 =>
    stieltjesNumPoly e (k + 1) - Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesNumPoly e k

/-- Denominator continuant polynomials $B_k(X) \in R[X]$ of the Stieltjes continued fraction
associated to `e : ℕ → R`, satisfying $B_0 = 1$, $B_1 = 1$, and
$B_{k+2} = B_{k+1} - e_{k+1} X B_k$. -/
noncomputable def stieltjesDenPoly (e : ℕ → R) : ℕ → Polynomial R
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    stieltjesDenPoly e (k + 1) - Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesDenPoly e k

@[simp]
theorem stieltjesNumPoly_zero (e : ℕ → R) : stieltjesNumPoly e 0 = 0 := by
  rfl

@[simp]
theorem stieltjesNumPoly_one (e : ℕ → R) : stieltjesNumPoly e 1 = Polynomial.C (e 0) := by
  rfl

@[simp]
theorem stieltjesNumPoly_add_two (e : ℕ → R) (k : ℕ) :
    stieltjesNumPoly e (k + 2) =
      stieltjesNumPoly e (k + 1) -
        Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesNumPoly e k := by
  rfl

@[simp]
theorem stieltjesDenPoly_zero (e : ℕ → R) : stieltjesDenPoly e 0 = 1 := by
  rfl

@[simp]
theorem stieltjesDenPoly_one (e : ℕ → R) : stieltjesDenPoly e 1 = 1 := by
  rfl

@[simp]
theorem stieltjesDenPoly_add_two (e : ℕ → R) (k : ℕ) :
    stieltjesDenPoly e (k + 2) =
      stieltjesDenPoly e (k + 1) -
        Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesDenPoly e k := by
  rfl

/-- Every denominator continuant polynomial $B_k(X)$ has constant coefficient `1`. -/
@[simp]
theorem stieltjesDenPoly_coeff_zero (e : ℕ → R) :
    ∀ k : ℕ, (stieltjesDenPoly e k).coeff 0 = 1
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [stieltjesDenPoly_add_two, Polynomial.coeff_sub, stieltjesDenPoly_coeff_zero e (k + 1),
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]

/-- Degree bound for the numerator continuants: $(A_k)_j = 0$ for
$j \ge \lfloor (k + 1) / 2 \rfloor$. -/
theorem stieltjesNumPoly_coeff_eq_zero (e : ℕ → R) :
    ∀ k j : ℕ, (k + 1) / 2 ≤ j → (stieltjesNumPoly e k).coeff j = 0
  | 0, j, _ => by simp
  | 1, j, hj => by
    have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_C, hj0]
  | k + 2, j, hj => by
    rw [stieltjesNumPoly_add_two, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    rw [stieltjesNumPoly_coeff_eq_zero e (k + 1) j (by omega), zero_sub]
    cases j with
    | zero => omega
    | succ j' =>
      rw [Polynomial.coeff_X_mul, stieltjesNumPoly_coeff_eq_zero e k j' (by omega), mul_zero,
        neg_zero]

/-- Degree bound for even-index numerator continuants: $(A_{2m})_j = 0$ for $j \ge m$. -/
theorem stieltjesNumPoly_even_coeff_eq_zero (e : ℕ → R) (m j : ℕ) (hj : m ≤ j) :
    (stieltjesNumPoly e (2 * m)).coeff j = 0 :=
  stieltjesNumPoly_coeff_eq_zero e (2 * m) j (by omega)

/-- Degree bound for odd-index numerator continuants: $(A_{2m+1})_j = 0$ for $j \ge m + 1$. -/
theorem stieltjesNumPoly_odd_coeff_eq_zero (e : ℕ → R) (m j : ℕ) (hj : m + 1 ≤ j) :
    (stieltjesNumPoly e (2 * m + 1)).coeff j = 0 :=
  stieltjesNumPoly_coeff_eq_zero e (2 * m + 1) j (by omega)

/-- Degree bound for the denominator continuants: $(B_k)_j = 0$ for
$j \ge \lfloor k / 2 \rfloor + 1$. -/
theorem stieltjesDenPoly_coeff_eq_zero (e : ℕ → R) :
    ∀ k j : ℕ, k / 2 + 1 ≤ j → (stieltjesDenPoly e k).coeff j = 0
  | 0, j, hj => by
    have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_one, hj0]
  | 1, j, hj => by
    have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_one, hj0]
  | k + 2, j, hj => by
    rw [stieltjesDenPoly_add_two, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    rw [stieltjesDenPoly_coeff_eq_zero e (k + 1) j (by omega), zero_sub]
    cases j with
    | zero => omega
    | succ j' =>
      rw [Polynomial.coeff_X_mul, stieltjesDenPoly_coeff_eq_zero e k j' (by omega), mul_zero,
        neg_zero]

/-- Degree bound for even-index denominator continuants: $(B_{2m})_j = 0$ for $j \ge m + 1$. -/
theorem stieltjesDenPoly_even_coeff_eq_zero (e : ℕ → R) (m j : ℕ) (hj : m + 1 ≤ j) :
    (stieltjesDenPoly e (2 * m)).coeff j = 0 :=
  stieltjesDenPoly_coeff_eq_zero e (2 * m) j (by omega)

/-- Degree bound for odd-index denominator continuants: $(B_{2m+1})_j = 0$ for $j \ge m + 1$. -/
theorem stieltjesDenPoly_odd_coeff_eq_zero (e : ℕ → R) (m j : ℕ) (hj : m + 1 ≤ j) :
    (stieltjesDenPoly e (2 * m + 1)).coeff j = 0 :=
  stieltjesDenPoly_coeff_eq_zero e (2 * m + 1) j (by omega)

/-- The Euler–Wallis determinant identity for the polynomial continuants of an `S`-fraction:
$A_{k+1} B_k - A_k B_{k+1} = \bigl(\prod_{j=0}^{k} e_j\bigr) X^k$. -/
theorem stieltjes_euler_wallis (e : ℕ → R) :
    ∀ k : ℕ,
      stieltjesNumPoly e (k + 1) * stieltjesDenPoly e k -
        stieltjesNumPoly e k * stieltjesDenPoly e (k + 1) =
        Polynomial.C (∏ j ∈ Finset.range (k + 1), e j) * Polynomial.X ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := stieltjes_euler_wallis e k
    rw [stieltjesNumPoly_add_two, stieltjesDenPoly_add_two]
    calc
      (stieltjesNumPoly e (k + 1) -
          Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesNumPoly e k) *
        stieltjesDenPoly e (k + 1) -
        stieltjesNumPoly e (k + 1) *
          (stieltjesDenPoly e (k + 1) -
            Polynomial.C (e (k + 1)) * Polynomial.X * stieltjesDenPoly e k)
        = Polynomial.C (e (k + 1)) * Polynomial.X *
            (stieltjesNumPoly e (k + 1) * stieltjesDenPoly e k -
              stieltjesNumPoly e k * stieltjesDenPoly e (k + 1)) := by ring
      _ = Polynomial.C (e (k + 1)) * Polynomial.X *
            (Polynomial.C (∏ j ∈ Finset.range (k + 1), e j) * Polynomial.X ^ k) := by rw [ih]
      _ = Polynomial.C (∏ j ∈ Finset.range (k + 2), e j) * Polynomial.X ^ (k + 1) := by
            rw [Finset.prod_range_succ (n := k + 1), map_mul, pow_succ]
            ring

end StieltjesPoly

section StieltjesCFLink

variable {K : Type*} [Field K]

/-- The `k`-th numerator continuant of `stieltjesCF e x` equals `(stieltjesNumPoly e k).eval x`. -/
theorem stieltjesCF_nums (e : ℕ → K) (x : K) :
    ∀ k : ℕ, (stieltjesCF e x).nums k = (stieltjesNumPoly e k).eval x
  | 0 => by
    rw [GenContFract.zeroth_num_eq_h, stieltjesCF_h, stieltjesNumPoly_zero, Polynomial.eval_zero]
  | 1 => by
    rw [GenContFract.first_num_eq (stieltjesCF_s_get?_zero e x), stieltjesCF_h,
      stieltjesNumPoly_one, Polynomial.eval_C, mul_zero, zero_add]
  | k + 2 => by
    rw [GenContFract.nums_recurrence (stieltjesCF_s_get?_succ e x k)
      (stieltjesCF_nums e x k) (stieltjesCF_nums e x (k + 1)), stieltjesNumPoly_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-- The `k`-th denominator continuant of `stieltjesCF e x` equals
`(stieltjesDenPoly e k).eval x`. -/
theorem stieltjesCF_dens (e : ℕ → K) (x : K) :
    ∀ k : ℕ, (stieltjesCF e x).dens k = (stieltjesDenPoly e k).eval x
  | 0 => by
    rw [GenContFract.zeroth_den_eq_one, stieltjesDenPoly_zero, Polynomial.eval_one]
  | 1 => by
    rw [GenContFract.first_den_eq (stieltjesCF_s_get?_zero e x), stieltjesDenPoly_one,
      Polynomial.eval_one]
  | k + 2 => by
    rw [GenContFract.dens_recurrence (stieltjesCF_s_get?_succ e x k)
      (stieltjesCF_dens e x k) (stieltjesCF_dens e x (k + 1)), stieltjesDenPoly_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

end StieltjesCFLink

section PowerSeriesExpansion

variable {R : Type*} [CommRing R]

private theorem stieltjesDenPoly_mul_invOfUnit (e : ℕ → R) (k : ℕ) :
    (stieltjesDenPoly e k : PowerSeries R) *
      PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp)

private theorem coeff_X_pow_mul_lt (k n : ℕ) (φ : PowerSeries R) (hn : n < k) :
    PowerSeries.coeff n (PowerSeries.X ^ k * φ) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hne : p.1 ≠ k := by omega
  simp [PowerSeries.coeff_X_pow, hne]

private theorem coeff_X_pow_mul_self (k : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff k (PowerSeries.X ^ k * φ) = PowerSeries.constantCoeff φ := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro p hp hne
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ k := fun h1 ↦ hne (Prod.ext h1 (by omega))
    simp [PowerSeries.coeff_X_pow, hp1]
  · intro hk
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hk

/-- The `k`-th formal power series convergent $A_k(X) / B_k(X) \in R\llbracket X \rrbracket$
of the Stieltjes continued fraction associated to `e : ℕ → R`. -/
noncomputable def stieltjesConvPS (e : ℕ → R) (k : ℕ) : PowerSeries R :=
  (stieltjesNumPoly e k : PowerSeries R) *
    PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1

theorem stieltjesConvPS_def (e : ℕ → R) (k : ℕ) :
    stieltjesConvPS e k =
      (stieltjesNumPoly e k : PowerSeries R) *
        PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 := by
  rfl

/-- Multiplying the `k`-th convergent power series by $B_k(X)$ recovers $A_k(X)$. -/
theorem stieltjesDenPoly_mul_stieltjesConvPS (e : ℕ → R) (k : ℕ) :
    (stieltjesDenPoly e k : PowerSeries R) * stieltjesConvPS e k =
      (stieltjesNumPoly e k : PowerSeries R) := by
  rw [stieltjesConvPS_def]
  calc
    (stieltjesDenPoly e k : PowerSeries R) *
      ((stieltjesNumPoly e k : PowerSeries R) *
        PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1)
      = (stieltjesNumPoly e k : PowerSeries R) *
          ((stieltjesDenPoly e k : PowerSeries R) *
            PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1) := by ring
    _ = (stieltjesNumPoly e k : PowerSeries R) := by
          rw [stieltjesDenPoly_mul_invOfUnit, mul_one]

private theorem stieltjesConvPS_succ_sub (e : ℕ → R) (k : ℕ) :
    stieltjesConvPS e (k + 1) - stieltjesConvPS e k =
      PowerSeries.X ^ k *
        (PowerSeries.C (∏ j ∈ Finset.range (k + 1), e j) *
          (PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 *
            PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1)) := by
  have hBk := stieltjesDenPoly_mul_invOfUnit e k
  have hBk1 := stieltjesDenPoly_mul_invOfUnit e (k + 1)
  have hEW :
      (stieltjesNumPoly e (k + 1) : PowerSeries R) * (stieltjesDenPoly e k : PowerSeries R) -
        (stieltjesNumPoly e k : PowerSeries R) * (stieltjesDenPoly e (k + 1) : PowerSeries R) =
        PowerSeries.C (∏ j ∈ Finset.range (k + 1), e j) * PowerSeries.X ^ k := by
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R)) (stieltjes_euler_wallis e k)
    simpa only [map_sub, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X] using h
  rw [stieltjesConvPS_def, stieltjesConvPS_def]
  calc
    (stieltjesNumPoly e (k + 1) : PowerSeries R) *
        PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1 -
      (stieltjesNumPoly e k : PowerSeries R) *
        PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1
      = (stieltjesNumPoly e (k + 1) : PowerSeries R) *
          ((stieltjesDenPoly e k : PowerSeries R) *
            PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1) *
          PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1 -
        (stieltjesNumPoly e k : PowerSeries R) *
          ((stieltjesDenPoly e (k + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1) *
          PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 := by
            rw [hBk, hBk1, mul_one, mul_one]
    _ = ((stieltjesNumPoly e (k + 1) : PowerSeries R) * (stieltjesDenPoly e k : PowerSeries R) -
          (stieltjesNumPoly e k : PowerSeries R) * (stieltjesDenPoly e (k + 1) : PowerSeries R)) *
        (PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 *
          PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1) := by ring
    _ = PowerSeries.X ^ k *
        (PowerSeries.C (∏ j ∈ Finset.range (k + 1), e j) *
          (PowerSeries.invOfUnit (stieltjesDenPoly e k : PowerSeries R) 1 *
            PowerSeries.invOfUnit (stieltjesDenPoly e (k + 1) : PowerSeries R) 1)) := by
            rw [hEW]; ring

/-- Consecutive convergent power series agree in all degrees `n < k`. -/
theorem stieltjesConvPS_sub_coeff_eq_zero (e : ℕ → R) (k n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (stieltjesConvPS e (k + 1) - stieltjesConvPS e k) = 0 := by
  rw [stieltjesConvPS_succ_sub]
  exact coeff_X_pow_mul_lt k n _ hn

/-- The leading discrepancy between consecutive convergent power series in degree `k` is
$\prod_{j=0}^{k} e_j$. -/
theorem stieltjesConvPS_sub_coeff_self (e : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (stieltjesConvPS e (k + 1) - stieltjesConvPS e k) =
      ∏ j ∈ Finset.range (k + 1), e j := by
  rw [stieltjesConvPS_succ_sub, coeff_X_pow_mul_self]
  simp [PowerSeries.constantCoeff_invOfUnit]

private theorem coeff_stieltjesConvPS_eq_of_lt (e : ℕ → R) (n : ℕ) :
    ∀ k : ℕ, n < k →
      PowerSeries.coeff n (stieltjesConvPS e k) = PowerSeries.coeff n (stieltjesConvPS e (n + 1))
  | 0, hk => absurd hk (Nat.not_lt_zero n)
  | k + 1, hk => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · rfl
    · have hzero := stieltjesConvPS_sub_coeff_eq_zero e k n hlt
      rw [map_sub, sub_eq_zero] at hzero
      rw [hzero, coeff_stieltjesConvPS_eq_of_lt e n k hlt]

/-- The formal power series expansion $F_e(X) \in R\llbracket X \rrbracket$ of the Stieltjes
continued fraction with coefficients `e : ℕ → R`, defined by stabilizing the coefficients of
the rational convergents $A_k / B_k$. -/
noncomputable def stieltjesPowerSeries (e : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (stieltjesConvPS e (n + 1))

theorem stieltjesPowerSeries_def (e : ℕ → R) :
    stieltjesPowerSeries e =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n (stieltjesConvPS e (n + 1)) := by
  rfl

@[simp]
theorem coeff_stieltjesPowerSeries (e : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (stieltjesPowerSeries e) =
      PowerSeries.coeff n (stieltjesConvPS e (n + 1)) :=
  PowerSeries.coeff_mk n _

private theorem coeff_stieltjesPowerSeries_sub_conv_lt (e : ℕ → R) (k n : ℕ) (hn : n < k) :
    PowerSeries.coeff n (stieltjesPowerSeries e - stieltjesConvPS e k) = 0 := by
  rw [map_sub, coeff_stieltjesPowerSeries, coeff_stieltjesConvPS_eq_of_lt e n k hn, sub_self]

private theorem coeff_stieltjesPowerSeries_sub_conv_self (e : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (stieltjesPowerSeries e - stieltjesConvPS e k) =
      ∏ j ∈ Finset.range (k + 1), e j := by
  rw [map_sub, coeff_stieltjesPowerSeries, ← map_sub]
  exact stieltjesConvPS_sub_coeff_self e k

/-- Padé approximation order identity (vanishing part): for every `n < k`, the `n`-th
coefficient of $B_k(X) F_e(X) - A_k(X)$ vanishes. -/
theorem stieltjesPowerSeries_pade_lt (e : ℕ → R) (k n : ℕ) (hn : n < k) :
    PowerSeries.coeff n
      ((stieltjesDenPoly e k : PowerSeries R) * stieltjesPowerSeries e -
        (stieltjesNumPoly e k : PowerSeries R)) = 0 := by
  have hfac :
      (stieltjesDenPoly e k : PowerSeries R) * stieltjesPowerSeries e -
        (stieltjesNumPoly e k : PowerSeries R) =
        (stieltjesDenPoly e k : PowerSeries R) *
          (stieltjesPowerSeries e - stieltjesConvPS e k) := by
    rw [mul_sub, stieltjesDenPoly_mul_stieltjesConvPS]
  rw [hfac, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [coeff_stieltjesPowerSeries_sub_conv_lt e k p.2 (by omega), mul_zero]

/-- Padé approximation order identity (leading error term): the `k`-th coefficient of
$B_k(X) F_e(X) - A_k(X)$ equals $\prod_{j=0}^{k} e_j$. -/
theorem stieltjesPowerSeries_pade_self (e : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k
      ((stieltjesDenPoly e k : PowerSeries R) * stieltjesPowerSeries e -
        (stieltjesNumPoly e k : PowerSeries R)) =
      ∏ j ∈ Finset.range (k + 1), e j := by
  have hfac :
      (stieltjesDenPoly e k : PowerSeries R) * stieltjesPowerSeries e -
        (stieltjesNumPoly e k : PowerSeries R) =
        (stieltjesDenPoly e k : PowerSeries R) *
          (stieltjesPowerSeries e - stieltjesConvPS e k) := by
    rw [mul_sub, stieltjesDenPoly_mul_stieltjesConvPS]
  rw [hfac, PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [Polynomial.coeff_coe, stieltjesDenPoly_coeff_zero, one_mul,
      coeff_stieltjesPowerSeries_sub_conv_self]
  · intro p hp hne
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 < k := by
      rcases eq_or_lt_of_le (show p.2 ≤ k by omega) with h2 | h2
      · exact absurd (Prod.ext (by omega) h2) hne
      · exact h2
    rw [coeff_stieltjesPowerSeries_sub_conv_lt e k p.2 hp2, mul_zero]
  · intro hk
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hk

end PowerSeriesExpansion

section ForwardHankel

variable {R : Type*} [CommRing R]

private theorem sum_denPoly_mul_coeff_eq (e : ℕ → R) (d s m : ℕ) (i : Fin (m + 1))
    (hdeg : ∀ t : ℕ, i.val + 1 ≤ t → (stieltjesDenPoly e d).coeff t = 0) :
    ∑ r : Fin (m + 1),
        (if r.val ≤ i.val then (stieltjesDenPoly e d).coeff (i.val - r.val) else 0) *
          PowerSeries.coeff (r.val + s) (stieltjesPowerSeries e) =
      PowerSeries.coeff (i.val + s)
        ((stieltjesDenPoly e d : PowerSeries R) * stieltjesPowerSeries e) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (stieltjesDenPoly e d : PowerSeries R) *
      PowerSeries.coeff b (stieltjesPowerSeries e))]
  have htrunc :
      ∑ t ∈ Finset.range (i.val + s + 1),
          PowerSeries.coeff t (stieltjesDenPoly e d : PowerSeries R) *
            PowerSeries.coeff (i.val + s - t) (stieltjesPowerSeries e) =
        ∑ t ∈ Finset.range (i.val + 1),
          (stieltjesDenPoly e d).coeff t *
            PowerSeries.coeff (i.val + s - t) (stieltjesPowerSeries e) := by
    simp_rw [Polynomial.coeff_coe]
    symm
    refine Finset.sum_subset (Finset.range_mono (show i.val + 1 ≤ i.val + s + 1 by omega)) ?_
    intro t _ ht
    simp only [Finset.mem_range, not_lt] at ht
    rw [hdeg t ht, zero_mul]
  rw [htrunc]
  have hfin :
      ∑ r : Fin (m + 1),
          (if r.val ≤ i.val then (stieltjesDenPoly e d).coeff (i.val - r.val) else 0) *
            PowerSeries.coeff (r.val + s) (stieltjesPowerSeries e) =
        ∑ r ∈ Finset.range (i.val + 1),
          (stieltjesDenPoly e d).coeff (i.val - r) *
            PowerSeries.coeff (r + s) (stieltjesPowerSeries e) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ (if r ≤ i.val then (stieltjesDenPoly e d).coeff (i.val - r) else 0) *
        PowerSeries.coeff (r + s) (stieltjesPowerSeries e))]
    rw [← Finset.sum_subset (Finset.range_mono (show i.val + 1 ≤ m + 1 by omega))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp [hle]
    · intro r _ hr
      have hgt : ¬ r ≤ i.val := by
        simp only [Finset.mem_range] at hr
        omega
      simp [hgt]
  rw [hfin]
  refine Finset.sum_nbij (fun r ↦ i.val - r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    dsimp only at h
    omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    refine ⟨i.val - t, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro r hr
    simp only [Finset.mem_range] at hr
    have h2 : i.val + s - (i.val - r) = r + s := by omega
    rw [h2]

private theorem hankelDet_shifted_stieltjesPowerSeries (e : ℕ → R) (s m : ℕ) (hs : s ≤ 1) :
    Matrix.det
        (Matrix.of fun i j : Fin (m + 1) ↦
          PowerSeries.coeff (i.val + j.val + s) (stieltjesPowerSeries e)) =
      ∏ i ∈ Finset.range (m + 1), ∏ k ∈ Finset.range (2 * i + s + 1), e k := by
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ PowerSeries.coeff (i.val + j.val + s) (stieltjesPowerSeries e)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i r ↦
      if r.val ≤ i.val then (stieltjesDenPoly e (2 * i.val + s)).coeff (i.val - r.val) else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i r hir
    change i < r at hir
    have hnot : ¬ r ≤ i := not_le_of_gt hir
    simp [L, hnot]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  have hLH_entry : ∀ i j : Fin (m + 1),
      (L * H) i j =
        PowerSeries.coeff (i.val + j.val + s)
          ((stieltjesDenPoly e (2 * i.val + s) : PowerSeries R) * stieltjesPowerSeries e) := by
    intro i j
    simp only [Matrix.mul_apply, L, H, Matrix.of_apply]
    have hEq : i.val + (j.val + s) = i.val + j.val + s := by omega
    rw [← hEq]
    simpa [add_assoc] using sum_denPoly_mul_coeff_eq e (2 * i.val + s) (j.val + s) m i
      (fun t ht ↦ stieltjesDenPoly_coeff_eq_zero e (2 * i.val + s) t (by omega))
  have hLH_tri : (L * H).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [hLH_entry]
    have hnum : (stieltjesNumPoly e (2 * i.val + s)).coeff (i.val + j.val + s) = 0 :=
      stieltjesNumPoly_coeff_eq_zero e (2 * i.val + s) (i.val + j.val + s) (by omega)
    have hpade := stieltjesPowerSeries_pade_lt e (2 * i.val + s) (i.val + j.val + s) (by omega)
    rw [map_sub, Polynomial.coeff_coe, hnum, sub_zero] at hpade
    exact hpade
  have hLH_diag : ∀ i : Fin (m + 1),
      (L * H) i i = ∏ k ∈ Finset.range (2 * i.val + s + 1), e k := by
    intro i
    rw [hLH_entry]
    have h2i : i.val + i.val + s = 2 * i.val + s := by omega
    rw [h2i]
    have hnum : (stieltjesNumPoly e (2 * i.val + s)).coeff (2 * i.val + s) = 0 :=
      stieltjesNumPoly_coeff_eq_zero e (2 * i.val + s) (2 * i.val + s) (by omega)
    have hpade := stieltjesPowerSeries_pade_self e (2 * i.val + s)
    rw [map_sub, Polynomial.coeff_coe, hnum, sub_zero] at hpade
    exact hpade
  have hdet : H.det = (L * H).det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  change H.det = _
  rw [hdet, Matrix.det_of_isUpperTriangular hLH_tri]
  simp_rw [hLH_diag]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ ∏ k ∈ Finset.range (2 * i + s + 1), e k)]

/-- Forward even Hankel determinant formula for the power series expansion of an `S`-fraction:
$\alpha_{2m}(F_e) = \prod_{i=0}^{m} \prod_{k=0}^{2i} e_k$. -/
theorem hankelDetEven_stieltjesPowerSeries (e : ℕ → R) (m : ℕ) :
    hankelDetEven (fun n ↦ PowerSeries.coeff n (stieltjesPowerSeries e)) m =
      ∏ i ∈ Finset.range (m + 1), ∏ k ∈ Finset.range (2 * i + 1), e k := by
  simpa [hankelDetEven_def] using hankelDet_shifted_stieltjesPowerSeries e 0 m (by omega)

/-- Forward odd Hankel determinant formula for the power series expansion of an `S`-fraction:
$\alpha_{2m+1}(F_e) = \prod_{i=0}^{m} \prod_{k=0}^{2i+1} e_k$. -/
theorem hankelDetOdd_stieltjesPowerSeries (e : ℕ → R) (m : ℕ) :
    hankelDetOdd (fun n ↦ PowerSeries.coeff n (stieltjesPowerSeries e)) m =
      ∏ i ∈ Finset.range (m + 1), ∏ k ∈ Finset.range (2 * i + 2), e k := by
  simpa [hankelDetOdd_def] using hankelDet_shifted_stieltjesPowerSeries e 1 m (by omega)

/-- Two-step multiplicative recurrence for the interleaved Hankel determinants of
`stieltjesPowerSeries e`: $\alpha_{k+2}(F_e) = \alpha_k(F_e) \prod_{j=0}^{k+2} e_j$. -/
theorem hankelDet_stieltjesPowerSeries_add_two (e : ℕ → R) (k : ℕ) :
    hankelDet (fun n ↦ PowerSeries.coeff n (stieltjesPowerSeries e)) (k + 2) =
      hankelDet (fun n ↦ PowerSeries.coeff n (stieltjesPowerSeries e)) k *
        ∏ j ∈ Finset.range (k + 3), e j := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hEq : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [hEq, hankelDet_two_mul, hankelDet_two_mul, hankelDetEven_stieltjesPowerSeries,
      hankelDetEven_stieltjesPowerSeries, Finset.prod_range_succ]
    congr 2
  · have hEq : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [hEq, hankelDet_two_mul_add_one, hankelDet_two_mul_add_one,
      hankelDetOdd_stieltjesPowerSeries, hankelDetOdd_stieltjesPowerSeries,
      Finset.prod_range_succ]
    congr 2

/-- The constant sequence `e ≡ 1` produces a power series (the Catalan generating function)
whose Hankel determinants all equal `1`. -/
theorem hankelDet_stieltjesPowerSeries_one (n : ℕ) :
    hankelDet (fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries (fun _ ↦ (1 : R)))) n = 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [hankelDet_two_mul, hankelDetEven_stieltjesPowerSeries]
    simp
  · rw [hankelDet_two_mul_add_one, hankelDetOdd_stieltjesPowerSeries]
    simp

end ForwardHankel

section MuirRogersTheorem

variable {K : Type*} [Field K]

private theorem det_sub_det_of_eq_except_last {R : Type*} [CommRing R] {m : ℕ}
    (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i j : Fin (m + 1), (i ≠ Fin.last m ∨ j ≠ Fin.last m) → M i j = N i j) :
    M.det - N.det =
      (M (Fin.last m) (Fin.last m) - N (Fin.last m) (Fin.last m)) *
        (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last m), Matrix.det_succ_row N (Fin.last m),
    ← Finset.sum_sub_distrib]
  have hsub : ∀ j : Fin (m + 1),
      M.submatrix (Fin.last m).succAbove j.succAbove =
        N.submatrix (Fin.last m).succAbove j.succAbove := by
    intro j
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    exact h a.castSucc (j.succAbove b) (Or.inl (Fin.castSucc_ne_last a))
  rw [Finset.sum_eq_single (Fin.last m)]
  · have heven : Even ((Fin.last m : ℕ) + (Fin.last m : ℕ)) := ⟨m, by simp⟩
    have hsub_last :
        M.submatrix Fin.castSucc Fin.castSucc = N.submatrix Fin.castSucc Fin.castSucc := by
      simpa [Fin.succAbove_last] using hsub (Fin.last m)
    simp only [Fin.succAbove_last, heven.neg_one_pow, one_mul, hsub_last]
    ring
  · intro j _ hj
    rw [hsub j, h (Fin.last m) j (Or.inr hj), sub_self]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem coeff_eq_of_hankel_shifted {d c : ℕ → K} {s m : ℕ}
    (hdet :
      Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ d (i.val + j.val + s)) =
        Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ c (i.val + j.val + s)))
    (hsub_ne : Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + s)) ≠ 0)
    (ih : ∀ r < 2 * (m + 1) + s, d r = c r) :
    d (2 * (m + 1) + s) = c (2 * (m + 1) + s) := by
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K := Matrix.of fun i j ↦ d (i.val + j.val + s)
  let N : Matrix (Fin (m + 2)) (Fin (m + 2)) K := Matrix.of fun i j ↦ c (i.val + j.val + s)
  have hagree : ∀ i j : Fin (m + 2),
      (i ≠ Fin.last (m + 1) ∨ j ≠ Fin.last (m + 1)) → M i j = N i j := by
    intro i j hij
    simp only [M, N, Matrix.of_apply]
    apply ih
    rcases hij with hi | hj
    · have hi' : i.val < m + 1 :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
      have hj' : j.val ≤ m + 1 := Nat.lt_succ_iff.mp j.isLt
      omega
    · have hi' : i.val ≤ m + 1 := Nat.lt_succ_iff.mp i.isLt
      have hj' : j.val < m + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
      omega
  have hdiff := det_sub_det_of_eq_except_last M N hagree
  change M.det = N.det at hdet
  rw [hdet, sub_self] at hdiff
  have hsub : M.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + s) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.val_castSucc, M, Matrix.of_apply]
    exact ih (i.val + j.val + s) (by omega)
  rw [hsub] at hdiff
  have hlast : M (Fin.last (m + 1)) (Fin.last (m + 1)) -
      N (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h0 | h0
    · exact h0
    · exact absurd h0 hsub_ne
  simp only [M, N, Matrix.of_apply, Fin.val_last, sub_eq_zero] at hlast
  rwa [show m + 1 + (m + 1) + s = 2 * (m + 1) + s by omega] at hlast

/-- **Muir–Rogers theorem**: if every Hankel determinant `hankelDet c n` of a sequence
`c : ℕ → K` over a field `K` is nonzero, then the formal `S`-fraction power series with
Muir–Rogers coefficients `muirRogersCoeff c` equals `PowerSeries.mk c`. -/
theorem stieltjesPowerSeries_muirRogersCoeff (c : ℕ → K) (hc : ∀ n, hankelDet c n ≠ 0) :
    stieltjesPowerSeries (muirRogersCoeff c) = PowerSeries.mk c := by
  let e : ℕ → K := muirRogersCoeff c
  let d : ℕ → K := fun n ↦ PowerSeries.coeff n (stieltjesPowerSeries e)
  suffices hcoeff : ∀ n, d n = c n by
    ext n
    simpa [d, e] using hcoeff n
  intro n
  refine Nat.strongRecOn n fun n ih ↦ ?_
  match n with
  | 0 =>
    simpa [d, e] using hankelDetEven_stieltjesPowerSeries e 0
  | 1 =>
    have h1 := hankelDetOdd_stieltjesPowerSeries e 0
    have hc0 : c 0 ≠ 0 := by simpa using hc 0
    simp only [hankelDetOdd_zero, Finset.prod_range_succ, Nat.mul_zero, Nat.zero_add] at h1
    simpa [d, e, mul_div_cancel₀ _ hc0] using h1
  | n + 2 =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hdet :
          Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ d (i.val + j.val + 0)) =
            Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ c (i.val + j.val + 0)) := by
        simpa [hankelDetEven_def, d, e] using
          (hankelDetEven_stieltjesPowerSeries e (m + 1)).trans
            (prod_prod_muirRogersCoeff_even c hc (m + 1))
      have hsub_ne : Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + 0)) ≠ 0 := by
        simpa [hankelDetEven_def, hankelDet_two_mul] using hc (2 * m)
      have hres := coeff_eq_of_hankel_shifted hdet hsub_ne (fun r hr ↦ ih r (by omega))
      simpa [show 2 * (m + 1) + 0 = 2 * m + 2 by omega] using hres
    · have hdet :
          Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ d (i.val + j.val + 1)) =
            Matrix.det (Matrix.of fun i j : Fin (m + 2) ↦ c (i.val + j.val + 1)) := by
        simpa [hankelDetOdd_def, d, e] using
          (hankelDetOdd_stieltjesPowerSeries e (m + 1)).trans
            (prod_prod_muirRogersCoeff_odd c hc (m + 1))
      have hsub_ne : Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦ c (i.val + j.val + 1)) ≠ 0 := by
        simpa [hankelDetOdd_def, hankelDet_two_mul_add_one] using hc (2 * m + 1)
      have hres := coeff_eq_of_hankel_shifted hdet hsub_ne (fun r hr ↦ ih r (by omega))
      simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hres

/-- If every `S`-fraction coefficient `e n` is nonzero over a field `K`, then every Hankel
determinant of the formal power series `stieltjesPowerSeries e` is nonzero. -/
theorem hankelDet_stieltjesPowerSeries_ne_zero (e : ℕ → K) (he : ∀ n, e n ≠ 0) (n : ℕ) :
    hankelDet (fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries e)) n ≠ 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [hankelDet_two_mul, hankelDetEven_stieltjesPowerSeries]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ he k
  · rw [hankelDet_two_mul_add_one, hankelDetOdd_stieltjesPowerSeries]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ he k

/-- Uniqueness of the `S`-fraction representation: if `e : ℕ → K` is everywhere nonzero over
a field `K`, then applying `muirRogersCoeff` to the coefficients of `stieltjesPowerSeries e`
recovers `e`. -/
theorem muirRogersCoeff_stieltjesPowerSeries (e : ℕ → K) (he : ∀ n, e n ≠ 0) :
    ∀ n : ℕ,
      muirRogersCoeff (fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries e)) n = e n
  | 0 => by
    simpa using hankelDetEven_stieltjesPowerSeries e 0
  | 1 => by
    have h0 : PowerSeries.coeff 0 (stieltjesPowerSeries e) = e 0 := by
      simpa using hankelDetEven_stieltjesPowerSeries e 0
    have h1 : PowerSeries.coeff 1 (stieltjesPowerSeries e) = e 0 * e 1 := by
      simpa [Finset.prod_range_succ] using hankelDetOdd_stieltjesPowerSeries e 0
    rw [muirRogersCoeff_one, h0, h1, mul_div_cancel_left₀ _ (he 0)]
  | 2 => by
    let c : ℕ → K := fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries e)
    have h0 : hankelDet c 0 = e 0 := by
      simpa [c] using hankelDetEven_stieltjesPowerSeries e 0
    have h1 : hankelDet c 1 = e 0 * e 1 := by
      simpa [c, Finset.prod_range_succ] using hankelDetOdd_stieltjesPowerSeries e 0
    have h2 : hankelDet c 2 = e 0 * (e 0 * e 1 * e 2) := by
      have h := hankelDet_stieltjesPowerSeries_add_two e 0
      change hankelDet c 2 = hankelDet c 0 * ∏ j ∈ Finset.range 3, e j at h
      rw [h, h0, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    change muirRogersCoeff c 2 = e 2
    rw [muirRogersCoeff_two, ← hankelDet_two c, ← hankelDet_one c, ← hankelDet_zero c, h0, h1, h2]
    have he0 : e 0 ≠ 0 := he 0
    have he1 : e 1 ≠ 0 := he 1
    field_simp [he0, he1]
  | n + 3 => by
    let c : ℕ → K := fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries e)
    have hrec1 : hankelDet c (n + 3) = hankelDet c (n + 1) * ∏ j ∈ Finset.range (n + 4), e j :=
      hankelDet_stieltjesPowerSeries_add_two e (n + 1)
    have hrec0 : hankelDet c (n + 2) = hankelDet c n * ∏ j ∈ Finset.range (n + 3), e j :=
      hankelDet_stieltjesPowerSeries_add_two e n
    have hne0 : hankelDet c n ≠ 0 := hankelDet_stieltjesPowerSeries_ne_zero e he n
    have hne1 : hankelDet c (n + 1) ≠ 0 := hankelDet_stieltjesPowerSeries_ne_zero e he (n + 1)
    have hprod : ∏ j ∈ Finset.range (n + 3), e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ he j
    change muirRogersCoeff c (n + 3) = e (n + 3)
    rw [muirRogersCoeff_add_three, hrec1, hrec0, Finset.prod_range_succ]
    field_simp [hne0, hne1, hprod]

/-- Non-vacuity witness over `ℚ`: the Catalan coefficient sequence satisfies
`∀ n, hankelDet c n ≠ 0` (indeed `hankelDet c n = 1`), is recovered by
`stieltjesPowerSeries (muirRogersCoeff c)`, and has initial terms `c 0 = 1`, `c 1 = 1`,
`c 2 = 2`. -/
theorem exists_rat_seq_hankelDet_ne_zero :
    ∃ c : ℕ → ℚ,
      (∀ n, hankelDet c n ≠ 0) ∧
      stieltjesPowerSeries (muirRogersCoeff c) = PowerSeries.mk c ∧
      c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 2 := by
  let c : ℕ → ℚ := fun r ↦ PowerSeries.coeff r (stieltjesPowerSeries (fun _ ↦ (1 : ℚ)))
  have hc : ∀ n, hankelDet c n ≠ 0 := fun n ↦ by
    rw [hankelDet_stieltjesPowerSeries_one (R := ℚ) n]
    exact one_ne_zero
  have hc0 : c 0 = 1 := by
    simpa [c] using hankelDet_stieltjesPowerSeries_one (R := ℚ) 0
  have hc1 : c 1 = 1 := by
    simpa [c] using hankelDet_stieltjesPowerSeries_one (R := ℚ) 1
  have hc2 : c 2 = 2 := by
    have h2 : c 0 * c 2 - c 1 * c 1 = 1 := by
      simpa [c] using hankelDet_stieltjesPowerSeries_one (R := ℚ) 2
    rw [hc0, hc1] at h2
    linarith
  exact ⟨c, hc, stieltjesPowerSeries_muirRogersCoeff c hc, hc0, hc1, hc2⟩

end MuirRogersTheorem

end GenContFract
