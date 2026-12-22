module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Frobenius–Euler Numbers, Polynomials, and Twisted Difference Operators

Under standard Lean axioms, for a parameter $u \neq 1$ in a field $F$, the Frobenius–Euler numbers
$H_n(u) \in F$ and Frobenius–Euler polynomials $H_n(u, X) \in F[X]$ generalize the classical Euler
numbers and polynomials (recovered over $\mathbb{Q}$ at $u = -1$) by replacing the alternating sum
equation $E_n(X + 1) + E_n(X) = 2 X^n$ with the twisted difference equation
$$H_n(u, X + 1) - u H_n(u, X) = (1 - u) X^n.$$
Because the recursive and polynomial definitions involve dividing only by $u - 1$ (and never by
nonzero natural numbers), the entire algebraic theory works over an arbitrary field $F$ of any
characteristic whenever $u \neq 1$.

This module develops the foundational algebraic theory of the twisted difference operator,
Frobenius–Euler numbers and polynomials, alternating $q$-power sums, geometric power-sum
telescoping identities, and the Shiratani–Yamamoto multiplication theorem:
* the $R$-linear twisted difference operator `PaperLib.Polynomial.frobeniusEulerDiff` sending
  $P(X) \mapsto P(X + 1) - u P(X)$, its exact degree and leading-coefficient preservation over any
  field for $u \neq 1$, injectivity for $u \neq 1$, and non-injectivity at $u = 1$;
* Frobenius–Euler numbers `PaperLib.frobeniusEuler` ($H_n(u)$) and polynomials
  `PaperLib.Polynomial.frobeniusEuler` ($H_n(u, X)$) over an arbitrary field, with explicit
  low-degree formulas, field-homomorphism invariance, monicity, and exact degree;
* the defining twisted difference equation, uniqueness characterization via injectivity of
  `PaperLib.Polynomial.frobeniusEulerDiff`, Appell binomial addition, formal differentiation,
  reflection symmetry $H_n(u^{-1}, 1 - X) = (-1)^n H_n(u, X)$, and specialization at $u = -1$ in
  $\mathbb{Q}[X]$ to `Polynomial.euler`;
* alternating $q$-power sums `PaperLib.alternatingQPowerSum`, geometric power-sum evaluations in
  terms of Frobenius–Euler polynomials (including odd and even fermionic specializations at
  $u = -q^{-1}$), and the Shiratani–Yamamoto multiplication theorem together with its odd-scale
  specialization at $u = -q^{-1}$.

## Main definitions

Inside `namespace PaperLib`:

- `Polynomial.frobeniusEulerDiff`: $R$-linear twisted difference operator
  $P(X) \mapsto P(X + 1) - u P(X)$ on $R[X]$
- `frobeniusEuler`, `Polynomial.frobeniusEuler`: Frobenius–Euler numbers $H_n(u) \in F$ and
  polynomials $H_n(u, X) \in F[X]$ over a field $F$
- `alternatingQPowerSum`: alternating $q$-power sums
  $S_{k, q}(n) = \sum_{l=0}^n (-1)^l q^l l^k$ over a commutative ring

## Main results

Inside `namespace PaperLib`:

- `Polynomial.frobeniusEulerDiff_injective`, `Polynomial.not_injective_frobeniusEulerDiff_one`:
  injectivity of the twisted difference operator over a field for $u \neq 1$ and failure at $u = 1$
- `Polynomial.frobeniusEuler_comp_X_add_one_sub`,
  `Polynomial.eq_frobeniusEuler_of_comp_X_add_one_sub`: defining twisted difference equation and
  uniqueness of Frobenius–Euler polynomials for $u \neq 1$
- `Polynomial.frobeniusEuler_comp_X_add_C`, `Polynomial.derivative_frobeniusEuler_succ`,
  `Polynomial.frobeniusEuler_inv_comp_one_sub_X`, `Polynomial.frobeniusEuler_neg_one`: Appell
  addition, formal derivative, reflection symmetry, and classical Euler specialization
- `Polynomial.one_sub_mul_sum_pow_mul_pow`, `Polynomial.frobeniusEuler_comp_natCast_mul_X`,
  `Polynomial.qInt_neg_mul_eval_frobeniusEuler_odd`: geometric power-sum telescoping and
  Shiratani–Yamamoto multiplication identities

## References

- L. Carlitz, *Eulerian Numbers and Polynomials*, Mathematics Magazine 32 (1959), no. 5, 247–260,
  doi:10.1080/19300980.1959.12467624.
- T. Kim, *Some identities on the $q$-Euler polynomials of higher order and $q$-Stirling numbers by
  the fermionic $p$-adic integral on $\mathbb{Z}_p$*, Russian J. Math. Phys. 16 (2009), no. 4,
  484–491, doi:10.1134/s1061920809040037.
- T. Kim, *Symmetry of power sum polynomials and multivariate fermionic $p$-adic invariant integral
  on $\mathbb{Z}_p$*, Russian J. Math. Phys. 16 (2009), no. 1, 93–96,
  doi:10.1134/s1061920809010063.
- T. Kim, *An identity of the symmetry for the Frobenius-Euler polynomials associated with the
  Fermionic $p$-adic invariant $q$-integrals on $\mathbb{Z}_p$*, Rocky Mountain J. Math. 41 (2011),
  no. 1, 239–247, doi:10.1216/rmj-2011-41-1-239.
- T. Kim, *Identities involving Frobenius–Euler polynomials arising from non-linear differential
  equations*, J. Number Theory 132 (2012), no. 12, 2854–2865, doi:10.1016/j.jnt.2012.05.033.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Springer US, 1977,
  ISBN 9781468400496, doi:10.1007/978-1-4684-0047-2.
- K. Shiratani and S. Yamamoto, *On a $p$-adic interpolation function for the Euler numbers and its
  derivatives*, Mem. Fac. Sci. Kyushu Univ. Ser. A 39 (1985), no. 1, 113–125,
  doi:10.2206/kyushumfs.39.113.
-/

public section

namespace PaperLib

/-! ### Twisted difference operator -/

namespace Polynomial

open _root_.Polynomial

section FrobeniusEulerDiffRing

variable {R : Type*} [CommRing R]

/-- The $R$-linear twisted difference operator $\Delta_u : R[X] \to R[X]$ sending a polynomial
$P(X)$ to $P(X + 1) - u P(X)$ over a commutative ring $R$. -/
@[expose] noncomputable def frobeniusEulerDiff (u : R) : R[X] →ₗ[R] R[X] where
  toFun P := P.comp (X + 1) - C u * P
  map_add' P Q := by rw [add_comp, mul_add]; abel
  map_smul' c P := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, _root_.RingHom.id_apply]; ring

/-- Function-level unfolding of `PaperLib.Polynomial.frobeniusEulerDiff`. -/
theorem frobeniusEulerDiff_def (u : R) :
    (frobeniusEulerDiff u : R[X] → R[X]) = fun P ↦ P.comp (X + 1) - C u * P := rfl

/-- Applying `PaperLib.Polynomial.frobeniusEulerDiff u` to $P \in R[X]$ yields
$P(X + 1) - C(u) P(X)$. -/
@[grind =]
theorem frobeniusEulerDiff_apply (u : R) (P : R[X]) :
    frobeniusEulerDiff u P = P.comp (X + 1) - C u * P := rfl

/-- Evaluating `PaperLib.Polynomial.frobeniusEulerDiff u` on a constant polynomial $C(c)$ gives
$C((1 - u) c)$. -/
@[simp, grind =]
theorem frobeniusEulerDiff_C (u c : R) : frobeniusEulerDiff u (C c) = C ((1 - u) * c) := by
  rw [frobeniusEulerDiff_apply, C_comp, ← C_mul, ← C_sub]; congr 1; ring

/-- Evaluating `PaperLib.Polynomial.frobeniusEulerDiff u` on $1 \in R[X]$ gives $C(1 - u)$. -/
@[simp, grind =]
theorem frobeniusEulerDiff_one (u : R) : frobeniusEulerDiff u 1 = C (1 - u) := by
  rw [← C_1, frobeniusEulerDiff_C, mul_one]

/-- Evaluating `PaperLib.Polynomial.frobeniusEulerDiff u` on $X \in R[X]$ gives
$C(1 - u) X + 1$. -/
theorem frobeniusEulerDiff_X (u : R) : frobeniusEulerDiff u X = C (1 - u) * X + 1 := by
  rw [frobeniusEulerDiff_apply, X_comp, C_sub, C_1]; ring

end FrobeniusEulerDiffRing

section FrobeniusEulerDiffField

variable {F : Type*} [Field F]

private lemma coeff_frobeniusEulerDiff_natDegree (u : F) (P : F[X]) :
    (frobeniusEulerDiff u P).coeff P.natDegree = (1 - u) * P.leadingCoeff := by
  have hX1_deg : (X + 1 : F[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_add_C (1 : F)
  have hX1_lc : (X + 1 : F[X]).leadingCoeff = 1 := by
    simpa only [C_1] using (monic_X_add_C (1 : F)).leadingCoeff
  have hcomp_deg : (P.comp (X + 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, hX1_deg, mul_one]
  have hcomp_lc : (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hX1_deg]; exact one_ne_zero), hX1_lc, one_pow, mul_one]
  have hcomp_coeff : (P.comp (X + 1)).coeff P.natDegree = P.leadingCoeff := by
    rw [← hcomp_lc, leadingCoeff, hcomp_deg]
  rw [frobeniusEulerDiff_apply, coeff_sub, hcomp_coeff, coeff_C_mul, coeff_natDegree]
  ring

/-- Over a field $F$, for every $u \neq 1$ and nonzero polynomial $P \in F[X]$, the twisted
difference $P(X + 1) - u P(X)$ has the same `natDegree` as $P$. -/
theorem natDegree_frobeniusEulerDiff {u : F} (hu : u ≠ 1) {P : F[X]} (hP : P ≠ 0) :
    (frobeniusEulerDiff u P).natDegree = P.natDegree := by
  have hX1_deg : (X + 1 : F[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_add_C (1 : F)
  have hle : (frobeniusEulerDiff u P).natDegree ≤ P.natDegree := by
    rw [frobeniusEulerDiff_apply]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le u P))
    rw [natDegree_comp, hX1_deg, mul_one]
  have hne : (frobeniusEulerDiff u P).coeff P.natDegree ≠ 0 := by
    rw [coeff_frobeniusEulerDiff_natDegree]
    exact mul_ne_zero (sub_ne_zero.mpr hu.symm) (leadingCoeff_ne_zero.mpr hP)
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- Over a field $F$, for every $u \neq 1$ and nonzero polynomial $P \in F[X]$, the leading
coefficient of $P(X + 1) - u P(X)$ equals $(1 - u)$ times the leading coefficient of $P$. -/
theorem leadingCoeff_frobeniusEulerDiff {u : F} (hu : u ≠ 1) {P : F[X]} (hP : P ≠ 0) :
    (frobeniusEulerDiff u P).leadingCoeff = (1 - u) * P.leadingCoeff := by
  rw [leadingCoeff, natDegree_frobeniusEulerDiff hu hP, coeff_frobeniusEulerDiff_natDegree]

/-- Over a field $F$ with $u \neq 1$, `PaperLib.Polynomial.frobeniusEulerDiff u P` vanishes if and
only if $P = 0$. -/
theorem frobeniusEulerDiff_eq_zero_iff {u : F} (hu : u ≠ 1) {P : F[X]} :
    frobeniusEulerDiff u P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hlc := leadingCoeff_frobeniusEulerDiff hu hP
  rw [h, leadingCoeff_zero] at hlc
  exact mul_ne_zero (sub_ne_zero.mpr hu.symm) (leadingCoeff_ne_zero.mpr hP) hlc.symm

/-- Over a field $F$, the twisted difference operator $P(X) \mapsto P(X + 1) - u P(X)$ is
injective whenever $u \neq 1$. -/
theorem frobeniusEulerDiff_injective {u : F} (hu : u ≠ 1) :
    Function.Injective (frobeniusEulerDiff u) := fun P Q hPQ ↦
  sub_eq_zero.mp <| (frobeniusEulerDiff_eq_zero_iff hu).mp <| by rw [map_sub, hPQ, sub_self]

/-- Sharpness of the hypothesis $u \neq 1$: at $u = 1$, the forward difference operator
$P(X) \mapsto P(X + 1) - P(X)$ over a field $F$ annihilates all constant polynomials and is
therefore not injective. -/
theorem not_injective_frobeniusEulerDiff_one :
    ¬ Function.Injective (frobeniusEulerDiff (1 : F)) := fun hinj ↦
  one_ne_zero <| hinj <| by rw [frobeniusEulerDiff_one, sub_self, C_0, map_zero]

end FrobeniusEulerDiffField

end Polynomial

/-! ### Frobenius–Euler numbers -/

section FrobeniusEulerNumbers

variable {F : Type*} [Field F]

/-- The $n$-th Frobenius–Euler number $H_n(u) \in F$ over a field $F$, defined recursively by
$H_0(u) = 1$ and $H_{n+1}(u) = (u - 1)^{-1} \sum_{k=0}^n \binom{n + 1}{k} H_k(u)$. -/
@[expose] def frobeniusEuler (u : F) : ℕ → F
  | 0 => 1
  | n + 1 => (u - 1)⁻¹ * ∑ k : Fin (n + 1), ((n + 1).choose k.val : F) * frobeniusEuler u k.val

/-- Structural unfolding of `PaperLib.frobeniusEuler` over `Finset.range`. -/
theorem frobeniusEuler_def (u : F) (n : ℕ) :
    frobeniusEuler u n =
      match n with
      | 0 => 1
      | m + 1 =>
        (u - 1)⁻¹ *
          ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * frobeniusEuler u k := by
  cases n with
  | zero => rw [frobeniusEuler]
  | succ m =>
    dsimp only
    rw [frobeniusEuler,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ((m + 1).choose k : F) * frobeniusEuler u k) (m + 1)]

/-- Zeroth Frobenius–Euler number: $H_0(u) = 1$. -/
@[simp, grind =]
theorem frobeniusEuler_zero (u : F) : frobeniusEuler u 0 = 1 := by
  rw [frobeniusEuler]

/-- Recursive formula for $H_{n+1}(u)$ as a sum over `Finset.range (n + 1)`. -/
theorem frobeniusEuler_succ (u : F) (n : ℕ) :
    frobeniusEuler u (n + 1) =
      (u - 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : F) * frobeniusEuler u k := by
  rw [frobeniusEuler,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ((n + 1).choose k : F) * frobeniusEuler u k) (n + 1)]

/-- Umbral binomial recurrence for Frobenius–Euler numbers: for $u \neq 1$ and $n \neq 0$,
$\sum_{k=0}^n \binom{n}{k} H_k(u) = u H_n(u)$. -/
theorem sum_choose_frobeniusEuler_eq_mul {u : F} (hu : u ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : F) * frobeniusEuler u k =
      u * frobeniusEuler u n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hrec := congr_arg ((u - 1) * ·) (frobeniusEuler_succ u m)
  rw [← mul_assoc, mul_inv_cancel₀ hu', one_mul] at hrec
  rw [Finset.sum_range_succ, ← hrec, Nat.choose_self, Nat.cast_one, one_mul]
  ring

/-- Cleared-denominator recurrence for Frobenius–Euler numbers: for $u \neq 1$ and $n \neq 0$,
$(1 - u) H_n(u) = -\sum_{k=0}^{n-1} \binom{n}{k} H_k(u)$. -/
theorem one_sub_mul_frobeniusEuler {u : F} (hu : u ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    (1 - u) * frobeniusEuler u n =
      -∑ k ∈ Finset.range n, (n.choose k : F) * frobeniusEuler u k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hrec := congr_arg ((u - 1) * ·) (frobeniusEuler_succ u m)
  rw [← mul_assoc, mul_inv_cancel₀ hu', one_mul] at hrec
  linear_combination -hrec

/-- Unified umbral recurrence for Frobenius–Euler numbers: for $u \neq 1$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n \binom{n}{k} H_k(u) - u H_n(u) = \delta_{n, 0} (1 - u)$. -/
theorem sum_choose_frobeniusEuler_sub_mul {u : F} (hu : u ≠ 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : F) * frobeniusEuler u k) -
        u * frobeniusEuler u n =
      if n = 0 then 1 - u else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [sum_choose_frobeniusEuler_eq_mul hu (Nat.succ_ne_zero m), sub_self]

/-- Uniqueness of Frobenius–Euler numbers from the umbral recurrence up to index $n$: for
$u \neq 1$, any sequence $g : \mathbb{N} \to F$ satisfying
$\sum_{k=0}^m \binom{m}{k} g(k) - u g(m) = \delta_{m, 0} (1 - u)$ for all $m \le n$ equals
$H_n(u)$. -/
theorem eq_frobeniusEuler_of_umbral {u : F} (hu : u ≠ 1) {n : ℕ} {g : ℕ → F}
    (hg : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range (m + 1), (m.choose k : F) * g k) - u * g m =
        if m = 0 then 1 - u else 0) :
    g n = frobeniusEuler u n := by
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hstrong : ∀ m : ℕ, m ≤ n → g m = frobeniusEuler u m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn
      have hgm := hg m hmn
      have hfm := sum_choose_frobeniusEuler_sub_mul hu m
      cases m with
      | zero =>
        simp only [↓reduceIte, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
          Nat.cast_one, one_mul] at hgm
        rw [frobeniusEuler_zero]
        exact mul_left_cancel₀ hu1 (by linear_combination -hgm)
      | succ r =>
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hgm hfm
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hgm hfm
        have hsum : ∑ k ∈ Finset.range (r + 1), ((r + 1).choose k : F) * g k =
            ∑ k ∈ Finset.range (r + 1), ((r + 1).choose k : F) * frobeniusEuler u k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkr : k < r + 1 := Finset.mem_range.mp hk
            rw [ih k hkr (le_trans (Nat.le_of_lt hkr) hmn)]
        rw [hsum] at hgm
        exact mul_left_cancel₀ hu1 (by linear_combination -(hgm - hfm))
  exact hstrong n le_rfl

/-- First Frobenius–Euler number: $H_1(u) = (u - 1)^{-1}$. -/
@[simp, grind =]
theorem frobeniusEuler_one_right (u : F) : frobeniusEuler u 1 = (u - 1)⁻¹ := by
  simp [frobeniusEuler_succ]

/-- Evaluation of $H_1(-q^{-1}) = -\frac{q}{1 + q}$ for $q \neq 0$ and $1 + q \neq 0$. -/
theorem frobeniusEuler_neg_inv_one_right {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) :
    frobeniusEuler (-q⁻¹) 1 = -q / (1 + q) := by
  rw [frobeniusEuler_one_right, eq_div_iff hq1]
  have h1 : -q⁻¹ - 1 ≠ 0 := fun h ↦ hq1 <| by
    have hmul := congr_arg (q * ·) h
    rw [mul_sub, mul_neg, mul_inv_cancel₀ hq0, mul_one, mul_zero] at hmul
    linear_combination -hmul
  apply mul_left_cancel₀ h1
  rw [← mul_assoc, mul_inv_cancel₀ h1]; field_simp [hq0]; ring

/-- Second Frobenius–Euler number for $u \neq 1$: $H_2(u) = \frac{u + 1}{(u - 1)^2}$. -/
theorem frobeniusEuler_two_right {u : F} (hu : u ≠ 1) :
    frobeniusEuler u 2 = (u + 1) / (u - 1) ^ 2 := by
  have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  rw [frobeniusEuler_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, frobeniusEuler_zero, mul_one,
    Nat.choose_one_right, frobeniusEuler_one_right]
  field_simp [hu']; ring

end FrobeniusEulerNumbers

/-- Every ring homomorphism between fields preserves Frobenius–Euler numbers:
$\varphi(H_n(u)) = H_n(\varphi(u))$. -/
theorem RingHom.map_frobeniusEuler {F L : Type*} [Field F] [Field L] (φ : F →+* L) (u : F)
    (n : ℕ) : φ (frobeniusEuler u n) = frobeniusEuler (φ u) n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [frobeniusEuler_succ, frobeniusEuler_succ, map_mul, map_inv₀, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, map_natCast, ih k (Finset.mem_range.mp hk)]

/-! ### Frobenius–Euler polynomials -/

namespace Polynomial

open _root_.Polynomial

section FrobeniusEulerPolynomials

open Finset

variable {F : Type*} [Field F]

/-- The $n$-th Frobenius–Euler polynomial $H_n(u, X) = \sum_{l=0}^n \binom{n}{l} H_l(u) X^{n-l}$
in $F[X]$ over a field $F$. -/
@[expose] noncomputable def frobeniusEuler (u : F) (n : ℕ) : F[X] :=
  ∑ l ∈ range (n + 1), C ((n.choose l : F) * PaperLib.frobeniusEuler u l) * X ^ (n - l)

/-- Explicit binomial expansion defining `PaperLib.Polynomial.frobeniusEuler`. -/
theorem frobeniusEuler_def (u : F) (n : ℕ) :
    Polynomial.frobeniusEuler u n =
      ∑ l ∈ range (n + 1), C ((n.choose l : F) * PaperLib.frobeniusEuler u l) * X ^ (n - l) :=
  rfl

/-- Coefficient of $X^k$ in $H_n(u, X)$: $\binom{n}{k} H_{n-k}(u)$ for $k \le n$ and $0$ for
$k > n$. -/
theorem coeff_frobeniusEuler (u : F) (n k : ℕ) :
    (Polynomial.frobeniusEuler u n).coeff k =
      if k ≤ n then (n.choose k : F) * PaperLib.frobeniusEuler u (n - k) else 0 := by
  simp_rw [frobeniusEuler_def, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hkn
  · have hmem : n - k ∈ range (n + 1) := mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n - k)]
    · rw [ite_eq_left (by omega), mul_one, Nat.choose_symm hkn]
    · intro l hl hne
      have hln : l < n + 1 := mem_range.mp hl
      rw [ite_eq_right (by omega), mul_zero]
    · intro hnot
      exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ite_eq_right (by omega), mul_zero]

/-- Evaluating $H_n(u, X)$ at $x \in F$ gives $\sum_{l=0}^n \binom{n}{l} H_l(u) x^{n-l}$. -/
@[grind =]
theorem eval_frobeniusEuler (u x : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).eval x =
      ∑ l ∈ range (n + 1), (n.choose l : F) * PaperLib.frobeniusEuler u l * x ^ (n - l) := by
  simp [frobeniusEuler_def, eval_finsetSum]

/-- Evaluating $H_n(u, X)$ at $x \in A$ in any commutative $F$-algebra $A$ gives
$\sum_{l=0}^n \binom{n}{l} H_l(u) x^{n-l}$. -/
theorem aeval_frobeniusEuler {A : Type*} [CommSemiring A] [Algebra F A] (u : F) (x : A)
    (n : ℕ) :
    aeval x (Polynomial.frobeniusEuler u n) =
      ∑ l ∈ range (n + 1),
        (n.choose l : A) * algebraMap F A (PaperLib.frobeniusEuler u l) * x ^ (n - l) := by
  simp [frobeniusEuler_def, map_sum]

/-- Mapping $H_n(u, X)$ along a field homomorphism $\varphi : F \to+* L$ gives
$H_n(\varphi(u), X)$. -/
@[simp, grind =]
theorem map_frobeniusEuler {L : Type*} [Field L] (φ : F →+* L) (u : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).map φ = Polynomial.frobeniusEuler (φ u) n := by
  simp_rw [frobeniusEuler_def, _root_.Polynomial.map_sum, _root_.Polynomial.map_mul, map_C,
    map_mul, map_natCast, PaperLib.RingHom.map_frobeniusEuler, _root_.Polynomial.map_pow, map_X]

/-- Zeroth Frobenius–Euler polynomial: $H_0(u, X) = 1$. -/
@[simp, grind =]
theorem frobeniusEuler_zero_right (u : F) : Polynomial.frobeniusEuler u 0 = 1 := by
  simp [frobeniusEuler_def]

/-- First Frobenius–Euler polynomial: $H_1(u, X) = X + (u - 1)^{-1}$. -/
theorem frobeniusEuler_one_right (u : F) :
    Polynomial.frobeniusEuler u 1 = X + C (u - 1)⁻¹ := by
  rw [frobeniusEuler_def, sum_range_succ, sum_range_one]
  simp

/-- Second Frobenius–Euler polynomial for $u \neq 1$:
$H_2(u, X) = X^2 + \frac{2}{u - 1} X + \frac{u + 1}{(u - 1)^2}$. -/
theorem frobeniusEuler_two_right {u : F} (hu : u ≠ 1) :
    Polynomial.frobeniusEuler u 2 =
      X ^ 2 + C (2 * (u - 1)⁻¹) * X + C ((u + 1) / (u - 1) ^ 2) := by
  rw [frobeniusEuler_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp [PaperLib.frobeniusEuler_two_right hu]

/-- Evaluating $H_n(u, X)$ at $0 \in F$ recovers the Frobenius–Euler number $H_n(u)$. -/
@[simp, grind =]
theorem eval_zero_frobeniusEuler (u : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).eval 0 = PaperLib.frobeniusEuler u n := by
  rw [← coeff_zero_eq_eval_zero, coeff_frobeniusEuler, ite_eq_left (Nat.zero_le n),
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]

/-- Algebra evaluation of $H_n(u, X)$ at $0 \in A$ in a commutative $F$-algebra $A$ gives the
image of $H_n(u)$ in $A$. -/
@[simp, grind =]
theorem aeval_zero_frobeniusEuler {A : Type*} [CommSemiring A] [Algebra F A] (u : F) (n : ℕ) :
    aeval (0 : A) (Polynomial.frobeniusEuler u n) =
      algebraMap F A (PaperLib.frobeniusEuler u n) := by
  rw [← map_zero (algebraMap F A), aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_zero_frobeniusEuler]

/-- Evaluating $H_n(u, X)$ at $1 \in F$ for $u \neq 1$ and $n \neq 0$ gives $u H_n(u)$. -/
theorem eval_one_frobeniusEuler {u : F} (hu : u ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    (Polynomial.frobeniusEuler u n).eval 1 = u * PaperLib.frobeniusEuler u n := by
  rw [eval_frobeniusEuler]
  simp only [one_pow, mul_one]
  exact sum_choose_frobeniusEuler_eq_mul hu hn

/-- The `natDegree` of $H_n(u, X) \in F[X]$ equals $n$. -/
@[simp, grind =]
theorem natDegree_frobeniusEuler (u : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_frobeniusEuler, ite_eq_right (by omega)]
  · rw [coeff_frobeniusEuler, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      PaperLib.frobeniusEuler_zero, mul_one]
    exact one_ne_zero

/-- Every Frobenius–Euler polynomial $H_n(u, X) \in F[X]$ is monic of degree $n$. -/
theorem monic_frobeniusEuler (u : F) (n : ℕ) : (Polynomial.frobeniusEuler u n).Monic := by
  rw [Monic, leadingCoeff, natDegree_frobeniusEuler, coeff_frobeniusEuler, ite_eq_left le_rfl,
    Nat.choose_self, Nat.cast_one, Nat.sub_self, PaperLib.frobeniusEuler_zero, mul_one]

/-- Every Frobenius–Euler polynomial $H_n(u, X) \in F[X]$ is nonzero. -/
theorem frobeniusEuler_ne_zero (u : F) (n : ℕ) : Polynomial.frobeniusEuler u n ≠ 0 :=
  (monic_frobeniusEuler u n).ne_zero

/-! ### Appell addition, difference equation, formal derivative, and reflection -/

/-- General polynomial Appell addition formula for Frobenius–Euler polynomials in $F[X]$: for any
$P, Q \in F[X]$, $H_n(u, P + Q) = \sum_{k=0}^n \binom{n}{k} H_k(u, P) Q^{n-k}$. -/
theorem frobeniusEuler_comp_add (u : F) (P Q : F[X]) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).comp (P + Q) =
      ∑ k ∈ range (n + 1),
        C (n.choose k : F) * (Polynomial.frobeniusEuler u k).comp P * Q ^ (n - k) := by
  simp_rw [frobeniusEuler_def, _root_.Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, add_pow,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_sigma', sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨l, j⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨l₁, j₁⟩ _ ⟨l₂, j₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
    omega
  · rintro ⟨k, l⟩ h
    simp only [mem_sigma, mem_range] at h
    exact ⟨⟨l, k - l⟩, by simp only [mem_sigma, mem_range]; omega,
      Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)⟩
  · rintro ⟨l, j⟩ h
    simp only [mem_sigma, mem_range] at h
    have hsub1 : n - l - j = n - (l + j) := by omega
    have hsub2 : l + j - l = j := by omega
    have hch : (n.choose l : F) * ((n - l).choose j : F) =
        (n.choose (l + j) : F) * ((l + j).choose l : F) := by
      have hnat := (Nat.choose_mul (n := n) (Nat.le_add_right l j)).symm
      rw [hsub2] at hnat
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    rw [hsub1, hsub2, ← C_eq_natCast]
    have hc : C ((n.choose l : F) * PaperLib.frobeniusEuler u l) * C ((n - l).choose j : F) =
        C (n.choose (l + j) : F) * C (((l + j).choose l : F) * PaperLib.frobeniusEuler u l) := by
      rw [← C_mul, ← C_mul]
      congr 1
      linear_combination PaperLib.frobeniusEuler u l * hch
    linear_combination P ^ j * Q ^ (n - (l + j)) * hc

/-- Appell binomial translation identity for Frobenius–Euler polynomials in $F[X]$:
$H_n(u, X + y) = \sum_{k=0}^n \binom{n}{k} y^{n-k} H_k(u, X)$. -/
theorem frobeniusEuler_comp_X_add_C (u y : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).comp (X + C y) =
      ∑ k ∈ range (n + 1), C ((n.choose k : F) * y ^ (n - k)) * Polynomial.frobeniusEuler u k := by
  rw [frobeniusEuler_comp_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [comp_X, ← C_pow, C_mul]
  ring

/-- Commuted Appell translation identity in $F[X]$:
$H_n(u, y + X) = \sum_{k=0}^n \binom{n}{k} y^{n-k} H_k(u, X)$. -/
theorem frobeniusEuler_comp_C_add_X (u y : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).comp (C y + X) =
      ∑ k ∈ range (n + 1), C ((n.choose k : F) * y ^ (n - k)) * Polynomial.frobeniusEuler u k := by
  rw [add_comm (C y) X, frobeniusEuler_comp_X_add_C]

/-- Appell binomial addition formula for Frobenius–Euler polynomial evaluations:
$H_n(u, x + y) = \sum_{k=0}^n \binom{n}{k} H_k(u, x) y^{n-k}$. -/
theorem eval_frobeniusEuler_add (u x y : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).eval (x + y) =
      ∑ k ∈ range (n + 1),
        (n.choose k : F) * (Polynomial.frobeniusEuler u k).eval x * y ^ (n - k) := by
  have h := congr_arg (eval x) (frobeniusEuler_comp_X_add_C u y n)
  simp only [eval_comp, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Defining twisted difference equation for Frobenius–Euler polynomials in $F[X]$ when $u \neq 1$:
$H_n(u, X + 1) - u H_n(u, X) = (1 - u) X^n$. -/
theorem frobeniusEuler_comp_X_add_one_sub {u : F} (hu : u ≠ 1) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).comp (X + 1) - C u * Polynomial.frobeniusEuler u n =
      C (1 - u) * X ^ n := by
  have h1 : (Polynomial.frobeniusEuler u n).comp (X + 1) =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : F) * (Polynomial.frobeniusEuler u k).eval 1) * X ^ (n - k) := by
    rw [add_comm X 1, ← C_1, frobeniusEuler_comp_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [comp_C, C_mul]
  rw [h1, frobeniusEuler_def, Finset.mul_sum, sum_range_succ' _ n, sum_range_succ' _ n]
  have hsucc :
      (∑ m ∈ range n,
          C ((n.choose (m + 1) : F) * (Polynomial.frobeniusEuler u (m + 1)).eval 1) *
            X ^ (n - (m + 1))) =
        ∑ m ∈ range n,
          C u * (C ((n.choose (m + 1) : F) * PaperLib.frobeniusEuler u (m + 1)) *
            X ^ (n - (m + 1))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval_one_frobeniusEuler hu (Nat.succ_ne_zero m), ← mul_assoc (C u), ← C_mul]
    congr 2
    ring
  rw [hsucc, Nat.choose_zero_right, Nat.cast_one, one_mul, frobeniusEuler_zero_right, eval_one,
    PaperLib.frobeniusEuler_zero, C_1, one_mul, one_mul, Nat.sub_zero, C_sub, C_1, sub_mul,
    one_mul]
  abel

/-- Applying `PaperLib.Polynomial.frobeniusEulerDiff u` to $H_n(u, X)$ for $u \neq 1$ yields
$(1 - u) X^n$. -/
@[simp, grind =]
theorem frobeniusEulerDiff_frobeniusEuler {u : F} (hu : u ≠ 1) (n : ℕ) :
    frobeniusEulerDiff u (Polynomial.frobeniusEuler u n) = C (1 - u) * X ^ n :=
  frobeniusEuler_comp_X_add_one_sub hu n

/-- Pointwise twisted difference equation for Frobenius–Euler polynomials when $u \neq 1$:
$H_n(u, x + 1) - u H_n(u, x) = (1 - u) x^n$. -/
theorem eval_frobeniusEuler_add_one_sub {u : F} (hu : u ≠ 1) (x : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).eval (x + 1) - u * (Polynomial.frobeniusEuler u n).eval x =
      (1 - u) * x ^ n := by
  simpa [eval_comp] using congr_arg (eval x) (frobeniusEuler_comp_X_add_one_sub hu n)

/-- Two-step evaluation for Frobenius–Euler polynomials when $u \neq 1$ and $n \ge 1$:
$H_n(u, 2) = 1 - u + u^2 H_n(u)$. -/
theorem eval_two_frobeniusEuler {u : F} (hu : u ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.frobeniusEuler u n).eval 2 = 1 - u + u ^ 2 * PaperLib.frobeniusEuler u n := by
  have h1 := eval_frobeniusEuler_add_one_sub hu 1 n
  rw [one_add_one_eq_two, one_pow, mul_one, eval_one_frobeniusEuler hu (Nat.ne_of_gt hn)] at h1
  linear_combination h1

/-- Uniqueness of Frobenius–Euler polynomials: for $u \neq 1$ in a field $F$, $H_n(u, X)$ is the
unique polynomial $P \in F[X]$ satisfying $P(X + 1) - u P(X) = (1 - u) X^n$. -/
theorem eq_frobeniusEuler_of_comp_X_add_one_sub {u : F} (hu : u ≠ 1) {n : ℕ} {P : F[X]}
    (h : P.comp (X + 1) - C u * P = C (1 - u) * X ^ n) :
    P = Polynomial.frobeniusEuler u n :=
  frobeniusEulerDiff_injective hu (h.trans (frobeniusEulerDiff_frobeniusEuler hu n).symm)

/-- Formal derivative of $H_{n+1}(u, X)$:
$\frac{\mathrm{d}}{\mathrm{d}X} H_{n+1}(u, X) = (n + 1) H_n(u, X)$. -/
theorem derivative_frobeniusEuler_succ (u : F) (n : ℕ) :
    _root_.Polynomial.derivative (Polynomial.frobeniusEuler u (n + 1)) =
      C ((n + 1 : ℕ) : F) * Polynomial.frobeniusEuler u n := by
  rw [frobeniusEuler_def, derivative_sum, sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    derivative_C, add_zero, frobeniusEuler_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hsub : n + 1 - l = n - l + 1 := by omega
  have hch : (((n + 1).choose l : F) * ((n - l + 1 : ℕ) : F)) =
      ((n + 1 : ℕ) : F) * (n.choose l : F) := by
    have hn : (n + 1).choose l * (n + 1 - l) = n.choose l * (n + 1) :=
      (Nat.choose_mul_succ_eq n l).symm
    rw [hsub] at hn
    have hcast : (((n + 1).choose l * (n - l + 1) : ℕ) : F) =
        ((n.choose l * (n + 1) : ℕ) : F) := congr_arg Nat.cast hn
    simpa only [Nat.cast_mul, mul_comm (n.choose l : F)] using hcast
  rw [hsub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul,
    ← mul_assoc, ← C_mul]
  congr 2
  linear_combination PaperLib.frobeniusEuler u l * hch

/-- General formal derivative formula for $H_n(u, X)$ for all $n \in \mathbb{N}$:
$\frac{\mathrm{d}}{\mathrm{d}X} H_n(u, X) = n H_{n-1}(u, X)$. -/
theorem derivative_frobeniusEuler (u : F) (n : ℕ) :
    _root_.Polynomial.derivative (Polynomial.frobeniusEuler u n) =
      C (n : F) * Polynomial.frobeniusEuler u (n - 1) := by
  cases n with
  | zero => simp
  | succ m => exact derivative_frobeniusEuler_succ u m

/-- Reflection symmetry for Frobenius–Euler polynomials in $F[X]$ when $u \neq 0$ and $u \neq 1$:
$H_n(u^{-1}, 1 - X) = (-1)^n H_n(u, X)$. -/
theorem frobeniusEuler_inv_comp_one_sub_X {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) :
    (Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X) =
      (-1) ^ n * Polynomial.frobeniusEuler u n := by
  have hu_inv : u⁻¹ ≠ 1 := inv_ne_one.mpr hu1
  set Q : F[X] := (-1) ^ n * (Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X)
  have hQ : Q = Polynomial.frobeniusEuler u n := by
    refine eq_frobeniusEuler_of_comp_X_add_one_sub hu1 ?_
    have hdiff := congr_arg (fun P : F[X] ↦ P.comp (-X))
      (frobeniusEuler_comp_X_add_one_sub hu_inv n)
    simp only [sub_comp, comp_assoc, add_comp, X_comp, one_comp, mul_comp, C_comp,
      X_pow_comp] at hdiff
    rw [show (-X + 1 : F[X]) = 1 - X by ring] at hdiff
    have hQcomp : Q.comp (X + 1) = (-1) ^ n * (Polynomial.frobeniusEuler u⁻¹ n).comp (-X) := by
      simp only [Q, mul_comp, neg_comp, one_comp, pow_comp, comp_assoc, sub_comp, X_comp]
      congr 2; ring
    rw [hQcomp]
    have hmul := congr_arg (fun P : F[X] ↦ -((-1 : F[X]) ^ n * C u * P)) hdiff
    have huu : C u * C u⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hu0, C_1]
    have hu1' : C u * C (1 - u⁻¹) = -C (1 - u) := by
      rw [← C_mul, ← C_neg]; congr 1; field_simp [hu0]; ring
    have hpow : (-1 : F[X]) ^ n * (-X : F[X]) ^ n = X ^ n := by rw [← mul_pow]; congr 1; ring
    calc
      (-1 : F[X]) ^ n * (Polynomial.frobeniusEuler u⁻¹ n).comp (-X) - C u * Q
        = (-1 : F[X]) ^ n * (C u * C u⁻¹) * (Polynomial.frobeniusEuler u⁻¹ n).comp (-X) -
            C u * ((-1) ^ n * (Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X)) := by
          rw [huu, mul_one]
      _ = -((-1 : F[X]) ^ n * C u *
            ((Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X) -
              C u⁻¹ * (Polynomial.frobeniusEuler u⁻¹ n).comp (-X))) := by ring
      _ = -((-1 : F[X]) ^ n * C u * (C (1 - u⁻¹) * (-X) ^ n)) := hmul
      _ = -(C u * C (1 - u⁻¹)) * ((-1 : F[X]) ^ n * (-X) ^ n) := by ring
      _ = C (1 - u) * X ^ n := by rw [hu1', neg_neg, hpow]
  calc
    (Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X)
      = ((-1 : F[X]) ^ n * (-1 : F[X]) ^ n) *
          (Polynomial.frobeniusEuler u⁻¹ n).comp (1 - X) := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1) ^ n * Q := by simp only [Q, mul_assoc]
    _ = (-1) ^ n * Polynomial.frobeniusEuler u n := by rw [hQ]

/-- Pointwise reflection symmetry for Frobenius–Euler polynomials when $u \neq 0$ and $u \neq 1$:
$H_n(u^{-1}, 1 - x) = (-1)^n H_n(u, x)$. -/
theorem eval_frobeniusEuler_inv_one_sub {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (x : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u⁻¹ n).eval (1 - x) =
      (-1) ^ n * (Polynomial.frobeniusEuler u n).eval x := by
  simpa [eval_comp] using congr_arg (eval x) (frobeniusEuler_inv_comp_one_sub_X hu0 hu1 n)

/-- Specialization of Frobenius–Euler polynomials at $u = -1$ in $\mathbb{Q}[X]$ recovers the
classical Euler polynomials `Polynomial.euler`. -/
@[simp, grind =]
theorem frobeniusEuler_neg_one (n : ℕ) :
    Polynomial.frobeniusEuler (-1 : ℚ) n = _root_.Polynomial.euler n := by
  symm
  refine eq_frobeniusEuler_of_comp_X_add_one_sub (by norm_num : (-1 : ℚ) ≠ 1) ?_
  have h := _root_.Polynomial.euler_comp_X_add_one_add n
  rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, h,
    show (1 - (-1 : ℚ)) = 2 by norm_num, map_ofNat]

/-- Specialization of Frobenius–Euler polynomials at $u = -1$ over any field $F$ that is a
$\mathbb{Q}$-algebra recovers the mapped classical Euler polynomial `Polynomial.euler`. -/
theorem frobeniusEuler_neg_one_eq_map [Algebra ℚ F] (n : ℕ) :
    Polynomial.frobeniusEuler (-1 : F) n = (_root_.Polynomial.euler n).map (algebraMap ℚ F) := by
  have h := map_frobeniusEuler (algebraMap ℚ F) (-1 : ℚ) n
  rw [map_neg, map_one, frobeniusEuler_neg_one] at h
  exact h.symm

end FrobeniusEulerPolynomials

end Polynomial

/-- Specialization of Frobenius–Euler numbers at $u = -1$ in $\mathbb{Q}$ agrees with the
constant term $E_n(0)$ of the classical Euler polynomial `Polynomial.euler n`. -/
theorem frobeniusEuler_neg_one (n : ℕ) :
    frobeniusEuler (-1 : ℚ) n = (_root_.Polynomial.euler n).eval 0 := by
  rw [← Polynomial.eval_zero_frobeniusEuler, Polynomial.frobeniusEuler_neg_one]

/-- Specialization of Frobenius–Euler numbers at $u = -1$ over any field $F$ that is a
$\mathbb{Q}$-algebra agrees with the image of $E_n(0)$ under `algebraMap ℚ F`. -/
theorem frobeniusEuler_neg_one_eq_algebraMap {F : Type*} [Field F] [Algebra ℚ F] (n : ℕ) :
    frobeniusEuler (-1 : F) n = algebraMap ℚ F ((_root_.Polynomial.euler n).eval 0) := by
  have h := RingHom.map_frobeniusEuler (algebraMap ℚ F) (-1 : ℚ) n
  rw [map_neg, map_one, frobeniusEuler_neg_one] at h
  exact h.symm

/-! ### Alternating $q$-power sums -/

section AlternatingQPowerSums

variable {R : Type*} [CommRing R]

/-- The alternating $q$-power sum $S_{k, q}(n) = \sum_{l=0}^n (-1)^l q^l l^k$ in a commutative
ring $R$. -/
@[expose] def alternatingQPowerSum (q : R) (k n : ℕ) : R :=
  ∑ l ∈ Finset.range (n + 1), (-1 : R) ^ l * q ^ l * (l : R) ^ k

/-- Explicit summation formula defining `PaperLib.alternatingQPowerSum`. -/
theorem alternatingQPowerSum_def (q : R) (k n : ℕ) :
    alternatingQPowerSum q k n =
      ∑ l ∈ Finset.range (n + 1), (-1 : R) ^ l * q ^ l * (l : R) ^ k :=
  rfl

/-- Base case at $n = 0$: $S_{k, q}(0) = 0^k$ in $R$. -/
@[simp, grind =]
theorem alternatingQPowerSum_zero_right (q : R) (k : ℕ) :
    alternatingQPowerSum q k 0 = 0 ^ k := by
  simp [alternatingQPowerSum_def]

/-- Step recurrence in the upper summation limit:
$S_{k, q}(n + 1) = S_{k, q}(n) + (-1)^{n+1} q^{n+1} (n + 1)^k$. -/
theorem alternatingQPowerSum_succ_right (q : R) (k n : ℕ) :
    alternatingQPowerSum q k (n + 1) =
      alternatingQPowerSum q k n + (-1 : R) ^ (n + 1) * q ^ (n + 1) * ((n + 1 : ℕ) : R) ^ k :=
  Finset.sum_range_succ _ (n + 1)

/-- At exponent $k = 0$, the alternating $q$-power sum $S_{0, q}(n)$ equals the signed-parameter
$q$-integer $[n + 1]_{-q}$. -/
@[simp, grind =]
theorem alternatingQPowerSum_zero_left (q : R) (n : ℕ) :
    alternatingQPowerSum q 0 n = QAnalogue.qInt (-q) (n + 1) := by
  rw [alternatingQPowerSum_def, QAnalogue.qInt_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_zero, mul_one, ← mul_pow, neg_one_mul]

/-- For every odd natural number $w$, $S_{0, q}(w - 1) = [w]_{-q}$. -/
theorem alternatingQPowerSum_zero_left_pred_odd {q : R} {w : ℕ} (hw : Odd w) :
    alternatingQPowerSum q 0 (w - 1) = QAnalogue.qInt (-q) w := by
  rcases hw with ⟨m, rfl⟩
  rw [alternatingQPowerSum_zero_left, Nat.add_sub_cancel]

/-- Geometric telescoping identity for $[w]_{-q}$ at odd $w$:
$(1 + q) [w]_{-q} = 1 + q^w$. -/
theorem one_add_mul_qInt_neg_odd (q : R) {w : ℕ} (hw : Odd w) :
    (1 + q) * QAnalogue.qInt (-q) w = 1 + q ^ w := by
  have h := QAnalogue.one_sub_mul_qInt (-q) w
  rw [sub_neg_eq_add, hw.neg_pow, sub_neg_eq_add] at h
  exact h

end AlternatingQPowerSums

/-- Every ring homomorphism between commutative rings preserves `PaperLib.alternatingQPowerSum`. -/
theorem RingHom.map_alternatingQPowerSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q : R) (k n : ℕ) :
    φ (alternatingQPowerSum q k n) = alternatingQPowerSum (φ q) k n := by
  simp [alternatingQPowerSum_def]

/-! ### Geometric power sums and Shiratani–Yamamoto multiplication theorem -/

namespace Polynomial

open _root_.Polynomial

section PowerSumAndMultiplication

open Finset

variable {F : Type*} [Field F]

/-- Geometric power-sum telescoping identity for Frobenius–Euler polynomials when $u \neq 1$:
$(1 - u) \sum_{l=0}^{m-1} u^{m-1-l} l^k = H_k(u, m) - u^m H_k(u)$. -/
theorem one_sub_mul_sum_pow_mul_pow {u : F} (hu : u ≠ 1) (m k : ℕ) :
    (1 - u) * ∑ l ∈ range m, u ^ (m - 1 - l) * (l : F) ^ k =
      (Polynomial.frobeniusEuler u k).eval (m : F) - u ^ m * PaperLib.frobeniusEuler u k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
    have hsum :
        (∑ l ∈ range m, u ^ (m - l) * (l : F) ^ k) =
          u * ∑ l ∈ range m, u ^ (m - 1 - l) * (l : F) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l < m := mem_range.mp hl
      have hexp : m - l = (m - 1 - l) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hdiff := eval_frobeniusEuler_add_one_sub hu (m : F) k
    rw [hsum, ← mul_assoc, mul_comm (1 - u) u, mul_assoc, ih, Nat.cast_add, Nat.cast_one]
    linear_combination -hdiff

private lemma neg_inv_ne_one {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) : -q⁻¹ ≠ 1 := by
  intro h
  apply hq1
  have hmul := congr_arg (q * ·) h
  rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hmul
  rw [← hmul]
  ring

private lemma qInt_two_eq_one_add (q : F) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

private lemma pow_mul_neg_inv_pow_sub {q : F} (hq0 : q ≠ 0) {d l : ℕ} (hld : l ≤ d) :
    q ^ d * (-q⁻¹) ^ (d - l) = (-1 : F) ^ (d - l) * q ^ l := by
  have hexp : d = (d - l) + l := by omega
  calc
    q ^ d * (-q⁻¹) ^ (d - l) = (q ^ (d - l) * q ^ l) * (-q⁻¹) ^ (d - l) := by
      rw [← pow_add, ← hexp]
    _ = (q * -q⁻¹) ^ (d - l) * q ^ l := by rw [mul_pow]; ring
    _ = (-1 : F) ^ (d - l) * q ^ l := by rw [mul_neg, mul_inv_cancel₀ hq0]

private lemma qInt_two_mul_sum_signed_pow {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    QAnalogue.qInt q 2 * ∑ l ∈ range n, (-1 : F) ^ (n - 1 - l) * q ^ l * (l : F) ^ m =
      q ^ n * (Polynomial.frobeniusEuler (-q⁻¹) m).eval (n : F) -
        (-1 : F) ^ n * PaperLib.frobeniusEuler (-q⁻¹) m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have htel := congr_arg (q ^ (d + 1) * ·)
    (one_sub_mul_sum_pow_mul_pow (neg_inv_ne_one hq0 hq1) (d + 1) m)
  have hq_fac : q ^ (d + 1) * (1 - -q⁻¹) = QAnalogue.qInt q 2 * q ^ d := by
    rw [qInt_two_eq_one_add, pow_succ' q d]; field_simp [hq0]; ring
  have hq_pow : q ^ (d + 1) * (-q⁻¹) ^ (d + 1) = (-1 : F) ^ (d + 1) := by
    rw [← mul_pow]; congr 1; field_simp [hq0]
  have hlhs :
      q ^ (d + 1) * ((1 - -q⁻¹) * ∑ l ∈ range (d + 1), (-q⁻¹) ^ (d + 1 - 1 - l) * (l : F) ^ m) =
        QAnalogue.qInt q 2 *
          ∑ l ∈ range (d + 1), (-1 : F) ^ (d + 1 - 1 - l) * q ^ l * (l : F) ^ m := by
    rw [← mul_assoc, hq_fac, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Nat.add_sub_cancel, ← mul_assoc,
      pow_mul_neg_inv_pow_sub hq0 (Nat.lt_succ_iff.mp (mem_range.mp hl))]
  rw [hlhs, mul_sub, ← mul_assoc (q ^ (d + 1)), hq_pow] at htel
  exact htel

private lemma neg_one_pow_sub_mul_self (d l : ℕ) (hld : l ≤ d) :
    (-1 : F) ^ (d - l) = (-1 : F) ^ d * (-1 : F) ^ l := by
  calc
    (-1 : F) ^ (d - l) = (-1 : F) ^ (d - l) * ((-1 : F) ^ l * (-1 : F) ^ l) := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    _ = (-1 : F) ^ d * (-1 : F) ^ l := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hld]

/-- Fermionic alternating $q$-power-sum identity for odd $n$: when $q \neq 0$, $1 + q \neq 0$,
and $n$ is odd,
$[2]_q \sum_{l=0}^{n-1} (-1)^l q^l l^m = q^n H_m(-q^{-1}, n) + H_m(-q^{-1})$. -/
theorem qInt_two_mul_sum_neg_one_pow_mul_odd {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {n : ℕ} (hn : Odd n) (m : ℕ) :
    QAnalogue.qInt q 2 * ∑ l ∈ range n, (-1 : F) ^ l * q ^ l * (l : F) ^ m =
      q ^ n * (Polynomial.frobeniusEuler (-q⁻¹) m).eval (n : F) +
        PaperLib.frobeniusEuler (-q⁻¹) m := by
  have hn0 : n ≠ 0 := by rcases hn with ⟨k, rfl⟩; omega
  have heven : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hbase := qInt_two_mul_sum_signed_pow hq0 hq1 hn0 m
  rw [hn.neg_one_pow, neg_one_mul, sub_neg_eq_add] at hbase
  rw [← hbase]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n - 1 := Nat.le_sub_one_of_lt (mem_range.mp hl)
  rw [neg_one_pow_sub_mul_self (n - 1) l hln, heven.neg_one_pow, one_mul]

/-- Fermionic alternating $q$-power-sum identity for odd $n$ expressed directly via
`PaperLib.alternatingQPowerSum`:
$[2]_q S_{m, q}(n - 1) = q^n H_m(-q^{-1}, n) + H_m(-q^{-1})$. -/
theorem qInt_two_mul_alternatingQPowerSum_pred_odd {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {n : ℕ} (hn : Odd n) (m : ℕ) :
    QAnalogue.qInt q 2 * alternatingQPowerSum q m (n - 1) =
      q ^ n * (Polynomial.frobeniusEuler (-q⁻¹) m).eval (n : F) +
        PaperLib.frobeniusEuler (-q⁻¹) m := by
  have hn1 : n - 1 + 1 = n := by rcases hn with ⟨k, rfl⟩; omega
  rw [alternatingQPowerSum_def, hn1]
  exact qInt_two_mul_sum_neg_one_pow_mul_odd hq0 hq1 hn m

/-- Fermionic alternating $q$-power-sum identity for even $n$: when $q \neq 0$, $1 + q \neq 0$,
and $n$ is even,
$q^n H_m(-q^{-1}, n) - H_m(-q^{-1}) = [2]_q \sum_{l=0}^{n-1} (-1)^{l-1} q^l l^m$. -/
theorem qInt_two_mul_sum_neg_one_zpow_sub_one_mul_even {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {n : ℕ} (hn : Even n) (m : ℕ) :
    q ^ n * (Polynomial.frobeniusEuler (-q⁻¹) m).eval (n : F) -
        PaperLib.frobeniusEuler (-q⁻¹) m =
      QAnalogue.qInt q 2 *
        ∑ l ∈ range n, (-1 : F) ^ ((l : ℤ) - 1) * q ^ l * (l : F) ^ m := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hodd : Odd (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    have hbase := qInt_two_mul_sum_signed_pow hq0 hq1 hn0 m
    rw [hn.neg_one_pow, one_mul] at hbase
    rw [← hbase]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n - 1 := Nat.le_sub_one_of_lt (mem_range.mp hl)
    have hsign : (-1 : F) ^ (n - 1 - l) = (-1 : F) ^ ((l : ℤ) - 1) := by
      rw [neg_one_pow_sub_mul_self (n - 1) l hln, hodd.neg_one_pow, neg_one_mul, sub_eq_add_neg,
        zpow_add₀ (by norm_num : (-1 : F) ≠ 0), zpow_natCast, zpow_neg_one, inv_neg, inv_one,
        mul_neg, mul_one]
    rw [hsign]

/-- Shiratani–Yamamoto multiplication theorem for Frobenius–Euler polynomials in $F[X]$: for
$(m : F) \neq 0$, $u \neq 1$, and $u^m \neq 1$,
$H_n(u, m X) = \frac{1 - u}{1 - u^m} m^n \sum_{l=0}^{m-1} u^{m-1-l} H_n(u^m, X + l / m)$. -/
theorem frobeniusEuler_comp_natCast_mul_X {u : F} {m : ℕ} (hm0 : (m : F) ≠ 0) (hu1 : u ≠ 1)
    (hum : u ^ m ≠ 1) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).comp (C (m : F) * X) =
      C ((1 - u) / (1 - u ^ m) * (m : F) ^ n) *
        ∑ l ∈ range m,
          C (u ^ (m - 1 - l)) *
            (Polynomial.frobeniusEuler (u ^ m) n).comp (X + C ((l : F) / (m : F))) := by
  have hm_ne : m ≠ 0 := by rintro rfl; exact hm0 Nat.cast_zero
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  set c : F := (1 - u) / (1 - u ^ (d + 1)) * ((d + 1 : ℕ) : F) ^ n
  set S : F[X] :=
    ∑ l ∈ range (d + 1),
      C (u ^ (d - l)) *
        (Polynomial.frobeniusEuler (u ^ (d + 1)) n).comp
          (C ((d + 1 : ℕ) : F)⁻¹ * X + C ((l : F) / ((d + 1 : ℕ) : F)))
  have htel : S.comp (X + 1) - C u * S =
      C ((1 - u ^ (d + 1)) * (((d + 1 : ℕ) : F)⁻¹) ^ n) * X ^ n := by
    have hS1 : S.comp (X + 1) =
        ∑ l ∈ range (d + 1),
          C (u ^ (d - l)) *
            (Polynomial.frobeniusEuler (u ^ (d + 1)) n).comp
              (C ((d + 1 : ℕ) : F)⁻¹ * X + C (((l + 1 : ℕ) : F) / ((d + 1 : ℕ) : F))) := by
      simp only [S, _root_.Polynomial.sum_comp, mul_comp, C_comp, comp_assoc, add_comp, X_comp]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2; rw [mul_add, mul_one, add_assoc, ← C_add]; congr 2
      rw [← one_div, ← add_div, add_comm 1 (l : F), ← Nat.cast_one, ← Nat.cast_add]
    rw [hS1, sum_range_succ]
    have hSu : C u * S =
        (∑ l ∈ range d,
            C (u ^ (d - l)) *
              (Polynomial.frobeniusEuler (u ^ (d + 1)) n).comp
                (C ((d + 1 : ℕ) : F)⁻¹ * X + C (((l + 1 : ℕ) : F) / ((d + 1 : ℕ) : F)))) +
          C (u ^ (d + 1)) *
            (Polynomial.frobeniusEuler (u ^ (d + 1)) n).comp (C ((d + 1 : ℕ) : F)⁻¹ * X) := by
      simp only [S]; rw [Finset.mul_sum, sum_range_succ' _ d]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hld : l < d := mem_range.mp hl
        rw [← mul_assoc, ← C_mul, ← pow_succ', show d - (l + 1) + 1 = d - l by omega]
      · rw [Nat.sub_zero, ← mul_assoc, ← C_mul, ← pow_succ', Nat.cast_zero, zero_div, C_0,
          add_zero]
    rw [hSu, Nat.sub_self, pow_zero, C_1, one_mul, div_self hm0, C_1]
    have hdiff := congr_arg (fun P : F[X] ↦ P.comp (C ((d + 1 : ℕ) : F)⁻¹ * X))
      (frobeniusEuler_comp_X_add_one_sub hum n)
    simp only [sub_comp, comp_assoc, add_comp, X_comp, one_comp, mul_comp, C_comp,
      X_pow_comp] at hdiff
    have hpow : (C ((d + 1 : ℕ) : F)⁻¹ * X) ^ n = C ((((d + 1 : ℕ) : F)⁻¹) ^ n) * X ^ n := by
      rw [mul_pow, C_pow]
    rw [hpow, ← mul_assoc, ← C_mul] at hdiff
    linear_combination hdiff
  have hR : C c * S = Polynomial.frobeniusEuler u n := by
    refine eq_frobeniusEuler_of_comp_X_add_one_sub hu1 ?_
    have hc : c * ((1 - u ^ (d + 1)) * (((d + 1 : ℕ) : F)⁻¹) ^ n) = 1 - u := by
      have hum' : 1 - u ^ (d + 1) ≠ 0 := sub_ne_zero.mpr hum.symm
      have hmn : ((d + 1 : ℕ) : F) ^ n ≠ 0 := pow_ne_zero n hm0
      dsimp only [c]; rw [inv_pow]; field_simp [hum', hmn]
    calc
      (C c * S).comp (X + 1) - C u * (C c * S) = C c * (S.comp (X + 1) - C u * S) := by
        rw [mul_comp, C_comp]; ring
      _ = C c * (C ((1 - u ^ (d + 1)) * (((d + 1 : ℕ) : F)⁻¹) ^ n) * X ^ n) := by rw [htel]
      _ = C (1 - u) * X ^ n := by rw [← mul_assoc, ← C_mul, hc]
  rw [congr_arg (fun P : F[X] ↦ P.comp (C ((d + 1 : ℕ) : F) * X)) hR.symm]
  simp only [S, mul_comp, C_comp, _root_.Polynomial.sum_comp, comp_assoc, add_comp, X_comp]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm0, C_1, one_mul]

/-- Pointwise Shiratani–Yamamoto multiplication formula for Frobenius–Euler polynomials: for
$(m : F) \neq 0$, $u \neq 1$, and $u^m \neq 1$,
$H_n(u, m x) = \frac{1 - u}{1 - u^m} m^n \sum_{l=0}^{m-1} u^{m-1-l} H_n(u^m, x + l / m)$. -/
theorem eval_frobeniusEuler_natCast_mul {u : F} {m : ℕ} (hm0 : (m : F) ≠ 0) (hu1 : u ≠ 1)
    (hum : u ^ m ≠ 1) (x : F) (n : ℕ) :
    (Polynomial.frobeniusEuler u n).eval ((m : F) * x) =
      (1 - u) / (1 - u ^ m) * (m : F) ^ n *
        ∑ l ∈ range m,
          u ^ (m - 1 - l) *
            (Polynomial.frobeniusEuler (u ^ m) n).eval (x + (l : F) / (m : F)) := by
  have h := congr_arg (eval x) (frobeniusEuler_comp_natCast_mul_X hm0 hu1 hum n)
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_finsetSum, eval_add] at h
  exact h

/-- Odd-scale fermionic specialization of the Shiratani–Yamamoto multiplication theorem at
$u = -q^{-1}$: for $q \neq 0$, odd $w$ with $(w : F) \neq 0$, $1 + q \neq 0$, and
$1 + q^w \neq 0$,
$[w]_{-q} H_n(-q^{-1}, w x) = w^n \sum_{l=0}^{w-1} (-1)^l q^l H_n(-q^{-w}, x + l / w)$. -/
theorem qInt_neg_mul_eval_frobeniusEuler_odd {q : F} (hq0 : q ≠ 0) {w : ℕ} (hw : Odd w)
    (hw0 : (w : F) ≠ 0) (hq1 : 1 + q ≠ 0) (hqw : 1 + q ^ w ≠ 0) (x : F) (n : ℕ) :
    QAnalogue.qInt (-q) w * (Polynomial.frobeniusEuler (-q⁻¹) n).eval ((w : F) * x) =
      (w : F) ^ n *
        ∑ l ∈ range w,
          (-1 : F) ^ l * q ^ l *
            (Polynomial.frobeniusEuler (-(q ^ w)⁻¹) n).eval (x + (l : F) / (w : F)) := by
  have hqw0 : q ^ w ≠ 0 := pow_ne_zero w hq0
  have hu1 : -q⁻¹ ≠ 1 := neg_inv_ne_one hq0 hq1
  have huw_eq : (-q⁻¹) ^ w = -(q ^ w)⁻¹ := by rw [hw.neg_pow, inv_pow]
  have huw1 : (-q⁻¹) ^ w ≠ 1 := huw_eq ▸ neg_inv_ne_one hqw0 hqw
  rw [eval_frobeniusEuler_natCast_mul hw0 hu1 huw1 x n, huw_eq]
  have hw_pos : 1 ≤ w := by rcases hw with ⟨k, rfl⟩; omega
  have heven : Even (w - 1) := by rcases hw with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hpref : QAnalogue.qInt (-q) w * ((1 - -q⁻¹) / (1 - -(q ^ w)⁻¹)) = q ^ (w - 1) := by
    have hnum : 1 - -q⁻¹ = (1 + q) * q⁻¹ := by field_simp [hq0]; ring
    have hden : 1 - -(q ^ w)⁻¹ = (1 + q ^ w) * (q ^ w)⁻¹ := by field_simp [hqw0]; ring
    have hden0 : (1 + q ^ w) * (q ^ w)⁻¹ ≠ 0 := mul_ne_zero hqw (inv_ne_zero hqw0)
    have hqw_split : q ^ w = q ^ (w - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ]
    rw [hnum, hden, ← mul_div_assoc, ← mul_assoc, mul_comm (QAnalogue.qInt (-q) w) (1 + q),
      one_add_mul_qInt_neg_odd q hw]
    field_simp [hq0, hqw0, hqw, hden0]
    rw [hqw_split]; ring
  set S := ∑ l ∈ range w, (-q⁻¹) ^ (w - 1 - l) *
    (Polynomial.frobeniusEuler (-(q ^ w)⁻¹) n).eval (x + (l : F) / (w : F))
  have hassoc : QAnalogue.qInt (-q) w * ((1 - -q⁻¹) / (1 - -(q ^ w)⁻¹) * (w : F) ^ n * S) =
      (w : F) ^ n * (QAnalogue.qInt (-q) w * ((1 - -q⁻¹) / (1 - -(q ^ w)⁻¹)) * S) := by ring
  rw [hassoc, hpref, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlw : l ≤ w - 1 := Nat.le_sub_one_of_lt (mem_range.mp hl)
  rw [← mul_assoc, pow_mul_neg_inv_pow_sub hq0 hlw, neg_one_pow_sub_mul_self (w - 1) l hlw,
    heven.neg_one_pow, one_mul]

end PowerSumAndMultiplication

end Polynomial

end PaperLib
