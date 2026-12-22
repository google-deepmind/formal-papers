module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Power Series of the Principal Lambert $W$ Function and Abel's Binomial Identity

This module proves Abel's binomial identity over arbitrary commutative rings, derives Cayley's
tree-convolution recurrence, and proves by elementary real analysis (termwise differentiation,
Cauchy products, and ODE uniqueness) that the Maclaurin series of `Real.lambertW` ($W_0$) and
the Cayley tree function $T(x) = -W_0(-x)$ converge on $(-e^{-1}, e^{-1})$:
$$W_0(x) = \sum_{m=1}^{\infty} \frac{(-m)^{m-1}}{m!} x^m, \qquad
  -W_0(-x) = \sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m.$$
It further develops the partial-sum API, strict monotonicity, strict upper bounds, termwise
derivative convergence, the exact Lambert-$W$ solution of the shifted log-reciprocal-square
equation $\ln(1 + \gamma) - (\theta + c) + \theta / (2(1 + \gamma)^2) = 0$, and concrete
low-order witnesses at $x = 1/4 < e^{-1}$.

## References

* Niklas L. P. Lundström, Gunnar J. Söderbacka, *Analytical approximations of Lotka-Volterra
  integrals*, arXiv:2311.03069 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Finset
open scoped Nat Topology

private lemma icc_one_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext k; simp only [mem_Icc, mem_insert]; omega

private lemma sum_icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, f k = ∑ j ∈ range n, f (j + 1) :=
  sum_nbij (· - 1) (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
    (fun _ h₁ _ h₂ h ↦ by
      have := (mem_Icc.mp h₁).1; have := (mem_Icc.mp h₂).1; dsimp at h; omega)
    (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩,
      Nat.add_sub_cancel j 1⟩)
    fun k hk ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]

/-! ### Abel's binomial identities over commutative rings -/

section AbelBinomial

private lemma sum_alternating_choose_pow_eq_zero {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    ∑ k ∈ range (n + 2),
      (-1 : R) ^ (n + 1 - k) * ((n + 1).choose k : R) * (a + k * b) ^ n = 0 := by
  open Polynomial in
  let p : R[X] := (C a + C b * X) ^ n
  have h1 : (C a + C b * X : R[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simpa [natDegree_C] using natDegree_X_le (R := R))))
  have hdeg : p.natDegree < n + 1 :=
    (natDegree_pow_le.trans (Nat.mul_le_mul_left n h1)).trans_lt (by omega)
  have hf := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (0 : R)
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at hf; rw [← hf]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [p, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, eval_pow, eval_add, eval_mul, eval_C, eval_X,
    mul_comm b]

private lemma choose_succ_mul_sub {n k : ℕ} (hk : k ≤ n) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  rw [← Nat.choose_symm (by omega : k ≤ n + 1), ← Nat.choose_symm hk,
    show n + 1 - k = (n - k) + 1 by omega, mul_comm ((n + 1).choose _)]
  linarith [Nat.add_one_mul_choose_eq n (n - k)]

private lemma abel_binomial_of_charZero :
    ∀ (n : ℕ) {A : Type} [CommRing A] [IsDomain A] [CharZero A] (x y z : A),
      (x + y + n * z) ^ n = (y + n * z) ^ n +
        ∑ k ∈ Icc 1 n, (n.choose k : A) * x * (x + k * z) ^ (k - 1) *
          (y + (n - k : ℕ) * z) ^ (n - k)
  | 0, _, _, _, _, _, _, _ => by simp
  | n + 1, A, _, _, _, x, y, z => by
    open Polynomial in
    set m : ℕ := n + 1
    let P : A[X] := (X + C ((m : A) * z)) ^ m +
      ∑ k ∈ Icc 1 m, C ((m.choose k : A) * x * (x + k * z) ^ (k - 1)) *
        (X + C (((m - k : ℕ) : A) * z)) ^ (m - k)
    let Q : A[X] := (X + C (x + (m : A) * z)) ^ m
    have hdQ : derivative Q = C (m : A) * (X + C (x + (m : A) * z)) ^ n := by
      simpa [Q, m] using derivative_X_add_C_pow (x + (m : A) * z) m
    have hdP : derivative P = C (m : A) * (X + C (x + (m : A) * z)) ^ n := by
      dsimp only [P]
      rw [derivative_add, derivative_X_add_C_pow, map_sum,
        show Icc 1 m = insert m (Icc 1 n) from icc_one_succ n, sum_insert (by simp [m]),
        show derivative (C ((m.choose m : A) * x * (x + (m : A) * z) ^ (m - 1)) *
            (X + C (((m - m : ℕ) : A) * z)) ^ (m - m)) = 0 by
          rw [Nat.sub_self, pow_zero, mul_one, derivative_C], zero_add]
      have hterm : ∀ k ∈ Icc 1 n,
          derivative (C ((m.choose k : A) * x * (x + k * z) ^ (k - 1)) *
              (X + C (((m - k : ℕ) : A) * z)) ^ (m - k)) =
            C (m : A) * ((n.choose k : A[X]) * C x * (C x + (k : A[X]) * C z) ^ (k - 1) *
              ((X + C z) + ((n - k : ℕ) : A[X]) * C z) ^ (n - k)) := by
        intro k hk
        rw [derivative_C_mul, derivative_X_add_C_pow,
          show m - k - 1 = n - k by have := (mem_Icc.mp hk).2; omega, ← mul_assoc, ← map_mul]
        have hch : (m.choose k : A) * ((m - k : ℕ) : A) = (m : A) * (n.choose k : A) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, choose_succ_mul_sub (mem_Icc.mp hk).2]
        rw [show (m.choose k : A) * x * (x + k * z) ^ (k - 1) * ((m - k : ℕ) : A) =
              (m : A) * ((n.choose k : A) * x * (x + k * z) ^ (k - 1)) by
            linear_combination (x * (x + k * z) ^ (k - 1)) * hch,
          show ((m - k : ℕ) : A) * z = z + ((n - k : ℕ) : A) * z by
            rw [show m - k = (n - k) + 1 by have := (mem_Icc.mp hk).2; omega]; push_cast; ring]
        simp only [map_mul, map_pow, map_add, map_natCast]; ring
      rw [sum_congr rfl hterm, ← mul_sum, show m - 1 = n by omega,
        show (X + C ((m : A) * z)) ^ n = ((X + C z) + (n : A[X]) * C z) ^ n by
          congr 1; simp only [m, Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add, map_mul,
            map_natCast]; ring,
        ← mul_add, ← abel_binomial_of_charZero n (A := A[X]) (C x) (X + C z) (C z)]
      congr 2; simp only [m, Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add, map_mul,
        map_natCast]; ring
    have hconst : P - Q = C ((P - Q).coeff 0) :=
      eq_C_of_derivative_eq_zero (by rw [derivative_sub, hdP, hdQ, sub_self])
    let c₀ : A := -(x + (m : A) * z)
    have hQ0 : evalRingHom c₀ Q = 0 := by
      simp only [Q, map_pow, map_add, coe_evalRingHom, eval_X, eval_C]
      rw [show c₀ + (x + (m : A) * z) = 0 by simp [c₀], zero_pow (by omega)]
    have hP0 : evalRingHom c₀ P = 0 := by
      have heval : evalRingHom c₀ P = (-x) ^ m + ∑ k ∈ Icc 1 m,
          (m.choose k : A) * x * (x + k * z) ^ (k - 1) * (-(x + k * z)) ^ (m - k) := by
        simp only [P, map_add, map_pow, map_sum, map_mul, coe_evalRingHom, eval_X, eval_C]
        refine congrArg₂ (· + ·) (by congr 1; simp [c₀]) (sum_congr rfl fun k hk ↦ ?_)
        rw [show c₀ + ((m - k : ℕ) : A) * z = -(x + (k : A) * z) by
          simp only [c₀, Nat.cast_sub (mem_Icc.mp hk).2]; ring]
      rw [heval, sum_icc_one_eq_sum_range]; simp only [m, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hfull : (-x) ^ m + ∑ j ∈ range m, (m.choose (j + 1) : A) * x *
            (x + (j + 1 : ℕ) * z) ^ j * (-(x + (j + 1 : ℕ) * z)) ^ (n - j) =
          x * ∑ k ∈ range (n + 2), (-1 : A) ^ (m - k) * (m.choose k : A) * (x + k * z) ^ n := by
        rw [sum_range_succ' _ m]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          zero_mul, add_zero, mul_add]
        rw [show x * ((-1 : A) ^ m * x ^ n) = (-x) ^ m by
          rw [neg_eq_neg_one_mul, mul_pow, show m = n + 1 from rfl, pow_succ]; ring,
          add_comm, mul_sum]
        congr 1; refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j < m := mem_range.mp hj
        rw [show m - (j + 1) = n - j by omega,
          neg_eq_neg_one_mul (x + ((j + 1 : ℕ) : A) * z), mul_pow]
        have hpow : (x + ((j + 1 : ℕ) : A) * z) ^ j * (x + ((j + 1 : ℕ) : A) * z) ^ (n - j) =
            (x + ((j + 1 : ℕ) : A) * z) ^ n := by rw [← pow_add, show j + (n - j) = n by omega]
        linear_combination x * (-1 : A) ^ (n - j) * (m.choose (j + 1) : A) * hpow
      rw [hfull, sum_alternating_choose_pow_eq_zero n x z, mul_zero]
    have hcoeff0 : (P - Q).coeff 0 = 0 := by
      have he := congrArg (evalRingHom c₀) hconst
      rw [map_sub, hP0, hQ0, sub_zero, coe_evalRingHom, eval_C] at he; exact he.symm
    have hy := congrArg (evalRingHom y) (sub_eq_zero.mp (by rw [hconst, hcoeff0, map_zero]))
    simp only [P, Q, map_add, map_pow, map_sum, map_mul, coe_evalRingHom, eval_X, eval_C] at hy
    rw [show x + y + (m : A) * z = y + (x + (m : A) * z) by ring, ← hy]

/-- **Abel's binomial identity** over an arbitrary commutative ring $R$: for all $x, y, z \in R$
and $n \in \mathbb{N}$,
$(x + y + n z)^n = (y + n z)^n + \sum_{k=1}^{n} \binom{n}{k} x (x + k z)^{k-1}
  (y + (n - k) z)^{n-k}$. -/
theorem abel_binomial {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    (x + y + n * z) ^ n = (y + n * z) ^ n +
      ∑ k ∈ Icc 1 n, (n.choose k : R) * x * (x + k * z) ^ (k - 1) *
        (y + (n - k : ℕ) * z) ^ (n - k) := by
  open Polynomial in
  let f1 : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) z
  let f2 : ℤ[X][X] →+* R := eval₂RingHom f1 x
  let f3 : ℤ[X][X][X] →+* R := eval₂RingHom f2 y
  have hfz : f3 (C (C X)) = z := by simp only [f3, f2, f1, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hfx : f3 (C X) = x := by simp only [f3, f2, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hfy : f3 X = y := by simp only [f3, coe_eval₂RingHom, eval₂_X]
  simpa only [map_pow, map_add, map_mul, map_natCast, map_sum, hfz, hfx, hfy] using
    congrArg f3 (abel_binomial_of_charZero n (C X : ℤ[X][X][X]) X (C (C X)))

/-- **Linearized (derivative-at-zero) Abel binomial identity**: over any commutative ring $R$, for
all $n \in \mathbb{N}$ and $y, z \in R$,
$n (y + n z)^{n-1} = \sum_{k=1}^{n} \binom{n}{k} (k z)^{k-1} (y + (n - k) z)^{n-k}$. -/
theorem abel_binomial_linear {R : Type*} [CommRing R] (n : ℕ) (y z : R) :
    (n : R) * (y + n * z) ^ (n - 1) =
      ∑ k ∈ Icc 1 n,
        (n.choose k : R) * (k * z) ^ (k - 1) * (y + (n - k : ℕ) * z) ^ (n - k) := by
  open Polynomial in
  have h := congrArg (fun p : R[X] ↦ p.coeff 1) (abel_binomial n (X : R[X]) (C y) (C z))
  have hq : (X + C y + (n : R[X]) * C z : R[X]) = X + C (y + n * z) := by
    rw [map_add, map_mul, map_natCast, add_assoc]
  rw [hq, ← show (derivative ((X + C (y + n * z) : R[X]) ^ n)).coeff 0 =
      ((X + C (y + n * z) : R[X]) ^ n).coeff 1 by
        simpa using coeff_derivative ((X + C (y + n * z) : R[X]) ^ n) 0,
    derivative_X_add_C_pow, coeff_zero_eq_eval_zero, coeff_add, ← map_natCast C n, ← map_mul,
    ← map_add, ← map_pow, coeff_C_succ, zero_add] at h
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add] at h
  rw [h]; change (lcoeff R 1) (∑ k ∈ Icc 1 n, _) = _; rw [map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  change (_ * X * _ * _).coeff 1 = _
  rw [show (n.choose k : R[X]) * X * (X + (k : R[X]) * C z) ^ (k - 1) *
        (C y + ((n - k : ℕ) : R[X]) * C z) ^ (n - k) =
      ((n.choose k : R[X]) * (X + (k : R[X]) * C z) ^ (k - 1) *
        (C y + ((n - k : ℕ) : R[X]) * C z) ^ (n - k)) * X by ring,
    coeff_mul_X, coeff_zero_eq_eval_zero]
  simp [eval_mul, eval_pow, eval_add, eval_X, eval_C]

/-- **Cayley's tree convolution identity** over any commutative ring $R$: for every $n \ge 1$,
$\sum_{k=1}^{n} \binom{n}{k} k^{k-1} (n - k)^{n - k} = n^n$. -/
theorem sum_choose_mul_pow_sub_one_eq_pow {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (n.choose k : R) * (k : R) ^ (k - 1) * ((n - k : ℕ) : R) ^ (n - k) =
      (n : R) ^ n := by
  have h := abel_binomial_linear (R := R) n 0 1; simp only [zero_add, mul_one] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [← h, Nat.add_sub_cancel, pow_succ']

/-- Natural-number form of Cayley's tree convolution identity: for every $n \ge 1$,
$\sum_{k=1}^{n} \binom{n}{k} k^{k-1} (n - k)^{n-k} = n^n$. -/
theorem Nat.sum_choose_mul_pow_sub_one_eq_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, n.choose k * k ^ (k - 1) * (n - k) ^ (n - k) = n ^ n := by
  apply Nat.cast_injective (R := ℤ); push_cast
  exact _root_.sum_choose_mul_pow_sub_one_eq_pow (R := ℤ) hn

/-- Reversed Cayley tree-convolution recurrence in $\mathbb{N}$: for every $n \ge 1$,
$\sum_{k=1}^{n-1} \binom{n}{k} k^k (n - k)^{n - k - 1} + n^{n-1} = n^n$. -/
theorem Nat.sum_choose_mul_pow_mul_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 (n - 1), n.choose k * k ^ k * (n - k) ^ (n - k - 1) + n ^ (n - 1) = n ^ n := by
  have hbase := Nat.sum_choose_mul_pow_sub_one_eq_pow hn
  rw [show Icc 1 n = insert n (Icc 1 (n - 1)) by ext k; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp only [mem_Icc]; omega)] at hbase
  simp only [Nat.choose_self, one_mul, Nat.sub_self, pow_zero, mul_one] at hbase
  rw [add_comm] at hbase; rw [← hbase]; congr 1
  refine sum_nbij (fun k ↦ n - k)
    (fun k hk ↦ by have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ h₁ _ h₂ heq ↦ by
      have := (mem_Icc.mp h₁).2; have := (mem_Icc.mp h₂).2; dsimp at heq; omega)
    (fun j hj ↦ by
      have := mem_Icc.mp hj
      exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_sub_self (by omega)⟩)
    fun k hk ↦ by
      have ⟨hk1, hkn⟩ := mem_Icc.mp hk
      rw [show n - (n - k) = k by omega, Nat.choose_symm (by omega)]; ring

end AbelBinomial

/-! ### Power series terms, partial sums, and Maclaurin expansion of `Real.lambertW` -/

namespace Real

noncomputable section

section SeriesDefs

/-- The $m$-th term of the Maclaurin series of `Real.lambertW`: $0$ for $m = 0$ and
$\frac{(-m)^{m-1}}{m!} x^m$ for $m \ge 1$. -/
def lambertWSeriesTerm (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0 else ((-(m : ℝ)) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m

/-- Definitional unfolding of `Real.lambertWSeriesTerm`. -/
theorem lambertWSeriesTerm_def (m : ℕ) (x : ℝ) : lambertWSeriesTerm m x =
    if m = 0 then 0 else ((-(m : ℝ)) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m := by rfl

/-- The $m$-th term of the Cayley tree series $T(x) = -W_0(-x)$: $0$ for $m = 0$ and
$\frac{m^{m-1}}{m!} x^m$ for $m \ge 1$. -/
def treeSeriesTerm (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0 else ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m

/-- Definitional unfolding of `Real.treeSeriesTerm`. -/
theorem treeSeriesTerm_def (m : ℕ) (x : ℝ) : treeSeriesTerm m x =
    if m = 0 then 0 else ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m := by rfl

/-- The $M$-th partial sum $\sum_{m=1}^{M} \frac{m^{m-1}}{m!} x^m$ of the Cayley tree series. -/
def treeSeriesPartialSum (M : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Icc 1 M, treeSeriesTerm m x

/-- Definitional unfolding of `Real.treeSeriesPartialSum`. -/
theorem treeSeriesPartialSum_def (M : ℕ) (x : ℝ) :
    treeSeriesPartialSum M x = ∑ m ∈ Icc 1 M, treeSeriesTerm m x := by rfl

private def treeSeriesDerivTerm (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0 else ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * x ^ (m - 1)

@[simp, grind =] theorem lambertWSeriesTerm_zero (x : ℝ) : lambertWSeriesTerm 0 x = 0 := by
  simp [lambertWSeriesTerm_def]

@[simp, grind =] theorem lambertWSeriesTerm_at_zero (m : ℕ) : lambertWSeriesTerm m 0 = 0 := by
  rw [lambertWSeriesTerm_def]; split_ifs with hm <;> simp [hm]

theorem lambertWSeriesTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    lambertWSeriesTerm m x = ((-(m : ℝ)) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m := by
  rw [lambertWSeriesTerm_def, ite_eq_right hm]

theorem lambertWSeriesTerm_succ (m : ℕ) (x : ℝ) : lambertWSeriesTerm (m + 1) x =
    ((-(m + 1 : ℝ)) ^ m / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
  rw [lambertWSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]

@[simp, grind =] theorem treeSeriesTerm_zero (x : ℝ) : treeSeriesTerm 0 x = 0 := by
  simp [treeSeriesTerm_def]

@[simp, grind =] theorem treeSeriesTerm_at_zero (m : ℕ) : treeSeriesTerm m 0 = 0 := by
  rw [treeSeriesTerm_def]; split_ifs with hm <;> simp [hm]

theorem treeSeriesTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    treeSeriesTerm m x = ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * x ^ m := by
  rw [treeSeriesTerm_def, ite_eq_right hm]

theorem treeSeriesTerm_succ (m : ℕ) (x : ℝ) :
    treeSeriesTerm (m + 1) x = (((m + 1 : ℝ) ^ m) / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by
  rw [treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]

private lemma treeSeriesDerivTerm_zero (x : ℝ) : treeSeriesDerivTerm 0 x = 0 := by
  simp [treeSeriesDerivTerm]

private lemma treeSeriesDerivTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    treeSeriesDerivTerm m x = ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * x ^ (m - 1) := by
  simp [treeSeriesDerivTerm, hm]

/-- Sign duality: `lambertWSeriesTerm m x = -treeSeriesTerm m (-x)`. -/
theorem lambertWSeriesTerm_eq_neg_treeSeriesTerm_neg (m : ℕ) (x : ℝ) :
    lambertWSeriesTerm m x = -treeSeriesTerm m (-x) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [lambertWSeriesTerm_succ, treeSeriesTerm_succ,
      show (-(k + 1 : ℝ)) ^ k = (-1 : ℝ) ^ k * (k + 1 : ℝ) ^ k by
        rw [neg_eq_neg_one_mul, mul_pow],
      show (-x) ^ (k + 1) = -((-1 : ℝ) ^ k * x ^ (k + 1)) by
        rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring]; ring

/-- Reverse sign duality: `treeSeriesTerm m x = -lambertWSeriesTerm m (-x)`. -/
theorem treeSeriesTerm_eq_neg_lambertWSeriesTerm_neg (m : ℕ) (x : ℝ) :
    treeSeriesTerm m x = -lambertWSeriesTerm m (-x) := by
  rw [lambertWSeriesTerm_eq_neg_treeSeriesTerm_neg, neg_neg, neg_neg]

theorem treeSeriesTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ treeSeriesTerm m x := by
  rw [treeSeriesTerm_def]; split_ifs
  · exact le_rfl
  · positivity

theorem treeSeriesTerm_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < treeSeriesTerm m x := by
  rw [treeSeriesTerm_of_ne_zero (by omega)]
  have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m); positivity

theorem abs_treeSeriesTerm (m : ℕ) (x : ℝ) : |treeSeriesTerm m x| = treeSeriesTerm m |x| := by
  cases m with
  | zero => simp
  | succ k =>
    rw [treeSeriesTerm_succ, treeSeriesTerm_succ, abs_mul, abs_pow, abs_of_nonneg (by positivity)]

theorem abs_lambertWSeriesTerm (m : ℕ) (x : ℝ) :
    |lambertWSeriesTerm m x| = treeSeriesTerm m |x| := by
  rw [lambertWSeriesTerm_eq_neg_treeSeriesTerm_neg, abs_neg, abs_treeSeriesTerm, abs_neg]

@[simp, grind =] theorem treeSeriesPartialSum_zero (x : ℝ) : treeSeriesPartialSum 0 x = 0 := by
  simp [treeSeriesPartialSum_def]

@[simp, grind =] theorem treeSeriesPartialSum_at_zero (M : ℕ) : treeSeriesPartialSum M 0 = 0 := by
  simp [treeSeriesPartialSum_def]

@[simp, grind =] theorem treeSeriesPartialSum_succ (M : ℕ) (x : ℝ) :
    treeSeriesPartialSum (M + 1) x = treeSeriesPartialSum M x + treeSeriesTerm (M + 1) x := by
  rw [treeSeriesPartialSum_def, treeSeriesPartialSum_def, icc_one_succ, sum_insert (by simp),
    add_comm]

/-- Partial sums written over `Finset.range (M + 1)`. -/
theorem treeSeriesPartialSum_eq_sum_range (M : ℕ) (x : ℝ) :
    treeSeriesPartialSum M x = ∑ m ∈ range (M + 1), treeSeriesTerm m x := by
  induction M with
  | zero => simp
  | succ M ih => rw [treeSeriesPartialSum_succ, sum_range_succ, ih]

end SeriesDefs

/-! ### Factorial domination, summability, and Maclaurin series identities -/

section MaclaurinSeries

private lemma mul_exp_one_lt_one {r : ℝ} (hr : r < exp (-1)) : r * exp 1 < 1 :=
  (mul_lt_mul_of_pos_right hr (exp_pos 1)).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero])

private lemma factorial_succ_cast (k : ℕ) :
    ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_succ k

private lemma pow_div_factorial_le_exp_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ exp 1 ^ n := by
  rw [← exp_natCast_mul, mul_one]; exact pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n

private lemma norm_treeSeriesDerivTerm_le {m : ℕ} {x r : ℝ} (hxr : |x| ≤ r) :
    ‖treeSeriesDerivTerm m x‖ ≤ exp 1 * (r * exp 1) ^ (m - 1) := by
  cases m with
  | zero => simp [treeSeriesDerivTerm_zero, (exp_pos 1).le]
  | succ k =>
    have hcoeff : ((k + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [factorial_succ_cast, pow_succ']
      field_simp [Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [Real.norm_eq_abs, treeSeriesDerivTerm_of_ne_zero (Nat.add_one_ne_zero k),
      Nat.add_sub_cancel, abs_mul, abs_pow, abs_of_nonneg (by positivity), hcoeff]
    exact (mul_le_mul ((pow_div_factorial_le_exp_pow (k + 1)).trans_eq (pow_succ' (exp 1) k))
      (pow_le_pow_left₀ (abs_nonneg x) hxr k) (by positivity) (by positivity)).trans_eq
      (by rw [mul_pow]; ring)

private lemma norm_mul_treeSeriesTerm_le {m : ℕ} {x r : ℝ} (hxr : |x| ≤ r) :
    ‖(m : ℝ) * treeSeriesTerm m x‖ ≤ (r * exp 1) ^ m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Real.norm_eq_abs, treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k), Nat.add_sub_cancel,
      ← mul_assoc, mul_div_assoc', ← pow_succ', abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (pow_div_factorial_le_exp_pow (k + 1))
      (pow_le_pow_left₀ (abs_nonneg x) hxr (k + 1)) (by positivity) (by positivity)).trans_eq
      (by rw [mul_pow, mul_comm])

private lemma norm_treeSeriesTerm_le {m : ℕ} {x r : ℝ} (hxr : |x| ≤ r) :
    ‖treeSeriesTerm m x‖ ≤ (r * exp 1) ^ m := by
  cases m with
  | zero => simp
  | succ k =>
    exact ((le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).trans_eq
      (by rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)])).trans
      (norm_mul_treeSeriesTerm_le hxr)

private lemma summable_norm_mul_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun m : ℕ ↦ ‖(m : ℝ) * treeSeriesTerm m x‖ :=
  (summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one hx)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ norm_mul_treeSeriesTerm_le le_rfl

private lemma summable_norm_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun m : ℕ ↦ ‖treeSeriesTerm m x‖ :=
  (summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one hx)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ norm_treeSeriesTerm_le le_rfl

private lemma summable_treeSeriesDerivTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun m : ℕ ↦ treeSeriesDerivTerm m x := by
  have hgeom : Summable fun m : ℕ ↦ exp 1 * (|x| * exp 1) ^ (m - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_sub_cancel] using
      (summable_geometric_of_lt_one (by positivity) (mul_exp_one_lt_one hx)).mul_left (exp 1)
  exact (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦
    norm_treeSeriesDerivTerm_le le_rfl).of_norm

/-- The Cayley tree series $\sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m$ is summable for
$|x| < e^{-1}$. -/
theorem summable_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun m : ℕ ↦ treeSeriesTerm m x := (summable_norm_treeSeriesTerm hx).of_norm

/-- The Lambert $W$ Maclaurin series $\sum_{m=1}^{\infty} \frac{(-m)^{m-1}}{m!} x^m$ is summable
for $|x| < e^{-1}$. -/
theorem summable_lambertWSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun m : ℕ ↦ lambertWSeriesTerm m x :=
  (summable_treeSeriesTerm (by simpa [abs_neg] using hx)).neg.congr fun m ↦
    (lambertWSeriesTerm_eq_neg_treeSeriesTerm_neg m x).symm

private lemma hasDerivAt_treeSeriesTerm (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ treeSeriesTerm m y) (treeSeriesDerivTerm m x) x := by
  cases m with
  | zero => simpa [treeSeriesTerm_zero, treeSeriesDerivTerm_zero] using hasDerivAt_const x (0 : ℝ)
  | succ k =>
    have hfun : (fun y ↦ treeSeriesTerm (k + 1) y) =
        fun y ↦ (((k + 1 : ℕ) : ℝ) ^ k / ((k + 1).factorial : ℝ)) * y ^ (k + 1) :=
      funext fun y ↦ by rw [treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k), Nat.add_sub_cancel]
    rw [hfun]
    convert (hasDerivAt_pow (k + 1) x).const_mul
      (((k + 1 : ℕ) : ℝ) ^ k / ((k + 1).factorial : ℝ)) using 1
    rw [treeSeriesDerivTerm_of_ne_zero (Nat.add_one_ne_zero k), Nat.add_sub_cancel,
      factorial_succ_cast]
    field_simp [Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma mul_treeSeriesDerivTerm (m : ℕ) (x : ℝ) :
    x * treeSeriesDerivTerm m x = (m : ℝ) * treeSeriesTerm m x := by
  cases m with
  | zero => simp [treeSeriesDerivTerm_zero]
  | succ k =>
    rw [treeSeriesDerivTerm_of_ne_zero (Nat.add_one_ne_zero k),
      treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k), Nat.add_sub_cancel, factorial_succ_cast,
      pow_succ']
    field_simp [Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma hasDerivAt_tsum_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    HasDerivAt (fun y ↦ ∑' m, treeSeriesTerm m y) (∑' m, treeSeriesDerivTerm m x) x := by
  set r : ℝ := (|x| + exp (-1)) / 2
  have hxr : |x| < r := by simp only [r]; linarith
  have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
  have hu : Summable fun m : ℕ ↦ exp 1 * (r * exp 1) ^ (m - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_sub_cancel] using
      (summable_geometric_of_lt_one (by positivity)
        (mul_exp_one_lt_one (show r < exp (-1) by simp only [r]; linarith))).mul_left (exp 1)
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) hu isOpen_Ioo isPreconnected_Ioo
    (fun m y _ ↦ hasDerivAt_treeSeriesTerm m y)
    (fun _ _ hy ↦ norm_treeSeriesDerivTerm_le (abs_lt.mpr hy).le)
    (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hr0, hr0⟩)
    (by simp [treeSeriesTerm_at_zero]) (Set.mem_Ioo.mpr (abs_lt.mp hxr))

private lemma mul_tsum_treeSeriesDerivTerm_ode {x : ℝ} (hx : |x| < exp (-1)) :
    x * (∑' m : ℕ, treeSeriesDerivTerm m x) * (1 - ∑' m : ℕ, treeSeriesTerm m x) =
      ∑' m : ℕ, treeSeriesTerm m x := by
  have hsm := summable_norm_mul_treeSeriesTerm hx
  have hst := summable_norm_treeSeriesTerm hx
  have hx_mul : x * (∑' m : ℕ, treeSeriesDerivTerm m x) =
      ∑' m : ℕ, (m : ℝ) * treeSeriesTerm m x := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ mul_treeSeriesDerivTerm m x
  have hcauchy :
      (∑' m : ℕ, (m : ℝ) * treeSeriesTerm m x) * (∑' m : ℕ, treeSeriesTerm m x) =
        ∑' n : ℕ, ((n : ℝ) * treeSeriesTerm n x - treeSeriesTerm n x) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsm hst]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
      ((k : ℝ) * treeSeriesTerm k x) * treeSeriesTerm j x)]
    rcases n with _ | m
    · simp
    · set N : ℕ := m + 1
      rw [sum_range_succ, Nat.sub_self, treeSeriesTerm_zero, mul_zero, add_zero, sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [← sum_icc_one_eq_sum_range m (fun k ↦ ((k : ℝ) * treeSeriesTerm k x) *
        treeSeriesTerm (N - k) x), show m = N - 1 by omega]
      have hterm : ∀ k ∈ Icc 1 (N - 1),
          ((k : ℝ) * treeSeriesTerm k x) * treeSeriesTerm (N - k) x =
            (x ^ N / (N.factorial : ℝ)) *
              ((N.choose k : ℝ) * (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k - 1)) := by
        intro k hk; have ⟨hk1, hkN⟩ := mem_Icc.mp hk
        rw [treeSeriesTerm_of_ne_zero (by omega), treeSeriesTerm_of_ne_zero (by omega)]
        have hch : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
            (N.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ N)
        have hfac : (N.factorial : ℝ) ≠ 0 ∧ (k.factorial : ℝ) ≠ 0 ∧
            ((N - k).factorial : ℝ) ≠ 0 :=
          ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
           Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
           Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)⟩
        have hkpow : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1; rw [Nat.add_sub_cancel, pow_succ']
        have hxpow : x ^ k * x ^ (N - k) = x ^ N := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hl : (k : ℝ) * ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ) * x ^ k) *
            (((N - k : ℕ) : ℝ) ^ (N - k - 1) / ((N - k).factorial : ℝ) * x ^ (N - k)) =
            ((k : ℝ) * (k : ℝ) ^ (k - 1)) * ((N - k : ℕ) : ℝ) ^ (N - k - 1) *
              (x ^ k * x ^ (N - k)) / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by ring
        rw [hl, hkpow, hxpow]
        field_simp [hfac.1, hfac.2.1, hfac.2.2]
        rw [← hch]; ring
      rw [sum_congr rfl hterm, ← mul_sum]
      have hcast : (∑ k ∈ Icc 1 (N - 1), (N.choose k : ℝ) * (k : ℝ) ^ k *
          ((N - k : ℕ) : ℝ) ^ (N - k - 1)) + (N : ℝ) ^ (N - 1) = (N : ℝ) ^ N := by
        exact_mod_cast Nat.sum_choose_mul_pow_mul_pow_sub_one (Nat.succ_pos m)
      have hNpow : (N : ℝ) * (N : ℝ) ^ (N - 1) = (N : ℝ) ^ N := by
        rw [show N - 1 = m by omega, show N = m + 1 from rfl, pow_succ']
      rw [show ∑ k ∈ Icc 1 (N - 1), (N.choose k : ℝ) * (k : ℝ) ^ k *
            ((N - k : ℕ) : ℝ) ^ (N - k - 1) = (N : ℝ) ^ N - (N : ℝ) ^ (N - 1) by linarith,
        treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m), ← hNpow]; ring
  rw [hsm.of_norm.tsum_sub hst.of_norm] at hcauchy
  rw [hx_mul]; linear_combination -hcauchy

/-- Functional equation of the Cayley tree power series on $(-e^{-1}, e^{-1})$:
$T(x) e^{-T(x)} = x$. -/
theorem tsum_treeSeriesTerm_mul_exp_neg {x : ℝ} (hx : |x| < exp (-1)) :
    (∑' m, treeSeriesTerm m x) * exp (-(∑' m, treeSeriesTerm m x)) = x := by
  let T : ℝ → ℝ := fun y ↦ ∑' m, treeSeriesTerm m y
  let T' : ℝ → ℝ := fun y ↦ ∑' m, treeSeriesDerivTerm m y
  let h : ℝ → ℝ := fun y ↦ T y * exp (-T y)
  have hT0 : T 0 = 0 := by simp [T, treeSeriesTerm_at_zero]
  have hT'0 : T' 0 = 1 := by
    have hsupp : ∀ m : ℕ, m ≠ 1 → treeSeriesDerivTerm m 0 = 0 := fun m hm ↦ by
      rcases m with _ | _ | j
      · exact treeSeriesDerivTerm_zero 0
      · exact absurd rfl hm
      · rw [treeSeriesDerivTerm_of_ne_zero (Nat.add_one_ne_zero _), Nat.add_sub_cancel,
          zero_pow (Nat.add_one_ne_zero j), mul_zero]
    rw [show T' 0 = ∑' m, treeSeriesDerivTerm m 0 from rfl, tsum_eq_single 1 hsupp,
      treeSeriesDerivTerm_of_ne_zero one_ne_zero]; simp
  have hderiv_h :
      ∀ {y : ℝ}, |y| < exp (-1) → HasDerivAt h (T' y * (1 - T y) * exp (-T y)) y := by
    intro y hy; have hTy := hasDerivAt_tsum_treeSeriesTerm hy
    convert hTy.fun_mul (hTy.fun_neg).exp using 1; ring
  have h0 : h 0 = 0 := by simp [h, hT0]
  have hlim_zero : Tendsto (fun y ↦ h y / y) (𝓝[≠] 0) (𝓝 1) := by
    have hd0 : HasDerivAt h 1 0 := by
      simpa [hT0, hT'0] using hderiv_h (by simpa [abs_zero] using exp_pos (-1) : |(0 : ℝ)| < _)
    simpa [smul_eq_mul, h0, div_eq_inv_mul] using hd0.tendsto_slope_zero
  have hq_deriv :
      ∀ {y : ℝ}, |y| < exp (-1) → y ≠ 0 → HasDerivAt (fun z ↦ h z / z) 0 y := by
    intro y hy hy0
    convert (hderiv_h hy).fun_div (hasDerivAt_id' y) hy0 using 1
    rw [show T' y * (1 - T y) * exp (-T y) * y - h y * 1 =
      (y * T' y * (1 - T y) - T y) * exp (-T y) by dsimp only [h]; ring,
      sub_eq_zero.mpr (mul_tsum_treeSeriesDerivTerm_ode hy), zero_mul, zero_div]
  have hside : ∀ {a b : ℝ} {l : Filter ℝ} [l.NeBot],
      (∀ y ∈ Set.Ioo a b, |y| < exp (-1) ∧ y ≠ 0) →
      x ∈ Set.Ioo a b → l ≤ 𝓝[≠] 0 → Set.Ioo a b ∈ l → h x = x := by
    intro a b l _ hab hxmem hle hmem
    have hconst : ∀ y ∈ Set.Ioo a b, h y / y = h x / x := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hq_deriv (hab z hz).1 (hab z hz).2).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hq_deriv (hab z hz).1 (hab z hz).2).deriv) hy hxmem
    have hlim_c : Tendsto (fun y ↦ h y / y) l (𝓝 (h x / x)) :=
      tendsto_const_nhds.congr' (by filter_upwards [hmem] with y hy; exact (hconst y hy).symm)
    exact (div_eq_one_iff_eq (hab x hxmem).2).mp
      (tendsto_nhds_unique hlim_c (hlim_zero.mono_left hle))
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · exact hside (l := 𝓝[<] 0)
      (fun y hy ↦ ⟨abs_lt.mpr ⟨hy.1, hy.2.trans (exp_pos (-1))⟩, hy.2.ne⟩)
      ⟨(abs_lt.mp hx).1, hxneg⟩ (nhdsWithin_mono 0 fun _ hy ↦ ne_of_lt hy)
      (Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1))))
  · exact h0
  · have he := exp_pos (-1)
    exact hside (l := 𝓝[>] 0)
      (fun y hy ↦ ⟨abs_lt.mpr ⟨(neg_lt_zero.mpr he).trans hy.1, hy.2⟩, hy.1.ne'⟩)
      ⟨hxpos, (abs_lt.mp hx).2⟩ (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)
      (Ioo_mem_nhdsGT he)

/-- Strict branch bound for the Cayley tree series: $\sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m < 1$
for every $|x| < e^{-1}$. -/
theorem tsum_treeSeriesTerm_lt_one {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' m, treeSeriesTerm m x < 1 := by
  by_contra hge; push Not at hge
  let T : ℝ → ℝ := fun y ↦ ∑' m, treeSeriesTerm m y
  have hcont : ContinuousOn T (Set.Ioo (-exp (-1)) (exp (-1))) := fun y hy ↦
    (hasDerivAt_tsum_treeSeriesTerm (abs_lt.mpr hy)).continuousAt.continuousWithinAt
  have hsub : Set.uIcc 0 x ⊆ Set.Ioo (-exp (-1)) (exp (-1)) :=
    (convex_Ioo _ _).ordConnected.uIcc_subset
      (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr (exp_pos (-1)), exp_pos (-1)⟩) (abs_lt.mp hx)
  have hmem : (1 : ℝ) ∈ Set.uIcc (T 0) (T x) :=
    Set.Icc_subset_uIcc ⟨by simp [T, treeSeriesTerm_at_zero], hge⟩
  obtain ⟨x₀, hx₀, hTx₀⟩ := intermediate_value_uIcc (hcont.mono hsub) hmem
  have hx₀' := hsub hx₀
  have heq := tsum_treeSeriesTerm_mul_exp_neg (abs_lt.mpr hx₀')
  change T x₀ * exp (-T x₀) = x₀ at heq; rw [hTx₀, one_mul] at heq; linarith [hx₀'.2]

/-- **Cayley tree Maclaurin series**: for every $x \in (-e^{-1}, e^{-1})$,
`HasSum (fun m ↦ treeSeriesTerm m x) (-lambertW (-x))`. -/
theorem hasSum_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun m ↦ treeSeriesTerm m x) (-lambertW (-x)) := by
  have hge : -exp (-1) ≤ -x := by linarith [(abs_lt.mp hx).2]
  have hw : -1 ≤ -(∑' m, treeSeriesTerm m x) := by linarith [tsum_treeSeriesTerm_lt_one hx]
  have hW := (lambertW_eq_iff hge hw).mpr (by rw [neg_mul, tsum_treeSeriesTerm_mul_exp_neg hx])
  rw [show -lambertW (-x) = ∑' m, treeSeriesTerm m x by linarith]
  exact (summable_treeSeriesTerm hx).hasSum

/-- **Cayley tree series evaluation**: for every $x \in (-e^{-1}, e^{-1})$,
$\sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m = -W_0(-x)$. -/
theorem tsum_treeSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' m, treeSeriesTerm m x = -lambertW (-x) := (hasSum_treeSeriesTerm hx).tsum_eq

/-- **Maclaurin series of `Real.lambertW`**: for every $x \in (-e^{-1}, e^{-1})$,
`HasSum (fun m ↦ lambertWSeriesTerm m x) (lambertW x)`. -/
theorem hasSum_lambertWSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun m ↦ lambertWSeriesTerm m x) (lambertW x) := by
  have hneg := (hasSum_treeSeriesTerm (x := -x) (by simpa [abs_neg] using hx)).neg
  rw [neg_neg, neg_neg] at hneg
  exact hneg.congr_fun fun m ↦ lambertWSeriesTerm_eq_neg_treeSeriesTerm_neg m x

/-- **Maclaurin series evaluation of `Real.lambertW`**: for every $x \in (-e^{-1}, e^{-1})$,
$\sum_{m=1}^{\infty} \frac{(-m)^{m-1}}{m!} x^m = W_0(x)$. -/
theorem tsum_lambertWSeriesTerm {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' m, lambertWSeriesTerm m x = lambertW x := (hasSum_lambertWSeriesTerm hx).tsum_eq

end MaclaurinSeries

/-! ### Partial sums, monotonicity, convergence, and termwise derivatives -/

section PartialSums

/-- Nonnegativity of the partial sums of the Cayley tree series for $x \ge 0$. -/
theorem treeSeriesPartialSum_nonneg {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    0 ≤ treeSeriesPartialSum M x := sum_nonneg fun m _ ↦ treeSeriesTerm_nonneg hx m

/-- Positivity of the partial sums of the Cayley tree series for $M \ge 1$ and $x > 0$. -/
theorem treeSeriesPartialSum_pos {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    0 < treeSeriesPartialSum M x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM; rw [treeSeriesPartialSum_succ]
  linarith [treeSeriesPartialSum_nonneg hx.le k, treeSeriesTerm_pos (Nat.succ_pos k) hx]

/-- Strict monotonicity of $M \mapsto \sum_{m=1}^{M} \frac{m^{m-1}}{m!} x^m$ for $x > 0$. -/
theorem strictMono_treeSeriesPartialSum_nat {x : ℝ} (hx : 0 < x) :
    StrictMono (fun M : ℕ ↦ treeSeriesPartialSum M x) :=
  strictMono_nat_of_lt_succ fun M ↦ by
    rw [treeSeriesPartialSum_succ]
    exact lt_add_of_pos_right _ (treeSeriesTerm_pos (Nat.succ_pos M) hx)

/-- Upper bound `treeSeriesPartialSum M x ≤ -lambertW (-x)` for $0 \le x < e^{-1}$. -/
theorem treeSeriesPartialSum_le_neg_lambertW {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < exp (-1)) (M : ℕ) :
    treeSeriesPartialSum M x ≤ -lambertW (-x) := by
  have hx_abs : |x| < exp (-1) := by rwa [abs_of_nonneg hx0]
  rw [treeSeriesPartialSum_eq_sum_range, ← tsum_treeSeriesTerm hx_abs]
  exact (summable_treeSeriesTerm hx_abs).sum_le_tsum (range (M + 1))
    (fun m _ ↦ treeSeriesTerm_nonneg hx0 m)

/-- Strict upper bound `treeSeriesPartialSum M x < -lambertW (-x)` for $0 < x < e^{-1}$. -/
theorem treeSeriesPartialSum_lt_neg_lambertW {x : ℝ} (hx0 : 0 < x) (hx : x < exp (-1)) (M : ℕ) :
    treeSeriesPartialSum M x < -lambertW (-x) :=
  (strictMono_treeSeriesPartialSum_nat hx0 (Nat.lt_succ_self M)).trans_le
    (treeSeriesPartialSum_le_neg_lambertW hx0.le hx (M + 1))

/-- Convergence of the partial sums of the Cayley tree series to $-W_0(-x)$ on $(-e^{-1}, e^{-1})$.
-/
theorem tendsto_treeSeriesPartialSum {x : ℝ} (hx : |x| < exp (-1)) :
    Tendsto (fun M : ℕ ↦ treeSeriesPartialSum M x) atTop (𝓝 (-lambertW (-x))) :=
  ((hasSum_treeSeriesTerm hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M ↦
    (treeSeriesPartialSum_eq_sum_range M x).symm

/-- Exact derivative of the $M$-th partial sum `treeSeriesPartialSum M`. -/
theorem hasDerivAt_treeSeriesPartialSum (M : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ treeSeriesPartialSum M y)
      (∑ m ∈ Icc 1 M, ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * x ^ (m - 1)) x := by
  have hfun : (fun y ↦ treeSeriesPartialSum M y) =
      fun y ↦ ∑ m ∈ Icc 1 M, treeSeriesTerm m y :=
    funext fun y ↦ treeSeriesPartialSum_def M y
  rw [hfun]
  convert HasDerivAt.fun_sum (u := Icc 1 M) fun m _ ↦ hasDerivAt_treeSeriesTerm m x using 1
  exact sum_congr rfl fun m hm ↦ (treeSeriesDerivTerm_of_ne_zero (by
    have := (mem_Icc.mp hm).1; omega) x).symm

/-- Derivative of $y \mapsto -W_0(-y)$ on $(-e^{-1}, e^{-1})$:
$(-W_0(-y))' = \bigl((1 + W_0(-y)) e^{W_0(-y)}\bigr)^{-1}$. -/
theorem hasDerivAt_neg_lambertW_neg {x : ℝ} (hx : |x| < exp (-1)) :
    HasDerivAt (fun y ↦ -lambertW (-y)) (((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹) x := by
  have hcomp := (hasDerivAt_lambertW (by linarith [(abs_lt.mp hx).2])).comp x (hasDerivAt_neg x)
  change HasDerivAt (-(lambertW ∘ fun y ↦ -y)) _ x
  convert hcomp.neg using 1
  rw [exp_neg, mul_neg_one, neg_neg, div_eq_inv_mul, mul_inv, mul_comm]

/-- Explicit derivative formula for $y \mapsto -W_0(-y)$ on $(-e^{-1}, e^{-1})$. -/
theorem deriv_neg_lambertW_neg {x : ℝ} (hx : |x| < exp (-1)) :
    deriv (fun y ↦ -lambertW (-y)) x = ((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹ :=
  (hasDerivAt_neg_lambertW_neg hx).deriv

/-- Convergence of the partial sums of the termwise derivative series to
`deriv (fun y ↦ -lambertW (-y)) x` on $(-e^{-1}, e^{-1})$. -/
theorem tendsto_deriv_treeSeriesPartialSum {x : ℝ} (hx : |x| < exp (-1)) :
    Tendsto (fun M : ℕ ↦
      ∑ m ∈ Icc 1 M, ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * x ^ (m - 1))
      atTop (𝓝 (deriv (fun y ↦ -lambertW (-y)) x)) := by
  have hsum : HasSum (fun m ↦ treeSeriesDerivTerm m x) (deriv (fun y ↦ -lambertW (-y)) x) := by
    have heq : (fun y ↦ ∑' m, treeSeriesTerm m y) =ᶠ[𝓝 x] (fun y ↦ -lambertW (-y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with y hy
      exact tsum_treeSeriesTerm (abs_lt.mpr hy)
    rw [((hasDerivAt_tsum_treeSeriesTerm hx).congr_of_eventuallyEq heq.symm).deriv]
    exact (summable_treeSeriesDerivTerm hx).hasSum
  refine (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
  dsimp only [Function.comp_apply]
  induction M with
  | zero => simp [treeSeriesDerivTerm_zero]
  | succ M ih =>
    rw [sum_range_succ, ih, icc_one_succ, sum_insert (by simp), add_comm,
      treeSeriesDerivTerm_of_ne_zero (Nat.add_one_ne_zero M)]

/-- Convergence of the partial sums of the termwise derivative series to
$\bigl((1 + W_0(-x)) e^{W_0(-x)}\bigr)^{-1}$ on $(-e^{-1}, e^{-1})$. -/
theorem tendsto_deriv_treeSeriesPartialSum_inv {x : ℝ} (hx : |x| < exp (-1)) :
    Tendsto (fun M : ℕ ↦
      ∑ m ∈ Icc 1 M, ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * x ^ (m - 1))
      atTop (𝓝 (((1 + lambertW (-x)) * exp (lambertW (-x)))⁻¹)) := by
  rw [← deriv_neg_lambertW_neg hx]; exact tendsto_deriv_treeSeriesPartialSum hx

end PartialSums

/-! ### Shifted log-reciprocal-square equation solved by Lambert $W$ -/

section LogRecipSq

/-- Sharp exponential bound: for all $\theta \in \mathbb{R}$ and $c \ge 0$,
$\theta e^{-2(\theta + c)} \le \frac{1}{2} e^{-1}$. -/
theorem theta_mul_exp_neg_two_mul_le_half_exp_neg_one {θ c : ℝ} (hc : 0 ≤ c) :
    θ * exp (-2 * (θ + c)) ≤ exp (-1) / 2 := by
  rcases le_total θ 0 with hθ | hθ
  · exact (mul_nonpos_of_nonpos_of_nonneg hθ (exp_pos _).le).trans (by positivity)
  · have h2 := mul_exp_neg_le_exp_neg_one (2 * θ)
    have h1 : exp (-2 * c) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hmul : θ * exp (-2 * (θ + c)) = (θ * exp (-(2 * θ))) * exp (-2 * c) := by
      rw [mul_assoc, ← exp_add]; congr 2; ring
    have hle := mul_le_mul_of_nonneg_left h1 (mul_nonneg hθ (exp_pos (-(2 * θ))).le)
    linarith

/-- Strict exponential bound: for all $\theta \in \mathbb{R}$ and $c \ge 0$,
$\theta e^{-2(\theta + c)} < e^{-1}$. -/
theorem theta_mul_exp_neg_two_mul_lt_exp_neg_one {θ c : ℝ} (hc : 0 ≤ c) :
    θ * exp (-2 * (θ + c)) < exp (-1) := by
  linarith [theta_mul_exp_neg_two_mul_le_half_exp_neg_one (θ := θ) hc, exp_pos (-1)]

/-- Radius-of-convergence membership: for $\theta \ge 0$ and $c \ge 0$,
$|\theta e^{-2(\theta + c)}| < e^{-1}$. -/
theorem abs_theta_mul_exp_neg_two_mul_lt_exp_neg_one {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    |θ * exp (-2 * (θ + c))| < exp (-1) := by
  rw [abs_of_nonneg (mul_nonneg hθ (exp_pos _).le)]
  exact theta_mul_exp_neg_two_mul_lt_exp_neg_one hc

/-- Positivity of the closed-form Lambert-$W$ root: for $\theta > 0$ and $c \ge 0$,
$0 < e^{\theta + c} e^{\frac{1}{2} W_0(-\theta e^{-2(\theta + c)})} - 1$. -/
theorem exp_mul_exp_half_lambertW_sub_one_pos {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) :
    0 < exp (θ + c) * exp ((1 / 2) * lambertW (-θ * exp (-2 * (θ + c)))) - 1 := by
  set z : ℝ := θ * exp (-2 * (θ + c))
  have hnegz_gt : -exp (-1) < -z := by
    linarith [theta_mul_exp_neg_two_mul_lt_exp_neg_one (θ := θ) hc]
  rw [show -θ * exp (-2 * (θ + c)) = -z by simp only [z]; ring, ← exp_add]
  have hW_gt : -2 * (θ + c) < lambertW (-z) := by
    rcases le_or_gt (-2 * (θ + c)) (-1) with hle | hgt
    · exact hle.trans_lt (lambertW_neg_one_lt hnegz_gt)
    · have harg_lt : (-2 * (θ + c)) * exp (-2 * (θ + c)) < -z := by
        simpa only [z, neg_mul] using
          mul_lt_mul_of_pos_right (by linarith : -2 * (θ + c) < -θ) (exp_pos (-2 * (θ + c)))
      have hu := mul_exp_neg_le_exp_neg_one (2 * (θ + c))
      rw [show -(2 * (θ + c)) = -2 * (θ + c) by ring] at hu
      exact (lambertW_mul_exp_self hgt.le).symm.trans_lt
        (lambertW_strictMonoOn (Set.mem_Ici.mpr (by linarith)) hnegz_gt.le harg_lt)
  linarith [one_lt_exp_iff.mpr (by linarith : 0 < (θ + c) + (1 / 2) * lambertW (-z))]

/-- Strict upper bound on the closed-form Lambert-$W$ root: for $\theta > 0$ and $c \ge 0$,
$e^{\theta + c} e^{\frac{1}{2} W_0(-\theta e^{-2(\theta + c)})} - 1 < e^{\theta + c} - 1$. -/
theorem exp_mul_exp_half_lambertW_sub_one_lt {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) :
    exp (θ + c) * exp ((1 / 2) * lambertW (-θ * exp (-2 * (θ + c)))) - 1 < exp (θ + c) - 1 := by
  have hz_pos : 0 < θ * exp (-2 * (θ + c)) := mul_pos hθ (exp_pos _)
  have hz_lt : θ * exp (-2 * (θ + c)) < exp (-1) := theta_mul_exp_neg_two_mul_lt_exp_neg_one hc
  have hW_neg : lambertW (-θ * exp (-2 * (θ + c))) < 0 := by
    rw [show -θ * exp (-2 * (θ + c)) = -(θ * exp (-2 * (θ + c))) by ring, ← lambertW_zero]
    exact lambertW_strictMonoOn (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith [exp_pos (-1)])) (by linarith)
  linarith [mul_lt_mul_of_pos_left (exp_lt_one_iff.mpr (by linarith : (1 / 2) *
    lambertW (-θ * exp (-2 * (θ + c))) < 0)) (exp_pos (θ + c))]

/-- Tree-series representation of the closed-form Lambert-$W$ root for $\theta \ge 0$ and
$c \ge 0$. -/
theorem exp_mul_exp_half_lambertW_sub_one_eq_tsum {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    exp (θ + c) * exp ((1 / 2) * lambertW (-θ * exp (-2 * (θ + c)))) - 1 =
      exp (θ + c - (1 / 2) * ∑' m, treeSeriesTerm m (θ * exp (-2 * (θ + c)))) - 1 := by
  rw [tsum_treeSeriesTerm (abs_theta_mul_exp_neg_two_mul_lt_exp_neg_one hθ hc), ← exp_add,
    show -(θ * exp (-2 * (θ + c))) = -θ * exp (-2 * (θ + c)) by ring]
  congr 2; ring

/-- **Exact Lambert-$W$ solution of the shifted log-reciprocal-square equation**: for all
$\theta \in \mathbb{R}$, $c \ge 0$, and $\gamma \ge 0$,
$\ln(1 + \gamma) - (\theta + c) + \frac{\theta}{2 (1 + \gamma)^2} = 0
  \iff \gamma = e^{\theta + c} e^{\frac{1}{2} W_0(-\theta e^{-2(\theta + c)})} - 1$. -/
theorem log_one_add_add_div_two_mul_sq_eq_iff {θ c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    log (1 + γ) - (θ + c) + θ / (2 * (1 + γ) ^ 2) = 0 ↔
      γ = exp (θ + c) * exp ((1 / 2) * lambertW (-θ * exp (-2 * (θ + c)))) - 1 := by
  set z : ℝ := θ * exp (-2 * (θ + c))
  have hge : -exp (-1) ≤ -z := by
    linarith [theta_mul_exp_neg_two_mul_lt_exp_neg_one (θ := θ) hc]
  rw [show -θ * exp (-2 * (θ + c)) = -z by simp only [z]; ring]
  constructor
  · intro heq
    set u : ℝ := 1 + γ
    have hu1 : 1 ≤ u := by simp only [u]; linarith
    have hu2_ge : 1 ≤ u ^ 2 := by nlinarith
    have hu2_pos : 0 < u ^ 2 := by linarith
    have hdiv2 : θ / (2 * u ^ 2) = (θ / u ^ 2) / 2 := by rw [mul_comm 2, ← div_div]
    have hu2_gt : θ < u ^ 2 := by
      by_contra hle; push Not at hle
      have hlog : log (u ^ 2) ≤ u ^ 2 - 1 := log_le_sub_one_of_pos hu2_pos
      have hlog2 : log (u ^ 2) = 2 * log u := by rw [log_pow]; norm_num
      have hdiv : ((u ^ 2 - 1) + θ / u ^ 2 - θ) * u ^ 2 = (u ^ 2 - 1) * (u ^ 2 - θ) := by
        field_simp [hu2_pos.ne']; ring
      have : (u ^ 2 - 1) + θ / u ^ 2 ≤ θ := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ u ^ 2 - 1)
          (by linarith : u ^ 2 - θ ≤ 0)]
      linarith
    have hlog_eq : -(θ / u ^ 2) = 2 * log u - 2 * (θ + c) := by linarith
    have hexp_w : exp (-(θ / u ^ 2)) = u ^ 2 * exp (-2 * (θ + c)) := by
      rw [hlog_eq, show 2 * log u - 2 * (θ + c) = (2 : ℕ) * log u + (-2 * (θ + c)) by
        push_cast; ring, exp_add, ← log_pow, exp_log hu2_pos]
    have hW : lambertW (-z) = -(θ / u ^ 2) :=
      (lambertW_eq_iff hge (by linarith [(div_lt_one hu2_pos).mpr hu2_gt])).mpr
        (by rw [hexp_w]; simp only [z]; field_simp [hu2_pos.ne'])
    have hu_eq : u = exp (θ + c) * exp ((1 / 2) * lambertW (-z)) := by
      rw [← exp_add, show (θ + c) + (1 / 2) * lambertW (-z) = log u by linarith [hW, hlog_eq],
        exp_log (by linarith)]
    simp only [u] at hu_eq; linarith
  · intro hγ_eq
    set w : ℝ := lambertW (-z)
    have hwew : w * exp w = -z := lambertW_mul_exp hge
    rw [show 1 + γ = exp ((θ + c) + (1 / 2) * w) by rw [hγ_eq, ← exp_add]; ring, log_exp,
      show (exp ((θ + c) + (1 / 2) * w)) ^ 2 = exp (2 * (θ + c)) * exp w by
        rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring]
    have hfrac : θ / (2 * (exp (2 * (θ + c)) * exp w)) = -(1 / 2) * w := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)))]
      have hz : z * exp (2 * (θ + c)) = θ := by
        simp only [z]; rw [mul_assoc, ← exp_add, show -2 * (θ + c) + 2 * (θ + c) = 0 by ring,
          exp_zero, mul_one]
      linear_combination -hz + exp (2 * (θ + c)) * hwew
    rw [hfrac]; ring

/-- Existence and uniqueness of a positive solution to the shifted log-reciprocal-square equation
for $\theta > 0$ and $c \ge 0$. -/
theorem existsUnique_log_one_add_add_div_two_mul_sq_eq_zero {θ c : ℝ}
    (hθ : 0 < θ) (hc : 0 ≤ c) :
    ∃! γ : ℝ, 0 < γ ∧ log (1 + γ) - (θ + c) + θ / (2 * (1 + γ) ^ 2) = 0 := by
  refine ⟨exp (θ + c) * exp ((1 / 2) * lambertW (-θ * exp (-2 * (θ + c)))) - 1, ?_, ?_⟩
  · have hpos := exp_mul_exp_half_lambertW_sub_one_pos hθ hc
    exact ⟨hpos, (log_one_add_add_div_two_mul_sq_eq_iff hc hpos.le).mpr rfl⟩
  · rintro γ ⟨hγpos, hγeq⟩
    exact (log_one_add_add_div_two_mul_sq_eq_iff hc hγpos.le).mp hγeq

end LogRecipSq

/-! ### Low-order evaluations and concrete nontrivial witnesses -/

section Witnesses

theorem lambertWSeriesTerm_one (x : ℝ) : lambertWSeriesTerm 1 x = x := by
  rw [lambertWSeriesTerm_of_ne_zero one_ne_zero]; norm_num

theorem lambertWSeriesTerm_two (x : ℝ) : lambertWSeriesTerm 2 x = -x ^ 2 := by
  rw [lambertWSeriesTerm_of_ne_zero (by decide)]; norm_num [Nat.factorial]

theorem lambertWSeriesTerm_three (x : ℝ) : lambertWSeriesTerm 3 x = (3 / 2) * x ^ 3 := by
  rw [lambertWSeriesTerm_of_ne_zero (by decide)]; norm_num [Nat.factorial]

theorem treeSeriesTerm_one (x : ℝ) : treeSeriesTerm 1 x = x := by
  rw [treeSeriesTerm_of_ne_zero one_ne_zero]; norm_num

theorem treeSeriesTerm_two (x : ℝ) : treeSeriesTerm 2 x = x ^ 2 := by
  rw [treeSeriesTerm_of_ne_zero (by decide)]; norm_num [Nat.factorial]

theorem treeSeriesTerm_three (x : ℝ) : treeSeriesTerm 3 x = (3 / 2) * x ^ 3 := by
  rw [treeSeriesTerm_of_ne_zero (by decide)]; norm_num [Nat.factorial]

/-- Explicit third partial sum: `treeSeriesPartialSum 3 x = x + x ^ 2 + (3 / 2) * x ^ 3`. -/
theorem treeSeriesPartialSum_three (x : ℝ) :
    treeSeriesPartialSum 3 x = x + x ^ 2 + (3 / 2) * x ^ 3 := by
  rw [treeSeriesPartialSum_succ, treeSeriesPartialSum_succ, treeSeriesPartialSum_succ,
    treeSeriesPartialSum_zero, zero_add, treeSeriesTerm_one, treeSeriesTerm_two,
    treeSeriesTerm_three]

/-- Concrete witness that $x = 1/4$ lies strictly inside the radius of convergence $e^{-1}$. -/
theorem abs_one_div_four_lt_exp_neg_one : |(1 / 4 : ℝ)| < exp (-1) := by
  rw [abs_of_pos (by norm_num), exp_neg, one_div, inv_lt_inv₀ (by norm_num) (exp_pos 1)]
  exact lt_trans exp_one_lt_d9 (by norm_num)

/-- Concrete convergence witness for the Cayley tree series at $x = 1/4$. -/
theorem hasSum_treeSeriesTerm_one_div_four :
    HasSum (fun m ↦ treeSeriesTerm m (1 / 4)) (-lambertW (-(1 / 4))) :=
  hasSum_treeSeriesTerm abs_one_div_four_lt_exp_neg_one

/-- Concrete convergence witness for the Lambert $W$ Maclaurin series at $x = 1/4$. -/
theorem hasSum_lambertWSeriesTerm_one_div_four :
    HasSum (fun m ↦ lambertWSeriesTerm m (1 / 4)) (lambertW (1 / 4)) :=
  hasSum_lambertWSeriesTerm abs_one_div_four_lt_exp_neg_one

/-- Concrete strict lower bound from the third partial sum at $x = 1/4$:
$43 / 128 < -W_0(-1/4)$. -/
theorem treeSeriesPartialSum_three_one_div_four_lt : (43 / 128 : ℝ) < -lambertW (-(1 / 4)) := by
  have hlt := treeSeriesPartialSum_lt_neg_lambertW (x := (1 / 4 : ℝ)) (by norm_num)
    (by simpa [abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] using
      abs_one_div_four_lt_exp_neg_one) 3
  rw [treeSeriesPartialSum_three] at hlt
  linarith [show (1 / 4 : ℝ) + (1 / 4) ^ 2 + (3 / 2) * (1 / 4) ^ 3 = 43 / 128 by norm_num]

end Witnesses

end

end Real
