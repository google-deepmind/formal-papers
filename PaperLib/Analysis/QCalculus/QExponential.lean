module

public import PaperLib.Analysis.QCalculus.ClassicalLimit
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Jackson $q$-Exponentials and Gauss--Jackson $q$-Binomial Power Polynomials

Reusable theory of Gauss--Jackson $q$-binomial power polynomials $(x + y)_q^n$ and the two Jackson
$q$-exponential functions $e_q(z)$ and $E_q(z)$, built on `QAnalogue.qInt`,
`QAnalogue.qFactorial`, `QAnalogue.qBinom`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`,
`QCalculus.qDeriv`, `PaperLib.Analysis.QCalculus.QGauss`, and
`PaperLib.Analysis.QCalculus.ClassicalLimit`:

1. **Gauss--Jackson $q$-binomial power polynomials (`QCalculus.qAddPow`)**: $(x + y)_q^n$ over
   commutative semirings, boundary and classical $q = 1$ evaluations, homogeneous scaling,
   functoriality along ring homomorphisms, $q$-Pochhammer factorizations $(1 - y)_q^n = (y; q)_n$
   and $(x + y)_q^n = x^n (-y / x; q)_n$, self-cancellation $(x - x)_q^n = 0$ ($n \ge 1$), a
   general polynomial $q$-derivative rule (`QCalculus.qDeriv_sum_pow`) valid at $x = 0$ as well as
   $x \ne 0$, and the left/right partial Jackson $q$-derivative formulas
   $D_{q, x}(x + y)_q^n = [n]_q (x + y)_q^{n - 1}$ and
   $D_{q, y}(x + y)_q^n = [n]_q (x + q y)_q^{n - 1}$.
2. **Little and big Jackson $q$-exponentials (`QCalculus.littleQExp`, `QCalculus.bigQExp`)**:
   absolute summability, Euler infinite-product representations
   $e_q(z) = ((1 - q) z; q)_\infty^{-1} = \prod_{k=0}^\infty (1 - (1 - q) q^k z)^{-1}$ for
   $\lVert (1 - q) z \rVert < 1$ and
   $E_q(z) = (-(1 - q) z; q)_\infty = \prod_{k=0}^\infty (1 + (1 - q) q^k z)$ for all $z$,
   nonvanishing of $e_q(z)$, the reciprocal relation $e_q(z) E_q(-z) = 1$, and the $q$-binomial
   Cauchy product $e_q(t x) E_q(t y) = \sum_{n=0}^\infty (x + y)_q^n t^n / [n]_q!$.
3. **Origin derivatives, Jackson $q$-derivative eigenfunction laws, complex analyticity, and
   classical $q \to 1^-$ limits**: Fréchet derivatives $e_q'(0) = E_q'(0) = 1$, unrestricted
   $q$-derivative laws $D_q e_q(z) = e_q(z)$ and $D_q E_q(z) = E_q(q z)$ (valid at $z = 0$ too),
   complex holomorphy and analyticity of $e_q$ on
   $\{z \in \mathbb{C} : \lvert (1 - q) z \rvert < 1\}$ and of $E_q$ on $\mathbb{C}$, and classical
   limits $e_q(z) \to e^z$, $E_q(z) \to e^z$, and $(x + y)_q^n \to (x + y)^n$ as $q \to 1^-$.
4. **Sharpness and concrete evaluation witnesses**: divergence of $\sum_{n=0}^\infty z^n / [n]_q!$
   whenever $\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert \ge 1$, and concrete positive lower
   bounds on $\mathbb{R}$ at $q = 1 / 2$ (`littleQExp (1 / 2) 1 > 1`).

## Main declarations

* `QCalculus.qAddPow`, `QCalculus.qAddPow_zero`, `QCalculus.qAddPow_one`,
  `QCalculus.qAddPow_zero_right`, `QCalculus.qAddPow_zero_left`, `QCalculus.qAddPow_one_left`,
  `QCalculus.qAddPow_mul_scale`, `QCalculus.map_qAddPow`,
  `QCalculus.qAddPow_one_neg_eq_qPochhammer`, `QCalculus.qAddPow_self_neg`,
  `QCalculus.qAddPow_eq_pow_mul_qPochhammer`, `QCalculus.qDeriv_sum_pow`,
  `QCalculus.qDeriv_qAddPow_left`, `QCalculus.qDeriv_qAddPow_right`.
* `QCalculus.littleQExp`, `QCalculus.bigQExp`, `QCalculus.littleQExp_zero_right`,
  `QCalculus.bigQExp_zero_right`, `QCalculus.summable_norm_littleQExp_term`,
  `QCalculus.summable_littleQExp_term`, `QCalculus.hasSum_littleQExp`,
  `QCalculus.littleQExp_eq_inv_qPochhammerInf`, `QCalculus.littleQExp_ne_zero`,
  `QCalculus.hasProd_littleQExp`, `QCalculus.tprod_littleQExp`,
  `QCalculus.summable_norm_bigQExp_term`, `QCalculus.summable_bigQExp_term`,
  `QCalculus.hasSum_bigQExp`, `QCalculus.bigQExp_eq_qPochhammerInf`,
  `QCalculus.hasProd_bigQExp`, `QCalculus.tprod_bigQExp`,
  `QCalculus.littleQExp_mul_bigQExp_neg`, `QCalculus.hasSum_qAddPow_div_qFactorial`.
* `QCalculus.hasDerivAt_littleQExp_zero`, `QCalculus.hasDerivAt_bigQExp_zero`,
  `QCalculus.qDeriv_littleQExp`, `QCalculus.qDeriv_bigQExp`,
  `QCalculus.differentiableOn_littleQExp`, `QCalculus.analyticOnNhd_littleQExp`,
  `QCalculus.analyticAt_littleQExp`, `QCalculus.differentiable_bigQExp`,
  `QCalculus.analyticAt_bigQExp`, `QCalculus.tendsto_littleQExp_nhdsLT_one`,
  `QCalculus.tendsto_bigQExp_nhdsLT_one`, `QCalculus.tendsto_qAddPow_nhdsLT_one`.
* `QCalculus.not_summable_littleQExp_term_of_one_le_norm`,
  `QCalculus.littleQExp_one_half_one_gt_one`.

## References

* Nazim I. Mahmudov, *A new class of generalized Genocchi polynomials*, arXiv:1202.0219 (2012)
  (source licensed under CC BY 3.0).
-/

namespace QCalculus

open Filter Finset
open scoped Topology

/-! ### Gauss--Jackson $q$-binomial power polynomials -/

section QAddPowCommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The Gauss--Jackson $q$-binomial power polynomial
$(x + y)_q^n = \sum_{k = 0}^n \binom{n}{k}_q q^{\binom{k}{2}} x^{n - k} y^k$ over a commutative
semiring `R`. -/
@[expose] public def qAddPow (q x y : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * q ^ (k.choose 2) * x ^ (n - k) * y ^ k

/-- Explicit finite-sum formula for `QCalculus.qAddPow`. -/
public theorem qAddPow_def (q x y : R) (n : ℕ) :
    qAddPow q x y n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * q ^ (k.choose 2) * x ^ (n - k) * y ^ k := rfl

/-- At degree `0`, $(x + y)_q^0 = 1$. -/
@[simp, grind =]
public theorem qAddPow_zero (q x y : R) : qAddPow q x y 0 = 1 := by
  simp [qAddPow_def]

/-- At degree `1`, $(x + y)_q^1 = x + y$. -/
@[simp, grind =]
public theorem qAddPow_one (q x y : R) : qAddPow q x y 1 = x + y := by
  rw [qAddPow_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Right-zero evaluation $(x + 0)_q^n = x^n$. -/
@[simp, grind =]
public theorem qAddPow_zero_right (q x : R) (n : ℕ) : qAddPow q x 0 n = x ^ n := by
  rw [qAddPow_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [zero_pow hk0, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- Left-zero evaluation $(0 + y)_q^n = q^{\binom{n}{2}} y^n$. -/
@[simp, grind =]
public theorem qAddPow_zero_left (q y : R) (n : ℕ) :
    qAddPow q 0 y n = q ^ (n.choose 2) * y ^ n := by
  rw [qAddPow_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Classical $q = 1$ specialization $(x + y)_1^n = (x + y)^n$. -/
@[simp, grind =]
public theorem qAddPow_one_left (x y : R) (n : ℕ) : qAddPow 1 x y n = (x + y) ^ n := by
  rw [qAddPow_def, add_comm x y, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QAnalogue.qBinom_one_left, one_pow, mul_one]
  ring

/-- Homogeneous scaling $(c x + c y)_q^n = c^n (x + y)_q^n$ over a commutative semiring `R`. -/
public theorem qAddPow_mul_scale (q c x y : R) (n : ℕ) :
    qAddPow q (c * x) (c * y) n = c ^ n * qAddPow q x y n := by
  rw [qAddPow_def, qAddPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : c ^ (n - k) * c ^ k = c ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  calc
    QAnalogue.qBinom q n k * q ^ k.choose 2 * (c * x) ^ (n - k) * (c * y) ^ k
        = (c ^ (n - k) * c ^ k) *
            (QAnalogue.qBinom q n k * q ^ k.choose 2 * x ^ (n - k) * y ^ k) := by
          rw [mul_pow, mul_pow]; ring
    _ = c ^ n * (QAnalogue.qBinom q n k * q ^ k.choose 2 * x ^ (n - k) * y ^ k) := by rw [hc]

/-- Ring homomorphisms preserve `QCalculus.qAddPow`. -/
public theorem map_qAddPow (f : R →+* S) (q x y : R) (n : ℕ) :
    f (qAddPow q x y n) = qAddPow (f q) (f x) (f y) n := by
  simp [qAddPow_def, QAnalogue.map_qBinom]

end QAddPowCommSemiring

section QAddPowCommRing

variable {R : Type*} [CommRing R]

/-- Finite $q$-Pochhammer factorization $(1 - y)_q^n = (y; q)_n$ over a commutative ring `R`. -/
theorem qAddPow_one_neg_eq_qPochhammer (q y : R) (n : ℕ) :
    qAddPow q 1 (-y) n = TauCeti.qPochhammer y q n := by
  rw [qAddPow_def, qPochhammer_eq_sum_qBinom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul y, mul_pow]
  ring

/-- Self-cancellation $(x - x)_q^n = 0$ for $1 \le n$ over a commutative ring `R`. -/
theorem qAddPow_self_neg (q x : R) {n : ℕ} (hn : 1 ≤ n) :
    qAddPow q x (-x) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hscale : qAddPow q (x * 1) (x * (-1)) (1 + m) = x ^ (1 + m) * qAddPow q 1 (-1) (1 + m) :=
    qAddPow_mul_scale q x 1 (-1) (1 + m)
  rw [mul_one, mul_neg_one] at hscale
  rw [hscale, qAddPow_one_neg_eq_qPochhammer, add_comm 1 m, TauCeti.qPochhammer_one_left,
    mul_zero]

end QAddPowCommRing

section QAddPowField

variable {K : Type*} [Field K]

/-- Homogeneous $q$-Pochhammer factorization $(x + y)_q^n = x^n (-y / x; q)_n$ for $x \ne 0$ over a
field `K`. -/
theorem qAddPow_eq_pow_mul_qPochhammer (q : K) {x : K} (hx : x ≠ 0) (y : K) (n : ℕ) :
    qAddPow q x y n = x ^ n * TauCeti.qPochhammer (-y / x) q n := by
  have hscale := qAddPow_mul_scale q x 1 (y / x) n
  rw [mul_one, mul_div_cancel₀ y hx] at hscale
  have hpoch := qAddPow_one_neg_eq_qPochhammer q (-y / x) n
  rw [show -(-y / x) = y / x by ring] at hpoch
  rw [hscale, hpoch]

end QAddPowField

section QAddPowQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Termwise Jackson $q$-derivative of a finite power sum
$D_q\bigl(t \mapsto \sum_{k < N} c_k t^k\bigr)(x) = \sum_{k < N} c_k [k]_q x^{k - 1}$ for $q \ne 1$
and every $x \in \mathbb{k}$ (including $x = 0$). -/
theorem qDeriv_sum_pow {q : 𝕜} (hq : q ≠ 1) (c : ℕ → 𝕜) (N : ℕ) (x : 𝕜) :
    qDeriv q (fun t ↦ ∑ k ∈ Finset.range N, c k * t ^ k) x =
      ∑ k ∈ Finset.range N, c k * (QAnalogue.qInt q k * x ^ (k - 1)) := by
  by_cases hx : x = 0
  · subst hx
    rw [qDeriv_zero]
    have hd : ∀ k : ℕ,
        HasDerivAt (fun t : 𝕜 ↦ c k * t ^ k) (c k * ((k : 𝕜) * (0 : 𝕜) ^ (k - 1))) 0 :=
      fun k ↦ (hasDerivAt_pow k (0 : 𝕜)).const_mul (c k)
    rw [(HasDerivAt.fun_sum fun k _ ↦ hd k).deriv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | k <;> simp
  · rw [qDeriv_fun_sum _ q _ hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qDeriv_const_mul q (c k) _ hx, qDeriv_pow hq k x]

/-- Left partial Jackson $q$-derivative of $(x + y)_q^n$: for $q \ne 1$, $1 \le n$, and all
$x, y \in \mathbb{k}$ (including $x = 0$),
$D_{q, x}(x + y)_q^n = [n]_q (x + y)_q^{n - 1}$. -/
theorem qDeriv_qAddPow_left {q : 𝕜} (hq : q ≠ 1) (x y : 𝕜) {n : ℕ} (hn : 1 ≤ n) :
    qDeriv q (fun t ↦ qAddPow q t y n) x = QAnalogue.qInt q n * qAddPow q x y (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Nat.add_sub_cancel]
  have hpoly : (fun t : 𝕜 ↦ qAddPow q t y (m + 1)) =
      fun t ↦ ∑ j ∈ Finset.range (m + 2),
        (QAnalogue.qBinom q (m + 1) (m + 1 - j) * q ^ ((m + 1 - j).choose 2) *
          y ^ (m + 1 - j)) * t ^ j := by
    funext t
    rw [qAddPow_def, ← Finset.sum_range_reflect _ (m + 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 2 - 1 - j = m + 1 - j by omega, Nat.sub_sub_self hj']
    ring
  rw [hpoly, qDeriv_sum_pow hq, ← Finset.sum_range_reflect _ (m + 2),
    Finset.sum_range_succ _ (m + 1)]
  have hlast : (QAnalogue.qBinom q (m + 1) (m + 1 - (m + 2 - 1 - (m + 1))) *
      q ^ ((m + 1 - (m + 2 - 1 - (m + 1))).choose 2) *
      y ^ (m + 1 - (m + 2 - 1 - (m + 1)))) *
      (QAnalogue.qInt q (m + 2 - 1 - (m + 1)) * x ^ (m + 2 - 1 - (m + 1) - 1)) = 0 := by
    rw [show m + 2 - 1 - (m + 1) = 0 by omega, QAnalogue.qInt_zero, zero_mul, mul_zero]
  rw [hlast, add_zero, qAddPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hj : m + 2 - 1 - k = m + 1 - k := by omega
  have hsub : m + 1 - (m + 1 - k) = k := by omega
  have hexp : m + 1 - k - 1 = m - k := by omega
  rw [hj, hsub, hexp]
  have habs := QAnalogue.qBinom_mul_qInt_sub q m k
  calc
    (QAnalogue.qBinom q (m + 1) k * q ^ k.choose 2 * y ^ k) *
        (QAnalogue.qInt q (m + 1 - k) * x ^ (m - k))
        = (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) *
            q ^ k.choose 2 * x ^ (m - k) * y ^ k := by ring
    _ = QAnalogue.qInt q (m + 1) *
          (QAnalogue.qBinom q m k * q ^ k.choose 2 * x ^ (m - k) * y ^ k) := by
        rw [habs]; ring

/-- Right partial Jackson $q$-derivative of $(x + y)_q^n$: for $q \ne 1$, $1 \le n$, and all
$x, y \in \mathbb{k}$ (including $y = 0$),
$D_{q, y}(x + y)_q^n = [n]_q (x + q y)_q^{n - 1}$. -/
theorem qDeriv_qAddPow_right {q : 𝕜} (hq : q ≠ 1) (x y : 𝕜) {n : ℕ} (hn : 1 ≤ n) :
    qDeriv q (fun t ↦ qAddPow q x t n) y = QAnalogue.qInt q n * qAddPow q x (q * y) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Nat.add_sub_cancel]
  have hpoly : (fun t : 𝕜 ↦ qAddPow q x t (m + 1)) =
      fun t ↦ ∑ k ∈ Finset.range (m + 2),
        (QAnalogue.qBinom q (m + 1) k * q ^ (k.choose 2) * x ^ (m + 1 - k)) * t ^ k := by
    funext t; simp only [qAddPow_def]
  rw [hpoly, qDeriv_sum_pow hq, Finset.sum_range_succ' _ (m + 1)]
  simp only [QAnalogue.qInt_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [qAddPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have habs := QAnalogue.qBinom_succ_mul_qInt q m k
  rw [Nat.succ_sub_succ_eq_sub, hch, pow_add q (k.choose 2) k, mul_pow q y k]
  calc
    (QAnalogue.qBinom q (m + 1) (k + 1) * (q ^ k.choose 2 * q ^ k) * x ^ (m - k)) *
        (QAnalogue.qInt q (k + 1) * y ^ k)
        = (QAnalogue.qBinom q (m + 1) (k + 1) * QAnalogue.qInt q (k + 1)) *
            q ^ k.choose 2 * x ^ (m - k) * (q ^ k * y ^ k) := by ring
    _ = QAnalogue.qInt q (m + 1) *
          (QAnalogue.qBinom q m k * q ^ k.choose 2 * x ^ (m - k) * (q ^ k * y ^ k)) := by
        rw [habs]; ring

end QAddPowQDeriv

/-! ### Little and big Jackson $q$-exponential series -/

section QExpDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Jackson's little $q$-exponential series $e_q(z) = \sum_{n = 0}^\infty \frac{z^n}{[n]_q!}$ over a
normed field `𝕜`. -/
noncomputable def littleQExp (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, z ^ n / QAnalogue.qFactorial q n

/-- Jackson's big $q$-exponential series
$E_q(z) = \sum_{n = 0}^\infty \frac{q^{\binom{n}{2}} z^n}{[n]_q!}$ over a normed field `𝕜`. -/
noncomputable def bigQExp (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n

/-- Explicit infinite-series unfolding of `QCalculus.littleQExp`. -/
theorem littleQExp_def (q z : 𝕜) :
    littleQExp q z = ∑' n : ℕ, z ^ n / QAnalogue.qFactorial q n := rfl

/-- Explicit infinite-series unfolding of `QCalculus.bigQExp`. -/
theorem bigQExp_def (q z : 𝕜) :
    bigQExp q z = ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n := rfl

/-- At $z = 0$, $e_q(0) = 1$. -/
@[simp, grind =]
theorem littleQExp_zero_right (q : 𝕜) : littleQExp q 0 = 1 := by
  rw [littleQExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- At $z = 0$, $E_q(0) = 1$. -/
@[simp, grind =]
theorem bigQExp_zero_right (q : 𝕜) : bigQExp q 0 = 1 := by
  rw [bigQExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero, zero_div]

private lemma littleQExp_term_eq_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (n : ℕ) :
    z ^ n / QAnalogue.qFactorial q n =
      ((1 - q) * z) ^ n / TauCeti.qPochhammer q q n := by
  have h1q : (1 - q) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_pow,
    mul_div_mul_left _ _ h1q]

private lemma bigQExp_term_eq_euler {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (n : ℕ) :
    q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n =
      (-1 : 𝕜) ^ n * q ^ (n.choose 2) * (-((1 - q) * z)) ^ n / TauCeti.qPochhammer q q n := by
  have h1q : (1 - q) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq)
  have hneg : (-1 : 𝕜) ^ n * (-((1 - q) * z)) ^ n = (1 - q) ^ n * z ^ n := by
    rw [neg_eq_neg_one_mul ((1 - q) * z), mul_pow, mul_pow, ← mul_assoc ((-1 : 𝕜) ^ n),
      ← pow_add (-1 : 𝕜) n n, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    show (-1 : 𝕜) ^ n * q ^ n.choose 2 * (-((1 - q) * z)) ^ n =
      ((-1 : 𝕜) ^ n * (-((1 - q) * z)) ^ n) * q ^ n.choose 2 by ring,
    hneg, mul_assoc ((1 - q) ^ n), mul_comm (z ^ n),
    mul_div_mul_left _ _ h1q]

end QExpDefs

section QExpCompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasProd_qPochhammerInf_factors {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    HasProd (fun k : ℕ ↦ 1 - q ^ k * w) (TauCeti.qPochhammerInf w q) := by
  have hm := (TauCeti.multipliable_one_sub_pow_mul hq w).hasProd.zero_mul
    (f := fun k : ℕ ↦ 1 - q ^ k * w)
  simpa only [pow_zero, one_mul, TauCeti.qPochhammerInf_def] using hm

/-- Absolute summability of the series for `QCalculus.littleQExp q z` when $\lVert q \rVert < 1$
and $\lVert (1 - q) z \rVert < 1$. -/
theorem summable_norm_littleQExp_term {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖z ^ n / QAnalogue.qFactorial q n‖ := by
  refine (summable_norm_qBinomial_term (0 : 𝕜) hq hz).congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, littleQExp_term_eq_qPochhammer hq]

/-- Summability of the series for `QCalculus.littleQExp q z` when $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem summable_littleQExp_term {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial q n :=
  (summable_norm_littleQExp_term hq hz).of_norm

/-- Euler's first identity (`HasSum` form) for `QCalculus.littleQExp`: when $\lVert q \rVert < 1$
and $\lVert (1 - q) z \rVert < 1$,
$\sum_{n = 0}^\infty \frac{z^n}{[n]_q!} = ((1 - q) z; q)_\infty^{-1}$. -/
theorem hasSum_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial q n)
      (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹ := by
  have h := hasSum_inv_qPochhammer_mul_pow hq hz
  rw [one_div] at h
  exact h.congr_fun fun n ↦ littleQExp_term_eq_qPochhammer hq z n

/-- Closed-form infinite $q$-Pochhammer representation
$e_q(z) = ((1 - q) z; q)_\infty^{-1}$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem littleQExp_eq_inv_qPochhammerInf {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    littleQExp q z = (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹ :=
  (hasSum_littleQExp hq hz).tsum_eq

/-- Nonvanishing $e_q(z) \ne 0$ on the convergence disk $\lVert (1 - q) z \rVert < 1$ for
$\lVert q \rVert < 1$. -/
theorem littleQExp_ne_zero {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    littleQExp q z ≠ 0 := by
  rw [littleQExp_eq_inv_qPochhammerInf hq hz]
  exact inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

/-- Euler infinite-product representation (`HasProd` form) for `QCalculus.littleQExp`: when
$\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert < 1$,
$\prod_{k = 0}^\infty (1 - (1 - q) q^k z)^{-1} = e_q(z)$. -/
theorem hasProd_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 - (1 - q) * q ^ k * z)⁻¹) (littleQExp q z) := by
  rw [littleQExp_eq_inv_qPochhammerInf hq hz]
  have hp := (hasProd_qPochhammerInf_factors hq ((1 - q) * z)).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)
  exact hp.congr fun s ↦ Finset.prod_congr rfl fun k _ ↦ by
    dsimp only
    rw [show 1 - q ^ k * ((1 - q) * z) = 1 - (1 - q) * q ^ k * z by ring]

/-- Euler infinite-product representation (`tprod` form) for `QCalculus.littleQExp`: when
$\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert < 1$,
$\prod_{k = 0}^\infty (1 - (1 - q) q^k z)^{-1} = e_q(z)$. -/
theorem tprod_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    (∏' k : ℕ, (1 - (1 - q) * q ^ k * z)⁻¹) = littleQExp q z :=
  (hasProd_littleQExp hq hz).tprod_eq

/-- Absolute summability of the series for `QCalculus.bigQExp q z` for $\lVert q \rVert < 1$ and
all $z \in \mathbb{k}$. -/
theorem summable_norm_bigQExp_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n‖ := by
  refine (summable_norm_euler_qPochhammerInf hq (-((1 - q) * z))).congr fun n ↦ ?_
  rw [bigQExp_term_eq_euler hq z n]

/-- Summability of the series for `QCalculus.bigQExp q z` for $\lVert q \rVert < 1$ and all
$z \in \mathbb{k}$. -/
theorem summable_bigQExp_term {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n :=
  (summable_norm_bigQExp_term hq z).of_norm

/-- Euler's second identity (`HasSum` form) for `QCalculus.bigQExp`: for $\lVert q \rVert < 1$ and
every $z \in \mathbb{k}$,
$\sum_{n = 0}^\infty \frac{q^{\binom{n}{2}} z^n}{[n]_q!} = (-(1 - q) z; q)_\infty$. -/
theorem hasSum_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum (fun n : ℕ ↦ q ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n)
      (TauCeti.qPochhammerInf (-((1 - q) * z)) q) :=
  (hasSum_euler_qPochhammerInf hq (-((1 - q) * z))).congr_fun fun n ↦
    bigQExp_term_eq_euler hq z n

/-- Closed-form infinite $q$-Pochhammer representation
$E_q(z) = (-(1 - q) z; q)_\infty$ for $\lVert q \rVert < 1$ and every $z \in \mathbb{k}$. -/
theorem bigQExp_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    bigQExp q z = TauCeti.qPochhammerInf (-((1 - q) * z)) q :=
  (hasSum_bigQExp hq z).tsum_eq

/-- Euler infinite-product representation (`HasProd` form) for `QCalculus.bigQExp`: for
$\lVert q \rVert < 1$ and every $z \in \mathbb{k}$,
$\prod_{k = 0}^\infty (1 + (1 - q) q^k z) = E_q(z)$. -/
theorem hasProd_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasProd (fun k : ℕ ↦ 1 + (1 - q) * q ^ k * z) (bigQExp q z) := by
  rw [bigQExp_eq_qPochhammerInf hq z]
  exact (hasProd_qPochhammerInf_factors hq (-((1 - q) * z))).congr fun s ↦
    Finset.prod_congr rfl fun k _ ↦ by ring

/-- Euler infinite-product representation (`tprod` form) for `QCalculus.bigQExp`: for
$\lVert q \rVert < 1$ and every $z \in \mathbb{k}$,
$\prod_{k = 0}^\infty (1 + (1 - q) q^k z) = E_q(z)$. -/
theorem tprod_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∏' k : ℕ, (1 + (1 - q) * q ^ k * z)) = bigQExp q z :=
  (hasProd_bigQExp hq z).tprod_eq

/-- Reciprocal identity $e_q(z) E_q(-z) = 1$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem littleQExp_mul_bigQExp_neg {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    littleQExp q z * bigQExp q (-z) = 1 := by
  rw [littleQExp_eq_inv_qPochhammerInf hq hz, bigQExp_eq_qPochhammerInf hq (-z), mul_neg, neg_neg]
  exact inv_mul_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

/-- Cauchy-product generating function of `QCalculus.qAddPow`: for $\lVert q \rVert < 1$ and
$\lVert (1 - q) (t x) \rVert < 1$,
$\sum_{n = 0}^\infty (x + y)_q^n \frac{t^n}{[n]_q!} = e_q(t x) E_q(t y)$. -/
theorem hasSum_qAddPow_div_qFactorial {q t x y : 𝕜} (hq : ‖q‖ < 1)
    (htx : ‖(1 - q) * (t * x)‖ < 1) :
    HasSum (fun n : ℕ ↦ qAddPow q x y n * t ^ n / QAnalogue.qFactorial q n)
      (littleQExp q (t * x) * bigQExp q (t * y)) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_bigQExp_term hq (t * y)) (summable_norm_littleQExp_term hq htx)
  rw [← bigQExp_def, ← littleQExp_def, mul_comm (bigQExp q (t * y))] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [qAddPow_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk := qFactorial_ne_zero_of_norm_lt_one hq k
  have hfnk := qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  have hfn := qFactorial_ne_zero_of_norm_lt_one hq n
  have hbinom := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  have htpow : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [mul_pow t y k, mul_pow t x (n - k)]
  field_simp [hfk, hfnk, hfn]
  rw [← hbinom, ← htpow]
  ring

end QExpCompleteNormedField

/-! ### Origin derivatives and Jackson $q$-derivative eigenfunction laws -/

section QExpQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasDerivAt_power_series_zero {c : ℕ → 𝕜} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    HasDerivAt (fun z : 𝕜 ↦ ∑' n : ℕ, c n * z ^ n) (c 1) 0 := by
  have hs_shift : Summable fun m : ℕ ↦ ‖c (m + 2)‖ * R ^ m := by
    refine (((summable_nat_add_iff 2).mpr hs).div_const (R ^ 2)).congr fun m ↦ ?_
    rw [pow_add R m 2, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
  let M : ℝ := ∑' m : ℕ, ‖c (m + 2)‖ * R ^ m
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hf0 : (∑' n : ℕ, c n * (0 : 𝕜) ^ n) = c 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow hn, mul_zero]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hR (by positivity : 0 < ε / (M + 1)))]
    with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hzR : ‖z‖ ≤ R := (hz.trans_le (min_le_left _ _)).le
  have hzε : M * ‖z‖ ≤ ε := by
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp (hz.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg z]
  have hsz_norm : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg _)
  have hsz : Summable fun n : ℕ ↦ c n * z ^ n := hsz_norm.of_norm
  have hsz1 : Summable fun n : ℕ ↦ c (n + 1) * z ^ (n + 1) := (summable_nat_add_iff 1).mpr hsz
  have htail_norm : Summable fun m : ℕ ↦ ‖c (m + 2) * z ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs_shift
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m) (norm_nonneg _)
  simp only [zero_add, smul_eq_mul, hf0]
  rw [hsz.tsum_eq_zero_add, hsz1.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  have hsub : c 0 + (c 1 * z + ∑' m : ℕ, c (m + 2) * z ^ (m + 2)) - c 0 - z * c 1 =
      z ^ 2 * ∑' m : ℕ, c (m + 2) * z ^ m := by
    rw [← tsum_mul_left]
    have hcongr : (∑' m : ℕ, c (m + 2) * z ^ (m + 2)) =
        ∑' m : ℕ, z ^ 2 * (c (m + 2) * z ^ m) :=
      tsum_congr fun m ↦ by rw [pow_add z m 2]; ring
    rw [hcongr]; ring
  rw [hsub, norm_mul, norm_pow]
  calc
    ‖z‖ ^ 2 * ‖∑' m : ℕ, c (m + 2) * z ^ m‖
        ≤ ‖z‖ ^ 2 * ∑' m : ℕ, ‖c (m + 2) * z ^ m‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm) (sq_nonneg ‖z‖)
    _ ≤ ‖z‖ ^ 2 * M := by
          refine mul_le_mul_of_nonneg_left (htail_norm.tsum_le_tsum (fun m ↦ ?_) hs_shift)
            (sq_nonneg ‖z‖)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m) (norm_nonneg _)
    _ = (M * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hzε (norm_nonneg z)

/-- The Fréchet derivative of `QCalculus.littleQExp q` at $0$ is $1$ whenever
$\lVert q \rVert < 1$. -/
theorem hasDerivAt_littleQExp_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (littleQExp q) 1 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm 𝕜
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  let z₀ : 𝕜 := ((1 - q) * u)⁻¹
  have hz0_ne : z₀ ≠ 0 := inv_ne_zero (mul_ne_zero h1q hu_ne)
  have hR : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0_ne
  have hz0_lt : ‖(1 - q) * z₀‖ < 1 := by
    have hmul : (1 - q) * z₀ = u⁻¹ := by
      dsimp only [z₀]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h1q, one_mul]
    rw [hmul, norm_inv]
    exact inv_lt_one_of_one_lt₀ hu
  have hs : Summable fun n : ℕ ↦ ‖(QAnalogue.qFactorial q n)⁻¹‖ * ‖z₀‖ ^ n := by
    refine (summable_norm_littleQExp_term hq hz0_lt).congr fun n ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
  have hd := hasDerivAt_power_series_zero (c := fun n ↦ (QAnalogue.qFactorial q n)⁻¹) hR hs
  simp only [QAnalogue.qFactorial_one_right, inv_one] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [littleQExp_def]
  exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, mul_comm]

/-- The Fréchet derivative of `QCalculus.bigQExp q` at $0$ is $1$ whenever $\lVert q \rVert < 1$. -/
theorem hasDerivAt_bigQExp_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    HasDerivAt (bigQExp q) 1 0 := by
  obtain ⟨z₀, hz0⟩ := NormedField.exists_one_lt_norm 𝕜
  have hR : 0 < ‖z₀‖ := zero_lt_one.trans hz0
  have hs : Summable fun n : ℕ ↦ ‖q ^ (n.choose 2) / QAnalogue.qFactorial q n‖ * ‖z₀‖ ^ n := by
    refine (summable_norm_bigQExp_term hq z₀).congr fun n ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_div, norm_pow, ← div_mul_eq_mul_div]
  have hd := hasDerivAt_power_series_zero (c := fun n ↦ q ^ (n.choose 2) / QAnalogue.qFactorial q n)
    hR hs
  have hc1 : q ^ (Nat.choose 1 2) / QAnalogue.qFactorial q 1 = 1 := by simp
  rw [hc1] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [bigQExp_def]
  exact tsum_congr fun n ↦ by rw [div_mul_eq_mul_div]

/-- Jackson $q$-derivative eigenfunction law $D_q e_q(z) = e_q(z)$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$ (including $z = 0$). -/
theorem qDeriv_littleQExp {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    qDeriv q (littleQExp q) z = littleQExp q z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [qDeriv_zero, (hasDerivAt_littleQExp_zero hq).deriv, littleQExp_zero_right]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hqz : ‖(1 - q) * (q * z)‖ < 1 := by
      rw [show (1 - q) * (q * z) = q * ((1 - q) * z) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hz
    have hw_ne : TauCeti.qPochhammerInf ((1 - q) * z) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
    have hqw_ne : TauCeti.qPochhammerInf ((1 - q) * (q * z)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqz
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq ((1 - q) * z)
    rw [show (1 - q) * z * q = (1 - q) * (q * z) by ring] at hshift
    rw [qDeriv_of_ne_zero hz0, littleQExp_eq_inv_qPochhammerInf hq hz,
      littleQExp_eq_inv_qPochhammerInf hq hqz]
    have h1w : 1 - (1 - q) * z ≠ 0 := left_ne_zero_of_mul (hshift ▸ hw_ne)
    rw [hshift]
    field_simp [hz0, h1q, h1w, hqw_ne]
    ring

/-- Jackson $q$-derivative shift law $D_q E_q(z) = E_q(q z)$ for $\lVert q \rVert < 1$ and all
$z \in \mathbb{k}$ (including $z = 0$). -/
theorem qDeriv_bigQExp {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qDeriv q (bigQExp q) z = bigQExp q (q * z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [qDeriv_zero, (hasDerivAt_bigQExp_zero hq).deriv, mul_zero, bigQExp_zero_right]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-((1 - q) * z))
    rw [show -((1 - q) * z) * q = -((1 - q) * (q * z)) by ring] at hshift
    rw [qDeriv_of_ne_zero hz0, bigQExp_eq_qPochhammerInf hq z,
      bigQExp_eq_qPochhammerInf hq (q * z), hshift]
    field_simp [hz0, h1q]
    ring

end QExpQDeriv

/-! ### Complex analyticity and classical $q \to 1^-$ limits -/

section ComplexAnalyticAndClassicalLimits

private lemma isOpen_littleQExp_disk (q : ℂ) :
    IsOpen {z : ℂ | ‖(1 - q) * z‖ < 1} :=
  isOpen_lt ((continuous_const.mul continuous_id).norm) continuous_const

/-- For $\lVert q \rVert < 1$ in $\mathbb{C}$, `QCalculus.littleQExp q` is complex differentiable
on the open disk $\{z \in \mathbb{C} : \lVert (1 - q) z \rVert < 1\}$. -/
theorem differentiableOn_littleQExp {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (littleQExp q) {z : ℂ | ‖(1 - q) * z‖ < 1} := by
  have hden : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf ((1 - q) * z) q) :=
    (TauCeti.differentiable_qPochhammerInf_left hq).comp (differentiable_id.const_mul (1 - q))
  have hinv : DifferentiableOn ℂ
      (fun z : ℂ ↦ (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹) {z : ℂ | ‖(1 - q) * z‖ < 1} :=
    hden.differentiableOn.inv fun z hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  exact hinv.congr fun z hz ↦ littleQExp_eq_inv_qPochhammerInf hq hz

/-- For $\lVert q \rVert < 1$ in $\mathbb{C}$, `QCalculus.littleQExp q` is complex analytic on a
neighborhood of every point of $\{z \in \mathbb{C} : \lVert (1 - q) z \rVert < 1\}$. -/
theorem analyticOnNhd_littleQExp {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (littleQExp q) {z : ℂ | ‖(1 - q) * z‖ < 1} :=
  (differentiableOn_littleQExp hq).analyticOnNhd (isOpen_littleQExp_disk q)

/-- For $\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert < 1$ in $\mathbb{C}$,
`QCalculus.littleQExp q` is complex analytic at `z`. -/
theorem analyticAt_littleQExp {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    AnalyticAt ℂ (littleQExp q) z :=
  analyticOnNhd_littleQExp hq z hz

/-- For $\lVert q \rVert < 1$ in $\mathbb{C}$, `QCalculus.bigQExp q` is entire. -/
theorem differentiable_bigQExp {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (bigQExp q) := by
  have hent : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (-((1 - q) * z)) q) :=
    (TauCeti.differentiable_qPochhammerInf_left hq).comp ((differentiable_id.const_mul (1 - q)).neg)
  simpa only [funext (bigQExp_eq_qPochhammerInf hq)] using hent

/-- For $\lVert q \rVert < 1$ in $\mathbb{C}$, `QCalculus.bigQExp q` is complex analytic at every
$z \in \mathbb{C}$. -/
theorem analyticAt_bigQExp {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    AnalyticAt ℂ (bigQExp q) z :=
  (differentiable_bigQExp hq).analyticAt z

/-- Classical $q \uparrow 1$ limit $e_q(z) \to e^z$ along `𝓝[<] (1 : ℝ)` for every
$z \in \mathbb{C}$. -/
theorem tendsto_littleQExp_nhdsLT_one (z : ℂ) :
    Tendsto (fun q : ℝ ↦ littleQExp (q : ℂ) z) (𝓝[<] 1) (𝓝 (Complex.exp z)) := by
  have h1q : Tendsto (fun q : ℝ ↦ ‖(1 - (q : ℂ)) * z‖) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun q : ℝ ↦ (1 : ℂ) - (q : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
    simpa using (hsub.mul_const z).norm
  refine (tendsto_inv_qPochhammerInf_mul_one_sub_nhdsLT_one z).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h1q.eventually (gt_mem_nhds zero_lt_one)] with q hq hz
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  rw [littleQExp_eq_inv_qPochhammerInf hq_norm hz, mul_comm z (1 - (q : ℂ))]

/-- Classical $q \uparrow 1$ limit $E_q(z) \to e^z$ along `𝓝[<] (1 : ℝ)` for every
$z \in \mathbb{C}$. -/
theorem tendsto_bigQExp_nhdsLT_one (z : ℂ) :
    Tendsto (fun q : ℝ ↦ bigQExp (q : ℂ) z) (𝓝[<] 1) (𝓝 (Complex.exp z)) := by
  have h := tendsto_qPochhammerInf_mul_one_sub_nhdsLT_one (-z)
  rw [neg_neg] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  rw [bigQExp_eq_qPochhammerInf hq_norm z, show -z * (1 - (q : ℂ)) = -((1 - (q : ℂ)) * z) by ring]

/-- Classical $q \uparrow 1$ limit $(x + y)_q^n \to (x + y)^n$ along `𝓝[<] (1 : ℝ)` for all
$x, y \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem tendsto_qAddPow_nhdsLT_one (x y : ℂ) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qAddPow (q : ℂ) x y n) (𝓝[<] 1) (𝓝 ((x + y) ^ n)) := by
  have hq1 : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [← qAddPow_one_left x y n, qAddPow_def]
  refine (tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_).congr
    fun q ↦ (qAddPow_def (q : ℂ) x y n).symm
  have hterm := (((tendsto_qBinom_nhdsLT_one n k).mul (hq1.pow (k.choose 2))).mul_const
    (x ^ (n - k))).mul_const (y ^ k)
  simpa only [QAnalogue.qBinom_one_left] using hterm

end ComplexAnalyticAndClassicalLimits

/-! ### Sharpness of the convergence radius and concrete witness at $q = 1 / 2$ -/

section SharpnessAndWitnesses

/-- Sharpness of the convergence radius $\lVert (1 - q) z \rVert < 1$ for `QCalculus.littleQExp`:
over any complete normed field `𝕜`, if $\lVert q \rVert < 1$ and $1 \le \lVert (1 - q) z \rVert$,
then $\sum_{n = 0}^\infty z^n / [n]_q!$ is not summable. -/
theorem not_summable_littleQExp_term_of_one_le_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : 1 ≤ ‖(1 - q) * z‖) :
    ¬ Summable fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial q n := by
  intro hs
  refine not_summable_qBinomial_of_one_le_norm (a := (0 : 𝕜)) hq hz (by simp) ?_
  refine hs.congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, littleQExp_term_eq_qPochhammer hq]

/-- Concrete positive witness on `ℝ`: at $q = 1 / 2$ and $z = 1$, $1 < e_{1/2}(1)$. -/
theorem littleQExp_one_half_one_gt_one : (1 : ℝ) < littleQExp (1 / 2 : ℝ) 1 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hz : ‖(1 - (1 / 2 : ℝ)) * 1‖ < 1 := by norm_num
  have hs := summable_littleQExp_term hq hz
  have hle : ∑ n ∈ Finset.range 2, (1 : ℝ) ^ n / QAnalogue.qFactorial (1 / 2 : ℝ) n ≤
      littleQExp (1 / 2 : ℝ) 1 := by
    rw [littleQExp_def]
    exact hs.sum_le_tsum (Finset.range 2) fun n _ ↦
      div_nonneg (by positivity) (qFactorial_pos (by norm_num) n).le
  have hsum2 : ∑ n ∈ Finset.range 2, (1 : ℝ) ^ n / QAnalogue.qFactorial (1 / 2 : ℝ) n = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  linarith

end SharpnessAndWitnesses

end QCalculus
