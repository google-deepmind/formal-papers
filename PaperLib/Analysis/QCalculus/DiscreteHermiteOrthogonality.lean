module

public import PaperLib.Analysis.QCalculus.Hermite
public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Analysis.QCalculus.Summation

/-!
# Discrete $q$-Hermite I Orthogonality, Moments, and Continuum Limit

Reusable Layer 3 theory of $q$-double factorials, symmetric two-sided Jackson $q$-integrals,
orthogonality and moments of the discrete $q$-Hermite I polynomials $h_n(x; q)$ on $[-1, 1]$, and
scaled discrete $q$-Hermite I polynomials $\widehat{H}_n(x; q)$ converging to the classical
probabilists' Hermite polynomials $\mathrm{He}_n(x)$ as $q \uparrow 1$:

1. **$q$-double factorials**: `qDoubleFactorialOdd` ($[2n - 1]_q!!$) and
   `qDoubleFactorialEven` ($[2n]_q!!$) over any commutative ring, product/Pochhammer/factorial
   identities, specialization at $q = 1$, continuum limits along `nhdsWithin 1 (Set.Iio 1)`, and
   positivity for $0 \le q$ over $\mathbb{R}$.
2. **Symmetric two-sided Jackson $q$-integral**: `symmetricJacksonIntegral` for
   $\int_{-a}^a f(x)\,d_q x$, linearity, even/odd parity reductions, scaling, two-sided Fundamental
   Theorem of $q$-Calculus, and two-sided Jackson integration by parts.
3. **Orthogonality and moments of discrete $q$-Hermite I polynomials**: the normalized weight
   `discreteQHermiteINormWeight` ($\omega^{(dH)}(x)$), denominator factorization and positivity,
   total integral $\int_{-1}^1 \omega^{(dH)}(x)\,d_q x = 1 - q$, orthogonality and squared norms
   of $h_n(x; q)$, even and odd moments, scaled polynomials `scaledDiscreteQHermiteI`
   ($\widehat{H}_n(x; q)$) and weight `scaledDiscreteQHermiteIWeight`
   ($\widehat{\omega}^{(dH)}(x)$), the scaled three-term recurrence, orthogonality on
   $[-1/\sqrt{1-q}, 1/\sqrt{1-q}]$, scaled even moments $[2p - 1]_q!!$, and the continuum limit
   $\widehat{H}_n(x; q) \to \mathrm{He}_n(x)$ as $q \uparrow 1$.

## Main declarations

* `QCalculus.qDoubleFactorialOdd`, `QCalculus.qDoubleFactorialEven`,
  `QCalculus.qDoubleFactorialEven_eq_pow_mul_qFactorial`,
  `QCalculus.qDoubleFactorialOdd_mul_qDoubleFactorialEven`,
  `QCalculus.tendsto_qDoubleFactorialOdd_nhdsLT_one`,
  `QCalculus.tendsto_qDoubleFactorialEven_nhdsLT_one`.
* `QCalculus.symmetricJacksonIntegral`, `QCalculus.symmetricJacksonIntegral_even`,
  `QCalculus.symmetricJacksonIntegral_odd`, `QCalculus.symmetricJacksonIntegral_comp_mul`,
  `QCalculus.symmetricJacksonIntegral_qDeriv_of_continuousAt_zero`,
  `QCalculus.symmetricJacksonIntegral_qDeriv_mul`.
* `QCalculus.discreteQHermiteINormWeight`,
  `QCalculus.symmetricJacksonIntegral_discreteQHermiteINormWeight`,
  `QCalculus.symmetricJacksonIntegral_discreteQHermiteI_mul`,
  `QCalculus.symmetricJacksonIntegral_pow_even_mul_discreteQHermiteINormWeight`,
  `QCalculus.symmetricJacksonIntegral_pow_odd_mul_discreteQHermiteINormWeight`.
* `QCalculus.scaledDiscreteQHermiteI`, `QCalculus.scaledDiscreteQHermiteIWeight`,
  `QCalculus.scaledDiscreteQHermiteI_succ_succ`,
  `QCalculus.symmetricJacksonIntegral_scaledDiscreteQHermiteI_mul`,
  `QCalculus.symmetricJacksonIntegral_pow_even_mul_scaledDiscreteQHermiteIWeight`,
  `QCalculus.tendsto_scaledDiscreteQHermiteI_nhdsLT_one`.

## References

* Sung-Soo Byun, Peter J. Forrester, Jaeseong Oh, *$q$-deformed Gaussian unitary ensemble:
  spectral moments and genus-type expansions*, arXiv:2404.03400 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace QCalculus

open scoped Nat Topology

/-! ### Odd and even $q$-double factorials -/

section QDoubleFactorialCommRing

variable {R : Type*} [CommRing R]

/-- Odd $q$-double factorial $[2n - 1]_q!! = \prod_{k = 0}^{n - 1} [2k + 1]_q$ over any
commutative ring `R`. -/
def qDoubleFactorialOdd (q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1)

/-- Explicit finite-product definition of `QCalculus.qDoubleFactorialOdd`. -/
theorem qDoubleFactorialOdd_def (q : R) (n : ℕ) :
    qDoubleFactorialOdd q n = ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) := rfl

@[simp, grind =] theorem qDoubleFactorialOdd_zero (q : R) :
    qDoubleFactorialOdd q 0 = 1 := by simp [qDoubleFactorialOdd_def]

/-- Recurrence $[2n + 1]_q!! = [2n - 1]_q!! \cdot [2n + 1]_q$. -/
theorem qDoubleFactorialOdd_succ (q : R) (n : ℕ) :
    qDoubleFactorialOdd q (n + 1) =
      qDoubleFactorialOdd q n * QAnalogue.qInt q (2 * n + 1) := by
  simp [qDoubleFactorialOdd_def, Finset.prod_range_succ]

/-- Even $q$-double factorial $[2n]_q!! = \prod_{k = 1}^{n} [2k]_q$ over any commutative ring
`R`. -/
def qDoubleFactorialEven (q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * (k + 1))

/-- Explicit finite-product definition of `QCalculus.qDoubleFactorialEven`. -/
theorem qDoubleFactorialEven_def (q : R) (n : ℕ) :
    qDoubleFactorialEven q n = ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * (k + 1)) := rfl

@[simp, grind =] theorem qDoubleFactorialEven_zero (q : R) :
    qDoubleFactorialEven q 0 = 1 := by simp [qDoubleFactorialEven_def]

/-- Recurrence $[2n + 2]_q!! = [2n]_q!! \cdot [2n + 2]_q$. -/
theorem qDoubleFactorialEven_succ (q : R) (n : ℕ) :
    qDoubleFactorialEven q (n + 1) =
      qDoubleFactorialEven q n * QAnalogue.qInt q (2 * (n + 1)) := by
  simp [qDoubleFactorialEven_def, Finset.prod_range_succ]

/-- Factorization $[2n]_q!! = (1 + q)^n [n]_{q^2}!$ over any commutative ring `R`. -/
theorem qDoubleFactorialEven_eq_pow_mul_qFactorial (q : R) (n : ℕ) :
    qDoubleFactorialEven q n = (1 + q) ^ n * QAnalogue.qFactorial (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qDoubleFactorialEven_succ, ih, QAnalogue.qFactorial_succ, QAnalogue.qInt_mul q 2 (n + 1),
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, pow_succ]
    ring

/-- Pairing identity $[2n - 1]_q!! \cdot [2n]_q!! = [2n]_q!$ over any commutative ring `R`. -/
theorem qDoubleFactorialOdd_mul_qDoubleFactorialEven (q : R) (n : ℕ) :
    qDoubleFactorialOdd q n * qDoubleFactorialEven q n = QAnalogue.qFactorial q (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qDoubleFactorialOdd_succ, qDoubleFactorialEven_succ, Nat.mul_succ,
      QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, ← ih]
    ring

/-- Classical specialization
$[2n - 1]_1!! = \text{if } n = 0 \text{ then } 1 \text{ else } (2n - 1)‼$. -/
@[simp, grind =] theorem qDoubleFactorialOdd_one_left (n : ℕ) :
    qDoubleFactorialOdd (1 : R) n =
      if n = 0 then (1 : R) else (((2 * n - 1)‼ : ℕ) : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qDoubleFactorialOdd_succ, QAnalogue.qInt_one_left, ih]
    cases n with
    | zero => simp
    | succ n =>
      have hsub1 : 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 := by omega
      have hsub2 : 2 * (n + 1) + 1 = 2 * (n + 1 + 1) - 1 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hsub1, Nat.doubleFactorial_add_two, ← hsub1, hsub2, Nat.cast_mul, mul_comm]

/-- Classical specialization $[2n]_1!! = (2n)‼$. -/
@[simp, grind =] theorem qDoubleFactorialEven_one_left (n : ℕ) :
    qDoubleFactorialEven (1 : R) n = (((2 * n)‼ : ℕ) : R) := by
  rw [qDoubleFactorialEven_eq_pow_mul_qFactorial, one_pow, QAnalogue.qFactorial_one_left,
    one_add_one_eq_two, Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end QDoubleFactorialCommRing

section QDoubleFactorialField

variable {K : Type*} [Field K]

/-- $q$-Pochhammer quotient formula $[2n]_q!! = (q^2; q^2)_n / (1 - q)^n$ for $q \ne 1$. -/
theorem qDoubleFactorialEven_eq_qPochhammer_div {q : K} (hq : q ≠ 1) (n : ℕ) :
    qDoubleFactorialEven q n = TauCeti.qPochhammer (q ^ 2) (q ^ 2) n / (1 - q) ^ n := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qDoubleFactorialEven_succ, ih, TauCeti.qPochhammer_succ, qInt_eq_one_sub_pow_div hq,
      show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, ← pow_mul, mul_comm 2 n, pow_mul,
      pow_succ (1 - q) n]
    field_simp [h1q]

/-- $q$-Pochhammer quotient formula $[2n - 1]_q!! = (q; q^2)_n / (1 - q)^n$ for $q \ne 1$. -/
theorem qDoubleFactorialOdd_eq_qPochhammer_div {q : K} (hq : q ≠ 1) (n : ℕ) :
    qDoubleFactorialOdd q n = TauCeti.qPochhammer q (q ^ 2) n / (1 - q) ^ n := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qDoubleFactorialOdd_succ, ih, TauCeti.qPochhammer_succ, qInt_eq_one_sub_pow_div hq,
      ← pow_mul, ← pow_succ', pow_succ (1 - q) n]
    field_simp [h1q]

end QDoubleFactorialField

section QDoubleFactorialReal

/-- Continuum limit $\lim_{q \to 1^-} [2n - 1]_q!! = (2n - 1)‼$ (and $1$ at $n = 0$). -/
theorem tendsto_qDoubleFactorialOdd_nhdsLT_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qDoubleFactorialOdd q n)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (if n = 0 then (1 : ℝ) else ((2 * n - 1)‼ : ℝ))) := by
  have hcont : Continuous (fun q : ℝ ↦ qDoubleFactorialOdd q n) := by
    simp only [qDoubleFactorialOdd_def, QAnalogue.qInt_def]
    fun_prop
  simpa only [qDoubleFactorialOdd_one_left] using
    (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Continuum limit $\lim_{q \to 1^-} [2n]_q!! = (2n)‼$. -/
theorem tendsto_qDoubleFactorialEven_nhdsLT_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qDoubleFactorialEven q n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((2 * n)‼ : ℝ)) := by
  have hcont : Continuous (fun q : ℝ ↦ qDoubleFactorialEven q n) := by
    simp only [qDoubleFactorialEven_def, QAnalogue.qInt_def]
    fun_prop
  simpa only [qDoubleFactorialEven_one_left] using
    (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Strict positivity $0 < [2n - 1]_q!!$ over `ℝ` for $0 \le q$. -/
theorem qDoubleFactorialOdd_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 < qDoubleFactorialOdd q n := by
  rw [qDoubleFactorialOdd_def]
  exact Finset.prod_pos fun k _ ↦ qInt_pos hq (Nat.succ_pos (2 * k))

/-- Strict positivity $0 < [2n]_q!!$ over `ℝ` for $0 \le q$. -/
theorem qDoubleFactorialEven_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 < qDoubleFactorialEven q n := by
  rw [qDoubleFactorialEven_def]
  exact Finset.prod_pos fun k _ ↦ qInt_pos hq (by omega)

end QDoubleFactorialReal

/-! ### Symmetric two-sided Jackson $q$-integral -/

section SymmetricJacksonIntegral

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Symmetric two-sided Jackson $q$-integral $\int_{-a}^a f(x)\,d_q x =
\int_0^a f(x)\,d_q x + \int_0^a f(-x)\,d_q x$ over a normed field `𝕜`. -/
noncomputable def symmetricJacksonIntegral (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) : 𝕜 :=
  jacksonIntegral q f a + jacksonIntegral q (fun x ↦ f (-x)) a

/-- Explicit defining formula of `QCalculus.symmetricJacksonIntegral`. -/
theorem symmetricJacksonIntegral_def (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonIntegral q f a =
      jacksonIntegral q f a + jacksonIntegral q (fun x ↦ f (-x)) a := rfl

@[simp, grind =] theorem symmetricJacksonIntegral_zero_right (q : 𝕜) (f : 𝕜 → 𝕜) :
    symmetricJacksonIntegral q f 0 = 0 := by simp [symmetricJacksonIntegral_def]

@[simp, grind =] theorem symmetricJacksonIntegral_one_left (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonIntegral 1 f a = 0 := by simp [symmetricJacksonIntegral_def]

/-- Congruence of `QCalculus.symmetricJacksonIntegral` under pointwise equality on
$\{\pm a q^n\}$. -/
theorem symmetricJacksonIntegral_congr (q : 𝕜) {f g : 𝕜 → 𝕜} (a : 𝕜)
    (hpos : ∀ n : ℕ, f (a * q ^ n) = g (a * q ^ n))
    (hneg : ∀ n : ℕ, f (-(a * q ^ n)) = g (-(a * q ^ n))) :
    symmetricJacksonIntegral q f a = symmetricJacksonIntegral q g a := by
  rw [symmetricJacksonIntegral_def, symmetricJacksonIntegral_def, jacksonIntegral_def,
    jacksonIntegral_def, jacksonIntegral_def, jacksonIntegral_def]
  congr 1
  · congr 1; exact tsum_congr fun n ↦ by rw [hpos n]
  · congr 1; exact tsum_congr fun n ↦ by rw [hneg n]

/-- Additivity of `QCalculus.symmetricJacksonIntegral` under bilateral summability. -/
theorem symmetricJacksonIntegral_add (q : 𝕜) {f g : 𝕜 → 𝕜} (a : 𝕜)
    (hf1 : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hf2 : Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n)))
    (hg1 : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hg2 : Summable fun n : ℕ ↦ q ^ n * g (-(a * q ^ n))) :
    symmetricJacksonIntegral q (fun x ↦ f x + g x) a =
      symmetricJacksonIntegral q f a + symmetricJacksonIntegral q g a := by
  simp only [symmetricJacksonIntegral_def, jacksonIntegral_def, mul_add]
  rw [hf1.tsum_add hg1, hf2.tsum_add hg2]
  ring

/-- Negation rule for `QCalculus.symmetricJacksonIntegral`. -/
theorem symmetricJacksonIntegral_neg (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonIntegral q (fun x ↦ -f x) a = -symmetricJacksonIntegral q f a := by
  simp only [symmetricJacksonIntegral_def, jacksonIntegral_def, mul_neg, tsum_neg]; ring

/-- Subtractivity of `QCalculus.symmetricJacksonIntegral` under bilateral summability. -/
theorem symmetricJacksonIntegral_sub (q : 𝕜) {f g : 𝕜 → 𝕜} (a : 𝕜)
    (hf1 : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hf2 : Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n)))
    (hg1 : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n))
    (hg2 : Summable fun n : ℕ ↦ q ^ n * g (-(a * q ^ n))) :
    symmetricJacksonIntegral q (fun x ↦ f x - g x) a =
      symmetricJacksonIntegral q f a - symmetricJacksonIntegral q g a := by
  have h := symmetricJacksonIntegral_add q (f := f) (g := fun x ↦ -g x) a hf1 hf2
    (by simpa [mul_neg] using hg1.neg) (by simpa [mul_neg] using hg2.neg)
  simpa only [sub_eq_add_neg, symmetricJacksonIntegral_neg] using h

/-- Left scalar linearity of `QCalculus.symmetricJacksonIntegral`. -/
theorem symmetricJacksonIntegral_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonIntegral q (fun x ↦ c * f x) a = c * symmetricJacksonIntegral q f a := by
  simp only [symmetricJacksonIntegral_def, jacksonIntegral_def,
    show ∀ n : ℕ, q ^ n * (c * f (a * q ^ n)) = c * (q ^ n * f (a * q ^ n)) from
      fun n ↦ by ring,
    show ∀ n : ℕ, q ^ n * (c * f (-(a * q ^ n))) = c * (q ^ n * f (-(a * q ^ n))) from
      fun n ↦ by ring,
    tsum_mul_left]
  ring

/-- Even-function reduction: when $f(-x) = f(x)$,
$\int_{-a}^a f(x)\,d_q x = 2 \int_0^a f(x)\,d_q x$. -/
theorem symmetricJacksonIntegral_even (q : 𝕜) {f : 𝕜 → 𝕜} (heven : ∀ x, f (-x) = f x) (a : 𝕜) :
    symmetricJacksonIntegral q f a = 2 * jacksonIntegral q f a := by
  rw [symmetricJacksonIntegral_def, show (fun x ↦ f (-x)) = f from funext heven, two_mul]

/-- Odd-function vanishing: when $f(-x) = -f(x)$, $\int_{-a}^a f(x)\,d_q x = 0$. -/
theorem symmetricJacksonIntegral_odd (q : 𝕜) {f : 𝕜 → 𝕜} (hodd : ∀ x, f (-x) = -f x) (a : 𝕜) :
    symmetricJacksonIntegral q f a = 0 := by
  rw [symmetricJacksonIntegral_def, jacksonIntegral_def, jacksonIntegral_def]
  simp only [hodd, mul_neg, tsum_neg]; ring

/-- Scaling identity: for $c \ne 0$,
$\int_{-a}^a f(c x)\,d_q x = c^{-1} \int_{-c a}^{c a} f(t)\,d_q t$. -/
theorem symmetricJacksonIntegral_comp_mul (q : 𝕜) {c : 𝕜} (hc : c ≠ 0) (f : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonIntegral q (fun x ↦ f (c * x)) a =
      c⁻¹ * symmetricJacksonIntegral q f (c * a) := by
  rw [symmetricJacksonIntegral_def, symmetricJacksonIntegral_def, jacksonIntegral_def,
    jacksonIntegral_def, jacksonIntegral_def, jacksonIntegral_def]
  have h1 : (∑' n : ℕ, q ^ n * f (c * (a * q ^ n))) =
      ∑' n : ℕ, q ^ n * f (c * a * q ^ n) :=
    tsum_congr fun n ↦ by rw [mul_assoc]
  have h2 : (∑' n : ℕ, q ^ n * f (c * -(a * q ^ n))) =
      ∑' n : ℕ, q ^ n * f (-(c * a * q ^ n)) :=
    tsum_congr fun n ↦ by rw [mul_neg, mul_assoc]
  rw [h1, h2]
  have hc_cancel : c⁻¹ * ((1 - q) * (c * a)) = (1 - q) * a := by
    field_simp [hc]
  calc (1 - q) * a * (∑' n : ℕ, q ^ n * f (c * a * q ^ n)) +
        (1 - q) * a * (∑' n : ℕ, q ^ n * f (-(c * a * q ^ n)))
      = (1 - q) * a * (∑' n : ℕ, q ^ n * f (c * a * q ^ n) +
          ∑' n : ℕ, q ^ n * f (-(c * a * q ^ n))) := by ring
    _ = c⁻¹ * ((1 - q) * (c * a)) * (∑' n : ℕ, q ^ n * f (c * a * q ^ n) +
          ∑' n : ℕ, q ^ n * f (-(c * a * q ^ n))) := by rw [hc_cancel]
    _ = c⁻¹ * ((1 - q) * (c * a) * (∑' n : ℕ, q ^ n * f (c * a * q ^ n)) +
          (1 - q) * (c * a) * (∑' n : ℕ, q ^ n * f (-(c * a * q ^ n)))) := by ring

/-- Change of variables to $[-1, 1]$: for $a \ne 0$,
$\int_{-1}^1 f(x)\,d_q x = a^{-1} \int_{-a}^a f(t / a)\,d_q t$. -/
theorem symmetricJacksonIntegral_div_left (q : 𝕜) (f : 𝕜 → 𝕜) {a : 𝕜} (ha : a ≠ 0) :
    symmetricJacksonIntegral q f 1 =
      a⁻¹ * symmetricJacksonIntegral q (fun t ↦ f (t / a)) a := by
  have h := symmetricJacksonIntegral_comp_mul q (inv_ne_zero ha) f a
  simp only [inv_inv, inv_mul_cancel₀ ha, inv_mul_eq_div] at h
  rw [h]; field_simp [ha]

end SymmetricJacksonIntegral

section SymmetricFTCAndIBP

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma qDeriv_comp_neg (q : 𝕜) (F : 𝕜 → 𝕜) (x : 𝕜) :
    qDeriv q (fun t ↦ F (-t)) x = -qDeriv q F (-x) := by
  by_cases hx : x = 0
  · subst hx; simp [qDeriv_zero, deriv_comp_neg]
  · rw [qDeriv_of_ne_zero hx, qDeriv_of_ne_zero (neg_ne_zero.mpr hx)]
    have hmul : -(q * x) = q * (-x) := by ring
    rw [hmul]; field_simp

/-- Two-sided Fundamental Theorem of $q$-Calculus: for $\lVert q \rVert < 1$, `F` continuous at `0`,
and bilateral summability, $\int_{-a}^a (D_q F)(x)\,d_q x = F(a) - F(-a)$. -/
theorem symmetricJacksonIntegral_qDeriv_of_continuousAt_zero {q : 𝕜} (hq : ‖q‖ < 1)
    {F : 𝕜 → 𝕜} (hF : ContinuousAt F 0) {a : 𝕜}
    (hs1 : Summable fun n : ℕ ↦ q ^ n * qDeriv q F (a * q ^ n))
    (hs2 : Summable fun n : ℕ ↦ q ^ n * qDeriv q F (-(a * q ^ n))) :
    symmetricJacksonIntegral q (qDeriv q F) a = F a - F (-a) := by
  let G : 𝕜 → 𝕜 := fun t ↦ F (-t)
  have hG : ContinuousAt G 0 :=
    hF.comp_of_eq (continuous_neg.continuousAt (x := (0 : 𝕜))) neg_zero
  have hsG : Summable fun n : ℕ ↦ q ^ n * qDeriv q G (a * q ^ n) := by
    refine hs2.neg.congr fun n ↦ ?_
    dsimp only [G]
    rw [qDeriv_comp_neg, mul_neg]
  have hftc1 := jacksonIntegral_qDeriv_of_continuousAt_zero hq hF hs1
  have hftc2 : jacksonIntegral q (qDeriv q G) a = F (-a) - F 0 := by
    simpa only [G, neg_zero] using jacksonIntegral_qDeriv_of_continuousAt_zero hq hG hsG
  have hneg : jacksonIntegral q (fun x ↦ qDeriv q F (-x)) a = -(F (-a) - F 0) := by
    rw [← hftc2, jacksonIntegral_def, jacksonIntegral_def]
    simp only [G, qDeriv_comp_neg, mul_neg, tsum_neg]; ring
  rw [symmetricJacksonIntegral_def, hftc1, hneg]; ring

/-- Two-sided Fundamental Theorem of $q$-Calculus when `F` is differentiable at `0` over a
complete nontrivially normed field `𝕜`. -/
theorem symmetricJacksonIntegral_qDeriv_of_differentiableAt_zero [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {F : 𝕜 → 𝕜} (hF : DifferentiableAt 𝕜 F 0) (a : 𝕜) :
    symmetricJacksonIntegral q (qDeriv q F) a = F a - F (-a) := by
  have hs1 := summable_pow_mul_qDeriv_of_differentiableAt_zero hq hF a
  have hs2 := summable_pow_mul_qDeriv_of_differentiableAt_zero hq hF (-a)
  have hs2' : Summable fun n : ℕ ↦ q ^ n * qDeriv q F (-(a * q ^ n)) := by
    simpa only [neg_mul] using hs2
  exact symmetricJacksonIntegral_qDeriv_of_continuousAt_zero hq hF.continuousAt hs1 hs2'

private lemma qDeriv_mul_at_node {q a : 𝕜} (ha : a ≠ 0) {u v : 𝕜 → 𝕜}
    (hu0 : q ≠ 0 ∨ DifferentiableAt 𝕜 u 0) (hv0 : q ≠ 0 ∨ DifferentiableAt 𝕜 v 0)
    (x : 𝕜) (hx : (∃ n : ℕ, x = a * q ^ n) ∨ (∃ n : ℕ, x = -(a * q ^ n))) :
    qDeriv q (fun t ↦ u t * v t) x = u x * qDeriv q v x + qDeriv q u x * v (q * x) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hq0 : q = 0 := by
      rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hn.symm).resolve_left ha)
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp hn.symm)).resolve_left ha)
    have hud := hu0.resolve_left (not_not.mpr hq0)
    have hvd := hv0.resolve_left (not_not.mpr hq0)
    simp only [qDeriv_zero, mul_zero]
    rw [show (fun t ↦ u t * v t) = u * v from rfl, deriv_mul hud hvd]
    ring
  · exact qDeriv_mul' q u v hx0

/-- Two-sided Jackson integration by parts on $[-a, a]$: for $\lVert q \rVert < 1$, $a \ne 0$,
`u` and `v` differentiable at `0` when $q = 0$, $u \cdot v$ continuous at `0`, and bilateral
summability of the integrand products,
$\int_{-a}^a u(x) (D_q v)(x)\,d_q x = (u(a) v(a) - u(-a) v(-a)) -
\int_{-a}^a (D_q u)(x) v(q x)\,d_q x$. -/
theorem symmetricJacksonIntegral_qDeriv_mul {q : 𝕜} (hq : ‖q‖ < 1)
    {u v : 𝕜 → 𝕜} {a : 𝕜} (ha : a ≠ 0)
    (hu0 : q ≠ 0 ∨ DifferentiableAt 𝕜 u 0) (hv0 : q ≠ 0 ∨ DifferentiableAt 𝕜 v 0)
    (huv : ContinuousAt (fun t ↦ u t * v t) 0)
    (hsum1 : Summable fun n : ℕ ↦ q ^ n * (u (a * q ^ n) * qDeriv q v (a * q ^ n)))
    (hsum2 : Summable fun n : ℕ ↦ q ^ n * (u (-(a * q ^ n)) * qDeriv q v (-(a * q ^ n))))
    (hsum3 : Summable fun n : ℕ ↦ q ^ n * (qDeriv q u (a * q ^ n) * v (q * (a * q ^ n))))
    (hsum4 : Summable fun n : ℕ ↦ q ^ n * (qDeriv q u (-(a * q ^ n)) * v (q * (-(a * q ^ n))))) :
    symmetricJacksonIntegral q (fun x ↦ u x * qDeriv q v x) a =
      (u a * v a - u (-a) * v (-a)) -
        symmetricJacksonIntegral q (fun x ↦ qDeriv q u x * v (q * x)) a := by
  let f : 𝕜 → 𝕜 := fun x ↦ u x * qDeriv q v x
  let g : 𝕜 → 𝕜 := fun x ↦ qDeriv q u x * v (q * x)
  have hs_prod1 : Summable fun n : ℕ ↦ q ^ n * qDeriv q (fun t ↦ u t * v t) (a * q ^ n) :=
    (hsum1.add hsum3).congr fun n ↦ by
      rw [qDeriv_mul_at_node ha hu0 hv0 _ (Or.inl ⟨n, rfl⟩), mul_add]
  have hs_prod2 : Summable fun n : ℕ ↦ q ^ n * qDeriv q (fun t ↦ u t * v t) (-(a * q ^ n)) :=
    (hsum2.add hsum4).congr fun n ↦ by
      rw [qDeriv_mul_at_node ha hu0 hv0 _ (Or.inr ⟨n, rfl⟩), mul_add]
  have hftc := symmetricJacksonIntegral_qDeriv_of_continuousAt_zero hq huv hs_prod1 hs_prod2
  have hcongr :
      symmetricJacksonIntegral q (qDeriv q (fun t ↦ u t * v t)) a =
        symmetricJacksonIntegral q (fun x ↦ f x + g x) a :=
    symmetricJacksonIntegral_congr q a
      (fun n ↦ qDeriv_mul_at_node ha hu0 hv0 _ (Or.inl ⟨n, rfl⟩))
      (fun n ↦ qDeriv_mul_at_node ha hu0 hv0 _ (Or.inr ⟨n, rfl⟩))
  have hadd := symmetricJacksonIntegral_add q (f := f) (g := g) a hsum1 hsum2 hsum3 hsum4
  rw [hcongr, hadd] at hftc
  exact eq_sub_of_add_eq hftc

end SymmetricFTCAndIBP

/-! ### Normalized discrete $q$-Hermite I weight, total integral, orthogonality, and moments -/

section DiscreteQHermiteINormWeight

private lemma qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    rcases le_or_gt 0 a with ha0 | ha0
    · linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ (n := k) hq0 hq1.le)).trans_lt ha]
    · linarith [mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq0 k)]
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a) ?_
    exact Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Normalized discrete $q$-Hermite I orthogonality weight
$\omega^{(dH)}(x) = \frac{(q x, -q x; q)_\infty}{(q, -1, -q; q)_\infty}$. -/
noncomputable def discreteQHermiteINormWeight (q x : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (-(q * x)) q) /
    (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q * TauCeti.qPochhammerInf (-q) q)

/-- Explicit defining formula of `QCalculus.discreteQHermiteINormWeight`. -/
theorem discreteQHermiteINormWeight_def (q x : ℝ) :
    discreteQHermiteINormWeight q x =
      (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (-(q * x)) q) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
          TauCeti.qPochhammerInf (-q) q) := rfl

/-- Expression in terms of `QCalculus.discreteQHermiteIWeight` for $|q| < 1$. -/
theorem discreteQHermiteINormWeight_eq_div_qPochhammerInf {q : ℝ} (hq : ‖q‖ < 1) (x : ℝ) :
    discreteQHermiteINormWeight q x =
      discreteQHermiteIWeight q x /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
          TauCeti.qPochhammerInf (-q) q) := by
  rw [discreteQHermiteINormWeight_def, discreteQHermiteIWeight_eq_mul_qPochhammerInf hq x]

/-- Parity symmetry $\omega^{(dH)}(-x) = \omega^{(dH)}(x)$. -/
theorem discreteQHermiteINormWeight_neg (q x : ℝ) :
    discreteQHermiteINormWeight q (-x) = discreteQHermiteINormWeight q x := by
  simp only [discreteQHermiteINormWeight_def, mul_neg, neg_neg,
    mul_comm (TauCeti.qPochhammerInf (-(q * x)) q)]

/-- Denominator factorization:
$(q, -1, -q; q)_\infty = 2 (q^2; q^2)_\infty (-q; q)_\infty$ for $0 \le q < 1$. -/
theorem discreteQHermiteINormWeight_den_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q * TauCeti.qPochhammerInf (-q) q =
      2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hneg1 : TauCeti.qPochhammerInf (-1 : ℝ) q = 2 * TauCeti.qPochhammerInf (-q) q := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℝ)
    simpa only [sub_neg_eq_add, neg_mul, one_mul, one_add_one_eq_two] using h
  have hsq := qPochhammerInf_sq_eq_mul_neg q hq
  rw [hneg1, show TauCeti.qPochhammerInf q q * (2 * TauCeti.qPochhammerInf (-q) q) *
      TauCeti.qPochhammerInf (-q) q =
      2 * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) *
      TauCeti.qPochhammerInf (-q) q by ring, ← hsq]

/-- Strict positivity of the denominator $(q, -1, -q; q)_\infty > 0$ for $0 \le q < 1$. -/
theorem discreteQHermiteINormWeight_den_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
      TauCeti.qPochhammerInf (-q) q := by
  have h1 : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_pos_of_lt_one hq1 hq0 hq1
  have h2 : 0 < TauCeti.qPochhammerInf (-1) q := qPochhammerInf_pos_of_lt_one (by norm_num) hq0 hq1
  have h3 : 0 < TauCeti.qPochhammerInf (-q) q :=
    qPochhammerInf_pos_of_lt_one (by linarith) hq0 hq1
  positivity

/-- Strict positivity $\omega^{(dH)}(q^k) > 0$ at every positive lattice point $q^k$ for
$0 \le q < 1$. -/
theorem discreteQHermiteINormWeight_pos_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    0 < discreteQHermiteINormWeight q (q ^ k) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq, discreteQHermiteIWeight_def]
  have harg : q ^ 2 * (q ^ k) ^ 2 < 1 := by
    rw [← mul_pow]
    exact pow_lt_one₀ (mul_nonneg hq0 (pow_nonneg hq0 k))
      ((mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq1.le)).trans_lt hq1) two_ne_zero
  exact div_pos (qPochhammerInf_pos_of_lt_one harg (sq_nonneg q)
    (pow_lt_one₀ hq0 hq1 two_ne_zero)) (discreteQHermiteINormWeight_den_pos hq0 hq1)

/-- Strict positivity $\omega^{(dH)}(-q^k) > 0$ at every negative lattice point $-q^k$ for
$0 \le q < 1$. -/
theorem discreteQHermiteINormWeight_pos_neg_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    0 < discreteQHermiteINormWeight q (-(q ^ k)) := by
  rw [discreteQHermiteINormWeight_neg]; exact discreteQHermiteINormWeight_pos_pow hq0 hq1 k

private lemma qPochhammerInf_odd_mul_neg_pow_eq_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) q = 1 := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  rw [mul_comm]; exact qPochhammerInf_neg_mul_odd_eq_one hq

private lemma discreteQHermiteIWeight_pow_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    discreteQHermiteIWeight q (q ^ k) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
    qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
  rw [discreteQHermiteIWeight_def, show q ^ 2 * (q ^ k) ^ 2 = q ^ 2 * (q ^ 2) ^ k by ring]
  exact eq_div_of_mul_eq hne
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) k])

private lemma discreteQHermiteINormWeight_pow_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    discreteQHermiteINormWeight q (q ^ k) =
      TauCeti.qPochhammerInf q (q ^ 2) / (2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq2_inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have heul := qPochhammerInf_odd_mul_neg_pow_eq_one hq0 hq1
  have hpoch : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
    qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
  rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq,
    discreteQHermiteIWeight_pow_eq hq0 hq1 k, discreteQHermiteINormWeight_den_eq hq0 hq1]
  have hinv : (TauCeti.qPochhammerInf (-q) q)⁻¹ = TauCeti.qPochhammerInf q (q ^ 2) :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm, heul])
  calc (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) /
        (2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) q)
      = (TauCeti.qPochhammerInf (-q) q)⁻¹ / (2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
        field_simp [hq2_inf, hpoch, right_ne_zero_of_mul_eq_one heul]
    _ = TauCeti.qPochhammerInf q (q ^ 2) / (2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
        rw [hinv]

/-- Total symmetric Jackson $q$-integral of `discreteQHermiteINormWeight`:
$\int_{-1}^1 \omega^{(dH)}(x)\,d_q x = 1 - q$ for $0 \le q < 1$. -/
theorem symmetricJacksonIntegral_discreteQHermiteINormWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    symmetricJacksonIntegral q (discreteQHermiteINormWeight q) 1 = 1 - q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [symmetricJacksonIntegral_even q (discreteQHermiteINormWeight_neg q) 1,
    jacksonIntegral_def, mul_one]
  have hsum_eq : (∑' k : ℕ, q ^ k * discreteQHermiteINormWeight q (1 * q ^ k)) =
      (TauCeti.qPochhammerInf q (q ^ 2) / 2) *
        ∑' k : ℕ, TauCeti.qPochhammer (0 : ℝ) (q ^ 2) k /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * q ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [one_mul, discreteQHermiteINormWeight_pow_eq hq0 hq1 k, TauCeti.qPochhammer_zero_left]
    ring
  rw [hsum_eq, tsum_qBinomial (0 : ℝ) hq2 hq, zero_mul, TauCeti.qPochhammerInf_zero_left]
  have hne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  field_simp [hne]

/-- Even moments of `discreteQHermiteINormWeight` on $[-1, 1]$:
$\int_{-1}^1 x^{2 p} \omega^{(dH)}(x)\,d_q x = (1 - q)(q; q^2)_p$ for $0 \le q < 1$. -/
theorem symmetricJacksonIntegral_pow_even_mul_discreteQHermiteINormWeight {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (p : ℕ) :
    symmetricJacksonIntegral q (fun x ↦ x ^ (2 * p) * discreteQHermiteINormWeight q x) 1 =
      (1 - q) * TauCeti.qPochhammer q (q ^ 2) p := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have heven : ∀ x : ℝ, (-x) ^ (2 * p) * discreteQHermiteINormWeight q (-x) =
      x ^ (2 * p) * discreteQHermiteINormWeight q x := fun x ↦ by
    rw [discreteQHermiteINormWeight_neg, pow_mul, neg_sq, ← pow_mul]
  rw [symmetricJacksonIntegral_even q heven 1, jacksonIntegral_def, mul_one]
  have hsum_eq : (∑' k : ℕ, q ^ k * ((1 * q ^ k) ^ (2 * p) *
        discreteQHermiteINormWeight q (1 * q ^ k))) =
      (TauCeti.qPochhammerInf q (q ^ 2) / 2) *
        ∑' k : ℕ, TauCeti.qPochhammer (0 : ℝ) (q ^ 2) k /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * (q ^ (2 * p + 1)) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [one_mul, discreteQHermiteINormWeight_pow_eq hq0 hq1 k, TauCeti.qPochhammer_zero_left,
      pow_add, pow_one, mul_pow, ← pow_mul, mul_comm k (2 * p), pow_mul]
    ring
  have hz : ‖q ^ (2 * p + 1)‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg hq0]
    exact pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero (2 * p))
  rw [hsum_eq, tsum_qBinomial (0 : ℝ) hq2 hz, zero_mul, TauCeti.qPochhammerInf_zero_left]
  have hdiv : TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ (2 * p + 1)) (q ^ 2) =
      TauCeti.qPochhammer q (q ^ 2) p := by
    have hmul := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q p
    rw [show q * (q ^ 2) ^ p = q ^ (2 * p + 1) by rw [← pow_mul, ← pow_succ']] at hmul
    have hne : TauCeti.qPochhammerInf (q ^ (2 * p + 1)) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz
    rw [hmul, mul_div_cancel_right₀ _ hne]
  calc 2 * ((1 - q) * (TauCeti.qPochhammerInf q (q ^ 2) / 2 *
          (1 / TauCeti.qPochhammerInf (q ^ (2 * p + 1)) (q ^ 2))))
      = (1 - q) * (TauCeti.qPochhammerInf q (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * p + 1)) (q ^ 2)) := by ring
    _ = (1 - q) * TauCeti.qPochhammer q (q ^ 2) p := by rw [hdiv]

/-- Odd moments of `discreteQHermiteINormWeight` on $[-1, 1]$ vanish:
$\int_{-1}^1 x^{2 p + 1} \omega^{(dH)}(x)\,d_q x = 0$. -/
theorem symmetricJacksonIntegral_pow_odd_mul_discreteQHermiteINormWeight (q : ℝ) (p : ℕ) :
    symmetricJacksonIntegral q (fun x ↦ x ^ (2 * p + 1) * discreteQHermiteINormWeight q x) 1 =
      0 := by
  refine symmetricJacksonIntegral_odd q (fun x ↦ ?_) 1
  rw [discreteQHermiteINormWeight_neg, pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]
  ring

private lemma discreteQHermiteIWeight_norm_le_of_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {x : ℝ} (hx : ‖x‖ ≤ 1) :
    ‖discreteQHermiteIWeight q x‖ ≤ 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have harg : ‖q ^ 2 * x ^ 2‖ ≤ ‖q ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 2) (pow_le_one₀ (norm_nonneg x) hx)
  have h1 : ‖1 - q ^ 2 * x ^ 2‖ ≤ 2 := by
    have hq2_le : ‖q ^ 2‖ ≤ 1 := hq2.le
    exact (norm_sub_le (1 : ℝ) _).trans (by rw [norm_one]; linarith)
  rw [discreteQHermiteIWeight_def]
  refine (TauCeti.norm_qPochhammerInf_le hq2 _).trans ?_
  have hexp : ‖q ^ 2‖ * ‖q ^ 2 * x ^ 2‖ / (1 - ‖q ^ 2‖) ≤ ‖q ^ 2‖ / (1 - ‖q ^ 2‖) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (harg.trans hq2.le)) (sub_pos.mpr hq2).le
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by norm_num)

private lemma summable_discreteQHermiteIWeight_mul_continuous {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Summable fun n : ℕ ↦
      q ^ n * (discreteQHermiteIWeight q (s * q ^ n) * f (s * q ^ n)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hf.continuousOn
  let C : ℝ := 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * max B 0
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left C) fun n ↦ ?_
  have hqn_le : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hqn_nn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hmem : s * q ^ n ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> simp [Set.mem_Icc] <;> constructor <;> linarith
  have hnorm_x : ‖s * q ^ n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact hmem
  have hw := discreteQHermiteIWeight_norm_le_of_le_one hq0 hq1 hnorm_x
  have hf_le : ‖f (s * q ^ n)‖ ≤ max B 0 := (hB _ hmem).trans (le_max_left _ _)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hqn_nn]
  calc q ^ n * (‖discreteQHermiteIWeight q (s * q ^ n)‖ * ‖f (s * q ^ n)‖)
      ≤ q ^ n * C := mul_le_mul_of_nonneg_left
        (mul_le_mul hw hf_le (norm_nonneg _) (by positivity)) hqn_nn
    _ = C * q ^ n := by ring

private lemma continuousAt_discreteQHermiteIWeight_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousAt (fun t : ℝ ↦ discreteQHermiteIWeight q (t / q)) 0 := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlim : Filter.Tendsto (fun t : ℝ ↦ q ^ 2 * (t / q) ^ 2) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ q ^ 2 * (t / q) ^ 2) := by fun_prop
    simpa using hc.tendsto 0
  have htend := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq2 hlim
  simpa only [ContinuousAt, discreteQHermiteIWeight_def, zero_div, zero_pow two_ne_zero,
    mul_zero, TauCeti.qPochhammerInf_zero_left] using htend

private lemma discreteQHermiteIWeight_div_one_eq_zero {q : ℝ} (hq0 : 0 < q)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    discreteQHermiteIWeight q (s / q) = 0 := by
  rw [discreteQHermiteIWeight_div hq0.ne']
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hs2, TauCeti.qPochhammerInf_one_left]

private lemma discreteQHermiteI_weight_ibp_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m k : ℕ) :
    symmetricJacksonIntegral q
        (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI (k + 1) q x *
          discreteQHermiteIWeight q x) 1 =
      (1 - q) * q ^ k *
        symmetricJacksonIntegral q
          (fun x ↦ qDeriv q (discreteQHermiteI m q) x * discreteQHermiteI k q x *
            discreteQHermiteIWeight q x) 1 := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  let u : ℝ → ℝ := discreteQHermiteI m q
  let v : ℝ → ℝ := fun t ↦ discreteQHermiteIWeight q (t / q) * discreteQHermiteI k q (t / q)
  have huv_cont : ContinuousAt (fun t ↦ u t * v t) 0 :=
    (continuous_discreteQHermiteI m q).continuousAt.mul
      ((continuousAt_discreteQHermiteIWeight_div hq0 hq1).mul
        (((continuous_discreteQHermiteI k q).comp (continuous_id.div_const q)).continuousAt))
  have hdv : ∀ {x : ℝ}, x ≠ 0 → qDeriv q v x =
      -((q ^ k)⁻¹ / (1 - q)) * discreteQHermiteIWeight q x * discreteQHermiteI (k + 1) q x :=
    fun hx ↦ qDeriv_discreteQHermiteIWeight_div_mul hq hq0.ne' hx k
  have hdu_cont : Continuous (qDeriv q u) := by
    cases m with
    | zero =>
      rw [show qDeriv q u = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
        dsimp only [u]; rw [show discreteQHermiteI 0 q = fun _ ↦ 1 from
          funext (discreteQHermiteI_zero q), qDeriv_const]]
      exact continuous_const
    | succ m =>
      rw [show qDeriv q u = fun x ↦ QAnalogue.qInt q (m + 1) * discreteQHermiteI m q x from
        funext (qDeriv_discreteQHermiteI hq1.ne m)]
      exact continuous_const.mul (continuous_discreteQHermiteI m q)
  have hs_dv : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      Summable fun n : ℕ ↦ q ^ n * (u (s * q ^ n) * qDeriv q v (s * q ^ n)) := fun s hs ↦ by
    have hcont : Continuous fun x ↦
        -((q ^ k)⁻¹ / (1 - q)) * (u x * discreteQHermiteI (k + 1) q x) :=
      continuous_const.mul ((continuous_discreteQHermiteI m q).mul
        (continuous_discreteQHermiteI (k + 1) q))
    refine (summable_discreteQHermiteIWeight_mul_continuous hq0.le hq1 hcont s hs).congr
      fun n ↦ ?_
    have hx : s * q ^ n ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
      (pow_ne_zero n hq0.ne')
    rw [hdv hx]; ring
  have hs_du : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      Summable fun n : ℕ ↦ q ^ n * (qDeriv q u (s * q ^ n) * v (q * (s * q ^ n))) := fun s hs ↦ by
    have hcont : Continuous fun x ↦ qDeriv q u x * discreteQHermiteI k q x :=
      hdu_cont.mul (continuous_discreteQHermiteI k q)
    refine (summable_discreteQHermiteIWeight_mul_continuous hq0.le hq1 hcont s hs).congr
      fun n ↦ ?_
    dsimp only [v]
    rw [show q * (s * q ^ n) / q = s * q ^ n from by field_simp [hq0.ne']]
    ring
  have hsum1 : Summable fun n : ℕ ↦ q ^ n * (u (1 * q ^ n) * qDeriv q v (1 * q ^ n)) :=
    hs_dv 1 (Or.inl rfl)
  have hsum2 : Summable fun n : ℕ ↦ q ^ n * (u (-(1 * q ^ n)) * qDeriv q v (-(1 * q ^ n))) := by
    simpa only [neg_mul] using hs_dv (-1) (Or.inr rfl)
  have hsum3 : Summable fun n : ℕ ↦ q ^ n * (qDeriv q u (1 * q ^ n) * v (q * (1 * q ^ n))) :=
    hs_du 1 (Or.inl rfl)
  have hsum4 : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q u (-(1 * q ^ n)) * v (q * (-(1 * q ^ n)))) := by
    simpa only [neg_mul] using hs_du (-1) (Or.inr rfl)
  have hibp := symmetricJacksonIntegral_qDeriv_mul hq one_ne_zero (Or.inl hq0.ne')
    (Or.inl hq0.ne') huv_cont hsum1 hsum2 hsum3 hsum4
  have hv1 : v 1 = 0 := by
    dsimp only [v]; rw [discreteQHermiteIWeight_div_one_eq_zero hq0 1 (Or.inl rfl), zero_mul]
  have hvm1 : v (-1) = 0 := by
    dsimp only [v]; rw [discreteQHermiteIWeight_div_one_eq_zero hq0 (-1) (Or.inr rfl), zero_mul]
  rw [hv1, hvm1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs :
      symmetricJacksonIntegral q (fun x ↦ u x * qDeriv q v x) 1 =
        -((q ^ k)⁻¹ / (1 - q)) *
          symmetricJacksonIntegral q
            (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI (k + 1) q x *
              discreteQHermiteIWeight q x) 1 := by
    rw [← symmetricJacksonIntegral_const_mul]
    refine symmetricJacksonIntegral_congr q 1 (fun n ↦ ?_) (fun n ↦ ?_)
    · have hx : 1 * q ^ n ≠ 0 := mul_ne_zero one_ne_zero (pow_ne_zero n hq0.ne')
      rw [hdv hx]; dsimp only [u]; ring
    · have hx : -(1 * q ^ n) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero one_ne_zero (pow_ne_zero n hq0.ne'))
      rw [hdv hx]; dsimp only [u]; ring
  have hrhs :
      symmetricJacksonIntegral q (fun x ↦ qDeriv q u x * v (q * x)) 1 =
        symmetricJacksonIntegral q
          (fun x ↦ qDeriv q (discreteQHermiteI m q) x * discreteQHermiteI k q x *
            discreteQHermiteIWeight q x) 1 := by
    refine symmetricJacksonIntegral_congr q 1 (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp only [u, v]; rw [mul_div_cancel_left₀ _ hq0.ne']; ring
    · dsimp only [u, v]; rw [mul_div_cancel_left₀ _ hq0.ne']; ring
  rw [hlhs, hrhs] at hibp
  calc symmetricJacksonIntegral q
        (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI (k + 1) q x *
          discreteQHermiteIWeight q x) 1
      = -((1 - q) * q ^ k) *
          (-((q ^ k)⁻¹ / (1 - q)) * symmetricJacksonIntegral q
            (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI (k + 1) q x *
              discreteQHermiteIWeight q x) 1) := by
          field_simp [h1q, pow_ne_zero k hq0.ne']
    _ = -((1 - q) * q ^ k) * -symmetricJacksonIntegral q
          (fun x ↦ qDeriv q (discreteQHermiteI m q) x * discreteQHermiteI k q x *
            discreteQHermiteIWeight q x) 1 := by rw [hibp]
    _ = _ := by ring

private lemma symmetricJacksonIntegral_discreteQHermiteI_mul_lt {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∀ m n : ℕ, m < n →
      symmetricJacksonIntegral q
        (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI n q x *
          discreteQHermiteINormWeight q x) 1 = 0 := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  intro m
  induction m with
  | zero =>
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    have hstep := discreteQHermiteI_weight_ibp_step hq0 hq1 0 k
    have h0 : (fun x : ℝ ↦ qDeriv q (discreteQHermiteI 0 q) x * discreteQHermiteI k q x *
        discreteQHermiteIWeight q x) = fun _ ↦ 0 := funext fun x ↦ by
      rw [show discreteQHermiteI 0 q = fun _ ↦ 1 from funext (discreteQHermiteI_zero q),
        qDeriv_const, zero_mul, zero_mul]
    rw [h0, show (fun _ : ℝ ↦ (0 : ℝ)) = fun t ↦ 0 * (1 : ℝ) from funext fun _ ↦ by ring,
      symmetricJacksonIntegral_const_mul, zero_mul, mul_zero] at hstep
    rw [show (fun x ↦ discreteQHermiteI 0 q x * discreteQHermiteI (k + 1) q x *
          discreteQHermiteINormWeight q x) =
        fun x ↦ (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
          TauCeti.qPochhammerInf (-q) q)⁻¹ *
          (discreteQHermiteI 0 q x * discreteQHermiteI (k + 1) q x *
            discreteQHermiteIWeight q x) from funext fun x ↦ by
        rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq, div_eq_mul_inv]; ring,
      symmetricJacksonIntegral_const_mul, hstep, mul_zero]
  | succ m ih =>
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    have hstep := discreteQHermiteI_weight_ibp_step hq0 hq1 (m + 1) k
    have hderiv :
        (fun x : ℝ ↦ qDeriv q (discreteQHermiteI (m + 1) q) x * discreteQHermiteI k q x *
          discreteQHermiteIWeight q x) =
        fun x ↦ QAnalogue.qInt q (m + 1) *
          (discreteQHermiteI m q x * discreteQHermiteI k q x *
            discreteQHermiteIWeight q x) := funext fun x ↦ by
      rw [qDeriv_discreteQHermiteI hq1.ne]; ring
    rw [hderiv, symmetricJacksonIntegral_const_mul] at hstep
    have hnorm :
        symmetricJacksonIntegral q
          (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI k q x *
            discreteQHermiteIWeight q x) 1 = 0 := by
      have ihk := ih k (Nat.succ_lt_succ_iff.mp hn)
      rw [show (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI k q x *
            discreteQHermiteINormWeight q x) =
          fun x ↦ (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
            TauCeti.qPochhammerInf (-q) q)⁻¹ *
            (discreteQHermiteI m q x * discreteQHermiteI k q x *
              discreteQHermiteIWeight q x) from funext fun x ↦ by
          rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq, div_eq_mul_inv]; ring,
        symmetricJacksonIntegral_const_mul] at ihk
      exact (mul_eq_zero.mp ihk).resolve_left
        (inv_ne_zero (discreteQHermiteINormWeight_den_pos hq0.le hq1).ne')
    rw [hnorm, mul_zero, mul_zero] at hstep
    rw [show (fun x ↦ discreteQHermiteI (m + 1) q x * discreteQHermiteI (k + 1) q x *
          discreteQHermiteINormWeight q x) =
        fun x ↦ (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
          TauCeti.qPochhammerInf (-q) q)⁻¹ *
          (discreteQHermiteI (m + 1) q x * discreteQHermiteI (k + 1) q x *
            discreteQHermiteIWeight q x) from funext fun x ↦ by
        rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq, div_eq_mul_inv]; ring,
      symmetricJacksonIntegral_const_mul, hstep, mul_zero]

private lemma symmetricJacksonIntegral_discreteQHermiteI_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ,
      symmetricJacksonIntegral q
        (fun x ↦ discreteQHermiteI n q x * discreteQHermiteI n q x *
          discreteQHermiteINormWeight q x) 1 =
        (1 - q) * TauCeti.qPochhammer q q n * q ^ (n * (n - 1) / 2) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  intro n
  induction n with
  | zero =>
    simpa only [discreteQHermiteI_zero, mul_one, one_mul, TauCeti.qPochhammer_zero,
      Nat.zero_mul, Nat.zero_div, pow_zero] using
      symmetricJacksonIntegral_discreteQHermiteINormWeight hq0.le hq1
  | succ n ih =>
    have hstep := discreteQHermiteI_weight_ibp_step hq0 hq1 (n + 1) n
    have hderiv :
        (fun x : ℝ ↦ qDeriv q (discreteQHermiteI (n + 1) q) x * discreteQHermiteI n q x *
          discreteQHermiteIWeight q x) =
        fun x ↦ QAnalogue.qInt q (n + 1) *
          (discreteQHermiteI n q x * discreteQHermiteI n q x *
            discreteQHermiteIWeight q x) := funext fun x ↦ by
      rw [qDeriv_discreteQHermiteI hq1.ne]; ring
    rw [hderiv, symmetricJacksonIntegral_const_mul] at hstep
    have hconv : ∀ m : ℕ,
        symmetricJacksonIntegral q
          (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI m q x *
            discreteQHermiteINormWeight q x) 1 =
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-1) q *
          TauCeti.qPochhammerInf (-q) q)⁻¹ *
          symmetricJacksonIntegral q
            (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI m q x *
              discreteQHermiteIWeight q x) 1 := fun m ↦ by
      rw [← symmetricJacksonIntegral_const_mul]
      refine symmetricJacksonIntegral_congr q 1 (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
        · rw [discreteQHermiteINormWeight_eq_div_qPochhammerInf hq, div_eq_mul_inv]; ring
    have hrec :
        symmetricJacksonIntegral q
          (fun x ↦ discreteQHermiteI (n + 1) q x * discreteQHermiteI (n + 1) q x *
            discreteQHermiteINormWeight q x) 1 =
        (1 - q) * q ^ n * QAnalogue.qInt q (n + 1) *
          symmetricJacksonIntegral q
            (fun x ↦ discreteQHermiteI n q x * discreteQHermiteI n q x *
              discreteQHermiteINormWeight q x) 1 := by
      rw [hconv (n + 1), hstep, hconv n]
      ring
    rw [hrec, ih]
    have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k) * (k + k - 1) / 2 = k * (2 * k - 1) := by
          cases k with
          | zero => simp
          | succ k =>
            have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
            have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [hsub, hsub2, show (k + 1 + (k + 1)) * (2 * k + 1) =
                2 * ((k + 1) * (2 * k + 1)) by ring,
              Nat.mul_div_right _ (by norm_num)]
        have h2 : (k + k + 1) * (k + k) / 2 = (2 * k + 1) * k := by
          rw [show (k + k + 1) * (k + k) = 2 * ((2 * k + 1) * k) by ring,
            Nat.mul_div_right _ (by norm_num)]
        rw [h1, h2]
        cases k with
        | zero => simp
        | succ k =>
          have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [hsub]; ring
      · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
          rw [Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
            Nat.mul_div_right _ (by norm_num)]
        have h2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
            Nat.mul_div_right _ (by norm_num)]
        rw [h1, h2]; ring
    calc (1 - q) * q ^ n * QAnalogue.qInt q (n + 1) *
          ((1 - q) * TauCeti.qPochhammer q q n * q ^ (n * (n - 1) / 2))
        = (1 - q) * (TauCeti.qPochhammer q q n * ((1 - q) * QAnalogue.qInt q (n + 1))) *
            (q ^ (n * (n - 1) / 2) * q ^ n) := by ring
      _ = (1 - q) * (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) * q ^ ((n + 1) * n / 2) := by
          rw [QAnalogue.one_sub_mul_qInt, ← pow_add, hexp]
      _ = (1 - q) * (TauCeti.qPochhammer q q (n + 1)) *
            q ^ ((n + 1) * (n + 1 - 1) / 2) := by
          rw [TauCeti.qPochhammer_succ, pow_succ', Nat.add_sub_cancel]

/-- Orthogonality and squared norm of the discrete $q$-Hermite I polynomials on $[-1, 1]$ with
respect to `QCalculus.discreteQHermiteINormWeight` for $0 < q < 1$:
$$\int_{-1}^1 h_m(x; q) h_n(x; q) \omega^{(dH)}(x)\,d_q x =
  \begin{cases} (1 - q) (q; q)_n q^{n(n-1)/2}, & m = n, \\ 0, & m \ne n. \end{cases}$$ -/
theorem symmetricJacksonIntegral_discreteQHermiteI_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m n : ℕ) :
    symmetricJacksonIntegral q
        (fun x ↦ discreteQHermiteI m q x * discreteQHermiteI n q x *
          discreteQHermiteINormWeight q x) 1 =
      if m = n then (1 - q) * TauCeti.qPochhammer q q n * q ^ (n * (n - 1) / 2) else 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    exact symmetricJacksonIntegral_discreteQHermiteI_mul_lt hq0 hq1 m n hlt
  · simp only [↓reduceIte]
    exact symmetricJacksonIntegral_discreteQHermiteI_sq hq0 hq1 m
  · simp only [hgt.ne', ↓reduceIte]
    have hcomm :
        (fun x : ℝ ↦ discreteQHermiteI m q x * discreteQHermiteI n q x *
          discreteQHermiteINormWeight q x) =
        fun x ↦ discreteQHermiteI n q x * discreteQHermiteI m q x *
          discreteQHermiteINormWeight q x := funext fun x ↦ by ring
    rw [hcomm]
    exact symmetricJacksonIntegral_discreteQHermiteI_mul_lt hq0 hq1 n m hgt

end DiscreteQHermiteINormWeight

/-! ### Scaled discrete $q$-Hermite I polynomials and continuum limit -/

section ScaledDiscreteQHermiteI

/-- Scaled discrete $q$-Hermite I polynomial
$\widehat{H}_n(x; q) = (1 - q)^{-n / 2} h_n(\sqrt{1 - q}\, x; q)$. -/
noncomputable def scaledDiscreteQHermiteI (n : ℕ) (q x : ℝ) : ℝ :=
  (1 - q) ^ (-(n : ℝ) / 2) * discreteQHermiteI n q (Real.sqrt (1 - q) * x)

/-- Explicit defining formula of `QCalculus.scaledDiscreteQHermiteI`. -/
theorem scaledDiscreteQHermiteI_def (n : ℕ) (q x : ℝ) :
    scaledDiscreteQHermiteI n q x =
      (1 - q) ^ (-(n : ℝ) / 2) * discreteQHermiteI n q (Real.sqrt (1 - q) * x) := rfl

@[simp, grind =] theorem scaledDiscreteQHermiteI_zero (q x : ℝ) :
    scaledDiscreteQHermiteI 0 q x = 1 := by
  simp [scaledDiscreteQHermiteI_def]

@[simp, grind =] theorem scaledDiscreteQHermiteI_one {q : ℝ} (hq : q < 1) (x : ℝ) :
    scaledDiscreteQHermiteI 1 q x = x := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  rw [scaledDiscreteQHermiteI_def, discreteQHermiteI_one, Nat.cast_one, neg_div, ← mul_assoc,
    Real.sqrt_eq_rpow, ← Real.rpow_add h1q]
  norm_num

/-- Scaled discrete $q$-Hermite I orthogonality weight
$\widehat{\omega}^{(dH)}(x) = (1 - q)^{-1/2} \omega^{(dH)}(\sqrt{1 - q}\, x)$. -/
noncomputable def scaledDiscreteQHermiteIWeight (q x : ℝ) : ℝ :=
  discreteQHermiteINormWeight q (Real.sqrt (1 - q) * x) / Real.sqrt (1 - q)

/-- Explicit defining formula of `QCalculus.scaledDiscreteQHermiteIWeight`. -/
theorem scaledDiscreteQHermiteIWeight_def (q x : ℝ) :
    scaledDiscreteQHermiteIWeight q x =
      discreteQHermiteINormWeight q (Real.sqrt (1 - q) * x) / Real.sqrt (1 - q) := rfl

private lemma rpow_neg_half_mul_step {q : ℝ} (hq : q < 1) (n : ℕ) :
    (1 - q) ^ (-((n + 2 : ℕ) : ℝ) / 2) =
      (1 - q) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt (1 - q))⁻¹ ∧
    (1 - q) ^ (-((n + 2 : ℕ) : ℝ) / 2) * (1 - q) =
      (1 - q) ^ (-(n : ℝ) / 2) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1q.le, ← Real.rpow_add h1q]
    congr 1; push_cast; ring
  · nth_rw 2 [← Real.rpow_one (1 - q)]
    rw [← Real.rpow_add h1q]
    congr 1; push_cast; ring

/-- Three-term recurrence for scaled discrete $q$-Hermite I polynomials ($q < 1$):
$\widehat{H}_{n + 2}(x; q) = x \widehat{H}_{n + 1}(x; q) - q^n [n + 1]_q \widehat{H}_n(x; q)$. -/
theorem scaledDiscreteQHermiteI_succ_succ {q : ℝ} (hq : q < 1) (n : ℕ) (x : ℝ) :
    scaledDiscreteQHermiteI (n + 2) q x =
      x * scaledDiscreteQHermiteI (n + 1) q x -
        q ^ n * QAnalogue.qInt q (n + 1) * scaledDiscreteQHermiteI n q x := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hs_ne : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  obtain ⟨hr1, hr2⟩ := rpow_neg_half_mul_step hq n
  rw [scaledDiscreteQHermiteI_def, discreteQHermiteI_succ_succ, ← QAnalogue.one_sub_mul_qInt,
    mul_sub]
  have hterm1 : (1 - q) ^ (-((n + 2 : ℕ) : ℝ) / 2) *
      (Real.sqrt (1 - q) * x * discreteQHermiteI (n + 1) q (Real.sqrt (1 - q) * x)) =
      x * scaledDiscreteQHermiteI (n + 1) q x := by
    rw [hr1, scaledDiscreteQHermiteI_def]
    field_simp [hs_ne]
  have hterm2 : (1 - q) ^ (-((n + 2 : ℕ) : ℝ) / 2) *
      (q ^ n * ((1 - q) * QAnalogue.qInt q (n + 1)) *
        discreteQHermiteI n q (Real.sqrt (1 - q) * x)) =
      q ^ n * QAnalogue.qInt q (n + 1) * scaledDiscreteQHermiteI n q x := by
    rw [scaledDiscreteQHermiteI_def, ← hr2]
    ring
  rw [hterm1, hterm2]

/-- Orthogonality and squared norms of scaled discrete $q$-Hermite I polynomials on
$[-1/\sqrt{1 - q}, 1/\sqrt{1 - q}]$ for $0 < q < 1$:
$$\int_{-1/\sqrt{1-q}}^{1/\sqrt{1-q}} \widehat{H}_m(x; q) \widehat{H}_n(x; q)
  \widehat{\omega}^{(dH)}(x)\,d_q x =
  \begin{cases} [n]_q!\, q^{n(n-1)/2}, & m = n, \\ 0, & m \ne n. \end{cases}$$ -/
theorem symmetricJacksonIntegral_scaledDiscreteQHermiteI_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m n : ℕ) :
    symmetricJacksonIntegral q
        (fun x ↦ scaledDiscreteQHermiteI m q x * scaledDiscreteQHermiteI n q x *
          scaledDiscreteQHermiteIWeight q x) (1 / Real.sqrt (1 - q)) =
      if m = n then QAnalogue.qFactorial q n * q ^ (n * (n - 1) / 2) else 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  have hc := symmetricJacksonIntegral_comp_mul q hs_pos.ne'
    (fun y ↦ discreteQHermiteI m q y * discreteQHermiteI n q y *
      discreteQHermiteINormWeight q y) (1 / Real.sqrt (1 - q))
  rw [mul_one_div_cancel hs_pos.ne',
    symmetricJacksonIntegral_discreteQHermiteI_mul hq0 hq1 m n] at hc
  have heq :
      symmetricJacksonIntegral q
        (fun x ↦ scaledDiscreteQHermiteI m q x * scaledDiscreteQHermiteI n q x *
          scaledDiscreteQHermiteIWeight q x) (1 / Real.sqrt (1 - q)) =
      ((1 - q) ^ (-(m : ℝ) / 2) * (1 - q) ^ (-(n : ℝ) / 2) / Real.sqrt (1 - q)) *
        symmetricJacksonIntegral q
          (fun x ↦ discreteQHermiteI m q (Real.sqrt (1 - q) * x) *
            discreteQHermiteI n q (Real.sqrt (1 - q) * x) *
            discreteQHermiteINormWeight q (Real.sqrt (1 - q) * x)) (1 / Real.sqrt (1 - q)) := by
    rw [← symmetricJacksonIntegral_const_mul]
    refine symmetricJacksonIntegral_congr q _ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      · simp only [scaledDiscreteQHermiteI_def, scaledDiscreteQHermiteIWeight_def]; ring
  rw [heq, hc]
  rcases eq_or_ne m n with rfl | hne
  · simp only [↓reduceIte]
    have hrpow : (1 - q) ^ (-(m : ℝ) / 2) * (1 - q) ^ (-(m : ℝ) / 2) / Real.sqrt (1 - q) *
        (Real.sqrt (1 - q))⁻¹ * (1 - q) = ((1 - q) ^ m)⁻¹ := by
      rw [← Real.rpow_add h1q, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) by ring,
        Real.rpow_neg h1q.le, Real.rpow_natCast]
      calc ((1 - q) ^ m)⁻¹ / Real.sqrt (1 - q) * (Real.sqrt (1 - q))⁻¹ * (1 - q)
          = ((1 - q) ^ m)⁻¹ * ((1 - q) / (Real.sqrt (1 - q) * Real.sqrt (1 - q))) := by ring
        _ = ((1 - q) ^ m)⁻¹ := by
            rw [Real.mul_self_sqrt h1q.le, div_self h1q.ne', mul_one]
    rw [show (1 - q) ^ (-(m : ℝ) / 2) * (1 - q) ^ (-(m : ℝ) / 2) / Real.sqrt (1 - q) *
        ((Real.sqrt (1 - q))⁻¹ *
          ((1 - q) * TauCeti.qPochhammer q q m * q ^ (m * (m - 1) / 2))) =
        ((1 - q) ^ (-(m : ℝ) / 2) * (1 - q) ^ (-(m : ℝ) / 2) / Real.sqrt (1 - q) *
          (Real.sqrt (1 - q))⁻¹ * (1 - q)) *
          TauCeti.qPochhammer q q m * q ^ (m * (m - 1) / 2) by ring,
      hrpow, qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
    field_simp [pow_ne_zero m h1q.ne']
  · simp [hne]

/-- Even moments of `scaledDiscreteQHermiteIWeight` on $[-1/\sqrt{1 - q}, 1/\sqrt{1 - q}]$ for
$0 \le q < 1$: $\int_{-1/\sqrt{1-q}}^{1/\sqrt{1-q}} x^{2p} \widehat{\omega}^{(dH)}(x)\,d_q x =
[2p - 1]_q!!$. -/
theorem symmetricJacksonIntegral_pow_even_mul_scaledDiscreteQHermiteIWeight {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (p : ℕ) :
    symmetricJacksonIntegral q
        (fun x ↦ x ^ (2 * p) * scaledDiscreteQHermiteIWeight q x) (1 / Real.sqrt (1 - q)) =
      qDoubleFactorialOdd q p := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  have hc := symmetricJacksonIntegral_comp_mul q hs_pos.ne'
    (fun y ↦ y ^ (2 * p) * discreteQHermiteINormWeight q y) (1 / Real.sqrt (1 - q))
  rw [mul_one_div_cancel hs_pos.ne',
    symmetricJacksonIntegral_pow_even_mul_discreteQHermiteINormWeight hq0 hq1 p] at hc
  have heq :
      symmetricJacksonIntegral q
        (fun x ↦ x ^ (2 * p) * scaledDiscreteQHermiteIWeight q x) (1 / Real.sqrt (1 - q)) =
      ((1 - q) ^ p * Real.sqrt (1 - q))⁻¹ *
        symmetricJacksonIntegral q
          (fun x ↦ (Real.sqrt (1 - q) * x) ^ (2 * p) *
            discreteQHermiteINormWeight q (Real.sqrt (1 - q) * x)) (1 / Real.sqrt (1 - q)) := by
    rw [← symmetricJacksonIntegral_const_mul]
    refine symmetricJacksonIntegral_congr q _ (fun n ↦ ?_) (fun n ↦ ?_) <;>
      · simp only [scaledDiscreteQHermiteIWeight_def]
        have hxpow : (Real.sqrt (1 - q) * (1 / Real.sqrt (1 - q) * q ^ n)) ^ (2 * p) =
            (1 - q) ^ p * (1 / Real.sqrt (1 - q) * q ^ n) ^ (2 * p) := by
          rw [mul_pow, pow_mul (Real.sqrt (1 - q)) 2 p, hsq]
        have hxpow_neg :
            (Real.sqrt (1 - q) * -(1 / Real.sqrt (1 - q) * q ^ n)) ^ (2 * p) =
            (1 - q) ^ p * (-(1 / Real.sqrt (1 - q) * q ^ n)) ^ (2 * p) := by
          rw [mul_pow, pow_mul (Real.sqrt (1 - q)) 2 p, hsq]
        try rw [hxpow]
        try rw [hxpow_neg]
        field_simp [hs_pos.ne', pow_ne_zero p h1q.ne']
  rw [heq, hc, qDoubleFactorialOdd_eq_qPochhammer_div hq1.ne]
  calc ((1 - q) ^ p * Real.sqrt (1 - q))⁻¹ *
        ((Real.sqrt (1 - q))⁻¹ * ((1 - q) * TauCeti.qPochhammer q (q ^ 2) p))
      = ((1 - q) / (Real.sqrt (1 - q) * Real.sqrt (1 - q))) *
          (TauCeti.qPochhammer q (q ^ 2) p / (1 - q) ^ p) := by ring
    _ = TauCeti.qPochhammer q (q ^ 2) p / (1 - q) ^ p := by
        rw [Real.mul_self_sqrt h1q.le, div_self h1q.ne', one_mul]

private lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), map_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_C_mul]
    calc Polynomial.hermite (n + 1) +
          Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n) -
          Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.derivative (Polynomial.hermite n)
        = Polynomial.hermite (n + 1) +
            Polynomial.C ((n + 1 : ℕ) : ℤ) *
              (Polynomial.X * Polynomial.hermite n -
                Polynomial.derivative (Polynomial.hermite n)) := by ring
      _ = Polynomial.hermite (n + 1) +
            Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite (n + 1) := by
          rw [← Polynomial.hermite_succ]
      _ = (Polynomial.C (1 : ℤ) + Polynomial.C ((n + 1 : ℕ) : ℤ)) *
            Polynomial.hermite (n + 1) := by
          rw [add_mul, map_one, one_mul]
      _ = Polynomial.C ((n + 1 + 1 : ℕ) : ℤ) * Polynomial.hermite (n + 1) := by
          rw [← map_add]; congr 2; omega

private lemma aeval_hermite_succ_succ (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (n + 2)) =
      x * Polynomial.aeval x (Polynomial.hermite (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n) := by
  rw [Polynomial.hermite_succ (n + 1), derivative_hermite_succ, map_sub, map_mul, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C]
  norm_cast

/-- Continuum limit $q \uparrow 1$ of the scaled discrete $q$-Hermite I polynomials to the
classical probabilists' Hermite polynomials:
$\lim_{q \to 1^-} \widehat{H}_n(x; q) = \mathrm{He}_n(x)$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem tendsto_scaledDiscreteQHermiteI_nhdsLT_one (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ scaledDiscreteQHermiteI n q x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Polynomial.aeval x (Polynomial.hermite n))) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hev : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), scaledDiscreteQHermiteI 1 q x = x := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact scaledDiscreteQHermiteI_one hq x
    rw [Polynomial.hermite_one, Polynomial.aeval_X]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  | more n ih0 ih1 =>
    have hq_id : Filter.Tendsto (fun q : ℝ ↦ q) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 : ℝ)) :=
      (continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hqint : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q (n + 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((n + 1 : ℕ) : ℝ)) := by
      have hcont : Continuous (fun q : ℝ ↦ QAnalogue.qInt q (n + 1)) := by
        simp only [QAnalogue.qInt_def]; fun_prop
      simpa only [QAnalogue.qInt_one_left] using
        (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto
        (fun q : ℝ ↦ x * scaledDiscreteQHermiteI (n + 1) q x -
          q ^ n * QAnalogue.qInt q (n + 1) * scaledDiscreteQHermiteI n q x)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (x * Polynomial.aeval x (Polynomial.hermite (n + 1)) -
          1 ^ n * ((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n))) :=
      (tendsto_const_nhds.mul ih1).sub (((hq_id.pow n).mul hqint).mul ih0)
    rw [one_pow, one_mul, ← aeval_hermite_succ_succ n x] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (scaledDiscreteQHermiteI_succ_succ hq n x).symm

end ScaledDiscreteQHermiteI

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the normalized discrete $q$-Hermite I total integral at
$q = 1 / 2$: $\int_{-1}^1 \omega^{(dH)}(x)\,d_{1/2} x = 1 / 2 > 0$. -/
theorem symmetricJacksonIntegral_discreteQHermiteINormWeight_witness :
    symmetricJacksonIntegral (1 / 2 : ℝ) (discreteQHermiteINormWeight (1 / 2)) 1 = 1 / 2 ∧
      0 < symmetricJacksonIntegral (1 / 2 : ℝ) (discreteQHermiteINormWeight (1 / 2)) 1 := by
  have h := symmetricJacksonIntegral_discreteQHermiteINormWeight
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- Concrete non-vacuity witness for the squared norm and continuum recurrence at $q = 1 / 2$,
$n = 1$: $\int_{-\sqrt{2}}^{\sqrt{2}} \widehat{H}_1(x; 1/2)^2 \widehat{\omega}^{(dH)}(x)\,d_{1/2} x
= 1$ and $\widehat{H}_2(x; 1/2) = x^2 - 1$. -/
theorem symmetricJacksonIntegral_discreteQHermiteI_one_two_witness (x : ℝ) :
    symmetricJacksonIntegral (1 / 2 : ℝ)
        (fun t ↦ scaledDiscreteQHermiteI 1 (1 / 2) t * scaledDiscreteQHermiteI 1 (1 / 2) t *
          scaledDiscreteQHermiteIWeight (1 / 2) t) (1 / Real.sqrt (1 - 1 / 2)) = 1 ∧
      scaledDiscreteQHermiteI 2 (1 / 2) x = x ^ 2 - 1 := by
  have h1 := symmetricJacksonIntegral_scaledDiscreteQHermiteI_mul
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1 1
  simp only [↓reduceIte, QAnalogue.qFactorial_one_right, Nat.sub_self, Nat.mul_zero,
    Nat.zero_div, pow_zero, mul_one] at h1
  have h2 := scaledDiscreteQHermiteI_succ_succ (q := (1 / 2 : ℝ)) (by norm_num) 0 x
  rw [scaledDiscreteQHermiteI_one (by norm_num), scaledDiscreteQHermiteI_zero, pow_zero,
    QAnalogue.qInt_one_right, one_mul, mul_one, ← sq] at h2
  exact ⟨h1, h2⟩

/-- Concrete orthogonality separation witness at $q = 1 / 2$:
$\int_{-1}^1 h_1(x; 1/2) h_0(x; 1/2) \omega^{(dH)}(x)\,d_{1/2} x = 0 \ne 1 / 2$. -/
theorem not_symmetricJacksonIntegral_discreteQHermiteI_one_one_zero_witness :
    symmetricJacksonIntegral (1 / 2 : ℝ)
        (fun x ↦ discreteQHermiteI 1 (1 / 2) x * discreteQHermiteI 0 (1 / 2) x *
          discreteQHermiteINormWeight (1 / 2) x) 1 = 0 := by
  simpa using symmetricJacksonIntegral_discreteQHermiteI_mul
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1 0

end Witnesses

end QCalculus
