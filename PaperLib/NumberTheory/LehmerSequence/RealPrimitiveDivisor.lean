module

public import PaperLib.NumberTheory.LehmerSequence.Archimedean
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Carmichael's Primitive Divisor Theorem for Real Lehmer and Lucas Sequences

This module proves Carmichael's 1913 Primitive Divisor Theorem under standard Lean axioms for
real Lehmer pairs ($c_1 > 0$, $c_1 - 4 c_2 > 0$), real Lucas pairs ($P^2 - 4 Q > 0$), and the
classical Fibonacci sequence `Nat.fib`:

1. **Dual Fibonacci pair and Fibonacci bridges**: introduces the dual Fibonacci Lehmer root
   `dualFibLehmerEta = -fibLehmerEta` forming a Lehmer pair with `(fibLehmerZeta, 5, 1)`, and
   identifies `lehmerSeqInt 1 (-1) k` and `lucasSeqInt 1 (-1) k` with `(Nat.fib k : ℤ)`.
2. **Real roots and factor comparison**: for any real Lehmer pair (`0 < c₁` and
   `0 < c₁ - 4 * c₂`), both roots $\zeta, \eta$ are real
   (`IsLehmerPair.exists_ofReal_eq_of_real`, `IsLehmerPair.im_eq_zero_of_real`), and every
   unit-circle factor `‖ζ - ω * η‖` is bounded below by `‖fibLehmerZeta - ω * fibLehmerEta‖`
   when `c₂ < 0` and by `‖fibLehmerZeta - ω * dualFibLehmerEta‖` when `0 < c₂`, yielding exact
   signed lower bounds (`IsLehmerPair.norm_lehmerCyclotomicComplex_fib_le_of_neg`,
   `IsLehmerPair.norm_lehmerCyclotomicComplex_dualFib_le_of_pos`, and
   `IsLehmerPair.norm_lehmerCyclotomicComplex_piecewise_le_of_real`) on
   `‖lehmerCyclotomicComplex ζ η k‖` for every $k \in \mathbb{N}$.
3. **Archimedean bound and Carmichael's theorem for $k \ge 13$**: combines the exact archimedean
   Möbius bound on the Fibonacci and dual-Fibonacci pairs (with direct evaluation at $k = 14$) and
   Stewart's extrinsic-factor bound $\lambda_k \le P^+(k / \gcd(k, 3))$ to prove
   $P^+(k / \gcd(k, 3)) < |\phi_k|$ and $1 < \Pi_k$, yielding a prime $p$ with $\varrho(p) = k$
   (hence a primitive prime divisor of $\widetilde{u}_k$) for every real Lehmer pair and every
   $k \ge 13$, as well as a genuine `IsLucasPrimitiveDivisor` for every real Lucas pair
   ($0 < P^2 - 4 Q$) and every $m \ge 13$.
4. **Sharpness and Fibonacci specialization**: records concrete witnesses showing sharpness of
   $13 \le k$ (`k = 12` for Fibonacci), $0 < c_1 - 4 c_2$ (`(1, 2)` at `k = 13`), and $0 < c_1$
   (`(-1, -2)` at `k = 13`), and deduces the exact characterization of primitive prime divisors of
   `Nat.fib j` for $j \ge 3$ ($j \ne 6$ and $j \ne 12$).

## Main declarations

* `dualFibLehmerEta`, `dualFibLehmerEta_def`, `instIsLehmerPairDualFib`: dual Fibonacci root
  $(\sqrt{5} - 1) / 2$ and `IsLehmerPair fibLehmerZeta dualFibLehmerEta 5 1`.
* `lehmerSeqInt_fib_eq_natFib`, `lucasSeqInt_fib_eq_natFib`: exact identifications of
  `lehmerSeqInt 1 (-1)` and `lucasSeqInt 1 (-1)` with `Nat.fib`.
* `IsLehmerPair.exists_ofReal_eq_of_real`, `IsLehmerPair.im_eq_zero_of_real`,
  `IsLehmerPair.norm_lehmerCyclotomicComplex_fib_le_of_neg`,
  `IsLehmerPair.norm_lehmerCyclotomicComplex_dualFib_le_of_pos`,
  `IsLehmerPair.norm_lehmerCyclotomicComplex_piecewise_le_of_real`: real-rootedness and signed
  cyclotomic norm lower bounds for real Lehmer pairs ($c_1 > 0$, $c_1 - 4 c_2 > 0$).
* `IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real`,
  `IsLehmerPair.one_lt_lehmerIntrinsicPart_of_real`,
  `IsLehmerPair.exists_prime_lehmerRank_eq_of_real`,
  `IsLehmerPair.exists_prime_dvd_lehmerSeqInt_and_forall_lt_not_dvd_of_real`: Carmichael's 1913
  primitive divisor theorem for real Lehmer pairs ($c_1 > 0$, $c_1 - 4 c_2 > 0$, $k \ge 13$).
* `IsLucasPair.exists_isLucasPrimitiveDivisor_of_real`: Carmichael's 1913 primitive divisor
  theorem for real Lucas pairs ($P^2 - 4 Q > 0$, $m \ge 13$).
* `lehmerIntrinsicPart_fib_twelve`, `not_exists_prime_dvd_lehmerSeqInt_one_two_thirteen`,
  `not_exists_prime_dvd_lehmerSeqInt_neg_one_neg_two_thirteen`: sharpness witnesses for
  $13 \le k$, $0 < c_1 - 4 c_2$, and $0 < c_1$.
* `Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd`, `Nat.not_exists_prime_dvd_fib_six`,
  `Nat.not_exists_prime_dvd_fib_twelve`, `Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd_iff`:
  sharp primitive prime divisor theorem for Fibonacci numbers `Nat.fib`.

## References

* Josep M. Brunat, Joan-C. Lario, *Periodicity of power Fibonacci sequences modulus a Fibonacci
  number*, arXiv:2204.00234 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DualFibonacciAndBridges

/-- Dual Fibonacci conjugate root $-\eta_{\mathrm{fib}} = (\sqrt{5} - 1) / 2 \in \mathbb{C}$,
forming a real Lehmer pair with `fibLehmerZeta` and parameters $(5, 1)$. -/
noncomputable def dualFibLehmerEta : ℂ := -fibLehmerEta

/-- Definitional unfolding of `dualFibLehmerEta`. -/
lemma dualFibLehmerEta_def : dualFibLehmerEta = -fibLehmerEta := rfl

/-- Positive witness: `(fibLehmerZeta, dualFibLehmerEta, 5, 1)` forms a Lehmer pair. -/
instance instIsLehmerPairDualFib : IsLehmerPair fibLehmerZeta dualFibLehmerEta 5 1 := by
  have hFib : IsLehmerPair fibLehmerZeta fibLehmerEta 1 (-1) := inferInstance
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < ‖fibLehmerZeta‖ := IsLehmerPair.one_lt_norm_zeta fibLehmerEta 1 (-1)
  have hmul_norm : ‖fibLehmerZeta‖ * ‖fibLehmerEta‖ = 1 := by
    simpa [norm_mul] using congrArg norm hFib.mul_eq
  have hlt : ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ := by
    nlinarith [norm_nonneg fibLehmerEta]
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_, fun {m} hm hpow ↦ ?_⟩
  · rw [dualFibLehmerEta_def, fibLehmerZeta_def, fibLehmerEta_def]
    norm_cast
    linarith [hs5_sq]
  · rw [dualFibLehmerEta_def, mul_neg, hFib.mul_eq]
    norm_num
  · rw [dualFibLehmerEta_def, norm_neg]
    exact hFib.norm_eta_le_norm_zeta
  · have hη_ne : dualFibLehmerEta ≠ 0 := by
      rw [dualFibLehmerEta_def, neg_ne_zero]
      exact IsLehmerPair.eta_ne_zero fibLehmerZeta fibLehmerEta 1 (-1)
    have hdiv_gt : 1 < ‖fibLehmerZeta / dualFibLehmerEta‖ := by
      rw [norm_div, dualFibLehmerEta_def, norm_neg, one_lt_div (norm_pos_iff.mpr (by
        rw [dualFibLehmerEta_def] at hη_ne; exact neg_ne_zero.mp hη_ne))]
      exact hlt
    have hpow_gt : 1 < ‖(fibLehmerZeta / dualFibLehmerEta) ^ m‖ := by
      rw [norm_pow]
      exact one_lt_pow₀ hdiv_gt (by omega)
    rw [hpow, norm_one] at hpow_gt
    exact lt_irrefl 1 hpow_gt

/-- Exact identification between the Fibonacci integer Lehmer sequence `lehmerSeqInt 1 (-1)` and
`Nat.fib`. -/
theorem lehmerSeqInt_fib_eq_natFib (k : ℕ) : lehmerSeqInt 1 (-1) k = (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lehmerSeqInt_add_two, Nat.fib_add_two, ih0, ih1]
    split_ifs <;> push_cast <;> ring

/-- Exact identification between the Fibonacci integer Lucas sequence `lucasSeqInt 1 (-1)` and
`Nat.fib`. -/
theorem lucasSeqInt_fib_eq_natFib (k : ℕ) : lucasSeqInt 1 (-1) k = (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeqInt_add_two, Nat.fib_add_two, ih0, ih1]
    push_cast
    ring

end DualFibonacciAndBridges

section RealFactorComparison

private lemma norm_sub_mul_sq_of_real_unit {x y : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) :
    ‖(x : ℂ) - ω * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) * ω.re := by
  have hω_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hω
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h1
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  linear_combination y ^ 2 * hω_sq

private lemma one_add_re_nonneg_and_one_sub_re_nonneg {ω : ℂ} (hω : ‖ω‖ = 1) :
    0 ≤ 1 + ω.re ∧ 0 ≤ 1 - ω.re := by
  have hω_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hω
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h1
    linarith
  have hre_sq : ω.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg ω.im]
  have hre_abs : |ω.re| ≤ 1 := (sq_le_one_iff_abs_le_one ω.re).mp hre_sq
  rcases abs_le.mp hre_abs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private lemma norm_lehmerCyclotomicComplex_le_of_forall_unit {ζ₀ η₀ ζ η : ℂ} (k : ℕ)
    (hle : ∀ ω : ℂ, ‖ω‖ = 1 → ‖ζ₀ - ω * η₀‖ ≤ ‖ζ - ω * η‖) :
    ‖lehmerCyclotomicComplex ζ₀ η₀ k‖ ≤ ‖lehmerCyclotomicComplex ζ η k‖ := by
  rw [lehmerCyclotomicComplex_def, lehmerCyclotomicComplex_def, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun h _ ↦ ?_
  refine hle _ ?_
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (k : ℂ) =
      (((2 * Real.pi * (h : ℝ) / (k : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- Real-rootedness of real Lehmer pairs: whenever $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair
with $c_1 > 0$ and $c_1 - 4 c_2 > 0$, there exist $x, y \in \mathbb{R}$ such that
$\zeta = (x : \mathbb{C})$ and $\eta = (y : \mathbb{C})$. -/
theorem exists_ofReal_eq_of_real [hP : IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) :
    ∃ x y : ℝ, ζ = (x : ℂ) ∧ η = (y : ℂ) := by
  set r₁ : ℝ := Real.sqrt (c₁ : ℝ)
  set r₂ : ℝ := Real.sqrt ((c₁ - 4 * c₂ : ℤ) : ℝ)
  have hr₁_sq : r₁ ^ 2 = (c₁ : ℝ) := Real.sq_sqrt (by exact_mod_cast hc₁.le)
  have hr₂_sq : r₂ ^ 2 = ((c₁ - 4 * c₂ : ℤ) : ℝ) := Real.sq_sqrt (by exact_mod_cast hdisc.le)
  have hadd_sq : (ζ + η) ^ 2 = (r₁ : ℂ) ^ 2 := by
    rw [hP.add_sq_eq, ← Complex.ofReal_pow, hr₁_sq]
    norm_cast
  have hsub_sq : (ζ - η) ^ 2 = (r₂ : ℂ) ^ 2 := by
    have h1 : (ζ - η) ^ 2 = (ζ + η) ^ 2 - 4 * (ζ * η) := by ring
    rw [h1, hP.add_sq_eq, hP.mul_eq, ← Complex.ofReal_pow, hr₂_sq]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hadd_sq with hadd | hadd <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsub_sq with hsub | hsub
  · exact ⟨(r₁ + r₂) / 2, (r₁ - r₂) / 2,
      by push_cast; linear_combination (hadd + hsub) / 2,
      by push_cast; linear_combination (hadd - hsub) / 2⟩
  · exact ⟨(r₁ - r₂) / 2, (r₁ + r₂) / 2,
      by push_cast; linear_combination (hadd + hsub) / 2,
      by push_cast; linear_combination (hadd - hsub) / 2⟩
  · exact ⟨(-r₁ + r₂) / 2, (-r₁ - r₂) / 2,
      by push_cast; linear_combination (hadd + hsub) / 2,
      by push_cast; linear_combination (hadd - hsub) / 2⟩
  · exact ⟨(-r₁ - r₂) / 2, (-r₁ + r₂) / 2,
      by push_cast; linear_combination (hadd + hsub) / 2,
      by push_cast; linear_combination (hadd - hsub) / 2⟩

/-- Real-rootedness in imaginary-part form: whenever $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair
with $c_1 > 0$ and $c_1 - 4 c_2 > 0$, we have $\mathrm{Im}(\zeta) = 0$ and
$\mathrm{Im}(\eta) = 0$. -/
theorem im_eq_zero_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) :
    ζ.im = 0 ∧ η.im = 0 := by
  obtain ⟨x, y, rfl, rfl⟩ := exists_ofReal_eq_of_real (ζ := ζ) (η := η) hc₁ hdisc
  exact ⟨Complex.ofReal_im x, Complex.ofReal_im y⟩

private lemma norm_sub_mul_sq_of_isLehmerPair_real (ζ η : ℂ) (c₁ c₂ : ℤ)
    [hP : IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂)
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    ‖ζ - ω * η‖ ^ 2 = (c₁ : ℝ) - 2 * (c₂ : ℝ) * (1 + ω.re) ∧
      ‖ζ - ω * η‖ ^ 2 = ((c₁ - 4 * c₂ : ℤ) : ℝ) + 2 * (c₂ : ℝ) * (1 - ω.re) := by
  obtain ⟨x, y, rfl, rfl⟩ := exists_ofReal_eq_of_real (ζ := ζ) (η := η) hc₁ hdisc
  have hxy_sum : (x + y) ^ 2 = (c₁ : ℝ) := by
    have h := hP.add_sq_eq
    norm_cast at h
  have hxy_prod : x * y = (c₂ : ℝ) := by
    have h := hP.mul_eq
    norm_cast at h
  rw [norm_sub_mul_sq_of_real_unit hω, hxy_prod]
  have hsum_sq : x ^ 2 + y ^ 2 = (c₁ : ℝ) - 2 * (c₂ : ℝ) := by linarith
  rw [hsum_sq]
  push_cast
  exact ⟨by ring, by ring⟩

/-- Signed real factor comparison for $c_2 < 0$: whenever $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair
with $c_1 > 0$, $c_1 - 4 c_2 > 0$, and $c_2 < 0$, every $k \in \mathbb{N}$ satisfies
$\|\phi_k(\zeta_{\mathrm{fib}}, \eta_{\mathrm{fib}})\| \le \|\phi_k(\zeta, \eta)\|$. -/
theorem norm_lehmerCyclotomicComplex_fib_le_of_neg [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) (hc₂ : c₂ < 0) (k : ℕ) :
    ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k‖ ≤
      ‖lehmerCyclotomicComplex ζ η k‖ := by
  refine norm_lehmerCyclotomicComplex_le_of_forall_unit k fun ω hω ↦ ?_
  obtain ⟨h1, _⟩ := norm_sub_mul_sq_of_isLehmerPair_real ζ η c₁ c₂ hc₁ hdisc hω
  obtain ⟨hfib, _⟩ := norm_sub_mul_sq_of_isLehmerPair_real fibLehmerZeta fibLehmerEta
    1 (-1) (by decide) (by decide) hω
  obtain ⟨hadd_nn, _⟩ := one_add_re_nonneg_and_one_sub_re_nonneg hω
  have hc₁_ge : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hc₂_le : (c₂ : ℝ) ≤ -1 := by exact_mod_cast (by omega : c₂ ≤ -1)
  have hsq : ‖fibLehmerZeta - ω * fibLehmerEta‖ ^ 2 ≤ ‖ζ - ω * η‖ ^ 2 := by
    rw [h1, hfib]
    push_cast
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Signed real factor comparison for $c_2 > 0$: whenever $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair
with $c_1 > 0$, $c_1 - 4 c_2 > 0$, and $c_2 > 0$, every $k \in \mathbb{N}$ satisfies
$\|\phi_k(\zeta_{\mathrm{fib}}, \eta_{\mathrm{fib}}^*)\| \le \|\phi_k(\zeta, \eta)\|$. -/
theorem norm_lehmerCyclotomicComplex_dualFib_le_of_pos [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) (hc₂ : 0 < c₂) (k : ℕ) :
    ‖lehmerCyclotomicComplex fibLehmerZeta dualFibLehmerEta k‖ ≤
      ‖lehmerCyclotomicComplex ζ η k‖ := by
  refine norm_lehmerCyclotomicComplex_le_of_forall_unit k fun ω hω ↦ ?_
  obtain ⟨_, h2⟩ := norm_sub_mul_sq_of_isLehmerPair_real ζ η c₁ c₂ hc₁ hdisc hω
  obtain ⟨_, hdual⟩ := norm_sub_mul_sq_of_isLehmerPair_real fibLehmerZeta dualFibLehmerEta
    5 1 (by decide) (by decide) hω
  obtain ⟨_, hsub_nn⟩ := one_add_re_nonneg_and_one_sub_re_nonneg hω
  have hdisc_ge : (1 : ℝ) ≤ ((c₁ - 4 * c₂ : ℤ) : ℝ) := by exact_mod_cast hdisc
  have hc₂_ge : (1 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₂
  have hsq : ‖fibLehmerZeta - ω * dualFibLehmerEta‖ ^ 2 ≤ ‖ζ - ω * η‖ ^ 2 := by
    rw [h2, hdual]
    push_cast
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Piecewise real factor comparison: whenever $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair with
$c_1 > 0$ and $c_1 - 4 c_2 > 0$ (so $c_2 \ne 0$), $|\phi_k(\zeta, \eta)|$ is bounded below by
$|\phi_k(\zeta_{\mathrm{fib}}, \eta_{\mathrm{fib}})|$ when $c_2 < 0$ and by
$|\phi_k(\zeta_{\mathrm{fib}}, \eta_{\mathrm{fib}}^*)|$ when $c_2 > 0$, for every
$k \in \mathbb{N}$. -/
theorem norm_lehmerCyclotomicComplex_piecewise_le_of_real [hP : IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) (k : ℕ) :
    (if c₂ < 0 then ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k‖
     else ‖lehmerCyclotomicComplex fibLehmerZeta dualFibLehmerEta k‖) ≤
      ‖lehmerCyclotomicComplex ζ η k‖ := by
  split_ifs with hc₂
  · exact norm_lehmerCyclotomicComplex_fib_le_of_neg (ζ := ζ) (η := η) hc₁ hdisc hc₂ k
  · have hc₂_pos : 0 < c₂ := lt_of_le_of_ne (Int.not_lt.mp hc₂) hP.c2_ne_zero.symm
    exact norm_lehmerCyclotomicComplex_dualFib_le_of_pos (ζ := ζ) (η := η) hc₁ hdisc hc₂_pos k

end IsLehmerPair

end RealFactorComparison

section ArchimedeanFibonacciBound

private lemma fibLehmerZeta_norm_eq : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma fibLehmerEta_norm_eq : ‖fibLehmerEta‖ = (Real.sqrt 5 - 1) / 2 := by
  have hs5 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [fibLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

private lemma sum_Ico_pow_mul_one_sub (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d = r - r ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    ring

private lemma sum_divisors_abs_log_fib_lt_one {η₀ : ℂ} (hnorm : ‖η₀‖ = ‖fibLehmerEta‖)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, |Real.log ‖1 - (η₀ / fibLehmerZeta) ^ d‖| < 1 := by
  set z : ℂ := η₀ / fibLehmerZeta
  set r : ℝ := ‖z‖
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_eq : r = (3 - Real.sqrt 5) / 2 := by
    dsimp [r, z]
    rw [norm_div, hnorm, fibLehmerEta_norm_eq, fibLehmerZeta_norm_eq]
    field_simp [show (1 + Real.sqrt 5) ≠ 0 by linarith]
    nlinarith [hs5_sq]
  have hr_pos : 0 < r := by rw [hr_eq]; linarith
  have hr_lt1 : r < 1 := by rw [hr_eq]; linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1mr_sq : (1 - r) ^ 2 = r := by
    rw [hr_eq]
    nlinarith [hs5_sq]
  have hterm_le : ∀ d : ℕ, 1 ≤ d → |Real.log ‖1 - z ^ d‖| ≤ r ^ d / (1 - r) := by
    intro d hd
    have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
    have hrd_le_r : r ^ d ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
    have hrd_lt1 : r ^ d < 1 := hrd_le_r.trans_lt hr_lt1
    have h1mrd_pos : 0 < 1 - r ^ d := sub_pos.mpr hrd_lt1
    have hlb : 1 - r ^ d ≤ ‖1 - z ^ d‖ := by
      have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
      simpa [norm_pow] using htri
    have hub : ‖1 - z ^ d‖ ≤ 1 + r ^ d := by
      have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z ^ d‖ := by
        simpa using norm_sub_le (1 : ℂ) (z ^ d)
      simpa [norm_pow] using htri
    have hnorm_pos : 0 < ‖1 - z ^ d‖ := h1mrd_pos.trans_le hlb
    have hlog_ub : Real.log ‖1 - z ^ d‖ ≤ r ^ d / (1 - r) := by
      have h1 : Real.log ‖1 - z ^ d‖ ≤ Real.log (1 + r ^ d) := Real.log_le_log hnorm_pos hub
      have h2 : Real.log (1 + r ^ d) ≤ r ^ d := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + r ^ d)]
      have h3 : r ^ d ≤ r ^ d / (1 - r) :=
        le_div_self hrd_pos.le h1mr_pos (by linarith)
      exact (h1.trans h2).trans h3
    have hlog_lb : -(r ^ d / (1 - r)) ≤ Real.log ‖1 - z ^ d‖ := by
      have h1 : Real.log (1 - r ^ d) ≤ Real.log ‖1 - z ^ d‖ := Real.log_le_log h1mrd_pos hlb
      have hinv : -Real.log (1 - r ^ d) = Real.log ((1 - r ^ d)⁻¹) := (Real.log_inv _).symm
      have h2 : Real.log ((1 - r ^ d)⁻¹) ≤ (1 - r ^ d)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mrd_pos)
      have h3 : (1 - r ^ d)⁻¹ - 1 = r ^ d / (1 - r ^ d) := by
        field_simp [h1mrd_pos.ne']
        ring
      have h4 : r ^ d / (1 - r ^ d) ≤ r ^ d / (1 - r) :=
        div_le_div_of_nonneg_left hrd_pos.le h1mr_pos (by linarith)
      linarith
    exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩
  have hsub_ico : k.divisors ⊆ Finset.Ico 1 (k + 1) := by
    intro d hd
    rw [Finset.mem_Ico]
    exact ⟨Nat.pos_of_mem_divisors hd,
      Nat.lt_succ_of_le (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd))⟩
  have hsum_div_le : ∑ d ∈ k.divisors, |Real.log ‖1 - z ^ d‖| ≤
      ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) := by
    refine (Finset.sum_le_sum fun d hd ↦
      hterm_le d (Nat.pos_of_mem_divisors hd)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun d _ _ ↦
      div_nonneg (pow_nonneg hr_pos.le d) h1mr_pos.le
  have hsum_ico : ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) = 1 - r ^ k := by
    have hdiv_sum : ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) =
        (∑ d ∈ Finset.Ico 1 (k + 1), r ^ d) / (1 - r) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_sum, div_eq_iff h1mr_pos.ne']
    have hmul := sum_Ico_pow_mul_one_sub r k
    calc
      ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d
        = ((1 - r) * ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d) / (1 - r) :=
          (mul_div_cancel_left₀ _ h1mr_pos.ne').symm
      _ = (r - r ^ (k + 1)) / (1 - r) := by rw [hmul]
      _ = (1 - r ^ k) * (1 - r) := by
          rw [div_eq_iff h1mr_pos.ne', mul_assoc, ← sq, h1mr_sq, pow_succ]
          ring
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  linarith

private lemma six_le_totient_of_thirteen_le {k : ℕ} (hk : 13 ≤ k) : 6 ≤ k.totient := by
  by_contra! hlt
  have hk_ne : k ≠ 0 := by omega
  have htot_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  have hfac_bound : ∀ p : ℕ, p.Prime → p ∣ k →
      p ^ (k.factorization p - 1) * (p - 1) ≤ 5 := by
    intro p hp hpk
    have hexp_pos : 0 < k.factorization p := hp.factorization_pos_of_dvd hk_ne hpk
    have hpow_dvd : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    have htot_dvd : (p ^ k.factorization p).totient ∣ k.totient := Nat.totient_dvd_of_dvd hpow_dvd
    rw [Nat.totient_prime_pow hp hexp_pos] at htot_dvd
    exact (Nat.le_of_dvd htot_pos htot_dvd).trans (by omega)
  have hnot_five : ¬ 5 ∣ k := by
    rintro ⟨r, rfl⟩
    have hr_pos : 0 < r := by omega
    by_cases h5r : 5 ∣ r
    · have h25 : 5 ^ 2 ∣ 5 * r := by
        obtain ⟨q, rfl⟩ := h5r
        exact ⟨q, by ring⟩
      have htot_25 : (5 ^ 2).totient ∣ (5 * r).totient := Nat.totient_dvd_of_dvd h25
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)] at htot_25
      have h20 : 20 ≤ (5 * r).totient := Nat.le_of_dvd htot_pos htot_25
      omega
    · have hmul : (5 * r).totient = 4 * r.totient :=
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5r
      have hr_tot : r.totient ≤ 1 := by omega
      have hr2 : r ∣ 2 := Nat.dvd_two_of_totient_le_one hr_pos hr_tot
      have hr_le : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
      omega
  have hk_dvd_24 : k ∣ 24 := by
    rw [← Nat.factorization_prime_le_iff_dvd hk_ne (by decide)]
    intro p hp
    by_cases hpk : p ∣ k
    · have hb := hfac_bound p hp hpk
      rcases eq_or_ne p 2 with rfl | hp2
      · have hf24 : (24 : ℕ).factorization 2 = 3 := by
          have heq : (24 : ℕ) = 2 ^ 3 * 3 := by decide
          rw [heq, Nat.factorization_mul (by decide) (by decide), add_apply,
            Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), mul_one, add_zero]
        rw [hf24]
        by_contra! hgt
        have h3 : 3 ≤ k.factorization 2 - 1 := by omega
        have hpow : 2 ^ 3 ≤ 2 ^ (k.factorization 2 - 1) := Nat.pow_le_pow_right (by decide) h3
        omega
      · rcases eq_or_ne p 3 with rfl | hp3
        · have hf24 : (24 : ℕ).factorization 3 = 1 := by
            have heq : (24 : ℕ) = 2 ^ 3 * 3 := by decide
            rw [heq, Nat.factorization_mul (by decide) (by decide), add_apply,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 3),
              Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
          rw [hf24]
          by_contra! hgt
          have h1 : 1 ≤ k.factorization 3 - 1 := by omega
          have hpow : 3 ^ 1 ≤ 3 ^ (k.factorization 3 - 1) := Nat.pow_le_pow_right (by decide) h1
          omega
        · exfalso
          have hp5 : p ≠ 5 := fun h5 ↦ hnot_five (h5 ▸ hpk)
          have hp7 : 7 ≤ p := by
            have := hp.two_le
            by_cases hp4 : p = 4
            · subst hp4; exact absurd hp (by decide)
            · by_cases hp6 : p = 6
              · subst hp6; exact absurd hp (by decide)
              · omega
          have hpow1 : 1 ≤ p ^ (k.factorization p - 1) := Nat.one_le_pow _ _ hp.pos
          have hpm1 : 6 ≤ p - 1 := by omega
          have hmul6 : 6 ≤ p ^ (k.factorization p - 1) * (p - 1) := Nat.mul_le_mul hpow1 hpm1
          omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
      exact Nat.zero_le _
  have hk_le24 : k ≤ 24 := Nat.le_of_dvd (by decide) hk_dvd_24
  interval_cases k <;>
    first
    | exact absurd hk_dvd_24 (by decide)
    | (exfalso; revert hlt; decide)

private lemma twelve_le_totient_of_seven_dvd {k : ℕ} (hk : 13 ≤ k) (hk14 : k ≠ 14)
    (h7 : 7 ∣ k) : 12 ≤ k.totient := by
  obtain ⟨r, rfl⟩ := h7
  have hr_ge3 : 3 ≤ r := by omega
  have hp7 : Nat.Prime 7 := by decide
  by_cases h7r : 7 ∣ r
  · have h49 : 7 ^ 2 ∣ 7 * r := by
      obtain ⟨q, rfl⟩ := h7r
      exact ⟨q, by ring⟩
    have htot49 : (7 ^ 2).totient ∣ (7 * r).totient := Nat.totient_dvd_of_dvd h49
    rw [Nat.totient_prime_pow hp7 (by decide : 0 < 2)] at htot49
    exact le_trans (by decide) (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htot49)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp7 h7r]
    have hr_tot : 2 ≤ r.totient := by
      by_contra! hr_le1
      have hr2 : r ∣ 2 := Nat.dvd_two_of_totient_le_one (by omega) (by omega)
      have := Nat.le_of_dvd (by decide) hr2
      omega
    omega

private lemma three_mul_lt_eight_fifths_pow {n : ℕ} (hn : 10 ≤ n) :
    3 * ((n : ℝ) + 1) < (8 / 5 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    rw [pow_succ']
    push_cast
    linarith

private lemma three_mul_maxPrimeFac_lt_phi_pow_totient {k : ℕ} (hk : 13 ≤ k) (hk14 : k ≠ 14) :
    3 * ((k / Nat.gcd k 3).maxPrimeFac : ℝ) < ‖fibLehmerZeta‖ ^ k.totient := by
  set m : ℕ := k / Nat.gcd k 3
  set Q : ℕ := m.maxPrimeFac
  have hm5 : 5 ≤ m := by
    have hkm : Nat.gcd k 3 * m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k 3)
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right k 3) with hg | hg <;>
      (rw [hg] at hkm; omega)
  have hQ_prime : Q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
  have hQ_dvd_k : Q ∣ k := dvd_trans Nat.maxPrimeFac_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k 3))
  have htot_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  have hQ_sub_le : Q - 1 ≤ k.totient := by
    have h1 : Q.totient ∣ k.totient := Nat.totient_dvd_of_dvd hQ_dvd_k
    rw [Nat.totient_prime hQ_prime] at h1
    exact Nat.le_of_dvd htot_pos h1
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_eq : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := fibLehmerZeta_norm_eq
  have hphi_gt_85 : (8 / 5 : ℝ) < ‖fibLehmerZeta‖ := by
    have hs5 : (11 / 5 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hphi_eq]
    linarith
  have hphi_ge1 : (1 : ℝ) ≤ ‖fibLehmerZeta‖ := by linarith
  have hphi_sq : ‖fibLehmerZeta‖ ^ 2 = ‖fibLehmerZeta‖ + 1 := by
    rw [hphi_eq]
    nlinarith [hs5_sq]
  have hphi6 : (17 : ℝ) < ‖fibLehmerZeta‖ ^ 6 := by
    have h6 : ‖fibLehmerZeta‖ ^ 6 = 8 * ‖fibLehmerZeta‖ + 5 := by
      calc
        ‖fibLehmerZeta‖ ^ 6 = (‖fibLehmerZeta‖ ^ 2) ^ 3 := by ring
        _ = (‖fibLehmerZeta‖ + 1) ^ 3 := by rw [hphi_sq]
        _ = ‖fibLehmerZeta‖ * (‖fibLehmerZeta‖ ^ 2) + 3 * (‖fibLehmerZeta‖ ^ 2) +
              3 * ‖fibLehmerZeta‖ + 1 := by ring
        _ = ‖fibLehmerZeta‖ * (‖fibLehmerZeta‖ + 1) + 3 * (‖fibLehmerZeta‖ + 1) +
              3 * ‖fibLehmerZeta‖ + 1 := by rw [hphi_sq]
        _ = (‖fibLehmerZeta‖ ^ 2) + 7 * ‖fibLehmerZeta‖ + 4 := by ring
        _ = 8 * ‖fibLehmerZeta‖ + 5 := by rw [hphi_sq]; ring
    rw [h6]
    linarith
  by_cases hQ5 : Q ≤ 5
  · have h6 : 6 ≤ k.totient := six_le_totient_of_thirteen_le hk
    have hpow : ‖fibLehmerZeta‖ ^ 6 ≤ ‖fibLehmerZeta‖ ^ k.totient :=
      pow_le_pow_right₀ hphi_ge1 h6
    have hQ_real : 3 * (Q : ℝ) ≤ 15 := by exact_mod_cast (by omega : 3 * Q ≤ 15)
    linarith
  · by_cases hQ7 : Q = 7
    · have h12 : 12 ≤ k.totient :=
        twelve_le_totient_of_seven_dvd hk hk14 (hQ7 ▸ hQ_dvd_k)
      have hpow12 : ‖fibLehmerZeta‖ ^ 12 ≤ ‖fibLehmerZeta‖ ^ k.totient :=
        pow_le_pow_right₀ hphi_ge1 h12
      have h289 : (289 : ℝ) < ‖fibLehmerZeta‖ ^ 12 := by
        calc
          (289 : ℝ) = 17 ^ 2 := by norm_num
          _ < (‖fibLehmerZeta‖ ^ 6) ^ 2 := pow_lt_pow_left₀ hphi6 (by norm_num) (by decide)
          _ = ‖fibLehmerZeta‖ ^ 12 := by ring
      have hQ_real : 3 * (Q : ℝ) = 21 := by rw [hQ7]; norm_num
      linarith
    · have hQ11 : 11 ≤ Q := by
        by_contra! hQ_lt11
        have hQ_ge6 : 6 ≤ Q := by omega
        interval_cases Q <;>
          first
          | exact absurd hQ_prime (by decide)
          | exact hQ7 rfl
      have hQ_sub10 : 10 ≤ Q - 1 := by omega
      have h85 := three_mul_lt_eight_fifths_pow hQ_sub10
      have hQ_cast : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by
        have : (Q - 1) + 1 = Q := by omega
        exact_mod_cast this
      rw [hQ_cast] at h85
      have hpow1 : (8 / 5 : ℝ) ^ (Q - 1) ≤ ‖fibLehmerZeta‖ ^ (Q - 1) :=
        pow_le_pow_left₀ (by norm_num) hphi_gt_85.le _
      have hpow2 : ‖fibLehmerZeta‖ ^ (Q - 1) ≤ ‖fibLehmerZeta‖ ^ k.totient :=
        pow_le_pow_right₀ hphi_ge1 hQ_sub_le
      linarith

private lemma maxPrimeFac_fourteen_eq_seven : (14 / Nat.gcd 14 3).maxPrimeFac = 7 := by
  have h14 : 14 / Nat.gcd 14 3 = 14 := by decide
  rw [h14]
  refine le_antisymm ((Nat.maxPrimeFac_le_iff (by decide)).mpr fun q hq hq14 ↦ ?_)
    (Nat.le_maxPrimeFac (by decide) (by decide : Nat.Prime 7) (by decide))
  have heq : (14 : ℕ) = 2 * 7 := by decide
  rw [heq] at hq14
  rcases hq.dvd_mul.mp hq14 with h2 | h7
  · exact (Nat.le_of_dvd (by decide) h2).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h7

private lemma maxPrimeFac_lt_norm_lehmerCyclotomicComplex_fib_fourteen
    {η₀ : ℂ} {c₁₀ c₂₀ : ℤ} [IsLehmerPair fibLehmerZeta η₀ c₁₀ c₂₀]
    (h14 : (lehmerCyclotomicInt c₁₀ c₂₀ 14).natAbs = 29 ∨
      (lehmerCyclotomicInt c₁₀ c₂₀ 14).natAbs = 13) :
    ((14 / Nat.gcd 14 3).maxPrimeFac : ℝ) <
      ‖lehmerCyclotomicComplex fibLehmerZeta η₀ 14‖ := by
  rw [maxPrimeFac_fourteen_eq_seven,
    ← IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta η₀ c₁₀ c₂₀ (by decide),
    Complex.norm_intCast]
  have hcast : |(lehmerCyclotomicInt c₁₀ c₂₀ 14 : ℝ)| =
      ((lehmerCyclotomicInt c₁₀ c₂₀ 14).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  rcases h14 with h29 | h13
  · rw [h29]; norm_num
  · rw [h13]; norm_num

private lemma lehmerCyclotomicInt_fib_fourteen_natAbs :
    (lehmerCyclotomicInt 1 (-1) 14).natAbs = 29 := by
  have h7 : ∏ d ∈ (7 : ℕ).divisors, lehmerCyclotomicInt 1 (-1) d = lehmerSeqInt 1 (-1) 7 :=
    IsLehmerPair.prod_divisors_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta (by decide)
  have h14 : ∏ d ∈ (14 : ℕ).divisors, lehmerCyclotomicInt 1 (-1) d = lehmerSeqInt 1 (-1) 14 :=
    IsLehmerPair.prod_divisors_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta (by decide)
  have hd7 : (7 : ℕ).divisors = {1, 7} := by decide
  have hd14 : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
  rw [hd7, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h7
  rw [hd14, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, one_mul, h7] at h14
  have hu7 : lehmerSeqInt 1 (-1) 7 = 13 := by decide
  have hu14 : lehmerSeqInt 1 (-1) 14 = 377 := by decide
  rw [hu7, hu14] at h14
  have hφ14 : lehmerCyclotomicInt 1 (-1) 14 = 29 := by omega
  rw [hφ14]
  decide

private lemma lehmerCyclotomicInt_dualFib_fourteen_natAbs :
    (lehmerCyclotomicInt 5 1 14).natAbs = 13 := by
  have h7 : ∏ d ∈ (7 : ℕ).divisors, lehmerCyclotomicInt 5 1 d = lehmerSeqInt 5 1 7 :=
    IsLehmerPair.prod_divisors_lehmerCyclotomicInt fibLehmerZeta dualFibLehmerEta (by decide)
  have h14 : ∏ d ∈ (14 : ℕ).divisors, lehmerCyclotomicInt 5 1 d = lehmerSeqInt 5 1 14 :=
    IsLehmerPair.prod_divisors_lehmerCyclotomicInt fibLehmerZeta dualFibLehmerEta (by decide)
  have hd7 : (7 : ℕ).divisors = {1, 7} := by decide
  have hd14 : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
  rw [hd7, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h7
  rw [hd14, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, one_mul, h7] at h14
  have hu7 : lehmerSeqInt 5 1 7 = 29 := by decide
  have hu14 : lehmerSeqInt 5 1 14 = 377 := by decide
  rw [hu7, hu14] at h14
  have hφ14 : lehmerCyclotomicInt 5 1 14 = 13 := by omega
  rw [hφ14]
  decide

private lemma maxPrimeFac_lt_norm_lehmerCyclotomicComplex_fib {η₀ : ℂ} {c₁₀ c₂₀ : ℤ}
    [IsLehmerPair fibLehmerZeta η₀ c₁₀ c₂₀] (hnorm : ‖η₀‖ = ‖fibLehmerEta‖)
    (h14 : (lehmerCyclotomicInt c₁₀ c₂₀ 14).natAbs = 29 ∨
      (lehmerCyclotomicInt c₁₀ c₂₀ 14).natAbs = 13)
    {k : ℕ} (hk : 13 ≤ k) :
    ((k / Nat.gcd k 3).maxPrimeFac : ℝ) <
      ‖lehmerCyclotomicComplex fibLehmerZeta η₀ k‖ := by
  by_cases hk14 : k = 14
  · subst hk14
    exact maxPrimeFac_lt_norm_lehmerCyclotomicComplex_fib_fourteen h14
  · have hk_pos : 1 ≤ k := by omega
    have harch := IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le
      (ζ := fibLehmerZeta) (η := η₀) c₁₀ c₂₀ hk_pos
    have herr := sum_divisors_abs_log_fib_lt_one hnorm hk_pos
    have habs_lt : |Real.log ‖lehmerCyclotomicComplex fibLehmerZeta η₀ k‖ -
        (k.totient : ℝ) * Real.log ‖fibLehmerZeta‖| < 1 := harch.trans_lt herr
    have hlog_lb : (k.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 <
        Real.log ‖lehmerCyclotomicComplex fibLehmerZeta η₀ k‖ := by
      linarith [(abs_lt.mp habs_lt).1]
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lb
    have hnorm_pos : 0 < ‖lehmerCyclotomicComplex fibLehmerZeta η₀ k‖ :=
      norm_pos_iff.mpr (IsLehmerPair.lehmerCyclotomicComplex_ne_zero c₁₀ c₂₀ hk_pos)
    have hphi_pos : 0 < ‖fibLehmerZeta‖ :=
      zero_lt_one.trans (IsLehmerPair.one_lt_norm_zeta η₀ c₁₀ c₂₀)
    rw [Real.exp_log hnorm_pos, Real.exp_sub, Real.exp_natCast_mul,
      Real.exp_log hphi_pos] at hexp_lt
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpow_pos : 0 < ‖fibLehmerZeta‖ ^ k.totient := pow_pos hphi_pos _
    have hdiv_lt : ‖fibLehmerZeta‖ ^ k.totient / 3 <
        ‖fibLehmerZeta‖ ^ k.totient / Real.exp 1 :=
      div_lt_div_of_pos_left hpow_pos (Real.exp_pos 1) hexp3
    have hQ := three_mul_maxPrimeFac_lt_phi_pow_totient hk hk14
    linarith

end ArchimedeanFibonacciBound

section RealLehmerAndLucasPrimitiveDivisors

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- Archimedean strict lower bound for real Lehmer pairs: whenever $c_1 > 0$,
$c_1 - 4 c_2 > 0$, and $k \ge 13$, the extrinsic upper bound $P^+(k / \gcd(k, 3))$ is strictly
smaller than $|\phi_k|$. -/
theorem maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) {k : ℕ} (hk : 13 ≤ k) :
    (k / Nat.gcd k 3).maxPrimeFac < (lehmerCyclotomicInt c₁ c₂ k).natAbs := by
  have hnorm_lt : ((k / Nat.gcd k 3).maxPrimeFac : ℝ) <
      ‖lehmerCyclotomicComplex ζ η k‖ := by
    have hpw := norm_lehmerCyclotomicComplex_piecewise_le_of_real (ζ := ζ) (η := η) hc₁ hdisc k
    by_cases hc₂ : c₂ < 0
    · simp only [hc₂, ↓reduceIte] at hpw
      refine lt_of_lt_of_le ?_ hpw
      exact maxPrimeFac_lt_norm_lehmerCyclotomicComplex_fib (c₁₀ := 1) (c₂₀ := -1) rfl
        (Or.inl lehmerCyclotomicInt_fib_fourteen_natAbs) hk
    · simp only [hc₂, ↓reduceIte] at hpw
      refine lt_of_lt_of_le ?_ hpw
      exact maxPrimeFac_lt_norm_lehmerCyclotomicComplex_fib (c₁₀ := 5) (c₂₀ := 1)
        (by rw [dualFibLehmerEta_def, norm_neg])
        (Or.inr lehmerCyclotomicInt_dualFib_fourteen_natAbs) hk
  rw [← cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega), Complex.norm_intCast,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hnorm_lt
  exact_mod_cast hnorm_lt

/-- Non-triviality of the intrinsic primitive part for real Lehmer pairs: whenever $c_1 > 0$,
$c_1 - 4 c_2 > 0$, and $k \ge 13$, we have $1 < \Pi_k$. -/
theorem one_lt_lehmerIntrinsicPart_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) {k : ℕ} (hk : 13 ≤ k) :
    1 < lehmerIntrinsicPart c₁ c₂ k := by
  have hpos := lehmerIntrinsicPart_pos c₁ c₂ k
  by_contra! hle
  have hpi1 : lehmerIntrinsicPart c₁ c₂ k = 1 := by omega
  have hmul := natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart ζ η (c₁ := c₁) (c₂ := c₂) k
  rw [hpi1, mul_one] at hmul
  have hextr := lehmerExtrinsicFactor_le_maxPrimeFac ζ η (c₁ := c₁) (c₂ := c₂) hk
  have hlt := maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
  omega

/-- Existence of a primitive rank-$k$ prime for real Lehmer pairs: whenever $c_1 > 0$,
$c_1 - 4 c_2 > 0$, and $k \ge 13$, there exists a prime $p$ with $\varrho(p) = k$. -/
theorem exists_prime_lehmerRank_eq_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) {k : ℕ} (hk : 13 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ lehmerRank c₁ c₂ p = k := by
  have hpi_gt1 := one_lt_lehmerIntrinsicPart_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart c₁ c₂ k ≠ 1)
  have hfac_pos : 0 < (lehmerIntrinsicPart c₁ c₂ k).factorization p :=
    hp.factorization_pos_of_dvd (by omega) hpdvd
  rw [factorization_lehmerIntrinsicPart ζ η (by omega) hp] at hfac_pos
  by_cases hr : lehmerRank c₁ c₂ p = k
  · exact ⟨p, hp, hr⟩
  · simp [hr] at hfac_pos

/-- Carmichael's Primitive Divisor Theorem for real Lehmer sequences: whenever
$(\zeta, \eta, c_1, c_2)$ is a Lehmer pair with $c_1 > 0$ and $c_1 - 4 c_2 > 0$, and $k \ge 13$,
there exists a prime $p$ such that $(p : \mathbb{Z}) \mid \widetilde{u}_k$ and
$(p : \mathbb{Z}) \nmid \widetilde{u}_i$ for every $1 \le i < k$. -/
theorem exists_prime_dvd_lehmerSeqInt_and_forall_lt_not_dvd_of_real [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂) {k : ℕ} (hk : 13 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i := by
  obtain ⟨p, hp, hr⟩ := exists_prime_lehmerRank_eq_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
  have hr_pos : 1 ≤ lehmerRank c₁ c₂ p := by omega
  have hcop : Nat.Coprime p c₂.natAbs := (pos_and_coprime_of_lehmerRank_pos hr_pos).2
  have hdvd_k : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k := by
    rw [← hr]
    exact dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop
  refine ⟨p, hp, hdvd_k, fun i hi hik hdvd ↦ ?_⟩
  have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop hi hdvd
  omega

end IsLehmerPair

namespace IsLucasPair

variable {γ δ : ℂ} {P Q : ℤ}

private lemma int_prime_dvd_of_dvd_pow {p : ℕ} (hp : p.Prime) {a : ℤ} {n : ℕ}
    (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  have hnat : p ∣ a.natAbs ^ n := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hnat))

private lemma lehmerEntryVal_eq_one_of_dvd_P {ζ η : ℂ} [IsLehmerPair ζ η (P ^ 2) Q]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpQ : ¬ (p : ℤ) ∣ Q) (hpP : (p : ℤ) ∣ P)
    (hr_ge13 : 13 ≤ lehmerRank (P ^ 2) Q p) :
    lehmerRank (P ^ 2) Q p = 2 * p ∧ lehmerEntryVal (P ^ 2) Q p = 1 := by
  have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc2 : Nat.Coprime p Q.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hp_ndisc : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q := by
    intro hdisc
    have h4Q : (p : ℤ) ∣ 4 * Q := by
      have h := dvd_sub (dvd_pow hpP two_ne_zero) hdisc
      rwa [sub_sub_cancel] at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4Q with hp4 | hpQ'
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp4))
      exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one)
    · exact hpQ hpQ'
  have hrank : lehmerRank (P ^ 2) Q p = 2 * p :=
    IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 ζ η hp hp_odd hpc2 hp_ndisc
      (dvd_pow hpP two_ne_zero)
  have hm : 13 ≤ 2 * p := hrank ▸ hr_ge13
  refine ⟨hrank, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [lehmerEntryVal_def, hrank]
  have hu2p_ne : lehmerSeqInt (P ^ 2) Q (2 * p) ≠ 0 :=
    IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by omega)
  have hp_dvd_u2p : (p : ℤ) ∣ lehmerSeqInt (P ^ 2) Q (2 * p) := by
    rw [← hrank]
    exact dvd_lehmerSeqInt_lehmerRank (P ^ 2) hp.one_lt.le hpc2
  have hge1 : 1 ≤ padicValInt p (lehmerSeqInt (P ^ 2) Q (2 * p)) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hp_dvd_u2p)).resolve_left hu2p_ne
  have hndvd_sq : ¬ (p : ℤ) ^ 2 ∣ lehmerSeqInt (P ^ 2) Q (2 * p) := by
    intro hpsq
    rw [IsLehmerPair.lehmerSeqInt_two_mul ζ η p] at hpsq
    have hndvd_up : ¬ (p : ℤ) ∣ lehmerSeqInt (P ^ 2) Q p := fun hup ↦ by
      have hle := lehmerRank_le_of_dvd hp.one_lt.le hpc2 hp.one_lt.le hup
      omega
    have hcop_up : Nat.Coprime (p ^ 2) (lehmerSeqInt (P ^ 2) Q p).natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦
        hndvd_up (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))).pow_left 2
    have hpsq_nat : p ^ 2 ∣ (lehmerSeqInt (P ^ 2) Q p).natAbs *
        (lehmerCompanionInt (P ^ 2) Q p).natAbs := by
      rw [← Int.natAbs_mul]
      have h1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpsq)
      simpa [Int.natAbs_pow] using h1
    have hpsq_vp : (p : ℤ) ^ 2 ∣ lehmerCompanionInt (P ^ 2) Q p := by
      have h1 := Int.natCast_dvd_natCast.mpr (hcop_up.dvd_of_dvd_mul_left hpsq_nat)
      simpa using Int.dvd_natAbs.mp h1
    set s : ℕ := (p - 1) / 2
    have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm'⟩ := hp.odd_of_ne_two hp_odd; omega
    have hs_ge3 : 3 ≤ s := by omega
    have hbin := IsLehmerPair.two_pow_mul_lehmerCompanionInt_odd ζ η (c₁ := P ^ 2) (c₂ := Q) s
    have hpsq_lhs : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j) : ℤ) * (P ^ 2) ^ (s - j) * (P ^ 2 - 4 * Q) ^ j := by
      rw [← hbin]
      exact dvd_mul_of_dvd_right (hp_eq ▸ hpsq_vp) _
    rw [Finset.sum_range_succ] at hpsq_lhs
    have hpsq_init : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range s,
        ((2 * s + 1).choose (2 * j) : ℤ) * (P ^ 2) ^ (s - j) * (P ^ 2 - 4 * Q) ^ j := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hlt : j < s := Finset.mem_range.mp hj
      have hpsq_P2 : (p : ℤ) ^ 2 ∣ P ^ 2 := pow_dvd_pow_of_dvd hpP 2
      have hpsq_pow : (p : ℤ) ^ 2 ∣ (P ^ 2) ^ (s - j) := dvd_pow hpsq_P2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpsq_pow _) _
    have hpsq_last : (p : ℤ) ^ 2 ∣
        ((2 * s + 1).choose (2 * s) : ℤ) * (P ^ 2) ^ (s - s) * (P ^ 2 - 4 * Q) ^ s :=
      (dvd_add_right hpsq_init).mp hpsq_lhs
    have hchoose : (2 * s + 1).choose (2 * s) = p := by
      have hsub : 2 * s + 1 - 2 * s = 1 := by omega
      rw [← Nat.choose_symm (by omega : 2 * s ≤ 2 * s + 1), hsub, Nat.choose_one_right, hp_eq]
    rw [hchoose, Nat.sub_self, pow_zero, mul_one, sq] at hpsq_last
    have hp_disc_pow : (p : ℤ) ∣ (P ^ 2 - 4 * Q) ^ s :=
      (mul_dvd_mul_iff_left hp_int_ne).mp hpsq_last
    exact hp_ndisc (int_prime_dvd_of_dvd_pow hp hp_disc_pow)
  have hlt2 : ¬ 2 ≤ padicValInt p (lehmerSeqInt (P ^ 2) Q (2 * p)) := fun h ↦
    hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
  omega

private lemma lehmerEntryVal_eq_one_of_dvd_disc {ζ η : ℂ} [IsLehmerPair ζ η (P ^ 2) Q]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hdisc : (p : ℤ) ∣ P ^ 2 - 4 * Q) (hr_ge13 : 13 ≤ lehmerRank (P ^ 2) Q p) :
    lehmerRank (P ^ 2) Q p = p ∧ lehmerEntryVal (P ^ 2) Q p = 1 := by
  have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc2 : Nat.Coprime p Q.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hp_nP : ¬ (p : ℤ) ∣ P := by
    intro hpP
    have h4Q : (p : ℤ) ∣ 4 * Q := by
      have h := dvd_sub (dvd_pow hpP two_ne_zero) hdisc
      rwa [sub_sub_cancel] at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4Q with hp4 | hpQ'
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp4))
      exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one)
    · exact hpQ hpQ'
  have hrank : lehmerRank (P ^ 2) Q p = p :=
    IsLehmerPair.lehmerRank_eq_self_of_dvd_disc ζ η hp hp_odd hpc2 hdisc
  have hm : 13 ≤ p := hrank ▸ hr_ge13
  refine ⟨hrank, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [lehmerEntryVal_def, hrank]
  have hup_ne : lehmerSeqInt (P ^ 2) Q p ≠ 0 :=
    IsLehmerPair.lehmerSeqInt_ne_zero ζ η hp.one_lt.le
  have hp_dvd_up : (p : ℤ) ∣ lehmerSeqInt (P ^ 2) Q p := by
    have hd := dvd_lehmerSeqInt_lehmerRank (P ^ 2) hp.one_lt.le hpc2
    rwa [hrank] at hd
  have hge1 : 1 ≤ padicValInt p (lehmerSeqInt (P ^ 2) Q p) :=
    ((padicValInt_dvd_iff 1 _).mp (by simpa using hp_dvd_up)).resolve_left hup_ne
  have hndvd_sq : ¬ (p : ℤ) ^ 2 ∣ lehmerSeqInt (P ^ 2) Q p := by
    intro hpsq
    set s : ℕ := (p - 1) / 2
    have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm'⟩ := hp.odd_of_ne_two hp_odd; omega
    have hs_ge6 : 6 ≤ s := by omega
    have hbin := IsLehmerPair.two_pow_mul_lehmerSeqInt_mul_odd_of_odd ζ η
      (c₁ := P ^ 2) (c₂ := Q) (d := 1) odd_one s
    rw [one_mul, lehmerCompanionInt_one, lehmerSeqInt_one] at hbin
    simp only [one_pow, mul_one] at hbin
    have hpsq_lhs : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℤ) * (P ^ 2) ^ (s - j) * (P ^ 2 - 4 * Q) ^ j := by
      rw [← hbin]
      exact dvd_mul_of_dvd_right (hp_eq ▸ hpsq) _
    rw [Finset.sum_range_succ'] at hpsq_lhs
    have hpsq_tail : (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range s,
        ((2 * s + 1).choose (2 * (k + 1) + 1) : ℤ) * (P ^ 2) ^ (s - (k + 1)) *
          (P ^ 2 - 4 * Q) ^ (k + 1) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hlt : k < s := Finset.mem_range.mp hk
      by_cases hks : k + 1 = s
      · have hpsq_disc : (p : ℤ) ^ 2 ∣ (P ^ 2 - 4 * Q) ^ (k + 1) := by
          rw [hks]
          exact dvd_trans (pow_dvd_pow_of_dvd hdisc 2) (pow_dvd_pow _ (by omega : 2 ≤ s))
        exact dvd_mul_of_dvd_right hpsq_disc _
      · have hchoose_dvd : p ∣ (2 * s + 1).choose (2 * (k + 1) + 1) := by
          rw [hp_eq]
          exact hp.dvd_choose_self (by omega) (by omega)
        have h1 : (p : ℤ) ∣ ((2 * s + 1).choose (2 * (k + 1) + 1) : ℤ) :=
          Int.natCast_dvd_natCast.mpr hchoose_dvd
        have h2 : (p : ℤ) ∣ (P ^ 2 - 4 * Q) ^ (k + 1) := dvd_pow hdisc (by omega)
        rw [sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left h1 _) h2
    have hpsq_first : (p : ℤ) ^ 2 ∣
        ((2 * s + 1).choose (2 * 0 + 1) : ℤ) * (P ^ 2) ^ (s - 0) * (P ^ 2 - 4 * Q) ^ 0 :=
      (dvd_add_right hpsq_tail).mp hpsq_lhs
    rw [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one,
      hp_eq, sq (p : ℤ)] at hpsq_first
    have hp_P2_pow : (p : ℤ) ∣ (P ^ 2) ^ s := (mul_dvd_mul_iff_left hp_int_ne).mp hpsq_first
    exact hp_nP (int_prime_dvd_of_dvd_pow hp (int_prime_dvd_of_dvd_pow hp hp_P2_pow))
  have hlt2 : ¬ 2 ≤ padicValInt p (lehmerSeqInt (P ^ 2) Q p) := fun h ↦
    hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
  omega

private lemma rank_and_coprime_of_dvd_intrinsic {ζ η : ℂ} [IsLehmerPair ζ η (P ^ 2) Q]
    {m q : ℕ} (hm : 13 ≤ m) (hq : q.Prime)
    (hq_pi : q ∣ lehmerIntrinsicPart (P ^ 2) Q m) :
    lehmerRank (P ^ 2) Q q = m ∧ Nat.Coprime q Q.natAbs ∧ ¬ (q : ℤ) ∣ Q ∧ q ≠ 2 := by
  have hpi_pos := lehmerIntrinsicPart_pos (P ^ 2) Q m
  have hfac_pos : 0 < (lehmerIntrinsicPart (P ^ 2) Q m).factorization q :=
    hq.factorization_pos_of_dvd (by omega) hq_pi
  rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by omega) hq] at hfac_pos
  have hr_eq : lehmerRank (P ^ 2) Q q = m := by
    by_contra hne
    simp [hne] at hfac_pos
  have hr_pos : 1 ≤ lehmerRank (P ^ 2) Q q := by omega
  have hcop : Nat.Coprime q Q.natAbs := (pos_and_coprime_of_lehmerRank_pos hr_pos).2
  have hqQ : ¬ (q : ℤ) ∣ Q := fun hQ ↦
    hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hQ)))
  have hq_odd : q ≠ 2 := by
    rintro rfl
    have h2le4 := IsLehmerPair.lehmerRank_two_le_four (c₁ := P ^ 2) ζ η hcop
    omega
  exact ⟨hr_eq, hcop, hqQ, hq_odd⟩

private lemma eq_and_entryVal_eq_one_of_dvd_intrinsic {ζ η : ℂ} [IsLehmerPair ζ η (P ^ 2) Q]
    {m q : ℕ} (hm : 13 ≤ m) (hq : q.Prime)
    (hq_pi : q ∣ lehmerIntrinsicPart (P ^ 2) Q m)
    (hq_pd : ¬ (q : ℤ) ∣ P → (q : ℤ) ∣ P ^ 2 - 4 * Q) :
    (m = 2 * q ∨ m = q) ∧ lehmerEntryVal (P ^ 2) Q q = 1 := by
  obtain ⟨hr_eq, _, hqQ, hq_odd⟩ :=
    rank_and_coprime_of_dvd_intrinsic (ζ := ζ) (η := η) hm hq hq_pi
  by_cases hqP : (q : ℤ) ∣ P
  · obtain ⟨hrank, hval⟩ :=
      lehmerEntryVal_eq_one_of_dvd_P (ζ := ζ) (η := η) hq hq_odd hqQ hqP (hr_eq.symm ▸ hm)
    exact ⟨Or.inl (hr_eq.symm.trans hrank), hval⟩
  · obtain ⟨hrank, hval⟩ := lehmerEntryVal_eq_one_of_dvd_disc (ζ := ζ) (η := η) hq hq_odd
      hqQ (hq_pd hqP) (hr_eq.symm ▸ hm)
    exact ⟨Or.inr (hr_eq.symm.trans hrank), hval⟩

private lemma maxPrimeFac_div_gcd_three_eq_of_eq_or_two_mul {m ℓ₀ : ℕ} (hm : 13 ≤ m)
    (hℓ₀ : ℓ₀.Prime) (hm_eq : m = 2 * ℓ₀ ∨ m = ℓ₀) :
    (m / Nat.gcd m 3).maxPrimeFac = ℓ₀ := by
  have hℓ₀_ge7 : 7 ≤ ℓ₀ := by rcases hm_eq with rfl | rfl <;> omega
  have hcop_ℓ₀3 : Nat.Coprime ℓ₀ 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦ by
    have := ((Nat.dvd_prime hℓ₀).mp h3).resolve_left (by decide)
    omega).symm
  have hcop3 : Nat.Coprime m 3 := by
    rcases hm_eq with rfl | rfl
    · exact Nat.Coprime.mul_left (by decide) hcop_ℓ₀3
    · exact hcop_ℓ₀3
  rw [hcop3.gcd_eq_one, Nat.div_one]
  rcases hm_eq with rfl | rfl
  · refine le_antisymm ((Nat.maxPrimeFac_le_iff (by omega)).mpr fun q hq hq2 ↦ ?_)
      (Nat.le_maxPrimeFac (by omega) hℓ₀ (dvd_mul_left ℓ₀ 2))
    rcases hq.dvd_mul.mp hq2 with hq2' | hqℓ₀
    · exact (Nat.le_of_dvd (by decide) hq2').trans (by omega)
    · exact Nat.le_of_dvd hℓ₀.pos hqℓ₀
  · exact le_antisymm Nat.maxPrimeFac_le (Nat.le_maxPrimeFac hℓ₀.ne_zero hℓ₀ dvd_rfl)

variable (γ δ) in
/-- Carmichael's Primitive Divisor Theorem for real Lucas pairs: whenever $(\gamma, \delta, P, Q)$
is a Lucas pair with $P^2 - 4 Q > 0$, every index $m \ge 13$ admits a primitive prime divisor $\ell$
of $L_m(P, Q)$ ($\ell \mid L_m(P, Q)$, $\ell \nmid P^2 - 4 Q$, and $\ell \nmid L_k(P, Q)$ for
$1 \le k < m$). -/
theorem exists_isLucasPrimitiveDivisor_of_real [h : IsLucasPair γ δ P Q]
    (hdisc : 0 < P ^ 2 - 4 * Q) {m : ℕ} (hm : 13 ≤ m) :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q m ℓ := by
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  have hc₁ : 0 < P ^ 2 := sq_pos_of_ne_zero h.P_ne_zero
  by_cases hex : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ lehmerIntrinsicPart (P ^ 2) Q m ∧
      ¬ (ℓ : ℤ) ∣ P ∧ ¬ (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q)
  · obtain ⟨ℓ, hℓ, hℓ_pi, hℓP, hℓD⟩ := hex
    obtain ⟨hr_eq, hcop, _, _⟩ :=
      rank_and_coprime_of_dvd_intrinsic (ζ := ζ) (η := η) hm hℓ hℓ_pi
    have hℓ_dvd_um : (ℓ : ℤ) ∣ lehmerSeqInt (P ^ 2) Q m :=
      hr_eq ▸ dvd_lehmerSeqInt_lehmerRank (P ^ 2) hℓ.one_lt.le hcop
    have hℓ_dvd_Lm : (ℓ : ℤ) ∣ lucasSeqInt P Q m :=
      dvd_trans hℓ_dvd_um (lehmerSeqInt_dvd_lucasSeqInt P Q m)
    have hlrank : lucasRank P Q ℓ = m := by
      rw [lucasRank_eq_lehmerRank_of_not_dvd_P hℓ hℓP, hr_eq]
    refine ⟨ℓ, hℓ, hℓ_dvd_Lm, hℓD, fun k hk hkm hℓ_Lk ↦ ?_⟩
    have hle := lucasRank_le_of_dvd hℓ.one_lt.le hcop hk hℓ_Lk
    omega
  · exfalso
    have hex_all : ∀ q : ℕ, q.Prime → q ∣ lehmerIntrinsicPart (P ^ 2) Q m →
        ¬ (q : ℤ) ∣ P → (q : ℤ) ∣ (P ^ 2 - 4 * Q) := by
      intro q hq hq_pi hqP
      by_contra hqD
      exact hex ⟨q, hq, hq_pi, hqP, hqD⟩
    have hpi_gt1 :=
      IsLehmerPair.one_lt_lehmerIntrinsicPart_of_real (ζ := ζ) (η := η) hc₁ hdisc hm
    obtain ⟨ℓ₀, hℓ₀, hℓ₀_pi⟩ :=
      Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart (P ^ 2) Q m ≠ 1)
    obtain ⟨hr₀_eq, _, _, hℓ₀_odd⟩ :=
      rank_and_coprime_of_dvd_intrinsic (ζ := ζ) (η := η) hm hℓ₀ hℓ₀_pi
    obtain ⟨hm_eq, hκ₁⟩ := eq_and_entryVal_eq_one_of_dvd_intrinsic (ζ := ζ) (η := η)
      hm hℓ₀ hℓ₀_pi (hex_all ℓ₀ hℓ₀ hℓ₀_pi)
    have huniq : ∀ q : ℕ, q.Prime → q ∣ lehmerIntrinsicPart (P ^ 2) Q m → q = ℓ₀ := by
      intro q hq hq_pi
      obtain ⟨_, _, _, hq_odd⟩ :=
        rank_and_coprime_of_dvd_intrinsic (ζ := ζ) (η := η) hm hq hq_pi
      obtain ⟨hm_q, _⟩ := eq_and_entryVal_eq_one_of_dvd_intrinsic (ζ := ζ) (η := η)
        hm hq hq_pi (hex_all q hq hq_pi)
      rcases hm_eq with rfl | rfl <;> rcases hm_q with hmq | hmq
      · omega
      · exact absurd (((Nat.dvd_prime hq).mp ⟨ℓ₀, hmq.symm⟩).resolve_left (by decide)) hq_odd.symm
      · exact absurd (((Nat.dvd_prime hℓ₀).mp ⟨q, hmq⟩).resolve_left (by decide)) hℓ₀_odd.symm
      · exact hmq.symm
    have hpi_eq : lehmerIntrinsicPart (P ^ 2) Q m = ℓ₀ := by
      refine Nat.eq_of_factorization_eq (by omega) hℓ₀.ne_zero fun q ↦ ?_
      by_cases hq : q.Prime
      · by_cases hqℓ₀ : q = ℓ₀
        · subst hqℓ₀
          rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by omega) hq,
            ite_eq_left_iff.mpr fun hne ↦ absurd hr₀_eq hne, hκ₁, hq.factorization_self]
        · have hq_ndvd_pi : ¬ q ∣ lehmerIntrinsicPart (P ^ 2) Q m := fun hdiv ↦
            hqℓ₀ (huniq q hq hdiv)
          rw [Nat.factorization_eq_zero_of_not_dvd hq_ndvd_pi,
            Nat.factorization_eq_zero_of_not_dvd fun hqℓ ↦
              hqℓ₀ (((Nat.dvd_prime hℓ₀).mp hqℓ).resolve_left hq.ne_one)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have hmax_eq : (m / Nat.gcd m 3).maxPrimeFac = ℓ₀ :=
      maxPrimeFac_div_gcd_three_eq_of_eq_or_two_mul hm hℓ₀ hm_eq
    have hextr_eq : lehmerExtrinsicFactor (P ^ 2) Q m = 1 := by
      rcases IsLehmerPair.lehmerExtrinsicFactor_eq_one_or_maxPrimeFac
          (c₁ := P ^ 2) (c₂ := Q) ζ η hm with h1 | hQ
      · exact h1
      · exfalso
        have hfac_zero := IsLehmerPair.factorization_lehmerExtrinsicFactor
          (c₁ := P ^ 2) (c₂ := Q) ζ η (k := m) (by omega) hℓ₀
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hr₀_eq hne, hQ, hmax_eq,
          hℓ₀.factorization_self] at hfac_zero
        omega
    have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
      (c₁ := P ^ 2) (c₂ := Q) ζ η m
    rw [hextr_eq, one_mul, hpi_eq] at hmul
    have hlt := IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
      (ζ := ζ) (η := η) hc₁ hdisc hm
    omega

end IsLucasPair

end RealLehmerAndLucasPrimitiveDivisors

section SharpnessWitnesses

private lemma isLehmerPair_one_two_roots :
    let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
    let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
    IsLehmerPair ζ η 1 2 := by
  intro ζ η
  have hs7_sq : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hadd_sq : (ζ + η) ^ 2 = (1 : ℂ) := by
    dsimp [ζ, η]
    ring
  have hmul : ζ * η = (2 : ℂ) := by
    dsimp [ζ, η]
    calc
      (((1 : ℝ) + Complex.I * Real.sqrt 7) / 2) * (((1 : ℝ) - Complex.I * Real.sqrt 7) / 2)
        = (1 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 := by push_cast; ring
      _ = (2 : ℂ) := by rw [Complex.I_sq, hs7_sq]; norm_num
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by
    have hconj : starRingEnd ℂ ζ = η := by
      dsimp [ζ, η]
      simp [sub_eq_add_neg, map_ofNat]
    rw [← hconj, Complex.norm_conj]
  refine ⟨by simpa using hadd_sq, by simpa using hmul, by decide, by decide, by decide,
    hnorm_eq.le, fun {m} hm hpow ↦ ?_⟩
  set z : ℂ := ζ / η
  have hz_int : IsIntegral ℤ z :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hpow]⟩
  have hz_inv_eq : z⁻¹ = z ^ (m - 1) := by
    have hmul_z : z * z ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm, hpow]
    exact (eq_inv_of_mul_eq_one_right hmul_z).symm
  have hz_inv_int : IsIntegral ℤ z⁻¹ := hz_inv_eq ▸ hz_int.pow (m - 1)
  have hsum_eq : z + z⁻¹ = ((-3 / 2 : ℚ) : ℂ) := by
    rw [inv_div]
    dsimp [z]
    push_cast
    have h1 : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
    field_simp [hζ_ne, hη_ne]
    rw [h1, hadd_sq, hmul]
    norm_num
  have hrat_complex : IsIntegral ℤ ((-3 / 2 : ℚ) : ℂ) := hsum_eq ▸ hz_int.add hz_inv_int
  have hrat : IsIntegral ℤ (-3 / 2 : ℚ) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hrat_complex
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have h2n : (2 * n : ℚ) = -3 := by
    have h1 : (n : ℚ) = -3 / 2 := hn
    linarith
  have h2n_int : (2 * n : ℤ) = -3 := by exact_mod_cast h2n
  omega

/-- Sharpness witness for the index threshold $13 \le k$ in
`IsLehmerPair.one_lt_lehmerIntrinsicPart_of_real`: for the Fibonacci Lehmer pair $(1, -1)$ at
$k = 12$, the intrinsic primitive part collapses to $\Pi_{12} = 1$. -/
theorem lehmerIntrinsicPart_fib_twelve : lehmerIntrinsicPart 1 (-1) 12 = 1 := by
  have hu12 : lehmerSeqInt 1 (-1) 12 = 144 := by decide
  have hr2 : lehmerRank 1 (-1) 2 = 3 :=
    (IsLehmerPair.lehmerRank_two_and_four_of_not_two_dvd_c1 (c₁ := 1) (c₂ := -1)
      fibLehmerZeta fibLehmerEta (by decide) (by decide)).1
  have hr3 : lehmerRank 1 (-1) 3 = 4 := by
    have hge := three_le_lehmerRank_of_prime 1 (c₂ := -1) (by decide : Nat.Prime 3) (by decide)
    have hle := lehmerRank_le_of_dvd (c₁ := 1) (c₂ := -1) (m := 3) (k := 4)
      (by decide) (by decide) (by decide) (by decide)
    have hne3 : lehmerRank 1 (-1) 3 ≠ 3 := by
      intro h3
      have hdvd := dvd_lehmerSeqInt_lehmerRank 1 (c₂ := -1) (m := 3) (by decide) (by decide)
      rw [h3, lehmerSeqInt_three] at hdvd
      exact absurd hdvd (by decide)
    omega
  refine Nat.eq_of_factorization_eq (Nat.ne_of_gt (lehmerIntrinsicPart_pos 1 (-1) 12))
    one_ne_zero fun p ↦ ?_
  rw [Nat.factorization_one, zero_apply]
  by_cases hp : p.Prime
  · rw [IsLehmerPair.factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta (by decide) hp]
    by_cases hr12 : lehmerRank 1 (-1) p = 12
    · exfalso
      have hdvd12 : (p : ℤ) ∣ lehmerSeqInt 1 (-1) 12 := by
        rw [← hr12]
        exact dvd_lehmerSeqInt_lehmerRank 1 hp.one_lt.le (by simp)
      rw [hu12] at hdvd12
      have hmul : p ∣ 2 ^ 4 * 3 ^ 2 := Int.natCast_dvd_natCast.mp hdvd12
      rcases hp.dvd_mul.mp hmul with h2 | h3
      · have hp2 : p = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one
        subst hp2
        omega
      · have hp3 : p = 3 :=
          ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3)).resolve_left
            hp.ne_one
        subst hp3
        omega
    · simp [hr12]
  · exact Nat.factorization_eq_zero_of_not_prime _ hp

/-- Sharpness witness for the real-discriminant hypothesis $0 < c_1 - 4 c_2$: the unit-circle
Lehmer pair $\bigl((1 + i\sqrt{7}) / 2, (1 - i\sqrt{7}) / 2, 1, 2\bigr)$ satisfies $0 < c_1$
($c_1 = 1$) and $c_1 - 4 c_2 = -7 \le 0$, while at $k = 13$ one has $\widetilde{u}_{13} = -1$,
$\Pi_{13} = 1$, and no prime divides $\widetilde{u}_{13}$. -/
theorem not_exists_prime_dvd_lehmerSeqInt_one_two_thirteen :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 1 2) ∧ (0 : ℤ) < 1 ∧ (1 : ℤ) - 4 * 2 ≤ 0 ∧
      lehmerIntrinsicPart 1 2 13 = 1 ∧
      ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 2 13 := by
  have hu13 : lehmerSeqInt 1 2 13 = -1 := by decide
  refine ⟨⟨_, _, isLehmerPair_one_two_roots⟩, by decide, by decide, ?_, ?_⟩
  · rw [lehmerIntrinsicPart_def, hu13]
    simp
  · rintro ⟨p, hp, hdvd⟩
    rw [hu13] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))

/-- Sharpness witness for the positive-parameter hypothesis $0 < c_1$: rotating the unit-circle
roots by $i$ gives a Lehmer pair for $(c_1, c_2) = (-1, -2)$, which satisfies
$c_1 - 4 c_2 = 7 > 0$ and $c_1 = -1 \le 0$, while at $k = 13$ one has $\widetilde{u}_{13} = -1$,
$\Pi_{13} = 1$, and no prime divides $\widetilde{u}_{13}$. -/
theorem not_exists_prime_dvd_lehmerSeqInt_neg_one_neg_two_thirteen :
    (∃ ζ η : ℂ, IsLehmerPair ζ η (-1) (-2)) ∧ (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) < -1 - 4 * (-2) ∧
      lehmerIntrinsicPart (-1) (-2) 13 = 1 ∧
      ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt (-1) (-2) 13 := by
  have h12 := isLehmerPair_one_two_roots
  set ζ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
  set η := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
  have hneg : IsLehmerPair (Complex.I * ζ) (Complex.I * η) (-1) (-2) := by
    refine ⟨?_, ?_, by decide, by decide, by decide, ?_, fun {m} hm hpow ↦ ?_⟩
    · calc
        (Complex.I * ζ + Complex.I * η) ^ 2 = Complex.I ^ 2 * (ζ + η) ^ 2 := by ring
        _ = ((-1 : ℤ) : ℂ) := by rw [Complex.I_sq, h12.add_sq_eq]; norm_num
    · calc
        (Complex.I * ζ) * (Complex.I * η) = Complex.I ^ 2 * (ζ * η) := by ring
        _ = ((-2 : ℤ) : ℂ) := by rw [Complex.I_sq, h12.mul_eq]; norm_num
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
      exact h12.norm_eta_le_norm_zeta
    · have hdiv : (Complex.I * ζ) / (Complex.I * η) = ζ / η :=
        mul_div_mul_left ζ η Complex.I_ne_zero
      rw [hdiv] at hpow
      exact h12.div_pow_ne_one hm hpow
  have hu13 : lehmerSeqInt (-1) (-2) 13 = -1 := by decide
  refine ⟨⟨Complex.I * ζ, Complex.I * η, hneg⟩, by decide, by decide, ?_, ?_⟩
  · rw [lehmerIntrinsicPart_def, hu13]
    simp
  · rintro ⟨p, hp, hdvd⟩
    rw [hu13] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))

end SharpnessWitnesses

section FibonacciCarmichael

namespace Nat

/-- Carmichael's primitive prime divisor theorem for Fibonacci numbers: for every integer
$j \ge 3$ with $j \ne 6$ and $j \ne 12$, there exists a prime $p$ dividing `Nat.fib j` such that
$p$ does not divide `Nat.fib i` for any $1 \le i < j$. -/
theorem exists_prime_dvd_fib_and_forall_lt_not_dvd {j : ℕ} (hj : 3 ≤ j) (hj6 : j ≠ 6)
    (hj12 : j ≠ 12) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib j ∧ ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ Nat.fib i := by
  by_cases hj13 : 13 ≤ j
  · obtain ⟨p, hp, hpdvd, hplt⟩ :=
      IsLehmerPair.exists_prime_dvd_lehmerSeqInt_and_forall_lt_not_dvd_of_real
        (ζ := fibLehmerZeta) (η := fibLehmerEta) (c₁ := 1) (c₂ := -1)
        (by decide) (by decide) hj13
    rw [lehmerSeqInt_fib_eq_natFib] at hpdvd
    refine ⟨p, hp, Int.natCast_dvd_natCast.mp hpdvd, fun i hi hij hpi ↦ ?_⟩
    exact hplt i hi hij (lehmerSeqInt_fib_eq_natFib i ▸ Int.natCast_dvd_natCast.mpr hpi)
  · interval_cases j
    · exact ⟨2, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨3, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨5, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact absurd rfl hj6
    · exact ⟨13, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨7, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨17, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨11, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact ⟨89, by decide, by decide, fun i hi hij ↦ by interval_cases i <;> decide⟩
    · exact absurd rfl hj12

/-- Sharpness at $j = 6$: `Nat.fib 6 = 8 = 2 ^ 3` has sole prime divisor $p = 2$, which already
divides `Nat.fib 3 = 2`, so no primitive prime divisor exists at $j = 6$. -/
theorem not_exists_prime_dvd_fib_six :
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib 6 ∧ ∀ i : ℕ, 1 ≤ i → i < 6 → ¬ p ∣ Nat.fib i := by
  rintro ⟨p, hp, h6, hlt⟩
  have hpow : p ∣ 2 ^ 3 := by simpa [show Nat.fib 6 = 8 by decide] using h6
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow)).resolve_left
    hp.ne_one
  exact hlt 3 (by decide) (by decide) (by rw [hp2]; decide)

/-- Sharpness at $j = 12$: `Nat.fib 12 = 144 = 2 ^ 4 * 3 ^ 2` has prime divisors $2$ and $3$,
which already divide `Nat.fib 3 = 2` and `Nat.fib 4 = 3`, so no primitive prime divisor exists at
$j = 12$. -/
theorem not_exists_prime_dvd_fib_twelve :
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib 12 ∧ ∀ i : ℕ, 1 ≤ i → i < 12 → ¬ p ∣ Nat.fib i := by
  rintro ⟨p, hp, h12, hlt⟩
  have hmul : p ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show Nat.fib 12 = 144 by decide] using h12
  rcases hp.dvd_mul.mp hmul with h2 | h3
  · have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left
      hp.ne_one
    exact hlt 3 (by decide) (by decide) (by rw [hp2]; decide)
  · have hp3 : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one
    exact hlt 4 (by decide) (by decide) (by rw [hp3]; decide)

/-- Exact characterization of primitive prime divisors of Fibonacci numbers for $j \ge 3$: a
primitive prime divisor of `Nat.fib j` exists if and only if $j \ne 6$ and $j \ne 12$. -/
theorem exists_prime_dvd_fib_and_forall_lt_not_dvd_iff {j : ℕ} (hj : 3 ≤ j) :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib j ∧ ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ Nat.fib i) ↔
      j ≠ 6 ∧ j ≠ 12 := by
  refine ⟨fun hex ↦ ⟨?_, ?_⟩, fun ⟨hj6, hj12⟩ ↦
    exists_prime_dvd_fib_and_forall_lt_not_dvd hj hj6 hj12⟩
  · rintro rfl
    exact not_exists_prime_dvd_fib_six hex
  · rintro rfl
    exact not_exists_prime_dvd_fib_twelve hex

end Nat

end FibonacciCarmichael

