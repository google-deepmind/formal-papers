module

public import PaperLib.Analysis.Polynomial.RootLocation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Anderson–Saff–Varga Sharpness of the Eneström–Kakeya Theorem

Exact characterization of boundary root attainment on the Eneström–Kakeya ratio circle
$\|w\| = \beta_n(p)$ and its reciprocal counterpart $\|w\| = \alpha_n(p)$ for polynomials
$p \in \mathbb{R}[X]$ with strictly positive coefficients through degree $n \ge 1$ (Anderson,
Saff, and Varga, 1981):

1. **Sharpness index set and GCD** (`Polynomial.enestromSharpnessSet`,
   `Polynomial.enestromSharpnessGcd`): collecting $n + 1$ together with every
   $j \in \{1, \dots, n\}$ such that $a_{n-j} / a_{n+1-j} < \beta_n(p)$, and taking
   $d = \gcd(S_n(p)) \ge 1$.
2. **Anderson–Saff–Varga Theorem B**:
   - Boundary root existence (`Polynomial.exists_aeval_eq_zero_norm_eq_enestromUpper_iff`): $p$
     has a complex root on $\|w\| = \beta_n(p)$ if and only if $1 < d$.
   - Exact root-of-unity parametrization
     (`Polynomial.aeval_eq_zero_and_norm_eq_enestromUpper_iff`,
     `Polynomial.aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one`): the boundary roots on
     $\|w\| = \beta_n(p)$ are precisely $\beta_n(p) \exp(2\pi i j / d)$ for $1 \le j < d$
     (equivalently $\beta_n(p)\omega$ with $\omega^d = 1$, $\omega \neq 1$).
   - Simplicity (`Polynomial.rootMultiplicity_eq_one_of_aeval_eq_zero_norm_eq_enestromUpper`):
     every complex root on $\|w\| = \beta_n(p)$ has multiplicity $1$.
   - Cyclotomic-block factorization (`Polynomial.exists_comp_C_enestromUpper_eq_geom_mul`):
     $p(\beta_n(p) X) = \bigl(\sum_{t=0}^{d-1} X^t\bigr) q(X^d)$ for a positive-coefficient
     polynomial $q$ of degree $m = (n + 1)/d - 1$ whose roots, when $m > 0$, lie strictly inside
     the open unit disk with $\beta_m(q) \le 1$.
3. **Reciprocal polynomial and lower-bound sharpness**
   (`Polynomial.natDegree_reverse_eq`, `Polynomial.coeff_reverse_pos`,
   `Polynomial.coeff_reverse_eq_zero`, `Polynomial.enestromUpper_reverse`,
   `Polynomial.aeval_reverse_inv_eq_zero_iff`,
   `Polynomial.exists_aeval_eq_zero_norm_eq_enestromLower_iff`): $p$ attains a complex root on the
   inner Eneström–Kakeya circle $\|w\| = \alpha_n(p)$ if and only if
   $1 < \mathrm{enestromSharpnessGcd}\; n\; p^*$.
4. **Sharpness and strictness witnesses** covering $d = 4, m = 0$ ($1 + X + X^2 + X^3$),
   $d = 2, m = 1$ ($1 + X + 2X^2 + 2X^3$), and $d = 1$ ($1 + 2X + 3X^2$).

## Main declarations

- `Polynomial.enestromSharpnessSet`, `Polynomial.enestromSharpnessSet_def`,
  `Polynomial.mem_enestromSharpnessSet_iff`, `Polynomial.succ_mem_enestromSharpnessSet`,
  `Polynomial.enestromSharpnessSet_nonempty`, `Polynomial.enestromSharpnessSet_zero`.
- `Polynomial.enestromSharpnessGcd`, `Polynomial.enestromSharpnessGcd_def`,
  `Polynomial.enestromSharpnessGcd_dvd_of_mem`, `Polynomial.enestromSharpnessGcd_dvd_succ`,
  `Polynomial.enestromSharpnessGcd_pos`, `Polynomial.enestromSharpnessGcd_zero`.
- `Polynomial.exists_aeval_eq_zero_norm_eq_enestromUpper_iff`,
  `Polynomial.aeval_eq_zero_and_norm_eq_enestromUpper_iff`,
  `Polynomial.aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one`,
  `Polynomial.rootMultiplicity_eq_one_of_aeval_eq_zero_norm_eq_enestromUpper`,
  `Polynomial.exists_comp_C_enestromUpper_eq_geom_mul`.
- `Polynomial.natDegree_reverse_eq`, `Polynomial.coeff_reverse_pos`,
  `Polynomial.coeff_reverse_eq_zero`, `Polynomial.enestromUpper_reverse`,
  `Polynomial.aeval_reverse_inv_eq_zero_iff`,
  `Polynomial.exists_aeval_eq_zero_norm_eq_enestromLower_iff`.
- Witnesses:
  `Polynomial.enestromSharpness_witness_cyclotomic_cubic`,
  `Polynomial.enestromSharpness_witness_factorized_cubic`,
  `Polynomial.enestromSharpness_witness_strict_quadratic`.

## References

* Matt Hohertz, *Bounds for zeros of Collatz polynomials, with necessary and sufficient
  strictness conditions*, arXiv:2012.08006 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Sharpness index set and GCD -/

section SharpnessSet

/-- The Eneström–Kakeya sharpness index set $S_n(p) \subseteq \{1, \dots, n+1\}$, consisting of
$n + 1$ together with all $j \in \{1, \dots, n\}$ where the ratio
$a_{n-j} / a_{n+1-j}$ is strictly smaller than $\beta_n(p)$. -/
noncomputable def enestromSharpnessSet (n : ℕ) (p : ℝ[X]) : Finset ℕ :=
  (Finset.Icc 1 (n + 1)).filter fun j ↦
    j = n + 1 ∨ p.coeff (n - j) / p.coeff (n + 1 - j) < enestromUpper n p

/-- The Eneström–Kakeya sharpness GCD $d_n(p) = \gcd S_n(p)$. -/
noncomputable def enestromSharpnessGcd (n : ℕ) (p : ℝ[X]) : ℕ :=
  (enestromSharpnessSet n p).gcd id

/-- Definitional unfolding of `Polynomial.enestromSharpnessSet`. -/
theorem enestromSharpnessSet_def (n : ℕ) (p : ℝ[X]) :
    enestromSharpnessSet n p =
      (Finset.Icc 1 (n + 1)).filter fun j ↦
        j = n + 1 ∨ p.coeff (n - j) / p.coeff (n + 1 - j) < enestromUpper n p := rfl

/-- Membership characterization for `Polynomial.enestromSharpnessSet`. -/
@[grind =]
theorem mem_enestromSharpnessSet_iff {n j : ℕ} {p : ℝ[X]} :
    j ∈ enestromSharpnessSet n p ↔
      1 ≤ j ∧ j ≤ n + 1 ∧
        (j = n + 1 ∨ p.coeff (n - j) / p.coeff (n + 1 - j) < enestromUpper n p) := by
  simp only [enestromSharpnessSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The index `n + 1` always belongs to `enestromSharpnessSet n p`. -/
@[simp]
theorem succ_mem_enestromSharpnessSet (n : ℕ) (p : ℝ[X]) :
    n + 1 ∈ enestromSharpnessSet n p :=
  mem_enestromSharpnessSet_iff.mpr ⟨by omega, le_rfl, Or.inl rfl⟩

/-- `enestromSharpnessSet n p` is always nonempty. -/
@[simp]
theorem enestromSharpnessSet_nonempty (n : ℕ) (p : ℝ[X]) :
    (enestromSharpnessSet n p).Nonempty :=
  ⟨n + 1, succ_mem_enestromSharpnessSet n p⟩

/-- At formal degree `0`, `enestromSharpnessSet 0 p` is the singleton `{1}`. -/
@[simp, grind =]
theorem enestromSharpnessSet_zero (p : ℝ[X]) : enestromSharpnessSet 0 p = {1} := by
  ext j
  rw [mem_enestromSharpnessSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, _⟩; omega
  · rintro rfl; exact ⟨le_rfl, le_rfl, Or.inl rfl⟩

/-- Definitional unfolding of `Polynomial.enestromSharpnessGcd`. -/
theorem enestromSharpnessGcd_def (n : ℕ) (p : ℝ[X]) :
    enestromSharpnessGcd n p = (enestromSharpnessSet n p).gcd id := rfl

/-- Every element of `enestromSharpnessSet n p` is divisible by `enestromSharpnessGcd n p`. -/
theorem enestromSharpnessGcd_dvd_of_mem {n j : ℕ} {p : ℝ[X]}
    (hj : j ∈ enestromSharpnessSet n p) : enestromSharpnessGcd n p ∣ j := by
  rw [enestromSharpnessGcd_def]
  exact Finset.gcd_dvd hj

/-- `enestromSharpnessGcd n p` always divides `n + 1`. -/
@[simp]
theorem enestromSharpnessGcd_dvd_succ (n : ℕ) (p : ℝ[X]) :
    enestromSharpnessGcd n p ∣ n + 1 :=
  enestromSharpnessGcd_dvd_of_mem (succ_mem_enestromSharpnessSet n p)

/-- `enestromSharpnessGcd n p` is always strictly positive. -/
@[simp]
theorem enestromSharpnessGcd_pos (n : ℕ) (p : ℝ[X]) :
    0 < enestromSharpnessGcd n p :=
  Nat.pos_of_dvd_of_pos (enestromSharpnessGcd_dvd_succ n p) (Nat.succ_pos n)

/-- At formal degree `0`, `enestromSharpnessGcd 0 p` equals `1`. -/
@[simp, grind =]
theorem enestromSharpnessGcd_zero (p : ℝ[X]) : enestromSharpnessGcd 0 p = 1 := by
  simp [enestromSharpnessGcd_def]

end SharpnessSet

/-! ### Anderson–Saff–Varga Theorem B -/

section AndersonSaffVarga

private lemma one_sub_mul_sum_range_succ {R : Type*} [CommRing R] (a : ℕ → R) (z : R) (n : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (n + 1), a k * z ^ k =
      a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k) * z ^ (k + 1)) - a n * z ^ (n + 1) := by
  induction n with
  | zero => rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (fun k ↦ (a (k + 1) - a k) * _)]
    ring

private lemma add_sum_range_sub_eq (a : ℕ → ℝ) (n : ℕ) :
    a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k)) = a n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma aeval_C_mul_eq_sum_range {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (β : ℝ) (ω : ℂ) :
    aeval ((β : ℂ) * ω) p =
      ∑ k ∈ Finset.range (n + 1), ((p.coeff k * β ^ k : ℝ) : ℂ) * ω ^ k := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hdeg))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.real_smul, mul_pow]
  push_cast
  ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    rcases eq_or_ne m k with rfl | hmk <;> simp_all [ne_comm]

private lemma scaledCoeff_mono_step {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {k : ℕ} (hk : k < n) :
    p.coeff k * enestromUpper n p ^ k ≤
      p.coeff (k + 1) * enestromUpper n p ^ (k + 1) := by
  have hβ : 0 < enestromUpper n p := enestromUpper_pos hn hpos
  have hmul := (div_le_iff₀ (hpos (k + 1) (by omega))).mp (div_le_enestromUpper hk p)
  calc
    p.coeff k * enestromUpper n p ^ k
        ≤ (enestromUpper n p * p.coeff (k + 1)) * enestromUpper n p ^ k :=
      mul_le_mul_of_nonneg_right hmul (pow_nonneg hβ.le k)
    _ = p.coeff (k + 1) * enestromUpper n p ^ (k + 1) := by rw [pow_succ]; ring

private lemma scaledCoeff_le_of_le {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    p.coeff i * enestromUpper n p ^ i ≤ p.coeff j * enestromUpper n p ^ j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    exact (ih (by omega)).trans (scaledCoeff_mono_step hn hpos (by omega))

private lemma scaledCoeff_lt_iff_mem {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {k : ℕ} (hk : k < n) :
    p.coeff k * enestromUpper n p ^ k < p.coeff (k + 1) * enestromUpper n p ^ (k + 1) ↔
      n - k ∈ enestromSharpnessSet n p := by
  have hβ : 0 < enestromUpper n p := enestromUpper_pos hn hpos
  have hpow : 0 < enestromUpper n p ^ k := pow_pos hβ k
  rw [mem_enestromSharpnessSet_iff]
  have h1 : 1 ≤ n - k := by omega
  have h2 : n - k ≤ n + 1 := by omega
  have h3 : n - k ≠ n + 1 := by omega
  have hsub1 : n - (n - k) = k := by omega
  have hsub2 : n + 1 - (n - k) = k + 1 := by omega
  simp only [h1, h2, h3, false_or, true_and, hsub1, hsub2]
  rw [div_lt_iff₀ (hpos (k + 1) (by omega))]
  have hrhs : p.coeff (k + 1) * enestromUpper n p ^ (k + 1) =
      (enestromUpper n p * p.coeff (k + 1)) * enestromUpper n p ^ k := by
    rw [pow_succ]; ring
  rw [hrhs, mul_lt_mul_iff_left₀ hpow]

private lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [Complex.normSq_apply, hre, one_mul] at hns
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma exists_pow_eq_one_and_ne_one_iff {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    (ζ ^ d = 1 ∧ ζ ≠ 1) ↔
      ∃ j ∈ Finset.Ico 1 d, ζ = Complex.exp (2 * Real.pi * Complex.I * j / d) := by
  have hd0 : d ≠ 0 := hd.ne'
  have : NeZero d := ⟨hd0⟩
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  constructor
  · rintro ⟨hpow, hne⟩
    obtain ⟨j, hj, hpow_eq⟩ := (Complex.isPrimitiveRoot_exp d hd0).eq_pow_of_pow_eq_one hpow
    have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * j / d) := by
      rw [← hpow_eq, ← Complex.exp_natCast_mul]
      congr 1
      ring
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hne
      simpa using hζ_eq
    exact ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj⟩, hζ_eq⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    refine ⟨?_, ?_⟩
    · rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      refine ⟨(j : ℤ), ?_⟩
      push_cast
      field_simp [hdC]
    · intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (j : ℂ) = (m * d : ℤ) := by
        push_cast
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (d : ℂ)) := by
          have := congrArg (· * (d : ℂ)) hm
          rw [div_mul_cancel₀ _ hdC] at this
          linear_combination this
        exact mul_left_cancel₀ h2piI h1
      have hInt : (j : ℤ) = m * (d : ℤ) := by exact_mod_cast hmul
      have hdvd : (d : ℤ) ∣ (j : ℤ) := ⟨m, by rw [hInt, mul_comm]⟩
      have hle : (d : ℤ) ≤ j := Int.le_of_dvd (by omega) hdvd
      omega

/-- **Anderson–Saff–Varga Theorem B (root-of-unity boundary characterization)**: for $n \ge 1$ and
$p \in \mathbb{R}[X]$ with $a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), a complex number $w$
satisfies $p(w) = 0$ and $\|w\| = \beta_n(p)$ if and only if $w = \beta_n(p)\,\omega$ for some
$d_n(p)$-th root of unity $\omega \neq 1$. -/
theorem aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {w : ℂ} :
    (aeval w p = 0 ∧ ‖w‖ = enestromUpper n p) ↔
      ∃ ω : ℂ, ω ^ enestromSharpnessGcd n p = 1 ∧ ω ≠ 1 ∧
        w = (enestromUpper n p : ℂ) * ω := by
  set β := enestromUpper n p
  have hβ : 0 < β := enestromUpper_pos hn hpos
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  set d := enestromSharpnessGcd n p
  have hd_pos : 0 < d := enestromSharpnessGcd_pos n p
  let b : ℕ → ℝ := fun k ↦ p.coeff k * β ^ k
  have hb_pos : ∀ k ≤ n, 0 < b k := fun k hk ↦ mul_pos (hpos k hk) (pow_pos hβ k)
  have hb_mono : ∀ k < n, b k ≤ b (k + 1) := fun k hk ↦ scaledCoeff_mono_step hn hpos hk
  constructor
  · rintro ⟨hw_root, hw_norm⟩
    set ω : ℂ := w / (β : ℂ)
    have hw_eq : w = (β : ℂ) * ω := (mul_div_cancel₀ w hβC).symm
    have hω_norm : ‖ω‖ = 1 := by
      rw [norm_div, hw_norm, Complex.norm_real, Real.norm_of_nonneg hβ.le, div_self hβ.ne']
    have hω_ne1 : ω ≠ 1 := by
      intro hω1
      have hpos_sum : 0 < ∑ k ∈ Finset.range (n + 1), b k :=
        Finset.sum_pos (fun k hk ↦ hb_pos k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      have heval : aeval w p = ((∑ k ∈ Finset.range (n + 1), b k : ℝ) : ℂ) := by
        rw [hw_eq, hω1, mul_one]
        simpa [b] using aeval_C_mul_eq_sum_range hdeg β 1
      rw [heval, Complex.ofReal_eq_zero] at hw_root
      exact hpos_sum.ne' hw_root
    have hω_ne0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    set u : ℂ := ω⁻¹
    have hu_norm : ‖u‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
    have htel_C : (1 - ω) * aeval ((β : ℂ) * ω) p =
        (b 0 : ℂ) + (∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * ω ^ (k + 1)) -
          (b n : ℂ) * ω ^ (n + 1) := by
      rw [aeval_C_mul_eq_sum_range hdeg β ω]
      have h := one_sub_mul_sum_range_succ (fun k ↦ (b k : ℂ)) ω n
      simpa [b] using h
    rw [← hw_eq, hw_root, mul_zero] at htel_C
    have hbal : (b n : ℂ) =
        (b 0 : ℂ) * u ^ (n + 1) +
          ∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * u ^ (n - k) := by
      have hmul := congrArg (· * u ^ (n + 1)) htel_C
      rw [zero_mul, sub_mul, add_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne0, one_pow,
        mul_one, Finset.sum_mul] at hmul
      have hsum_eq : ∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * ω ^ (k + 1) * u ^ (n + 1) =
          ∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * u ^ (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hpow_split : u ^ (n + 1) = u ^ (k + 1) * u ^ (n - k) := by
          rw [← pow_add, show (k + 1) + (n - k) = n + 1 by omega]
        rw [mul_assoc, hpow_split, ← mul_assoc (ω ^ (k + 1)), ← mul_pow, mul_inv_cancel₀ hω_ne0,
          one_pow, one_mul]
      rw [hsum_eq] at hmul
      exact (sub_eq_zero.mp hmul.symm).symm
    have hre_eq : b n = b 0 * (u ^ (n + 1)).re +
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u ^ (n - k)).re := by
      have hre := congrArg Complex.re hbal
      simpa [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul] using hre
    have hdiff_zero : b 0 * (1 - (u ^ (n + 1)).re) +
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (1 - (u ^ (n - k)).re) = 0 := by
      have htel_R := add_sum_range_sub_eq b n
      have hsub : b 0 * (1 - (u ^ (n + 1)).re) +
          ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (1 - (u ^ (n - k)).re) =
          (b 0 + ∑ k ∈ Finset.range n, (b (k + 1) - b k)) -
            (b 0 * (u ^ (n + 1)).re +
              ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u ^ (n - k)).re) := by
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, htel_R, ← hre_eq, sub_self]
    have hre_le : ∀ m : ℕ, 0 ≤ 1 - (u ^ m).re := fun m ↦ by
      have := Complex.re_le_norm (u ^ m)
      rw [norm_pow, hu_norm, one_pow] at this
      linarith
    have hterm1_nn : 0 ≤ b 0 * (1 - (u ^ (n + 1)).re) :=
      mul_nonneg (hb_pos 0 (Nat.zero_le n)).le (hre_le (n + 1))
    have hterm2_nn : ∀ k ∈ Finset.range n, 0 ≤ (b (k + 1) - b k) * (1 - (u ^ (n - k)).re) :=
      fun k hk ↦ mul_nonneg (sub_nonneg.mpr (hb_mono k (Finset.mem_range.mp hk)))
        (hre_le (n - k))
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (1 - (u ^ (n - k)).re) :=
      Finset.sum_nonneg hterm2_nn
    obtain ⟨hz1, hz2⟩ := (add_eq_zero_iff_of_nonneg hterm1_nn hsum_nn).mp hdiff_zero
    have hu_succ : u ^ (n + 1) = 1 := by
      have hre1 : (u ^ (n + 1)).re = 1 := by
        rcases mul_eq_zero.mp hz1 with hb0 | hre0
        · exact absurd hb0 (hb_pos 0 (Nat.zero_le n)).ne'
        · linarith
      exact eq_one_of_norm_eq_one_of_re_eq_one (by rw [norm_pow, hu_norm, one_pow]) hre1
    have hz2_each := (Finset.sum_eq_zero_iff_of_nonneg hterm2_nn).mp hz2
    have hω_mem : ∀ j ∈ enestromSharpnessSet n p, ω ^ j = 1 := by
      intro j hj
      rw [mem_enestromSharpnessSet_iff] at hj
      obtain ⟨hj1, hjn, hcase⟩ := hj
      by_cases hjn1 : j = n + 1
      · rw [hjn1]
        simpa [u, inv_pow] using congrArg (·⁻¹) hu_succ
      · have hj_le : j ≤ n := by omega
        have hlt : p.coeff (n - j) / p.coeff (n + 1 - j) < β := hcase.resolve_left hjn1
        set k := n - j
        have hk : k < n := by omega
        have hjk : n - k = j := by omega
        have hbk : b k < b (k + 1) := (scaledCoeff_lt_iff_mem hn hpos hk).mpr (by
          rw [hjk, mem_enestromSharpnessSet_iff]
          exact ⟨hj1, hjn, Or.inr hlt⟩)
        have hzero := hz2_each k (Finset.mem_range.mpr hk)
        have hre1 : (u ^ j).re = 1 := by
          rcases mul_eq_zero.mp hzero with hdiff0 | hre0
          · linarith
          · rw [hjk] at hre0; linarith
        have huj : u ^ j = 1 :=
          eq_one_of_norm_eq_one_of_re_eq_one (by rw [norm_pow, hu_norm, one_pow]) hre1
        simpa [u, inv_pow] using congrArg (·⁻¹) huj
    have hdvd_d : orderOf ω ∣ d :=
      Finset.dvd_gcd fun j hj ↦ orderOf_dvd_of_pow_eq_one (hω_mem j hj)
    exact ⟨ω, orderOf_dvd_iff_pow_eq_one.mp hdvd_d, hω_ne1, hw_eq⟩
  · rintro ⟨ω, hω_pow, hω_ne1, rfl⟩
    have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω_pow hd_pos.ne'
    refine ⟨?_, ?_⟩
    · have h1sub : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
      apply mul_left_cancel₀ h1sub
      rw [mul_zero, aeval_C_mul_eq_sum_range hdeg β ω]
      have htel := one_sub_mul_sum_range_succ (fun k ↦ (b k : ℂ)) ω n
      have hdvd_succ : d ∣ n + 1 := enestromSharpnessGcd_dvd_succ n p
      have hω_succ : ω ^ (n + 1) = 1 := by
        obtain ⟨m, hm⟩ := hdvd_succ
        rw [hm, pow_mul, hω_pow, one_pow]
      have hsum_terms :
          ∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * ω ^ (k + 1) =
            ∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rcases eq_or_lt_of_le (hb_mono k hkn) with heq | hlt
        · simp [← heq]
        · have hmem : n - k ∈ enestromSharpnessSet n p :=
            (scaledCoeff_lt_iff_mem hn hpos hkn).mp hlt
          have hdvd_j : d ∣ n - k := enestromSharpnessGcd_dvd_of_mem hmem
          have hdvd_k1 : d ∣ k + 1 := by
            have heq_sub : k + 1 = (n + 1) - (n - k) := by omega
            rw [heq_sub]
            exact Nat.dvd_sub hdvd_succ hdvd_j
          obtain ⟨r, hr⟩ := hdvd_k1
          have hωk1 : ω ^ (k + 1) = 1 := by rw [hr, pow_mul, hω_pow, one_pow]
          rw [hωk1, mul_one]
      calc
        (1 - ω) * ∑ k ∈ Finset.range (n + 1), (b k : ℂ) * ω ^ k
            = (b 0 : ℂ) + (∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ) * ω ^ (k + 1)) -
                (b n : ℂ) * ω ^ (n + 1) := by simpa [b] using htel
        _ = (b 0 : ℂ) + (∑ k ∈ Finset.range n, ((b (k + 1) - b k : ℝ) : ℂ)) - (b n : ℂ) := by
              rw [hsum_terms, hω_succ, mul_one]
        _ = ((b 0 + ∑ k ∈ Finset.range n, (b (k + 1) - b k) - b n : ℝ) : ℂ) := by push_cast; rfl
        _ = 0 := by rw [add_sum_range_sub_eq b n, sub_self, Complex.ofReal_zero]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, hω_norm, mul_one]

/-- **Anderson–Saff–Varga Theorem B (cyclotomic angular parametrization)**: for $n \ge 1$ and
$p \in \mathbb{R}[X]$ with $a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), a complex number $w$
satisfies $p(w) = 0$ and $\|w\| = \beta_n(p)$ if and only if
$w = \beta_n(p)\,\exp(2\pi i j / d_n(p))$ for some $1 \le j < d_n(p)$ (both sides being
false when $d_n(p) = 1$). -/
theorem aeval_eq_zero_and_norm_eq_enestromUpper_iff
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {w : ℂ} :
    (aeval w p = 0 ∧ ‖w‖ = enestromUpper n p) ↔
      ∃ j ∈ Finset.Ico 1 (enestromSharpnessGcd n p),
        w = (enestromUpper n p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * j / (enestromSharpnessGcd n p : ℂ)) := by
  rw [aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one hn hdeg hpos]
  constructor
  · rintro ⟨ω, hpow, hne, rfl⟩
    obtain ⟨j, hj, rfl⟩ :=
      (exists_pow_eq_one_and_ne_one_iff (enestromSharpnessGcd_pos n p) ω).mp ⟨hpow, hne⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    set ω := Complex.exp (2 * Real.pi * Complex.I * j / (enestromSharpnessGcd n p : ℂ))
    obtain ⟨hpow, hne⟩ :=
      (exists_pow_eq_one_and_ne_one_iff (enestromSharpnessGcd_pos n p) ω).mpr ⟨j, hj, rfl⟩
    exact ⟨ω, hpow, hne, rfl⟩

/-- **Anderson–Saff–Varga Theorem B (boundary root existence criterion)**: for $n \ge 1$ and
$p \in \mathbb{R}[X]$ with $a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), $p$ has a complex root
on $\|w\| = \beta_n(p)$ if and only if $1 < d_n(p)$. -/
theorem exists_aeval_eq_zero_norm_eq_enestromUpper_iff
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    (∃ w : ℂ, aeval w p = 0 ∧ ‖w‖ = enestromUpper n p) ↔ 1 < enestromSharpnessGcd n p := by
  have hd_pos : 0 < enestromSharpnessGcd n p := enestromSharpnessGcd_pos n p
  constructor
  · rintro ⟨w, hw, hnorm⟩
    obtain ⟨j, hj, _⟩ :=
      (aeval_eq_zero_and_norm_eq_enestromUpper_iff hn hdeg hpos).mp ⟨hw, hnorm⟩
    have hj_mem := Finset.mem_Ico.mp hj
    omega
  · intro hd_gt
    set ω := Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (enestromSharpnessGcd n p : ℂ))
    refine ⟨(enestromUpper n p : ℂ) * ω, ?_⟩
    rw [aeval_eq_zero_and_norm_eq_enestromUpper_iff hn hdeg hpos]
    exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hd_gt⟩, rfl⟩

/-- **Anderson–Saff–Varga Theorem B (cyclotomic-block factorization)**: for $n \ge 1$ and
$p \in \mathbb{R}[X]$ with $a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), writing
$d = d_n(p)$, there exists $q \in \mathbb{R}[X]$ of degree $m = (n + 1) / d - 1$ with
$q_k > 0$ ($k \le m$), $q_k = 0$ ($k > m$),
$p(\beta_n(p) X) = \bigl(\sum_{t=0}^{d-1} X^t\bigr)\, q(X^d)$, and when $m > 0$,
$\beta_m(q) \le 1$ with all complex roots of $q$ strictly inside the open unit disk. -/
theorem exists_comp_C_enestromUpper_eq_geom_mul
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    let d := enestromSharpnessGcd n p
    ∃ q : ℝ[X],
      q.natDegree = (n + 1) / d - 1 ∧
      (∀ k ≤ q.natDegree, 0 < q.coeff k) ∧
      (∀ k > q.natDegree, q.coeff k = 0) ∧
      p.comp (C (enestromUpper n p) * X) = (∑ t ∈ Finset.range d, X ^ t) * q.comp (X ^ d) ∧
      (0 < q.natDegree →
        (∀ ζ : ℂ, aeval ζ q = 0 → ‖ζ‖ < 1) ∧ enestromUpper q.natDegree q ≤ 1) := by
  intro d
  set β := enestromUpper n p
  have hβ : 0 < β := enestromUpper_pos hn hpos
  have hd_pos : 0 < d := enestromSharpnessGcd_pos n p
  have hd_dvd : d ∣ n + 1 := enestromSharpnessGcd_dvd_succ n p
  set m : ℕ := (n + 1) / d - 1
  have hdiv_pos : 1 ≤ (n + 1) / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
  have hmul_eq : (m + 1) * d = n + 1 := by
    rw [Nat.sub_add_cancel hdiv_pos]
    exact Nat.div_mul_cancel hd_dvd
  let b : ℕ → ℝ := fun k ↦ p.coeff k * β ^ k
  have hb_block : ∀ r t : ℕ, t < d → r * d + t ≤ n → b (r * d + t) = b (r * d) := by
    intro r t ht hle
    induction t with
    | zero => simp
    | succ t ih =>
      have hk_le : r * d + (t + 1) ≤ n := hle
      have hk_lt : r * d + t < n := by omega
      have hnot_dvd : ¬ (d ∣ r * d + (t + 1)) := by
        intro hdvd
        have h1 : d ∣ t + 1 := (Nat.dvd_add_right (dvd_mul_left d r)).mp hdvd
        have hle_d : d ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) h1
        omega
      have hnot_mem : n - (r * d + t) ∉ enestromSharpnessSet n p := by
        intro hmem
        have hdvd_j : d ∣ n - (r * d + t) := enestromSharpnessGcd_dvd_of_mem hmem
        have heq : r * d + (t + 1) = (n + 1) - (n - (r * d + t)) := by omega
        apply hnot_dvd
        rw [heq]
        exact Nat.dvd_sub hd_dvd hdvd_j
      have hnot_lt : ¬ b (r * d + t) < b (r * d + t + 1) := by
        rwa [scaledCoeff_lt_iff_mem hn hpos hk_lt]
      have hle_step : b (r * d + t) ≤ b (r * d + t + 1) := scaledCoeff_mono_step hn hpos hk_lt
      have heq_step : b (r * d + t + 1) = b (r * d + t) := le_antisymm (not_lt.mp hnot_lt) hle_step
      rw [show r * d + (t + 1) = r * d + t + 1 by ring, heq_step, ih (by omega) (by omega)]
  let q : ℝ[X] := ∑ r ∈ Finset.range (m + 1), C (b (r * d)) * X ^ r
  have hq_coeff : ∀ k : ℕ, q.coeff k = if k ≤ m then b (k * d) else 0 := by
    intro k
    simp only [q, finsetSum_coeff]
    split_ifs with hkm
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        rw [coeff_C_mul_X_pow]
        simp [hrk.symm]
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (by omega)) hk_not
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < m + 1 := Finset.mem_range.mp hr
      rw [coeff_C_mul_X_pow]
      simp [show k ≠ r by omega]
  have hq_pos : ∀ k ≤ m, 0 < q.coeff k := fun k hk ↦ by
    rw [hq_coeff k]
    simp only [hk, ↓reduceIte]
    have hkd : k * d ≤ n := by
      have : k * d ≤ m * d := Nat.mul_le_mul_right d hk
      have : m * d + d = n + 1 := by linarith
      omega
    exact mul_pos (hpos (k * d) hkd) (pow_pos hβ (k * d))
  have hq_zero : ∀ k > m, q.coeff k = 0 := fun k hk ↦ by
    rw [hq_coeff k]
    simp [show ¬ k ≤ m by omega]
  have hq_deg : q.natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hq_zero)
      (hq_pos m le_rfl).ne'
  have hfac : p.comp (C β * X) = (∑ t ∈ Finset.range d, X ^ t) * q.comp (X ^ d) := by
    ext k
    rw [coeff_comp_C_mul_X]
    have hcomp_q : q.comp (X ^ d) = ∑ r ∈ Finset.range (m + 1), C (b (r * d)) * X ^ (r * d) := by
      simp only [q, sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring_nf
    rw [hcomp_q, Finset.sum_mul]
    simp only [finsetSum_coeff, Finset.mul_sum]
    have hcoeff_term : ∀ t r : ℕ, ((X ^ t * (C (b (r * d)) * X ^ (r * d)) : ℝ[X]).coeff k) =
        if r * d + t = k then b (r * d) else 0 := fun t r ↦ by
      have heq : (X ^ t * (C (b (r * d)) * X ^ (r * d)) : ℝ[X]) =
          C (b (r * d)) * X ^ (r * d + t) := by
        rw [mul_left_comm, ← pow_add, add_comm t (r * d)]
      rw [heq, coeff_C_mul_X_pow]
      simp [eq_comm]
    simp_rw [hcoeff_term]
    by_cases hkn : k ≤ n
    · set r₀ := k / d
      set t₀ := k % d
      have ht₀ : t₀ < d := Nat.mod_lt k hd_pos
      have hr₀t₀ : r₀ * d + t₀ = k := by rw [mul_comm]; exact Nat.div_add_mod k d
      have hr₀ : r₀ < m + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul_eq]; omega)
      rw [Finset.sum_eq_single t₀]
      · rw [Finset.sum_eq_single r₀]
        · simp only [hr₀t₀, ↓reduceIte]
          exact (by rw [← hr₀t₀]; exact hb_block r₀ t₀ ht₀ (hr₀t₀ ▸ hkn) : b k = b (r₀ * d))
        · intro r _ hrr₀
          have hne : r * d + t₀ ≠ k := by
            intro heq
            have : r * d + t₀ = r₀ * d + t₀ := heq.trans hr₀t₀.symm
            exact hrr₀ (Nat.eq_of_mul_eq_mul_right hd_pos (by omega))
          simp [hne]
        · intro h
          exact absurd (Finset.mem_range.mpr hr₀) h
      · intro t ht htt₀
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : r * d + t ≠ k := by
          intro heq
          have ht_lt : t < d := Finset.mem_range.mp ht
          have hmod : (r * d + t) % d = t := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]
          exact htt₀ (by rw [← hmod, heq])
        simp [hne]
      · intro h
        exact absurd (Finset.mem_range.mpr ht₀) h
    · have hkn_gt : k > n := by omega
      rw [hdeg k hkn_gt, zero_mul]
      refine (Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun r hr ↦ ?_).symm
      have ht_lt : t < d := Finset.mem_range.mp ht
      have hr_lt : r < m + 1 := Finset.mem_range.mp hr
      have hle_n : r * d + t ≤ n := by
        have : r * d ≤ m * d := Nat.mul_le_mul_right d (by omega)
        have : m * d + d = n + 1 := by linarith
        omega
      simp [show r * d + t ≠ k by omega]
  refine ⟨q, hq_deg, fun k hk ↦ hq_pos k (hq_deg ▸ hk), fun k hk ↦ hq_zero k (hq_deg ▸ hk),
    hfac, ?_⟩
  intro hm_pos
  rw [hq_deg] at hm_pos ⊢
  have hq_upp : enestromUpper m q ≤ 1 := by
    rw [enestromUpper_le_iff hm_pos]
    intro r hr
    have hr1 : r + 1 ≤ m := hr
    rw [hq_coeff r, hq_coeff (r + 1)]
    simp only [hr.le, hr1, ↓reduceIte]
    have hmul_le : (r + 1) * d ≤ n := by
      have : (r + 1) * d ≤ m * d := Nat.mul_le_mul_right d hr
      have : m * d + d = n + 1 := by linarith
      omega
    have hmono_b : b (r * d) ≤ b ((r + 1) * d) :=
      scaledCoeff_le_of_le hn hpos (Nat.mul_le_mul_right d (Nat.le_succ r)) hmul_le
    have hb_r1_pos : 0 < b ((r + 1) * d) :=
      mul_pos (hpos ((r + 1) * d) hmul_le) (pow_pos hβ ((r + 1) * d))
    exact (div_le_one hb_r1_pos).mpr hmono_b
  refine ⟨fun ζ hζ ↦ ?_, hq_upp⟩
  have hle1 : ‖ζ‖ ≤ 1 :=
    (norm_le_enestromUpper hm_pos hq_zero hq_pos hζ).trans hq_upp
  refine lt_of_le_of_ne hle1 fun hnorm1 ↦ ?_
  have hdeg_pow : 0 < (X ^ d - C ζ : ℂ[X]).degree := by
    rw [degree_X_pow_sub_C hd_pos ζ]
    exact Nat.cast_pos.mpr hd_pos
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pow
  have hzd : z ^ d = ζ := by
    simpa [IsRoot.def, sub_eq_zero] using hz
  have hz_norm : ‖z‖ = 1 := by
    have hnorm_pow : ‖z‖ ^ d = 1 := by rw [← norm_pow, hzd, hnorm1]
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact absurd hnorm_pow (pow_lt_one₀ (norm_nonneg z) hlt hd_pos.ne').ne
    · exact heq
    · exact absurd hnorm_pow (one_lt_pow₀ hgt hd_pos.ne').ne'
  have hp_root : aeval ((β : ℂ) * z) p = 0 := by
    have hcomp_eval : aeval ((β : ℂ) * z) p = aeval z (p.comp (C β * X)) := by
      rw [aeval_comp, map_mul, aeval_C, aeval_X]
      rfl
    rw [hcomp_eval, hfac, map_mul, aeval_comp, map_pow, aeval_X, hzd, hζ, mul_zero]
  have hw_norm : ‖(β : ℂ) * z‖ = β := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, hz_norm, mul_one]
  obtain ⟨ω, hω_pow, _, hω_eq⟩ :=
    (aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one hn hdeg hpos).mp
      ⟨hp_root, hw_norm⟩
  have hz_eq : z = ω := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne') hω_eq
  have hζ_one : ζ = 1 := by rw [← hzd, hz_eq, hω_pow]
  rw [hζ_one] at hζ
  have hq1_pos : 0 < ∑ r ∈ Finset.range (m + 1), q.coeff r :=
    Finset.sum_pos (fun r hr ↦ hq_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  have hq1_eq : aeval (1 : ℂ) q = ((∑ r ∈ Finset.range (m + 1), q.coeff r : ℝ) : ℂ) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hq_zero))]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Complex.real_smul]
  rw [hq1_eq, Complex.ofReal_eq_zero] at hζ
  exact hq1_pos.ne' hζ

/-- **Anderson–Saff–Varga Theorem B (simplicity of boundary roots)**: for $n \ge 1$ and
$p \in \mathbb{R}[X]$ with $a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), every complex root $w$
of $p$ satisfying $\|w\| = \beta_n(p)$ has multiplicity $1$. -/
theorem rootMultiplicity_eq_one_of_aeval_eq_zero_norm_eq_enestromUpper
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) {w : ℂ}
    (hw : aeval w p = 0) (hnorm : ‖w‖ = enestromUpper n p) :
    (p.map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 := by
  set β := enestromUpper n p
  have hβ : 0 < β := enestromUpper_pos hn hpos
  set d := enestromSharpnessGcd n p
  have hd_pos : 0 < d := enestromSharpnessGcd_pos n p
  obtain ⟨ω, hω_pow, hω_ne1, hw_eq⟩ :=
    (aeval_eq_zero_and_norm_eq_enestromUpper_iff_pow_eq_one hn hdeg hpos).mp ⟨hw, hnorm⟩
  obtain ⟨q, _, hq_pos, _, hfac, _⟩ :=
    exists_comp_C_enestromUpper_eq_geom_mul hn hdeg hpos
  let P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff n = 0 := by rw [h0, coeff_zero]
    simp only [P, coeff_map] at hcoeff
    exact (hpos n le_rfl).ne' (Complex.ofReal_eq_zero.mp hcoeff)
  have hP_root : P.IsRoot w := by rwa [IsRoot.def, eval_map_algebraMap]
  have hm_ge : 1 ≤ P.rootMultiplicity w := (rootMultiplicity_pos hP0).mpr hP_root
  have hnot_gt : ¬ 1 < P.rootMultiplicity w := by
    rw [one_lt_rootMultiplicity_iff_isRoot hP0]
    rintro ⟨_, hderiv_root⟩
    let g : ℝ[X] := ∑ t ∈ Finset.range d, X ^ t
    have hgeom : (X - 1 : ℝ[X]) * g = X ^ d - 1 := by
      rw [mul_comm]
      exact geom_sum_mul (X : ℝ[X]) d
    have hg_eval : aeval ω g = 0 := by
      have hev := congrArg (aeval ω) hgeom
      simp only [map_mul, map_sub, aeval_X, map_one, map_pow] at hev
      have hev0 : (ω - 1) * aeval ω g = 0 := by rw [hev, hω_pow, sub_self]
      exact (mul_eq_zero.mp hev0).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hderiv_geom := congrArg derivative hgeom
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
      derivative_X_pow] at hderiv_geom
    have hg_deriv_ne0 : aeval ω (derivative g) ≠ 0 := by
      have hev := congrArg (aeval ω) hderiv_geom
      simp only [map_add, map_mul, map_sub, aeval_X, map_one, map_natCast, map_pow,
        hg_eval, zero_add] at hev
      have hω_ne0 : ω ≠ 0 := by
        intro h0
        rw [h0, zero_pow hd_pos.ne'] at hω_pow
        exact zero_ne_one hω_pow
      have hrhs_ne0 : (d : ℂ) * ω ^ (d - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') (pow_ne_zero (d - 1) hω_ne0)
      intro h0
      rw [h0, mul_zero] at hev
      exact hrhs_ne0 hev.symm
    have hq1_ne0 : aeval (1 : ℂ) q ≠ 0 := by
      have hpos_sum : 0 < ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k :=
        Finset.sum_pos (fun k hk ↦ hq_pos k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos q.natDegree)⟩
      have hev : aeval (1 : ℂ) q = ((∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k : ℝ) : ℂ) := by
        rw [aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl)]
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Complex.real_smul]
      rw [hev]
      exact Complex.ofReal_ne_zero.mpr hpos_sum.ne'
    have hderiv_fac := congrArg derivative hfac
    rw [derivative_comp, derivative_C_mul_X, derivative_mul] at hderiv_fac
    have hev_fac := congrArg (aeval ω) hderiv_fac
    simp only [map_mul, map_add, aeval_comp, aeval_X, map_pow, hω_pow] at hev_fac
    have hcomp_arg : aeval ω (C (enestromUpper n p)) * ω = w := by
      simp only [aeval_C]
      exact hw_eq.symm
    have hg_zero_term :
        aeval ω (∑ t ∈ Finset.range (enestromSharpnessGcd n p), (X : ℝ[X]) ^ t) = 0 := by
      simpa [g, d] using hg_eval
    have hP_deriv : derivative P = (derivative p).map (algebraMap ℝ ℂ) := by
      simp [P, derivative_map]
    rw [IsRoot.def, hP_deriv, eval_map_algebraMap] at hderiv_root
    rw [hcomp_arg, hderiv_root, mul_zero, hg_zero_term, zero_mul, add_zero] at hev_fac
    exact (mul_ne_zero hg_deriv_ne0 hq1_ne0) hev_fac.symm
  dsimp only [P] at hm_ge hnot_gt
  omega

end AndersonSaffVarga

/-! ### Reciprocal polynomial and lower-bound sharpness -/

section ReciprocalSharpness

private lemma natDegree_eq_of_coeff_pos {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hdeg)
    (hpos n le_rfl).ne'

/-- When $p \in \mathbb{R}[X]$ vanishes above $n$ and has positive coefficients up to $n$, its
reciprocal polynomial $p^*$ has exact `natDegree` equal to $n$. -/
theorem natDegree_reverse_eq {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    p.reverse.natDegree = n := by
  have hnd : p.natDegree = n := natDegree_eq_of_coeff_pos hdeg hpos
  have hp0 : p ≠ 0 := fun h0 ↦ (hpos 0 (Nat.zero_le n)).ne' (by simp [h0])
  have htr : p.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (hpos 0 (Nat.zero_le n)).ne')
  rw [reverse_natDegree, hnd, htr, Nat.sub_zero]

/-- When $p \in \mathbb{R}[X]$ vanishes above $n$ and has positive coefficients up to $n$, every
coefficient of $p^*$ up to $n$ is strictly positive (specifically $(p^*)_k = p_{n-k}$). -/
theorem coeff_reverse_pos {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    ∀ k ≤ n, 0 < p.reverse.coeff k := by
  intro k hk
  have hnd : p.natDegree = n := natDegree_eq_of_coeff_pos hdeg hpos
  rw [coeff_reverse, hnd, revAt_le hk]
  exact hpos (n - k) (Nat.sub_le n k)

/-- When $p \in \mathbb{R}[X]$ vanishes above $n$ and has positive coefficients up to $n$, every
coefficient of $p^*$ above $n$ vanishes. -/
theorem coeff_reverse_eq_zero {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    ∀ k > n, p.reverse.coeff k = 0 :=
  fun _ hk ↦ coeff_eq_zero_of_natDegree_lt ((natDegree_reverse_eq hdeg hpos).trans_lt hk)

/-- The upper Eneström–Kakeya ratio bound of the reciprocal polynomial $p^*$ equals the
reciprocal of the lower Eneström–Kakeya ratio bound of $p$:
$\beta_n(p^*) = \alpha_n(p)^{-1}$. -/
theorem enestromUpper_reverse {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    enestromUpper n p.reverse = (enestromLower n p)⁻¹ := by
  have hnd : p.natDegree = n := natDegree_eq_of_coeff_pos hdeg hpos
  have hα : 0 < enestromLower n p := enestromLower_pos hn hpos
  have hratio : ∀ k < n,
      p.reverse.coeff k / p.reverse.coeff (k + 1) =
        (p.coeff (n - 1 - k) / p.coeff ((n - 1 - k) + 1))⁻¹ := by
    intro k hk
    rw [coeff_reverse, coeff_reverse, hnd, revAt_le hk.le, revAt_le hk]
    rw [show n - 1 - k + 1 = n - k by omega, show n - (k + 1) = n - 1 - k by omega, inv_div]
  refine le_antisymm ?_ ?_
  · rw [enestromUpper_le_iff hn]
    intro k hk
    rw [hratio k hk]
    have hj : n - 1 - k < n := by omega
    exact inv_anti₀ hα (enestromLower_le_div hj p)
  · have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨j, hj_mem, hj_eq⟩ :=
      Finset.exists_mem_eq_inf' hne fun k ↦ p.coeff k / p.coeff (k + 1)
    have hjn : j < n := Finset.mem_range.mp hj_mem
    have hα_eq : enestromLower n p = p.coeff j / p.coeff (j + 1) := by
      simp only [enestromLower_def, hn, ↓reduceDIte, hj_eq]
    set k := n - 1 - j
    have hkn : k < n := by omega
    have hjk : n - 1 - k = j := by omega
    rw [hα_eq, ← hjk, ← hratio k hkn]
    exact div_le_enestromUpper hkn p.reverse

/-- For any real polynomial $p \in \mathbb{R}[X]$ and any nonzero complex number $w \ne 0$,
$p(w) = 0$ if and only if $p^*(w^{-1}) = 0$. -/
theorem aeval_reverse_inv_eq_zero_iff (p : ℝ[X]) {w : ℂ} (hw : w ≠ 0) :
    aeval w p = 0 ↔ aeval w⁻¹ p.reverse = 0 := by
  let : Invertible w := invertibleOfNonzero hw
  simpa [aeval_def] using (eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) w p).symm

/-- **Lower-bound sharpness of Eneström–Kakeya**: for $n \ge 1$ and $p \in \mathbb{R}[X]$ with
$a_k = 0$ ($k > n$) and $a_k > 0$ ($k \le n$), $p$ admits a complex root on the inner circle
$\|w\| = \alpha_n(p)$ if and only if $1 < d_n(p^*)$. -/
theorem exists_aeval_eq_zero_norm_eq_enestromLower_iff
    {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hdeg : ∀ k > n, p.coeff k = 0)
    (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    (∃ w : ℂ, aeval w p = 0 ∧ ‖w‖ = enestromLower n p) ↔
      1 < enestromSharpnessGcd n p.reverse := by
  have hα : 0 < enestromLower n p := enestromLower_pos hn hpos
  have hrev_deg := coeff_reverse_eq_zero hdeg hpos
  have hrev_pos := coeff_reverse_pos hdeg hpos
  have hrev_upp := enestromUpper_reverse hn hdeg hpos
  rw [← exists_aeval_eq_zero_norm_eq_enestromUpper_iff hn hrev_deg hrev_pos, hrev_upp]
  constructor
  · rintro ⟨w, hw, hnorm⟩
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hα.ne')
    refine ⟨w⁻¹, (aeval_reverse_inv_eq_zero_iff p hw0).mp hw, ?_⟩
    rw [norm_inv, hnorm]
  · rintro ⟨z, hz, hnorm⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ (inv_pos.mpr hα).ne')
    refine ⟨z⁻¹, (aeval_reverse_inv_eq_zero_iff p (inv_ne_zero hz0)).mpr (by simpa using hz), ?_⟩
    rw [norm_inv, hnorm, inv_inv]

end ReciprocalSharpness

/-! ### Sharpness and strictness witnesses -/

section Witnesses

/-- Sharpness witness ($n = 3$, $d = 4$, $m = 0$): for $p = 1 + X + X^2 + X^3$, we have
$\alpha_3(p) = \beta_3(p) = 1$, $S_3(p) = \{4\}$, $d_3(p) = 4$,
$p(X) = (1 + X + X^2 + X^3) \cdot 1$, $i$ is a simple root on $\|w\| = 1$, and the lower
Eneström–Kakeya circle is also attained. -/
theorem enestromSharpness_witness_cyclotomic_cubic :
    let p : ℝ[X] := 1 + X + X ^ 2 + X ^ 3
    enestromLower 3 p = 1 ∧ enestromUpper 3 p = 1 ∧
      enestromSharpnessSet 3 p = {4} ∧ enestromSharpnessGcd 3 p = 4 ∧
      p.comp (C (enestromUpper 3 p) * X) =
        (∑ t ∈ Finset.range 4, X ^ t) * (1 : ℝ[X]).comp (X ^ 4) ∧
      aeval Complex.I p = 0 ∧ ‖Complex.I‖ = enestromUpper 3 p ∧
      (p.map (algebraMap ℝ ℂ)).rootMultiplicity Complex.I = 1 ∧
      (∃ w : ℂ, aeval w p = 0 ∧ ‖w‖ = enestromLower 3 p) := by
  intro p
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 1 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 1 := by simp [p, coeff_one, coeff_X]
  have hc3 : p.coeff 3 = 1 := by simp [p, coeff_one, coeff_X]
  have hdeg : ∀ k > 3, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hpos : ∀ k ≤ 3, 0 < p.coeff k := fun k hk ↦ by interval_cases k <;> linarith
  have hlow : enestromLower 3 p = 1 := le_antisymm
    (by simpa [hc0, hc1] using enestromLower_le_div (n := 3) (k := 0) (by decide) p)
    ((le_enestromLower_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2, hc3])
  have hupp : enestromUpper 3 p = 1 := le_antisymm
    ((enestromUpper_le_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2, hc3])
    (by simpa [hc0, hc1] using div_le_enestromUpper (n := 3) (k := 0) (by decide) p)
  have hset : enestromSharpnessSet 3 p = {4} := by
    ext j
    rw [mem_enestromSharpnessSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj4, hcase⟩
      interval_cases j
      · norm_num [hc2, hc3, hupp] at hcase
      · norm_num [hc1, hc2, hupp] at hcase
      · norm_num [hc0, hc1, hupp] at hcase
      · rfl
    · rintro rfl
      exact ⟨by decide, le_rfl, Or.inl rfl⟩
  have hgcd : enestromSharpnessGcd 3 p = 4 := by
    rw [enestromSharpnessGcd_def, hset]; simp
  have hfac : p.comp (C (enestromUpper 3 p) * X) =
      (∑ t ∈ Finset.range 4, X ^ t) * (1 : ℝ[X]).comp (X ^ 4) := by
    rw [hupp, C_1, one_mul, comp_X, one_comp, mul_one]
    simp [p, Finset.sum_range_succ, add_assoc]
  have hI_root : aeval Complex.I p = 0 := by
    simp [p, Complex.I_sq, show (Complex.I : ℂ) ^ 3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]; ring]
  have hI_norm : ‖Complex.I‖ = enestromUpper 3 p := by rw [Complex.norm_I, hupp]
  have hI_mult : (p.map (algebraMap ℝ ℂ)).rootMultiplicity Complex.I = 1 :=
    rootMultiplicity_eq_one_of_aeval_eq_zero_norm_eq_enestromUpper (by decide) hdeg hpos
      hI_root hI_norm
  exact ⟨hlow, hupp, hset, hgcd, hfac, hI_root, hI_norm, hI_mult,
    ⟨Complex.I, hI_root, by rw [Complex.norm_I, hlow]⟩⟩

/-- Sharpness witness ($n = 3$, $d = 2$, $m = 1$): for $p = 1 + X + 2X^2 + 2X^3$ and
$q = 1 + 2X$, we have $\alpha_3(p) = 1/2$, $\beta_3(p) = 1$, $S_3(p) = \{2, 4\}$,
$d_3(p) = 2$, $p(X) = (1 + X)\,q(X^2)$, $\beta_1(q) = 1/2 \le 1$ with root $-1/2 \in \mathbb{D}$,
simple boundary root $-1$ on $\|w\| = 1$, and $d_3(p^*) = 1$ so no roots lie on $\|w\| = 1/2$. -/
theorem enestromSharpness_witness_factorized_cubic :
    let p : ℝ[X] := 1 + X + C 2 * X ^ 2 + C 2 * X ^ 3
    let q : ℝ[X] := 1 + C 2 * X
    enestromLower 3 p = 1 / 2 ∧ enestromUpper 3 p = 1 ∧
      enestromSharpnessSet 3 p = {2, 4} ∧ enestromSharpnessGcd 3 p = 2 ∧
      q.natDegree = 1 ∧ enestromUpper 1 q = 1 / 2 ∧
      p.comp (C (enestromUpper 3 p) * X) = (∑ t ∈ Finset.range 2, X ^ t) * q.comp (X ^ 2) ∧
      (∀ ζ : ℂ, aeval ζ q = 0 → ‖ζ‖ < 1) ∧
      aeval (-1 / 2 : ℂ) q = 0 ∧ ‖(-1 / 2 : ℂ)‖ < 1 ∧
      aeval (-1 : ℂ) p = 0 ∧ ‖(-1 : ℂ)‖ = enestromUpper 3 p ∧
      (p.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) = 1 ∧
      enestromSharpnessGcd 3 p.reverse = 1 ∧
      ¬ (∃ w : ℂ, aeval w p = 0 ∧ ‖w‖ = enestromLower 3 p) := by
  intro p q
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 1 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 2 := by simp [p, coeff_one, coeff_X]
  have hc3 : p.coeff 3 = 2 := by simp [p, coeff_one, coeff_X]
  have hdeg : ∀ k > 3, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hpos : ∀ k ≤ 3, 0 < p.coeff k := fun k hk ↦ by interval_cases k <;> linarith
  have hlow : enestromLower 3 p = 1 / 2 := le_antisymm
    (by simpa [hc1, hc2] using enestromLower_le_div (n := 3) (k := 1) (by decide) p)
    ((le_enestromLower_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2, hc3])
  have hupp : enestromUpper 3 p = 1 := le_antisymm
    ((enestromUpper_le_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2, hc3])
    (by simpa [hc0, hc1] using div_le_enestromUpper (n := 3) (k := 0) (by decide) p)
  have hset : enestromSharpnessSet 3 p = {2, 4} := by
    ext j
    rw [mem_enestromSharpnessSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj4, hcase⟩
      interval_cases j
      · norm_num [hc2, hc3, hupp] at hcase
      · left; rfl
      · norm_num [hc0, hc1, hupp] at hcase
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide, Or.inr (by norm_num [hc1, hc2, hupp])⟩
      · exact ⟨by decide, le_rfl, Or.inl rfl⟩
  have hgcd : enestromSharpnessGcd 3 p = 2 := by
    rw [enestromSharpnessGcd_def, hset]; decide
  have hq0 : q.coeff 0 = 1 := by simp [q]
  have hq1 : q.coeff 1 = 2 := by simp [q, coeff_one]
  have hq_above : ∀ k > 1, q.coeff k = 0 := fun k hk ↦ by
    simp [q, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hq_deg : q.natDegree = 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hq_above) (by linarith)
  have hq_upp : enestromUpper 1 q = 1 / 2 := by rw [enestromUpper_one, hq0, hq1]
  have hfac : p.comp (C (enestromUpper 3 p) * X) =
      (∑ t ∈ Finset.range 2, X ^ t) * q.comp (X ^ 2) := by
    rw [hupp, C_1, one_mul, comp_X]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, q, add_comp, one_comp, mul_comp, C_comp, X_comp]
    ring
  have hq_roots : ∀ ζ : ℂ, aeval ζ q = 0 → ‖ζ‖ < 1 := fun ζ hζ ↦ by
    have hq_pos : ∀ k ≤ 1, 0 < q.coeff k := fun k hk ↦ by interval_cases k <;> linarith
    have hle := norm_le_enestromUpper le_rfl hq_above hq_pos hζ
    rw [hq_upp] at hle
    linarith
  have hq_root_val : aeval (-1 / 2 : ℂ) q = 0 := by simp [q]; ring
  have hq_root_norm : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hp_root : aeval (-1 : ℂ) p = 0 := by simp [p]; ring
  have hp_norm : ‖(-1 : ℂ)‖ = enestromUpper 3 p := by simp [hupp]
  have hp_mult : (p.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) = 1 :=
    rootMultiplicity_eq_one_of_aeval_eq_zero_norm_eq_enestromUpper (by decide) hdeg hpos
      hp_root hp_norm
  have hrev_upp : enestromUpper 3 p.reverse = 2 := by
    rw [enestromUpper_reverse (by decide) hdeg hpos, hlow]; norm_num
  have hnd : p.natDegree = 3 := natDegree_eq_of_coeff_pos hdeg hpos
  have hrev_set : enestromSharpnessSet 3 p.reverse = {1, 3, 4} := by
    ext j
    rw [mem_enestromSharpnessSet_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj4, hcase⟩
      interval_cases j
      · left; rfl
      · simp only [coeff_reverse, hnd, show revAt 3 1 = 2 by simp,
          show revAt 3 2 = 1 by simp, hc1, hc2, hrev_upp] at hcase
        norm_num at hcase
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, by decide, Or.inr (by
          simp [coeff_reverse, hnd, revAt_le, hc0, hc1, hrev_upp])⟩
      · exact ⟨by decide, by decide, Or.inr (by
          simp [coeff_reverse, hnd, revAt_le, hc2, hc3, hrev_upp])⟩
      · exact ⟨by decide, le_rfl, Or.inl rfl⟩
  have hrev_gcd : enestromSharpnessGcd 3 p.reverse = 1 := by
    rw [enestromSharpnessGcd_def, hrev_set]; decide
  have hno_low : ¬ ∃ w : ℂ, aeval w p = 0 ∧ ‖w‖ = enestromLower 3 p := by
    rw [exists_aeval_eq_zero_norm_eq_enestromLower_iff (by decide) hdeg hpos, hrev_gcd]
    decide
  exact ⟨hlow, hupp, hset, hgcd, hq_deg, hq_upp, hfac, hq_roots, hq_root_val, hq_root_norm,
    hp_root, hp_norm, hp_mult, hrev_gcd, hno_low⟩

/-- Strictness witness ($n = 2$, $d = 1$): for $p = 1 + 2X + 3X^2$, we have
$\alpha_2(p) = 1/2$, $\beta_2(p) = 2/3$, $S_2(p) = S_2(p^*) = \{2, 3\}$, and
$d_2(p) = d_2(p^*) = 1$, so every complex root $w$ of $p$ lies in the open annulus
$1/2 < \|w\| < 2/3$. -/
theorem enestromSharpness_witness_strict_quadratic :
    let p : ℝ[X] := 1 + C 2 * X + C 3 * X ^ 2
    enestromLower 2 p = 1 / 2 ∧ enestromUpper 2 p = 2 / 3 ∧
      enestromSharpnessSet 2 p = {2, 3} ∧ enestromSharpnessGcd 2 p = 1 ∧
      enestromSharpnessSet 2 p.reverse = {2, 3} ∧ enestromSharpnessGcd 2 p.reverse = 1 ∧
      (∀ w : ℂ, aeval w p = 0 → 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 / 3) := by
  intro p
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 2 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 3 := by simp [p, coeff_one]
  have hdeg : ∀ k > 2, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega]
  have hpos : ∀ k ≤ 2, 0 < p.coeff k := fun k hk ↦ by interval_cases k <;> linarith
  have hlow : enestromLower 2 p = 1 / 2 := le_antisymm
    (by simpa [hc0, hc1] using enestromLower_le_div (n := 2) (k := 0) (by decide) p)
    ((le_enestromLower_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2])
  have hupp : enestromUpper 2 p = 2 / 3 := le_antisymm
    ((enestromUpper_le_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hc0, hc1, hc2])
    (by simpa [hc1, hc2] using div_le_enestromUpper (n := 2) (k := 1) (by decide) p)
  have hset : enestromSharpnessSet 2 p = {2, 3} := by
    ext j
    rw [mem_enestromSharpnessSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj3, hcase⟩
      interval_cases j
      · norm_num [hc1, hc2, hupp] at hcase
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide, Or.inr (by norm_num [hc0, hc1, hupp])⟩
      · exact ⟨by decide, le_rfl, Or.inl rfl⟩
  have hgcd : enestromSharpnessGcd 2 p = 1 := by
    rw [enestromSharpnessGcd_def, hset]; decide
  have hrev_upp : enestromUpper 2 p.reverse = 2 := by
    rw [enestromUpper_reverse (by decide) hdeg hpos, hlow]; norm_num
  have hnd : p.natDegree = 2 := natDegree_eq_of_coeff_pos hdeg hpos
  have hrev_set : enestromSharpnessSet 2 p.reverse = {2, 3} := by
    ext j
    rw [mem_enestromSharpnessSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj3, hcase⟩
      interval_cases j
      · simp only [coeff_reverse, hnd, show revAt 2 1 = 1 by simp,
          show revAt 2 2 = 0 by simp, hc0, hc1, hrev_upp] at hcase
        norm_num at hcase
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide, Or.inr (by
          simp [coeff_reverse, hnd, revAt_le, hc1, hc2, hrev_upp]; norm_num)⟩
      · exact ⟨by decide, le_rfl, Or.inl rfl⟩
  have hrev_gcd : enestromSharpnessGcd 2 p.reverse = 1 := by
    rw [enestromSharpnessGcd_def, hrev_set]; decide
  have hstrict : ∀ w : ℂ, aeval w p = 0 → 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 / 3 := by
    intro w hw
    obtain ⟨hle_low, hle_upp⟩ :=
      enestromLower_le_norm_and_norm_le_enestromUpper (by decide) hdeg hpos hw
    have hne_low : ‖w‖ ≠ enestromLower 2 p := by
      intro heq
      have hgt : 1 < enestromSharpnessGcd 2 p.reverse :=
        (exists_aeval_eq_zero_norm_eq_enestromLower_iff (by decide) hdeg hpos).mp ⟨w, hw, heq⟩
      omega
    have hne_upp : ‖w‖ ≠ enestromUpper 2 p := by
      intro heq
      have hgt : 1 < enestromSharpnessGcd 2 p :=
        (exists_aeval_eq_zero_norm_eq_enestromUpper_iff (by decide) hdeg hpos).mp ⟨w, hw, heq⟩
      omega
    rw [hlow] at hle_low hne_low
    rw [hupp] at hle_upp hne_upp
    exact ⟨lt_of_le_of_ne hle_low hne_low.symm, lt_of_le_of_ne hle_upp hne_upp⟩
  exact ⟨hlow, hupp, hset, hgcd, hrev_set, hrev_gcd, hstrict⟩

end Witnesses

end Polynomial
