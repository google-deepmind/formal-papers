module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import PaperLib.NumberTheory.Analytic.SiegelWalfisz.ZeroFree
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# Twisted Chebyshev Bounds and the Siegel–Walfisz Equidistribution Theorem

This module proves the Siegel–Walfisz theorem on the uniform equidistribution of primes in
arithmetic progressions across polylogarithmic moduli $1 \le q \le (\log x)^A$ in Lean with
standard axioms:

1. **Progression Chebyshev prime-logarithm sum (`Chebyshev.thetaProg`)**: the progression first
   Chebyshev function $\vartheta(x; q, a) = \sum_{p \le x,\, p \equiv a \pmod q} \log p$ on
   `ZMod q`, its vanishing for $x < 2$, nonnegativity, monotonicity, comparison with
   `Chebyshev.psiMod` via $0 \le \psi(x; q, a) - \vartheta(x; q, a) \le \psi(x) - \vartheta(x)$,
   and bridges to integer-congruence `[ZMOD q]` sums over `Finset.Icc 2 ⌊x⌋₊` and
   `Finset.Ioc 0 ⌊x⌋₊`.
2. **Siegel–Walfisz bound for twisted Chebyshev sums
   (`Chebyshev.exists_norm_psiTwist_le_exp_sqrt_log`)**: combining primitive-conductor reduction
   (`Chebyshev.norm_psiTwist_sub_primitiveCharacter_le`), the truncated explicit formula
   (`DirichletCharacter.exists_psiTwist_truncated_explicit_formula`), the symmetric unconditional
   polylogarithmic zero-free strip (`DirichletCharacter.exists_polylog_zero_free_region`), and
   Jensen unit-band zero counts (`DirichletCharacter.exists_dirichletZeroCount_unit_band_le`) at
   truncation height $T = \exp(\frac{1}{2} c_1 \sqrt{\log x})$ yields
   $\|\psi(x, \chi)\| \le C\,x\,\exp(-c\sqrt{\log x})$ uniformly for all $x \ge 2$,
   $1 \le q \le (\log x)^A$, and $\chi \neq 1$ modulo $q$.
3. **The Siegel–Walfisz equidistribution theorem (`Chebyshev.exists_abs_psiMod_sub_le_exp_sqrt_log`,
   `Chebyshev.exists_abs_thetaProg_sub_le_exp_sqrt_log`, and integer-congruence specializations)**:
   averaging against character orthogonality (`Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist`),
   isolating the principal character via `Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log`, and
   transferring from $\psi(x; q, a)$ to $\vartheta(x; q, a)$ via
   `Chebyshev.psi_sub_theta_le_mul_sqrt` yields uniform $O_A(x\exp(-c\sqrt{\log x}))$
   equidistribution for both `psiMod` and `thetaProg` (as well as `psiModError` and `[ZMOD q]`
   prime-logarithm and von Mangoldt sums).
4. **Base-case reductions, modulus-$4$ witnesses, and coprimality sharpness**: exact $q = 1$
   reductions to `Chebyshev.psi` and `Chebyshev.theta`, concrete modulus-$4$ character-twist and
   progression identities, upper bounds $\vartheta(x; q, r) \le \log q$ and
   $\psi(x; q, r) \le 2(\log q)(\log x)$ when $\neg \mathrm{IsCoprime}(r, q)$ and $q \ge 2$, and
   refutation of the Siegel–Walfisz error bound when coprimality is dropped (including at $q = 4$,
   $r = 2$).

## Main declarations

* `Chebyshev.thetaProg`, `Chebyshev.thetaProg_def`, `Chebyshev.thetaProg_of_lt_two`,
  `Chebyshev.thetaProg_nonneg`, `Chebyshev.thetaProg_mono`: progression first Chebyshev function
  $\vartheta(x; q, a)$ on `ZMod q` and its basic properties.
* `Chebyshev.thetaProg_le_psiMod`, `Chebyshev.psiMod_sub_thetaProg_le_psi_sub_theta`: prime-power
  comparison $0 \le \psi(x; q, a) - \vartheta(x; q, a) \le \psi(x) - \vartheta(x)$.
* `Chebyshev.sum_Ioc_vonMangoldt_modEq_eq_psiMod`,
  `Chebyshev.sum_Icc_prime_log_modEq_eq_thetaProg`: bridges between `[ZMOD q]` integer-congruence
  sums and `Chebyshev.psiMod` / `Chebyshev.thetaProg`.
* `Chebyshev.exists_norm_psiTwist_le_exp_sqrt_log`: Siegel–Walfisz cancellation bound for
  nonprincipal twisted Chebyshev sums $\psi(x, \chi)$.
* `Chebyshev.exists_abs_psiMod_sub_le_exp_sqrt_log`, `Chebyshev.exists_psiModError_le_exp_sqrt_log`,
  `Chebyshev.exists_abs_thetaProg_sub_le_exp_sqrt_log`: the Siegel–Walfisz theorem for
  $\psi(x; q, a)$, $E(x; q)$, and $\vartheta(x; q, a)$ on unit residue classes in `ZMod q`.
* `Chebyshev.exists_abs_sum_vonMangoldt_modEq_sub_le_exp_sqrt_log`,
  `Chebyshev.exists_abs_sum_prime_log_modEq_sub_le_exp_sqrt_log`: one-line `[ZMOD q]`
  integer-congruence forms of the Siegel–Walfisz theorem under `IsCoprime r (q : ℤ)`.
* `Chebyshev.psiMod_one`, `Chebyshev.thetaProg_one`: base-case reductions at modulus $q = 1$.
* `Chebyshev.exists_mod_four_quad_psiTwist_eq_sub`, `Chebyshev.thetaProg_four_one_five`,
  `Chebyshev.thetaProg_four_three_five`: concrete modulus-$4$ progression and Gaussian character
  witnesses.
* `Chebyshev.thetaProg_le_log_of_not_isUnit`,
  `Chebyshev.sum_Icc_prime_log_modEq_le_log_of_not_isCoprime`,
  `Chebyshev.psiMod_le_two_mul_log_mul_log_of_not_isUnit`,
  `Chebyshev.not_exists_siegelWalfisz_bound_of_not_isCoprime`,
  `Chebyshev.not_exists_siegelWalfisz_bound_mod_four_two`: necessity and sharpness of the
  coprimality condition $\gcd(r, q) = 1$.

## References

* Jin Li, *Large Even Number Represent The Sum Of Odd Primes*, arXiv:1404.3296 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Complex Real Filter Finset DirichletCharacter
open scoped Topology ComplexConjugate ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-! ### Section 1: Progression First Chebyshev Function and Integer-Congruence Bridges -/

/-- The arithmetic-progression Chebyshev first function
$\vartheta(x; q, a) = \sum_{p \le x,\, p \text{ prime},\, p \equiv a \pmod q} \log p$ for a
modulus $q \in \mathbb{N}$, a residue class $a \in \mathbb{Z}/q\mathbb{Z}$, and
$x \in \mathbb{R}$. -/
noncomputable def thetaProg (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p

/-- Definitional expansion of `Chebyshev.thetaProg`. -/
theorem thetaProg_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaProg q a x =
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p := by
  rfl

/-- For $x < 2$, `Chebyshev.thetaProg q a x` vanishes since no prime lies in
$(0, \lfloor x \rfloor]$. -/
@[simp, grind =]
theorem thetaProg_of_lt_two (q : ℕ) (a : ZMod q) {x : ℝ} (hx : x < 2) :
    thetaProg q a x = 0 := by
  rw [thetaProg_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hp_ioc, hp_prime, _⟩ := Finset.mem_filter.mp hp
  have hp_le : p ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hp_ioc).2
  have hx_nn : 0 ≤ x := by
    by_contra hlt; push Not at hlt
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
    have := hp_prime.two_le; omega
  have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx_nn)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  linarith

/-- `Chebyshev.thetaProg q a x` is nonnegative for all $q$, $a$, and $x$. -/
theorem thetaProg_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ thetaProg q a x := by
  rw [thetaProg_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
  exact Real.log_nonneg hp1

/-- `Chebyshev.thetaProg q a` is monotone on $\mathbb{R}$. -/
theorem thetaProg_mono (q : ℕ) (a : ZMod q) : Monotone (thetaProg q a) := by
  intro x y hxy
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [thetaProg_of_lt_two q a hx2]
    exact thetaProg_nonneg q a y
  · rw [thetaProg_def, thetaProg_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)))
      fun p hp _ ↦ ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
    exact Real.log_nonneg hp1

/-- At modulus $q = 1$, `Chebyshev.psiMod 1 a x` coincides with `Chebyshev.psi x`. -/
@[simp, grind =]
theorem psiMod_one (a : ZMod 1) (x : ℝ) : psiMod 1 a x = Chebyshev.psi x := by
  rw [psiMod_def, Chebyshev.psi]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp [Subsingleton.elim ((n : ℕ) : ZMod 1) a]

/-- At modulus $q = 1$, `Chebyshev.thetaProg 1 a x` coincides with `Chebyshev.theta x`. -/
@[simp, grind =]
theorem thetaProg_one (a : ZMod 1) (x : ℝ) : thetaProg 1 a x = Chebyshev.theta x := by
  rw [thetaProg_def, Chebyshev.theta]
  refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp [Subsingleton.elim ((p : ℕ) : ZMod 1) a]

/-- Every prime contribution to `Chebyshev.thetaProg` appears in `Chebyshev.psiMod`, so
$\vartheta(x; q, a) \le \psi(x; q, a)$. -/
theorem thetaProg_le_psiMod (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaProg q a x ≤ psiMod q a x := by
  rw [thetaProg_def, psiMod_def]
  have hrew :
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p =
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Λ p :=
    Finset.sum_congr rfl fun p hp ↦
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
  rw [hrew]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨hp_ioc, _, hpa⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp_ioc, hpa⟩

/-- The prime-power remainder $\psi(x; q, a) - \vartheta(x; q, a)$ is bounded above by the full
Chebyshev difference $\psi(x) - \vartheta(x)$. -/
theorem psiMod_sub_thetaProg_le_psi_sub_theta (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x - thetaProg q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiMod_def, thetaProg_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases hn_prime : n.Prime
  · by_cases hna : ((n : ℕ) : ZMod q) = a
    · simp [hn_prime, hna, ArithmeticFunction.vonMangoldt_apply_prime hn_prime]
    · simp [hn_prime, hna]
  · by_cases hna : ((n : ℕ) : ZMod q) = a
    · simp [hn_prime, hna]
    · simp [hn_prime, hna, ArithmeticFunction.vonMangoldt_nonneg]

/-- Integer-congruence `[ZMOD q]` von Mangoldt sum over `Finset.Ioc 0 ⌊x⌋₊` equals
`Chebyshev.psiMod q (r : ZMod q) x`. -/
theorem sum_Ioc_vonMangoldt_modEq_eq_psiMod (q : ℕ) (r : ℤ) (x : ℝ) :
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD q]), Λ n) =
      psiMod q (r : ZMod q) x := by
  rw [psiMod_def]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

/-- Integer-congruence `[ZMOD q]` prime-logarithm sum over `Finset.Icc 2 ⌊x⌋₊` equals
`Chebyshev.thetaProg q (r : ZMod q) x`. -/
theorem sum_Icc_prime_log_modEq_eq_thetaProg (q : ℕ) (r : ℤ) (x : ℝ) :
    (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]), Real.log p) =
      thetaProg q (r : ZMod q) x := by
  rw [thetaProg_def]
  refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, ← ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast]
  constructor
  · rintro ⟨⟨hp2, hpx⟩, hp, hmod⟩
    exact ⟨⟨by omega, hpx⟩, hp, hmod⟩
  · rintro ⟨⟨_, hpx⟩, hp, hmod⟩
    exact ⟨⟨hp.two_le, hpx⟩, hp, hmod⟩

/-! ### Section 2: Elementary Sub-Exponential Decay and Unit-Band Zero Summation -/

/-- Harmonic sum upper bound $\sum_{m=1}^{N} m^{-1} \le 1 + \log N$ for $N \ge 1$. -/
private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast; field_simp; ring
      linarith [ih (by omega)]

/-- Polynomial powers of $\log x$ are absorbed into $\exp(-a \sqrt{\log x})$ for large $x$. -/
private lemma exists_log_rpow_mul_exp_neg_sqrt_le {a B ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * Real.sqrt (Real.log x)) ≤ ε := by
  set k : ℕ := Nat.ceil (2 * B) + 2
  have hkB : 2 * B + 1 ≤ (k : ℝ) := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (2 * B)]
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set S₀ : ℝ := max 2 (M / ε + 1)
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  refine ⟨Real.exp (S₀ ^ 2),
    by linarith [Real.add_one_le_exp (S₀ ^ 2), show 4 ≤ S₀ ^ 2 by nlinarith], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : S₀ ^ 2 ≤ u := (Real.log_exp (S₀ ^ 2)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hx)
  have hu_pos : 0 < u := by nlinarith
  set s : ℝ := Real.sqrt u
  have hs_ge : S₀ ≤ s := (Real.sqrt_sq (by linarith : 0 ≤ S₀)).symm.trans_le
    (Real.sqrt_le_sqrt hu_ge)
  have hs_pos : 0 < s := by linarith
  have hexp_le : Real.exp (-a * s) ≤ M * s ^ (-(k : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp (a * s) (by positivity) k
    rw [mul_pow, ← Real.rpow_natCast s,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    rw [show -a * s = -(a * s) by ring, Real.exp_neg, Real.rpow_neg hs_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
      one_mul, show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    linarith
  have hu_eq : u ^ B = s ^ (2 * B) := by
    rw [show u = s ^ (2 : ℝ) by rw [Real.rpow_two]; exact (Real.sq_sqrt hu_pos.le).symm,
      ← Real.rpow_mul hs_pos.le]
  have hs_pow_le : s ^ (2 * B) * s ^ (-(k : ℝ)) ≤ s ^ (-1 : ℝ) :=
    (Real.rpow_add hs_pos _ _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hM_s : M * s ^ (-1 : ℝ) ≤ ε := by
    have h1 : M / ε ≤ s := by linarith [le_max_right 2 (M / ε + 1)]
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hs_pos]
    linarith [(div_le_iff₀ hε).mp h1]
  calc u ^ B * Real.exp (-a * s)
      ≤ u ^ B * (M * s ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (s ^ (2 * B) * s ^ (-(k : ℝ))) := by rw [hu_eq]; ring
    _ ≤ M * s ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hs_pow_le hM_pos.le
    _ ≤ ε := hM_s

/-- Completing the square bounds $\sqrt{x}$ by $\exp(c^2/2) x \exp(-c\sqrt{\log x})$ for
$x \ge 1$. -/
private lemma sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set s : ℝ := Real.sqrt (Real.log x)
  have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlog_nn
  have hlhs : Real.sqrt x = Real.exp (s ^ 2 / 2) := by
    rw [hs_sq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hrhs : Real.exp (c ^ 2 / 2) * x * Real.exp (-c * s) =
      Real.exp (c ^ 2 / 2 + s ^ 2 - c * s) := by
    conv_lhs => rw [← Real.exp_log hx_pos, ← hs_sq]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hlhs, hrhs]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - c)])

/-- Global bound $(\log x)^2 \le 16\,\exp(c^2/2)\,x\,\exp(-c\sqrt{\log x})$ for all $x \ge 1$. -/
private lemma sq_log_le_const_mul_self_mul_exp_neg_sqrt_log (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have hx4_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hlog_rpow : Real.log (x ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log x :=
      Real.log_rpow hx_pos (1 / 4 : ℝ)
    linarith [Real.log_le_sub_one_of_pos hx4_pos]
  have hsq_le : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
    have hpow2 : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)), ← Real.rpow_mul hx_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    exact (pow_le_pow_left₀ hlog_nn h4 2).trans_eq hpow2
  calc (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := hsq_le
    _ ≤ 16 * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left (sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log c hx) (by norm_num)
    _ = 16 * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-- Pointwise bound `‖Chebyshev.psiTwist χ x‖ ≤ Chebyshev.psi x` for any Dirichlet character. -/
private lemma norm_psiTwist_le_psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiTwist χ x‖ ≤ Chebyshev.psi x := by
  rw [psiTwist_def, Chebyshev.psi]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)

/-- Compact-regime bound on `‖Chebyshev.psiTwist χ x‖` for `2 ≤ x ≤ X₀`. -/
private lemma norm_psiTwist_le_of_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x X₀ c : ℝ} (hc : 0 < c) (hx2 : 2 ≤ x) (hxX : x ≤ X₀) :
    ‖psiTwist χ x‖ ≤
      ((Real.log 4 + 4) * Real.exp (c * Real.sqrt (Real.log X₀))) *
        x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hpsi : ‖psiTwist χ x‖ ≤ (Real.log 4 + 4) * x :=
    (norm_psiTwist_le_psi χ x).trans (Chebyshev.psi_le_const_mul_self hx_pos.le)
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log X₀) :=
    Real.sqrt_le_sqrt (Real.log_le_log hx_pos hxX)
  have hone_le : 1 ≤ Real.exp (c * Real.sqrt (Real.log X₀)) *
      Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc ‖psiTwist χ x‖
      ≤ ((Real.log 4 + 4) * x) * 1 := by rw [mul_one]; exact hpsi
    _ ≤ ((Real.log 4 + 4) * x) * (Real.exp (c * Real.sqrt (Real.log X₀)) *
          Real.exp (-c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
    _ = ((Real.log 4 + 4) * Real.exp (c * Real.sqrt (Real.log X₀))) *
          x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-- Reciprocal-norm sum over nontrivial zeros up to height $T \ge 2$, combining a real-part lower
bound $\delta \le \mathrm{Re}(\rho)$ on $|\mathrm{Im}(\rho)| \le 1$ with unit-band zero counts on
$1 \le |\mathrm{Im}(\rho)| \le T$. -/
private lemma sum_dirichletZeroFinset_div_norm_le {d : ℕ} [NeZero d]
    {χ₀ : DirichletCharacter ℂ d} (hχ₀_ne : χ₀ ≠ 1) {T δ C_cnt : ℝ}
    (hT : 2 ≤ T) (hδ : 0 < δ) (hC_cnt : 0 < C_cnt)
    (hcnt : ∀ u : ℝ, (dirichletZeroCount χ₀ (u - 1) (u + 1) : ℝ) ≤
      C_cnt * Real.log ((d : ℝ) * (|u| + 4)))
    (hre_lo : ∀ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, δ ≤ ρ.re) :
    (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
      (C_cnt / δ) * Real.log ((d : ℝ) * 4) ∧
    (∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
      (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
        4 * C_cnt * Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T) := by
  classical
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hlow : (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
      (C_cnt / δ) * Real.log ((d : ℝ) * 4) := by
    have hc0 := hcnt 0
    simp only [zero_sub, zero_add, abs_zero] at hc0
    calc ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / δ := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hlo := hre_lo ρ hρ
          have hnorm : δ ≤ ‖ρ‖ :=
            (hlo.trans (le_abs_self ρ.re)).trans (Complex.abs_re_le_norm ρ)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ hnorm
      _ = ((dirichletZeroCount χ₀ (-1) 1 : ℕ) : ℝ) / δ := by
          rw [dirichletZeroCount_def, ← Finset.sum_div]; push_cast; rfl
      _ ≤ (C_cnt * Real.log ((d : ℝ) * 4)) / δ := div_le_div_of_nonneg_right hc0 hδ.le
      _ = (C_cnt / δ) * Real.log ((d : ℝ) * 4) := by ring
  refine ⟨hlow, ?_⟩
  set N : ℕ := ⌈T⌉₊
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by linarith)
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN_le : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ T)).le
  set B : ℕ → Finset ℂ := fun m ↦
    dirichletZeroFinset χ₀ (m : ℝ) ((m : ℝ) + 1) ∪
      dirichletZeroFinset χ₀ (-((m : ℝ) + 1)) (-(m : ℝ))
  have hcover : dirichletZeroFinset χ₀ (-T) T ⊆
      dirichletZeroFinset χ₀ (-1) 1 ∪ (Finset.Icc 1 N).biUnion B := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
    rw [Finset.mem_union]
    rcases le_or_gt |ρ.im| 1 with him1 | him_gt1
    · left
      exact (mem_dirichletZeroFinset hχ₀_ne).mpr
        ⟨hL, h0, h1, (abs_le.mp him1).1, (abs_le.mp him1).2⟩
    · right
      set m : ℕ := ⌊|ρ.im|⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast him_gt1.le)
      have hmN : m ≤ N := by
        have hm_le_r : (m : ℝ) ≤ (N : ℝ) :=
          (Nat.floor_le (abs_nonneg _)).trans ((abs_le.mpr ⟨hlo, hhi⟩).trans hTN)
        exact_mod_cast hm_le_r
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, ?_⟩
      have hm_le : (m : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
      have hm_lt : |ρ.im| < (m : ℝ) + 1 := Nat.lt_floor_add_one |ρ.im|
      dsimp only [B]
      rw [Finset.mem_union, mem_dirichletZeroFinset hχ₀_ne, mem_dirichletZeroFinset hχ₀_ne]
      rcases le_or_gt 0 ρ.im with hpos | hneg
      · left
        rw [abs_of_nonneg hpos] at hm_le hm_lt
        exact ⟨hL, h0, h1, hm_le, hm_lt.le⟩
      · right
        rw [abs_of_neg hneg] at hm_le hm_lt
        exact ⟨hL, h0, h1, by linarith, by linarith⟩
  have hband_le : ∀ m ∈ Finset.Icc 1 N,
      (∑ ρ ∈ B m, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
        (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * (m : ℝ)⁻¹ := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_le_T1 : (m : ℝ) ≤ T + 1 := (Nat.cast_le.mpr hmN).trans hN_le
    have hnorm_ge : ∀ ρ ∈ B m, (m : ℝ) ≤ ‖ρ‖ := fun ρ hρ ↦ by
      dsimp only [B] at hρ
      rw [Finset.mem_union, mem_dirichletZeroFinset hχ₀_ne, mem_dirichletZeroFinset hχ₀_ne] at hρ
      have him_ge : (m : ℝ) ≤ |ρ.im| := by
        rcases hρ with ⟨_, _, _, hlo, _⟩ | ⟨_, _, _, _, hhi⟩
        · exact hlo.trans (le_abs_self _)
        · exact (by linarith : (m : ℝ) ≤ -ρ.im).trans (neg_le_abs _)
      exact him_ge.trans (Complex.abs_im_le_norm ρ)
    have hcnt_pos : (dirichletZeroCount χ₀ (m : ℝ) ((m : ℝ) + 1) : ℝ) ≤
        C_cnt * Real.log ((d : ℝ) * (T + 5)) := by
      have hsub : dirichletZeroCount χ₀ (m : ℝ) ((m : ℝ) + 1) ≤
          dirichletZeroCount χ₀ ((m : ℝ) - 1) ((m : ℝ) + 1) :=
        dirichletZeroCount_mono hχ₀_ne (by linarith) le_rfl
      calc (dirichletZeroCount χ₀ (m : ℝ) ((m : ℝ) + 1) : ℝ)
          ≤ (dirichletZeroCount χ₀ ((m : ℝ) - 1) ((m : ℝ) + 1) : ℝ) := Nat.cast_le.mpr hsub
        _ ≤ C_cnt * Real.log ((d : ℝ) * (|(m : ℝ)| + 4)) := hcnt (m : ℝ)
        _ ≤ C_cnt * Real.log ((d : ℝ) * (T + 5)) := by
            rw [abs_of_pos hm_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by nlinarith)) hC_cnt.le
    have hcnt_neg : (dirichletZeroCount χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)) : ℝ) ≤
        C_cnt * Real.log ((d : ℝ) * (T + 5)) := by
      have hsub : dirichletZeroCount χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)) ≤
          dirichletZeroCount χ₀ (-(m : ℝ) - 1) (-(m : ℝ) + 1) :=
        dirichletZeroCount_mono hχ₀_ne (by linarith) (by linarith)
      calc (dirichletZeroCount χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)) : ℝ)
          ≤ (dirichletZeroCount χ₀ (-(m : ℝ) - 1) (-(m : ℝ) + 1) : ℝ) := Nat.cast_le.mpr hsub
        _ ≤ C_cnt * Real.log ((d : ℝ) * (|-(m : ℝ)| + 4)) := hcnt (-(m : ℝ))
        _ ≤ C_cnt * Real.log ((d : ℝ) * (T + 5)) := by
            rw [abs_neg, abs_of_pos hm_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by nlinarith)) hC_cnt.le
    have hB_cnt : ((∑ ρ ∈ B m, dirichletZeroOrder χ₀ ρ : ℕ) : ℝ) ≤
        2 * C_cnt * Real.log ((d : ℝ) * (T + 5)) := by
      have hunion := Finset.sum_union_inter
        (s₁ := dirichletZeroFinset χ₀ (m : ℝ) ((m : ℝ) + 1))
        (s₂ := dirichletZeroFinset χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)))
        (f := dirichletZeroOrder χ₀)
      have hnat : ∑ ρ ∈ B m, dirichletZeroOrder χ₀ ρ ≤
          dirichletZeroCount χ₀ (m : ℝ) ((m : ℝ) + 1) +
            dirichletZeroCount χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)) := by
        dsimp only [B]; rw [dirichletZeroCount_def, dirichletZeroCount_def]; omega
      have hcast : ((∑ ρ ∈ B m, dirichletZeroOrder χ₀ ρ : ℕ) : ℝ) ≤
          (dirichletZeroCount χ₀ (m : ℝ) ((m : ℝ) + 1) : ℝ) +
            (dirichletZeroCount χ₀ (-((m : ℝ) + 1)) (-(m : ℝ)) : ℝ) := by exact_mod_cast hnat
      linarith
    calc ∑ ρ ∈ B m, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ B m, (dirichletZeroOrder χ₀ ρ : ℝ) * (m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos (hnorm_ge ρ hρ)
      _ = ((∑ ρ ∈ B m, dirichletZeroOrder χ₀ ρ : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * (m : ℝ)⁻¹ := by gcongr
  have hlogN_le : 1 + Real.log (N : ℝ) ≤ 2 * (1 + Real.log T) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (2 * T) :=
      Real.log_le_log (Nat.cast_pos.mpr hN1) (by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    linarith
  have hlog_dT5_nn : 0 ≤ Real.log ((d : ℝ) * (T + 5)) := Real.log_nonneg (by nlinarith)
  have hunion_le : ∀ (s₁ s₂ : Finset ℂ) (f : ℂ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := fun s₁ s₂ f hf ↦ by
    have hid := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
    have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith
  have hbiUnion_le : ∀ (I : Finset ℕ),
      ∑ ρ ∈ I.biUnion B, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ ≤
        ∑ m ∈ I, ∑ ρ ∈ B m, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ := fun I ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hunion_le _ _ _ fun _ ↦ by positivity).trans (add_le_add_right ih _)
  calc ∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖
      ≤ ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1 ∪ (Finset.Icc 1 N).biUnion B,
          (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
    _ ≤ (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) +
          ∑ ρ ∈ (Finset.Icc 1 N).biUnion B, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ :=
        hunion_le _ _ _ fun _ ↦ by positivity
    _ ≤ (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
          ∑ m ∈ Finset.Icc 1 N, ∑ ρ ∈ B m, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ :=
        add_le_add hlow (hbiUnion_le (Finset.Icc 1 N))
    _ ≤ (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
          ∑ m ∈ Finset.Icc 1 N, (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * (m : ℝ)⁻¹ :=
        add_le_add_right (Finset.sum_le_sum hband_le) _
    _ = (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
          (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ (C_cnt / δ) * Real.log ((d : ℝ) * (4 : ℝ)) +
          (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * (1 + Real.log (N : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hN1)
          (by positivity)) _
    _ ≤ (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
          (2 * C_cnt * Real.log ((d : ℝ) * (T + 5))) * (2 * (1 + Real.log T)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlogN_le (by positivity)) _
    _ = (C_cnt / δ) * Real.log ((d : ℝ) * 4) +
          4 * C_cnt * Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T) := by ring

/-! ### Section 3: Siegel–Walfisz Bound for Twisted Chebyshev Sums -/

/-- Zero-sum and polylogarithmic strip bounds for a primitive nonprincipal character $\chi_0$
modulo $d \le (\log x)^A$ at truncation height $T = \exp(\frac{1}{2} c_1 \sqrt{\log x})$. -/
private lemma norm_zeroSum_primitive_le_of_large {A c₁ c₁' C_cnt : ℝ} (hA : 0 < A)
    (hc₁_pos : 0 < c₁) (hc₁_le1 : c₁ ≤ 1) (hc₁_le' : c₁ ≤ c₁') (hC_cnt : 0 < C_cnt)
    (hstrip : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 →
      ∀ {X : ℝ}, 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ A →
        ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
          |s.im| ≤ Real.exp (Real.sqrt (Real.log X)) →
          χ.LFunction s = 0 →
          c₁' / Real.sqrt (Real.log X) ≤ s.re ∧ s.re ≤ 1 - c₁' / Real.sqrt (Real.log X))
    (hcnt : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ,
        (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
          C_cnt * Real.log ((q : ℝ) * (|T| + 4)))
    {d : ℕ} [NeZero d] {χ₀ : DirichletCharacter ℂ d} (hχ₀_prim : χ₀.IsPrimitive) (hχ₀_ne : χ₀ ≠ 1)
    {x : ℝ} (hx2 : 2 ≤ x) (hdx : (d : ℝ) ≤ (Real.log x) ^ A)
    (hu_ge : (4 / c₁) ^ 2 ≤ Real.log x)
    (hu2_exp : (Real.log x) ^ 2 * Real.exp (-(c₁ / 4) * Real.sqrt (Real.log x)) ≤ 1) :
    let s : ℝ := Real.sqrt (Real.log x)
    let T : ℝ := Real.exp ((c₁ / 2) * s)
    let K_low : ℝ := (C_cnt / c₁) * (2 * A + 2)
    let K_band : ℝ := 8 * C_cnt * (2 * A + 2)
    2 ≤ T ∧ T ≤ x ∧
      (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
        K_low * Real.log x ∧
      ‖∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
          (dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        (K_low + K_band) * x * Real.exp (-(c₁ / 4) * s) := by
  classical
  intro s T K_low K_band
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hd3 : 3 ≤ d := three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set u : ℝ := Real.log x
  have hu_ge16 : 16 ≤ u := by
    have h4 : (4 : ℝ) ≤ 4 / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith)
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hs_ge_div : 4 / c₁ ≤ s := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / c₁)]
    exact Real.sqrt_le_sqrt hu_ge
  have hs_ge4 : 4 ≤ s := by
    have h := mul_le_mul_of_nonneg_right hs_ge_div hc₁_pos.le
    rw [div_mul_cancel₀ _ hc₁_pos.ne'] at h
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ s) hc₁_le1]
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hcs_ge2 : 2 ≤ (c₁ / 2) * s := by
    have h := mul_le_mul_of_nonneg_left hs_ge_div (by positivity : 0 ≤ c₁ / 2)
    have hcan : (c₁ / 2) * (4 / c₁) = 2 := by field_simp [hc₁_pos.ne']; ring
    linarith
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; linarith [Real.add_one_le_exp ((c₁ / 2) * s)]
  have hT_le_exp_s : T ≤ Real.exp s := Real.exp_le_exp.mpr (by nlinarith)
  have hT_le_x : T ≤ x := by
    calc T ≤ Real.exp s := hT_le_exp_s
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by nlinarith)
      _ = x := Real.exp_log hx_pos
  have hlog_u_le : Real.log u ≤ 2 * s := by
    rw [← hs_sq, Real.log_pow]; simp only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hlog_d_s : Real.log (d : ℝ) ≤ 2 * A * s := by
    calc Real.log (d : ℝ) ≤ Real.log (u ^ A) := Real.log_le_log hd_pos hdx
      _ = A * Real.log u := Real.log_rpow hu_pos A
      _ ≤ A * (2 * s) := mul_le_mul_of_nonneg_left hlog_u_le hA.le
      _ = 2 * A * s := by ring
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4_le
      _ = 2 := Real.log_exp 2
  have hlog_d4_le : Real.log ((d : ℝ) * 4) ≤ (2 * A + 2) * s := by
    rw [Real.log_mul hd_pos.ne' (by norm_num)]; nlinarith
  have hlog_dT5_le : Real.log ((d : ℝ) * (T + 5)) ≤ (2 * A + 2) * s := by
    have hexp_s_ge5 : 5 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hT5 : T + 5 ≤ Real.exp (2 * s) := by
      have h2e : 2 * Real.exp s ≤ Real.exp s * Real.exp s :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos s).le
      rw [← Real.exp_add, ← two_mul] at h2e; linarith
    have hlog_T5 : Real.log (T + 5) ≤ 2 * s :=
      (Real.log_le_log (by linarith) hT5).trans_eq (Real.log_exp (2 * s))
    rw [Real.log_mul hd_pos.ne' (by linarith)]; linarith
  have h1_logT_le : 1 + Real.log T ≤ 2 * s := by
    have hlogT : Real.log T = (c₁ / 2) * s := Real.log_exp _
    rw [hlogT]; nlinarith
  set δ : ℝ := c₁ / s
  have hδ_pos : 0 < δ := by positivity
  have hstrip_T : ∀ ρ ∈ dirichletZeroFinset χ₀ (-T) T, δ ≤ ρ.re ∧ ρ.re ≤ 1 - δ := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
    have him : |ρ.im| ≤ Real.exp s := (abs_le.mpr ⟨hlo, hhi⟩).trans hT_le_exp_s
    obtain ⟨hre_lo, hre_hi⟩ := hstrip χ₀ hχ₀_prim hχ₀_ne hx2 hdx h0 h1 him hL
    have hcmp : δ ≤ c₁' / s := div_le_div_of_nonneg_right hc₁_le' hs_pos.le
    exact ⟨hcmp.trans hre_lo, hre_hi.trans (by linarith)⟩
  have hstrip_1 : ∀ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, δ ≤ ρ.re := fun ρ hρ ↦ by
    refine (hstrip_T ρ ?_).1
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
    exact (mem_dirichletZeroFinset hχ₀_ne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
  obtain ⟨hsum_1, hsum_T⟩ :=
    sum_dirichletZeroFinset_div_norm_le hχ₀_ne hT_ge2 hδ_pos hC_cnt (hcnt χ₀ hχ₀_prim hχ₀_ne)
      hstrip_1
  have hlow_u : (C_cnt / δ) * Real.log ((d : ℝ) * 4) ≤ K_low * u := by
    have hrew : C_cnt / δ = (C_cnt / c₁) * s := by
      dsimp only [δ]; field_simp [hc₁_pos.ne', hs_pos.ne']
    rw [hrew]
    calc (C_cnt / c₁) * s * Real.log ((d : ℝ) * 4)
        ≤ (C_cnt / c₁) * s * ((2 * A + 2) * s) :=
          mul_le_mul_of_nonneg_left hlog_d4_le (by positivity)
      _ = K_low * s ^ 2 := by dsimp only [K_low]; ring
      _ = K_low * u := by rw [hs_sq]
  have hband_u : 4 * C_cnt * Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T) ≤ K_band * u := by
    have h2 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
    have hprod : Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T) ≤
        ((2 * A + 2) * s) * (2 * s) :=
      mul_le_mul hlog_dT5_le h1_logT_le h2 (by positivity)
    calc 4 * C_cnt * Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T)
        = (4 * C_cnt) * (Real.log ((d : ℝ) * (T + 5)) * (1 + Real.log T)) := by ring
      _ ≤ (4 * C_cnt) * (((2 * A + 2) * s) * (2 * s)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = K_band * s ^ 2 := by dsimp only [K_band]; ring
      _ = K_band * u := by rw [hs_sq]
  have hsum_1_u : ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ ≤
      K_low * u := hsum_1.trans hlow_u
  have hsum_T_u : ∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ ≤
      (K_low + K_band) * u := hsum_T.trans (by linarith)
  set c : ℝ := c₁ / 4
  have hu1_exp : u * Real.exp (-c * s) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : u ≤ u ^ 2) (by positivity)).trans hu2_exp
  refine ⟨hT_ge2, hT_le_x, hsum_1_u, ?_⟩
  have hterm : ∀ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
      ‖(dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        ((dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) * (x * Real.exp (-c₁ * s)) := fun ρ hρ ↦ by
    have hre_hi := (hstrip_T ρ hρ).2
    have hx_pow : x ^ ρ.re ≤ x * Real.exp (-c₁ * s) := by
      have hsplit : x ^ ρ.re = x * x ^ (ρ.re - 1) := by
        conv_lhs => rw [show ρ.re = 1 + (ρ.re - 1) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hmon : x ^ (ρ.re - 1) ≤ x ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      have hexp_eq : x ^ (-δ) = Real.exp (-c₁ * s) := by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [δ]
        change u * -(c₁ / s) = -c₁ * s
        rw [← hs_sq]; field_simp [hs_pos.ne']
      rw [hsplit, ← hexp_eq]
      exact mul_le_mul_of_nonneg_left hmon hx_pos.le
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    calc (dirichletZeroOrder χ₀ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)
        ≤ (dirichletZeroOrder χ₀ ρ : ℝ) * ((x * Real.exp (-c₁ * s)) / ‖ρ‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx_pow (norm_nonneg ρ))
            (Nat.cast_nonneg _)
      _ = ((dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) * (x * Real.exp (-c₁ * s)) := by ring
  have hexp_cmp : Real.exp (-c₁ * s) ≤ Real.exp (-c * s) * Real.exp (-c * s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)
  have hK_nn : 0 ≤ K_low + K_band := by dsimp only [K_low, K_band]; positivity
  calc ‖∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
          (dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
          ‖(dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
          ((dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) * (x * Real.exp (-c₁ * s)) :=
        Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) *
          (x * Real.exp (-c₁ * s)) := (Finset.sum_mul ..).symm
    _ ≤ ((K_low + K_band) * u) * (x * Real.exp (-c₁ * s)) :=
        mul_le_mul_of_nonneg_right hsum_T_u (by positivity)
    _ ≤ ((K_low + K_band) * u) * (x * (Real.exp (-c * s) * Real.exp (-c * s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cmp hx_pos.le) (by positivity)
    _ = (K_low + K_band) * x * Real.exp (-c * s) * (u * Real.exp (-c * s)) := by ring
    _ ≤ (K_low + K_band) * x * Real.exp (-c * s) * 1 :=
        mul_le_mul_of_nonneg_left hu1_exp (by positivity)
    _ = (K_low + K_band) * x * Real.exp (-c * s) := mul_one _

/-- Large-$x$ explicit-formula and zero-strip estimate for `Chebyshev.psiTwist` of a primitive
nonprincipal Dirichlet character $\chi_0$ modulo $d \le (\log x)^A$. -/
private lemma norm_psiTwist_primitive_le_of_large {A c₁ c₁' C_exp C_cnt : ℝ} (hA : 0 < A)
    (hc₁_pos : 0 < c₁) (hc₁_le1 : c₁ ≤ 1) (hc₁_le' : c₁ ≤ c₁')
    (hC_exp : 0 < C_exp) (hC_cnt : 0 < C_cnt)
    (hstrip : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 →
      ∀ {X : ℝ}, 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ A →
        ∀ {s : ℂ}, 0 < s.re → s.re < 1 →
          |s.im| ≤ Real.exp (Real.sqrt (Real.log X)) →
          χ.LFunction s = 0 →
          c₁' / Real.sqrt (Real.log X) ≤ s.re ∧ s.re ≤ 1 - c₁' / Real.sqrt (Real.log X))
    (hexp : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖psiTwist χ x +
          ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C_exp * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
              (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((q : ℝ) * x)) ^ 2))
    (hcnt : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ,
        (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
          C_cnt * Real.log ((q : ℝ) * (|T| + 4)))
    {d : ℕ} [NeZero d] {χ₀ : DirichletCharacter ℂ d} (hχ₀_prim : χ₀.IsPrimitive) (hχ₀_ne : χ₀ ≠ 1)
    {x : ℝ} (hx2 : 2 ≤ x) (hdx : (d : ℝ) ≤ (Real.log x) ^ A)
    (hu_ge : (4 / c₁) ^ 2 ≤ Real.log x)
    (hu2_exp : (Real.log x) ^ 2 * Real.exp (-(c₁ / 4) * Real.sqrt (Real.log x)) ≤ 1) :
    let c : ℝ := c₁ / 4
    let K_low : ℝ := (C_cnt / c₁) * (2 * A + 2)
    let K_band : ℝ := 8 * C_cnt * (2 * A + 2)
    (Real.log x) ^ 2 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) ∧
      ‖psiTwist χ₀ x‖ ≤
        (K_low + K_band + C_exp * (1 + A + K_low + (A + 1) ^ 2)) *
          x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  intro c K_low K_band
  obtain ⟨hT_ge2, hT_le_x, hsum_1_u, hZ_final⟩ := norm_zeroSum_primitive_le_of_large
    hA hc₁_pos hc₁_le1 hc₁_le' hC_cnt hstrip hcnt hχ₀_prim hχ₀_ne hx2 hdx hu_ge hu2_exp
  have hx_pos : 0 < x := by linarith
  have hd3 : 3 ≤ d := three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set u : ℝ := Real.log x
  set s : ℝ := Real.sqrt u
  set T : ℝ := Real.exp ((c₁ / 2) * s)
  have hu_ge16 : 16 ≤ u := by
    have h4 : (4 : ℝ) ≤ 4 / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith)
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hs_ge4 : 4 ≤ s := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hu_ge16
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hlog_d_u : Real.log (d : ℝ) ≤ A * u := by
    calc Real.log (d : ℝ) ≤ Real.log (u ^ A) := Real.log_le_log hd_pos hdx
      _ = A * Real.log u := Real.log_rpow hu_pos A
      _ ≤ A * u := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos hu_pos]) hA.le
  have hu2_le_xexp : u ^ 2 ≤ x * Real.exp (-c * s) := by
    have hpow := Real.pow_div_factorial_le_exp (3 * u / 4) (by positivity) 3
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at hpow
    have hpoly : u ^ 2 ≤ Real.exp (3 * u / 4) := by
      have hrew : (3 * u / 4) ^ 3 / 6 = (9 / 128 * u) * u ^ 2 := by ring
      have hge1 : 1 ≤ 9 / 128 * u := by linarith
      calc u ^ 2 = 1 * u ^ 2 := (one_mul _).symm
        _ ≤ (9 / 128 * u) * u ^ 2 := mul_le_mul_of_nonneg_right hge1 (sq_nonneg u)
        _ = (3 * u / 4) ^ 3 / 6 := hrew.symm
        _ ≤ Real.exp (3 * u / 4) := hpow
    have hexp_ge : Real.exp (3 * u / 4) ≤ x * Real.exp (-c * s) := by
      conv_rhs => rw [← Real.exp_log hx_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcs_le : c * s ≤ s / 4 := by dsimp only [c]; nlinarith
      have hs_le_u : s / 4 ≤ u / 4 := by nlinarith
      dsimp only [u]; linarith
    exact hpoly.trans hexp_ge
  have hu1_le_xexp : u ≤ x * Real.exp (-c * s) := (by nlinarith : u ≤ u ^ 2).trans hu2_le_xexp
  have hform := hexp d χ₀ hχ₀_prim hχ₀_ne x T hx2 hT_ge2 hT_le_x
  have hlog_dx_sq : (Real.log ((d : ℝ) * x)) ^ 2 ≤ (A + 1) ^ 2 * u ^ 2 := by
    have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have h1 : Real.log ((d : ℝ) * x) ≤ (A + 1) * u := by
      rw [Real.log_mul hd_pos.ne' hx_pos.ne']; linarith
    have h0 : 0 ≤ Real.log ((d : ℝ) * x) := Real.log_nonneg (by nlinarith)
    calc (Real.log ((d : ℝ) * x)) ^ 2 ≤ ((A + 1) * u) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (A + 1) ^ 2 * u ^ 2 := by ring
  have hT_inv : x / T = x * Real.exp (-c * s) * Real.exp (-c * s) := by
    dsimp only [T, c]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hfrac_le : x / T * (Real.log ((d : ℝ) * x)) ^ 2 ≤
      (A + 1) ^ 2 * x * Real.exp (-c * s) := by
    calc x / T * (Real.log ((d : ℝ) * x)) ^ 2
        ≤ (x * Real.exp (-c * s) * Real.exp (-c * s)) * ((A + 1) ^ 2 * u ^ 2) := by
          rw [hT_inv]; gcongr
      _ = (A + 1) ^ 2 * x * Real.exp (-c * s) * (u ^ 2 * Real.exp (-c * s)) := by ring
      _ ≤ (A + 1) ^ 2 * x * Real.exp (-c * s) * 1 :=
          mul_le_mul_of_nonneg_left hu2_exp (by positivity)
      _ = (A + 1) ^ 2 * x * Real.exp (-c * s) := mul_one _
  set Z : ℂ := ∑ ρ ∈ dirichletZeroFinset χ₀ (-T) T,
    (dirichletZeroOrder χ₀ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  have hform_bd : ‖psiTwist χ₀ x + Z‖ ≤
      C_exp * (1 + A + K_low + (A + 1) ^ 2) * (x * Real.exp (-c * s)) := by
    have hK_low_nn : 0 ≤ K_low := by dsimp only [K_low]; positivity
    have hrhs : u + Real.log (d : ℝ) +
        (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) +
        x / T * (Real.log ((d : ℝ) * x)) ^ 2 ≤
        (1 + A + K_low + (A + 1) ^ 2) * (x * Real.exp (-c * s)) := by
      have h1 : u + Real.log (d : ℝ) +
          (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) ≤
          (1 + A + K_low) * u := by linarith
      have h2 : (1 + A + K_low) * u ≤ (1 + A + K_low) * (x * Real.exp (-c * s)) :=
        mul_le_mul_of_nonneg_left hu1_le_xexp (by positivity)
      linarith
    calc ‖psiTwist χ₀ x + Z‖
        ≤ C_exp * (u + Real.log (d : ℝ) +
            (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) +
            x / T * (Real.log ((d : ℝ) * x)) ^ 2) := hform
      _ ≤ C_exp * ((1 + A + K_low + (A + 1) ^ 2) * (x * Real.exp (-c * s))) :=
          mul_le_mul_of_nonneg_left hrhs hC_exp.le
      _ = C_exp * (1 + A + K_low + (A + 1) ^ 2) * (x * Real.exp (-c * s)) := by ring
  have htri : ‖psiTwist χ₀ x‖ ≤ ‖psiTwist χ₀ x + Z‖ + ‖Z‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (psiTwist χ₀ x + Z) Z
  have hψ_bd : ‖psiTwist χ₀ x‖ ≤
      (K_low + K_band + C_exp * (1 + A + K_low + (A + 1) ^ 2)) * (x * Real.exp (-c * s)) := by
    calc ‖psiTwist χ₀ x‖
        ≤ C_exp * (1 + A + K_low + (A + 1) ^ 2) * (x * Real.exp (-c * s)) +
            (K_low + K_band) * x * Real.exp (-c * s) := htri.trans (add_le_add hform_bd hZ_final)
      _ = (K_low + K_band + C_exp * (1 + A + K_low + (A + 1) ^ 2)) * (x * Real.exp (-c * s)) := by
          ring
  refine ⟨hu2_le_xexp, ?_⟩
  simpa only [mul_assoc] using hψ_bd

/-- **Siegel–Walfisz bound for twisted Chebyshev sums**: for every $A > 0$, there exist constants
$c > 0$ and $C > 0$ such that for all $x \ge 2$, all $q \in \mathbb{N} \setminus \{0\}$ with
$q \le (\log x)^A$, and every nonprincipal complex Dirichlet character $\chi$ modulo $q$,
$\|\psi(x, \chi)\| \le C\,x\,\exp(-c\sqrt{\log x})$. -/
theorem exists_norm_psiTwist_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
          ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁', hc₁'_pos, hstrip⟩ := DirichletCharacter.exists_polylog_zero_free_region hA
  obtain ⟨C_exp, hC_exp, hexp⟩ := DirichletCharacter.exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  set c₁ : ℝ := min 1 c₁'
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one hc₁'_pos
  set c : ℝ := c₁ / 4
  have hc_pos : 0 < c := by positivity
  set K_low : ℝ := (C_cnt / c₁) * (2 * A + 2)
  set K_band : ℝ := 8 * C_cnt * (2 * A + 2)
  set C_large : ℝ := 2 * A + (K_low + K_band + C_exp * (1 + A + K_low + (A + 1) ^ 2))
  obtain ⟨X₁, _, hX₁⟩ := exists_log_rpow_mul_exp_neg_sqrt_le
    (a := c) (B := 2) (ε := 1) hc_pos zero_lt_one
  set X₀ : ℝ := max (Real.exp ((4 / c₁) ^ 2)) X₁
  set C_small : ℝ := (Real.log 4 + 4) * Real.exp (c * Real.sqrt (Real.log X₀))
  set C : ℝ := max C_large C_small + 1
  refine ⟨c, C, hc_pos, by positivity, fun {x} hx2 {q} _ hqx χ hχ_ne ↦ ?_⟩
  rcases le_or_gt X₀ x with hx_big | hx_small
  · let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
    have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ_ne <| by
      rw [← changeLevel_primitiveCharacter (χ := χ)]
      change changeLevel χ.conductor_dvd_level χ₀ = 1
      rw [h1, changeLevel_one]
    have hd_r_le_q : (χ.conductor : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
    have hu_ge : (4 / c₁) ^ 2 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos ((4 / c₁) ^ 2))
        ((le_max_left _ _).trans hx_big)
      rwa [Real.log_exp] at h
    have hu2_exp : (Real.log x) ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 := by
      simpa only [Real.rpow_two] using hX₁ x ((le_max_right _ _).trans hx_big)
    obtain ⟨hu2_le, hχ₀_bd⟩ := norm_psiTwist_primitive_le_of_large hA hc₁_pos (min_le_left _ _)
      (min_le_right _ _) hC_exp hC_cnt hstrip hexp hcnt hχ₀_prim hχ₀_ne hx2
      (hd_r_le_q.trans hqx) hu_ge hu2_exp
    have hu_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hlog_q_u : Real.log (q : ℝ) ≤ A * Real.log x := by
      calc Real.log (q : ℝ) ≤ Real.log ((Real.log x) ^ A) := Real.log_le_log hq_pos hqx
        _ = A * Real.log (Real.log x) := Real.log_rpow hu_pos A
        _ ≤ A * Real.log x := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos hu_pos]) hA.le
    have hprim_diff : ‖psiTwist χ x - psiTwist χ₀ x‖ ≤
        2 * A * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      calc ‖psiTwist χ x - psiTwist χ₀ x‖
          ≤ 2 * Real.log (q : ℝ) * Real.log x := norm_psiTwist_sub_primitiveCharacter_le χ hx2
        _ ≤ 2 * (A * Real.log x) * Real.log x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_q_u zero_le_two) hu_pos.le
        _ = 2 * A * (Real.log x) ^ 2 := by ring
        _ ≤ 2 * A * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left hu2_le (by positivity)
    have htri : ‖psiTwist χ x‖ ≤ ‖psiTwist χ x - psiTwist χ₀ x‖ + ‖psiTwist χ₀ x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (psiTwist χ x - psiTwist χ₀ x) (psiTwist χ₀ x)
    have htot : ‖psiTwist χ x‖ ≤ C_large * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      dsimp only [C_large]; nlinarith
    exact htot.trans (by gcongr; linarith [le_max_left C_large C_small])
  · exact (norm_psiTwist_le_of_le χ hc_pos hx2 hx_small.le).trans
      (by gcongr; linarith [le_max_right C_large C_small])

/-! ### Section 4: The Siegel–Walfisz Equidistribution Theorem -/

/-- Norm of the conjugate of a complex Dirichlet character value is at most $1$. -/
private lemma norm_star_apply_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : ‖star (χ a)‖ ≤ 1 := by
  rw [norm_star]
  exact χ.norm_le_one a

/-- Integer coprimality `IsCoprime r (q : ℤ)` is equivalent to `IsUnit (r : ZMod q)` for any
`q : ℕ` with `1 ≤ q`. -/
private lemma isUnit_intCast_zmod_iff {q : ℕ} (hq : 1 ≤ q) {r : ℤ} :
    IsUnit (r : ZMod q) ↔ IsCoprime r (q : ℤ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  constructor
  · intro hu
    let m : ℕ := (r % (q : ℤ)).toNat
    have hm_eq : (m : ℤ) = r % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r hq_pos.ne')
    have hcop_nat : m.Coprime q := by
      rw [← ZMod.isUnit_iff_coprime]
      have hcast : ((m : ℕ) : ZMod q) = (r : ZMod q) := by
        have h1 := congrArg (Int.cast : ℤ → ZMod q) hm_eq
        simpa [ZMod.intCast_mod] using h1
      rwa [hcast]
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
    have hmod_def : (m : ℤ) = r - (q : ℤ) * (r / (q : ℤ)) := hm_eq.trans (Int.emod_def r (q : ℤ))
    refine ⟨u, v - u * (r / (q : ℤ)), ?_⟩
    linear_combination huv - u * hmod_def
  · rintro ⟨u, v, huv⟩
    have hcast := congrArg (Int.cast : ℤ → ZMod q) huv
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast
    exact IsUnit.of_mul_eq_one (u : ZMod q) hcast

/-- Principal-character Chebyshev twist evaluation at primitive conductor $1$. -/
private lemma psiTwist_primitiveCharacter_one_eq {q : ℕ} [NeZero q] (x : ℝ) :
    psiTwist (1 : DirichletCharacter ℂ q).primitiveCharacter x = (Chebyshev.psi x : ℂ) := by
  have hcond1 : (1 : DirichletCharacter ℂ q).conductor = 1 := conductor_one
  rw [psiTwist_def, Chebyshev.psi, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hu : IsUnit (n : ZMod (1 : DirichletCharacter ℂ q).conductor) := by
    rw [ZMod.isUnit_iff_coprime, hcond1]; exact Nat.coprime_one_right n
  rw [primitiveCharacter_one, MulChar.one_apply hu, mul_one]

/-- **The Siegel–Walfisz Theorem for `Chebyshev.psiMod`**: for every $A > 0$, there exist
constants $c > 0$ and $C > 0$ such that for all $x \ge 2$, all $q \in \mathbb{N} \setminus \{0\}$
with $q \le (\log x)^A$, and every unit residue class $a \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$\lvert \psi(x; q, a) - x / \varphi(q) \rvert \le C\,x\,\exp(-c\sqrt{\log x})$. -/
theorem exists_abs_psiMod_sub_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
          ∀ {a : ZMod q}, IsUnit a →
            |Chebyshev.psiMod q a x - x / q.totient| ≤
              C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨c_pnt, C_pnt, hc_pnt, hC_pnt, hpnt⟩ :=
    Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  obtain ⟨c_tw, C_tw, hc_tw, hC_tw, htw⟩ := exists_norm_psiTwist_le_exp_sqrt_log hA
  set c : ℝ := min c_pnt c_tw
  have hc_pos : 0 < c := lt_min hc_pnt hc_tw
  set C : ℝ := C_pnt + C_tw + 32 * A * Real.exp (c ^ 2 / 2)
  refine ⟨c, C, hc_pos, by positivity, fun {x} hx2 {q} _ hqx {a} ha ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hs_nn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hu_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have htot_ge1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have horth := psiMod_eq_inv_totient_mul_sum_psiTwist ha x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    MulChar.one_apply ha, star_one, one_mul, mul_add] at horth
  have hpsi1_diff : ‖psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤
      2 * Real.log (q : ℝ) * Real.log x := by
    simpa only [psiTwist_primitiveCharacter_one_eq] using
      norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ q) hx2
  have hmain_split : ((psiMod q a x - x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * (psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)) +
      ((Chebyshev.psi x - x) / q.totient : ℝ) +
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), star (χ a) * psiTwist χ x := by
    push_cast
    rw [horth]
    field_simp [htot_pos.ne']
    ring
  have hnorm_tot_inv : ‖((q.totient : ℂ))⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hterm1 : ‖(q.totient : ℂ)⁻¹ *
      (psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ))‖ ≤
      32 * A * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [norm_mul, hnorm_tot_inv]
    have hlog_q_u : Real.log (q : ℝ) ≤ A * Real.log x := by
      calc Real.log (q : ℝ) ≤ Real.log ((Real.log x) ^ A) := Real.log_le_log hq_pos hqx
        _ = A * Real.log (Real.log x) := Real.log_rpow hu_pos A
        _ ≤ A * Real.log x := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos hu_pos]) hA.le
    have hsq_bd := sq_log_le_const_mul_self_mul_exp_neg_sqrt_log c (by linarith : 1 ≤ x)
    calc (q.totient : ℝ)⁻¹ * ‖psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖
        ≤ 1 * (2 * Real.log (q : ℝ) * Real.log x) :=
          mul_le_mul (inv_le_one_of_one_le₀ htot_ge1) hpsi1_diff (norm_nonneg _) zero_le_one
      _ ≤ 2 * (A * Real.log x) * Real.log x := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_q_u zero_le_two)
            hu_pos.le
      _ = 2 * A * (Real.log x) ^ 2 := by ring
      _ ≤ 2 * A * (16 * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hsq_bd (by positivity)
      _ = 32 * A * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have hterm2 : ‖(((Chebyshev.psi x - x) / q.totient : ℝ) : ℂ)‖ ≤
      C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos htot_pos]
    have hexp_cmp : Real.exp (-c_pnt * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c_pnt c_tw])
    calc |Chebyshev.psi x - x| / q.totient
        ≤ |Chebyshev.psi x - x| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one htot_ge1
      _ = |Chebyshev.psi x - x| := div_one _
      _ ≤ C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)) := hpnt x hx2
      _ ≤ C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
  have hterm3 : ‖(q.totient : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), star (χ a) * psiTwist χ x‖ ≤
      C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [norm_mul, hnorm_tot_inv]
    have hexp_cmp : Real.exp (-c_tw * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c_pnt c_tw])
    have hcard_le : ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ q.totient := by
      have hcard_univ : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      have hle : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card ≤
          Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
      exact_mod_cast hle.trans_eq hcard_univ
    have hsum_le : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        star (χ a) * psiTwist χ x‖ ≤
        (q.totient : ℝ) * (C_tw * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), star (χ a) * psiTwist χ x‖
          ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖star (χ a) * psiTwist χ x‖ := norm_sum_le _ _
        _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
            refine Finset.sum_le_sum fun χ hχ ↦ ?_
            have hne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
            rw [norm_mul]
            calc ‖star (χ a)‖ * ‖psiTwist χ x‖
                ≤ 1 * (C_tw * x * Real.exp (-c_tw * Real.sqrt (Real.log x))) :=
                  mul_le_mul (norm_star_apply_le_one χ a) (htw hx2 hqx χ hne)
                    (norm_nonneg _) zero_le_one
              _ = C_tw * x * Real.exp (-c_tw * Real.sqrt (Real.log x)) := one_mul _
              _ ≤ C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
                  mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
        _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) *
              (C_tw * x * Real.exp (-c * Real.sqrt (Real.log x))) := by simp
        _ ≤ (q.totient : ℝ) * (C_tw * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc (q.totient : ℝ)⁻¹ *
          ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), star (χ a) * psiTwist χ x‖
        ≤ (q.totient : ℝ)⁻¹ *
            ((q.totient : ℝ) * (C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)) := inv_mul_cancel_left₀ htot_pos.ne' _
  have hnorm_lhs : |psiMod q a x - x / q.totient| =
      ‖((psiMod q a x - x / q.totient : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hmain_split]
  set E₁ : ℂ :=
    (q.totient : ℂ)⁻¹ * (psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ))
  set E₂ : ℂ := (((Chebyshev.psi x - x) / q.totient : ℝ) : ℂ)
  set E₃ : ℂ := (q.totient : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), star (χ a) * psiTwist χ x
  have htri : ‖E₁ + E₂ + E₃‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  calc ‖E₁ + E₂ + E₃‖
      ≤ 32 * A * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          C_tw * x * Real.exp (-c * Real.sqrt (Real.log x)) := by linarith
    _ = C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by dsimp only [C]; ring

/-- **The Siegel–Walfisz Theorem for `Chebyshev.psiModError`**: for every $A > 0$, there exist
constants $c > 0$ and $C > 0$ such that the maximal coprime progression discrepancy $E(x; q)$
satisfies $E(x; q) \le C\,x\,\exp(-c\sqrt{\log x})$ for all $x \ge 2$ and
$1 \le q \le (\log x)^A$. -/
theorem exists_psiModError_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
          Chebyshev.psiModError q x ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC, hpsi⟩ := exists_abs_psiMod_sub_le_exp_sqrt_log hA
  refine ⟨c, C, hc, hC, fun {x} hx2 {q} _ hqx ↦ ?_⟩
  rw [psiModError_def]
  exact Finset.sup'_le _ _ fun u _ ↦ hpsi hx2 hqx u.isUnit

/-- **The Siegel–Walfisz Theorem for `Chebyshev.thetaProg`**: for every $A > 0$, there exist
constants $c > 0$ and $C > 0$ such that for all $x \ge 2$, all $q \in \mathbb{N} \setminus \{0\}$
with $q \le (\log x)^A$, and every unit residue class $a \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$\lvert \vartheta(x; q, a) - x / \varphi(q) \rvert \le C\,x\,\exp(-c\sqrt{\log x})$. -/
theorem exists_abs_thetaProg_sub_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
          ∀ {a : ZMod q}, IsUnit a →
            |Chebyshev.thetaProg q a x - x / q.totient| ≤
              C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C₁, hc, hC₁, hpsi⟩ := exists_abs_psiMod_sub_le_exp_sqrt_log hA
  obtain ⟨M₀, hM₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, C₁ + M * Real.exp (c ^ 2 / 2), hc, by positivity, fun {x} hx2 {q} _ hqx {a} ha ↦ ?_⟩
  have hdiff : |psiMod q a x - thetaProg q a x| ≤
      M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (thetaProg_le_psiMod q a x))]
    calc psiMod q a x - thetaProg q a x
        ≤ Chebyshev.psi x - Chebyshev.theta x := psiMod_sub_thetaProg_le_psi_sub_theta q a x
      _ ≤ M₀ * Real.sqrt x := hM₀ x
      _ ≤ M * Real.sqrt x := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg x)
      _ ≤ M * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left (sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log c (by linarith))
            hM_pos.le
      _ = M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have htri : |thetaProg q a x - x / q.totient| ≤
      |psiMod q a x - x / q.totient| + |psiMod q a x - thetaProg q a x| := by
    rw [show thetaProg q a x - x / q.totient =
      (psiMod q a x - x / q.totient) - (psiMod q a x - thetaProg q a x) by ring]
    exact abs_sub _ _
  calc |thetaProg q a x - x / q.totient|
      ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        htri.trans (add_le_add (hpsi hx2 hqx ha) hdiff)
    _ = (C₁ + M * Real.exp (c ^ 2 / 2)) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-- **Integer-congruence Siegel–Walfisz theorem for von Mangoldt sums**: for every $A > 0$, there
exist $c > 0$ and $C > 0$ such that for all $x \ge 2$, $1 \le q \le (\log x)^A$, and
$r \in \mathbb{Z}$ coprime to $q$,
$\left\lvert \sum_{1 \le n \le x,\, n \equiv r \pmod q} \Lambda(n) -
  \frac{x}{\varphi(q)} \right\rvert \le C\,x\,\exp(-c\sqrt{\log x})$. -/
theorem exists_abs_sum_vonMangoldt_modEq_sub_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
          ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
            |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD q]), Λ n) -
                x / q.totient| ≤
              C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC, hsw⟩ := exists_abs_psiMod_sub_le_exp_sqrt_log hA
  refine ⟨c, C, hc, hC, fun {x} hx2 {q} hq1 hqx {r} hcop ↦ ?_⟩
  let _ : NeZero q := ⟨by omega⟩
  rw [sum_Ioc_vonMangoldt_modEq_eq_psiMod]
  exact hsw hx2 hqx ((isUnit_intCast_zmod_iff hq1).mpr hcop)

/-- **Integer-congruence Siegel–Walfisz theorem for prime-logarithm sums**: for every $A > 0$,
there exist $c > 0$ and $C > 0$ such that for all $x \ge 2$, $1 \le q \le (\log x)^A$, and
$r \in \mathbb{Z}$ coprime to $q$,
$\left\lvert \sum_{p \le x,\, p \text{ prime},\, p \equiv r \pmod q} \log p -
  \frac{x}{\varphi(q)} \right\rvert \le C\,x\,\exp(-c\sqrt{\log x})$. -/
theorem exists_abs_sum_prime_log_modEq_sub_le_exp_sqrt_log {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x →
        ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
          ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
            |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
                Real.log p) - x / q.totient| ≤
              C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC, hsw⟩ := exists_abs_thetaProg_sub_le_exp_sqrt_log hA
  refine ⟨c, C, hc, hC, fun {x} hx2 {q} hq1 hqx {r} hcop ↦ ?_⟩
  let _ : NeZero q := ⟨by omega⟩
  rw [sum_Icc_prime_log_modEq_eq_thetaProg]
  exact hsw hx2 hqx ((isUnit_intCast_zmod_iff hq1).mpr hcop)

/-! ### Section 5: Modulus-$4$ Witnesses and Coprimality Sharpness -/

/-- Concrete modulus-$4$ progression evaluation: $\vartheta(5; 4, 1) = \log 5$ (witnessed by the
prime $p = 5 \equiv 1 \pmod 4$). -/
theorem thetaProg_four_one_five : thetaProg 4 1 5 = Real.log 5 := by
  rw [thetaProg_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
  have hset : (Finset.Ioc 0 5).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 4) = 1) = {5} := by
    decide
  rw [hset, Finset.sum_singleton]; norm_num

/-- Concrete modulus-$4$ progression evaluation: $\vartheta(5; 4, 3) = \log 3$ (witnessed by the
prime $p = 3 \equiv 3 \pmod 4$). -/
theorem thetaProg_four_three_five : thetaProg 4 3 5 = Real.log 3 := by
  rw [thetaProg_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
  have hset : (Finset.Ioc 0 5).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 4) = 3) = {3} := by
    decide
  rw [hset, Finset.sum_singleton]; norm_num

/-- **Gaussian character modulus-$4$ witness**: the primitive nonprincipal quadratic character
$\chi_{-4}$ modulo $4$ satisfies $\psi(x, \chi_{-4}) = \psi(x; 4, 1) - \psi(x; 4, 3)$ for all
$x \in \mathbb{R}$. -/
theorem exists_mod_four_quad_psiTwist_eq_sub :
    ∃ χ : DirichletCharacter ℂ 4,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧
        ∀ x : ℝ, psiTwist χ x = ((psiMod 4 1 x - psiMod 4 3 x : ℝ) : ℂ) := by
  have hsf_m1 : Squarefree (-1 : ℤ) := squarefree_one.neg
  have hfd_m1 : TauCeti.Multiquadratic.fundamentalDiscriminant (-1) = -4 := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_def]; decide
  have hDm4 : Int.IsFundamentalDiscr (-4) :=
    hfd_m1 ▸ TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant hsf_m1
  let χ : DirichletCharacter ℂ 4 :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4) hDm4
  have hprim : χ.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hDm4
  have hne1 : χ ≠ 1 := by
    rw [ne_eq, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]; decide
  have hsq : χ ^ 2 = 1 :=
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hDm4).sq_eq_one
  have h0 : χ 0 = 0 := DirichletCharacter.map_zero' χ (by decide)
  have h1 : χ 1 = 1 := map_one χ
  have h2 : χ 2 = 0 :=
    MulChar.map_nonunit χ (show ¬ IsUnit ((2 : ℕ) : ZMod 4) by
      rw [ZMod.isUnit_iff_coprime]; decide)
  have h3 : χ 3 = -1 := by
    have hneg1 : χ (-1) = -1 := by
      rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
        TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one]
      norm_num
    simpa [show (-1 : ZMod 4) = 3 by decide] using hneg1
  refine ⟨χ, hprim, hne1, hsq, fun x ↦ ?_⟩
  rw [psiTwist_def, psiMod_def, psiMod_def, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hcases ((n : ℕ) : ZMod 4) with hz | hz | hz | hz
  · rw [hz, h0]; simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]
  · rw [hz, h1]; simp [show (1 : ZMod 4) ≠ 3 by decide]
  · rw [hz, h2]; simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]
  · rw [hz, h3]; simp [show (3 : ZMod 4) ≠ 1 by decide]

/-- **Coprimality necessity for `Chebyshev.thetaProg`**: when $q \ge 2$ and
$a \in \mathbb{Z}/q\mathbb{Z}$ is not a unit, at most one prime divides $q$ and lies in $a$, so
$\vartheta(x; q, a) \le \log q$ for all $x \in \mathbb{R}$. -/
theorem thetaProg_le_log_of_not_isUnit {q : ℕ} (hq : 2 ≤ q) {a : ZMod q} (ha : ¬ IsUnit a)
    (x : ℝ) : thetaProg q a x ≤ Real.log q := by
  let _ : NeZero q := ⟨by omega⟩
  rw [thetaProg_def]
  set S := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a)
  rcases S.eq_empty_or_nonempty with hS | ⟨p₀, hp₀⟩
  · rw [hS, Finset.sum_empty]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  · obtain ⟨_, hp₀_prime, hp₀_mod⟩ := Finset.mem_filter.mp hp₀
    have hp₀_dvd : p₀ ∣ q := by
      by_contra hndvd
      exact ha (hp₀_mod ▸ (ZMod.isUnit_iff_coprime p₀ q).mpr
        (hp₀_prime.coprime_iff_not_dvd.mpr hndvd))
    have hsub : S ⊆ {p₀} := by
      intro p hp
      obtain ⟨_, hp_prime, hp_mod⟩ := Finset.mem_filter.mp hp
      have hp_dvd : p ∣ q := by
        by_contra hndvd
        exact ha (hp_mod ▸ (ZMod.isUnit_iff_coprime p q).mpr
          (hp_prime.coprime_iff_not_dvd.mpr hndvd))
      have heq_zmod : ((p : ℕ) : ZMod q) = ((p₀ : ℕ) : ZMod q) := hp_mod.trans hp₀_mod.symm
      have hcong : p ≡ p₀ [MOD q] := (ZMod.natCast_eq_natCast_iff p p₀ q).mp heq_zmod
      have hdvd_p₀ : p ∣ p₀ := (Nat.ModEq.dvd_iff (hcong.of_dvd hp_dvd) dvd_rfl).mp dvd_rfl
      have heq : p = p₀ := (hp₀_prime.eq_one_or_self_of_dvd p hdvd_p₀).resolve_left hp_prime.ne_one
      exact Finset.mem_singleton.mpr heq
    have hp₀_le_q : (p₀ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hp₀_dvd
    calc ∑ p ∈ S, Real.log p
        ≤ ∑ p ∈ ({p₀} : Finset ℕ), Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
            by_cases hp0 : p = 0
            · simp [hp0]
            · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)
      _ = Real.log p₀ := Finset.sum_singleton _ _
      _ ≤ Real.log q := Real.log_le_log (by exact_mod_cast hp₀_prime.pos) hp₀_le_q

/-- **Coprimality necessity for integer-congruence prime sums**: when $q \ge 2$ and
$\neg \mathrm{IsCoprime}(r, q)$, the progression prime sum satisfies
$\sum_{p \le x,\, p \equiv r \pmod q} \log p \le \log q$ for all $x \in \mathbb{R}$. -/
theorem sum_Icc_prime_log_modEq_le_log_of_not_isCoprime {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : ¬ IsCoprime r (q : ℤ)) (x : ℝ) :
    (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]), Real.log p) ≤
      Real.log q := by
  rw [sum_Icc_prime_log_modEq_eq_thetaProg]
  exact thetaProg_le_log_of_not_isUnit hq (mt (isUnit_intCast_zmod_iff (by omega)).mp hr) x

/-- **Coprimality necessity for `Chebyshev.psiMod`**: when $q \ge 2$ and
$a \in \mathbb{Z}/q\mathbb{Z}$ is not a unit, only prime powers dividing $q$ contribute to
$\psi(x; q, a)$, so $\psi(x; q, a) \le 2(\log q)(\log x)$ for all $x \ge 2$. -/
theorem psiMod_le_two_mul_log_mul_log_of_not_isUnit {q : ℕ} (hq : 2 ≤ q) {a : ZMod q}
    (ha : ¬ IsUnit a) {x : ℝ} (hx : 2 ≤ x) :
    psiMod q a x ≤ 2 * Real.log q * Real.log x := by
  let _ : NeZero q := ⟨by omega⟩
  have h1 : ‖psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤
      2 * Real.log q * Real.log x := by
    simpa only [psiTwist_primitiveCharacter_one_eq] using
      norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ q) hx
  set S_bad : ℝ :=
    ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ IsUnit ((n : ℕ) : ZMod q)), Λ n
  have hS_nn : 0 ≤ S_bad := Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hreal_eq : psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ) =
      -(S_bad : ℂ) := by
    dsimp only [S_bad]
    rw [psiTwist_def, Chebyshev.psi, Finset.sum_filter, Complex.ofReal_sum, Complex.ofReal_sum,
      ← neg_sub, ← Finset.sum_sub_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun n _ ↦ ?_)
    by_cases hu : IsUnit ((n : ℕ) : ZMod q)
    · simp [hu, MulChar.one_apply hu]
    · simp [hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu]
  rw [hreal_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn] at h1
  have hsub : psiMod q a x ≤ S_bad := by
    rw [psiMod_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    obtain ⟨hn_ioc, hna⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn_ioc, hna ▸ ha⟩
  exact hsub.trans h1

/-- **Sharpness of the coprimality hypothesis in the Siegel–Walfisz theorem**: for any modulus
$q \ge 2$ and any residue $r \in \mathbb{Z}$ with $\neg \mathrm{IsCoprime}(r, q)$, the prime sum
$\sum_{p \le x,\, p \equiv r \pmod q} \log p$ cannot satisfy an asymptotic bound with error
$C\,x\,\exp(-c\sqrt{\log x})$ for any $c, C > 0$. -/
theorem not_exists_siegelWalfisz_bound_of_not_isCoprime {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : ¬ IsCoprime r (q : ℤ)) :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
            Real.log p) - x / q.totient| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  rintro ⟨c, C, hc, hC, hbd⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  obtain ⟨X₁, hX₁_ge4, hX₁⟩ := exists_log_rpow_mul_exp_neg_sqrt_le
    (a := c) (B := 0) (ε := 1 / (4 * C * q.totient)) hc (by positivity)
  set x : ℝ := max X₁ (4 * (q.totient : ℝ) * (Real.log q + 1))
  have hx2 : 2 ≤ x := by linarith [le_max_left X₁ (4 * (q.totient : ℝ) * (Real.log q + 1))]
  have hx_pos : 0 < x := by linarith
  have hsum_le := sum_Icc_prime_log_modEq_le_log_of_not_isCoprime hq hr x
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hx_ge_log : 4 * (q.totient : ℝ) * (Real.log q + 1) ≤ x := le_max_right _ _
  have hlog_lt : Real.log q ≤ x / (4 * q.totient) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  have hdiff_lo : 3 * (x / (4 * q.totient)) + 1 ≤
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
          Real.log p) - x / q.totient| := by
    have h1 : x / q.totient -
        (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
          Real.log p) ≤
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
          Real.log p) - x / q.totient| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : x / q.totient - (x / (4 * q.totient) - 1) = 3 * (x / (4 * q.totient)) + 1 := by
      field_simp [htot_pos.ne']; ring
    linarith
  have hexp_small : C * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ x / (4 * q.totient) := by
    have hd := hX₁ x (le_max_left _ _)
    rw [Real.rpow_zero, one_mul] at hd
    have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C * x)
    have hrhs : (C * x) * (1 / (4 * C * q.totient)) = x / (4 * q.totient) := by
      field_simp [hC.ne', htot_pos.ne']
    linarith
  have hbd_x := hbd x hx2
  have hpos_x_div : 0 < x / (4 * q.totient) := by positivity
  linarith

/-- **Concrete modulus-$4$, residue-$2$ counterexample**: the Siegel–Walfisz error bound fails for
primes congruent to $2 \pmod 4$, where only $p = 2$ contributes ($\vartheta(x; 4, 2) = \log 2$)
while $x / \varphi(4) = x / 2$. -/
theorem not_exists_siegelWalfisz_bound_mod_four_two :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 2 [ZMOD 4]),
            Real.log p) - x / (Nat.totient 4)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  refine not_exists_siegelWalfisz_bound_of_not_isCoprime (by norm_num : 2 ≤ 4) ?_
  rintro ⟨u, v, huv⟩
  have hmod2 : (u * 2 + v * (4 : ℕ)) % 2 = (1 : ℤ) % 2 := congrArg (· % 2) huv
  omega

end Chebyshev

end
