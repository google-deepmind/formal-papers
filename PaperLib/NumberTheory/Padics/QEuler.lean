/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.Padics.QVolkenborn

import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.PadicIntegral
import PaperLib.NumberTheory.Padics.FermionicQDistribution

/-!
# Fermionic $q$-Distribution Extensions, Exponential Moments, and Carlitz $q$-Euler Polynomials

For an odd prime $p \ne 2$, a complete ultrametric field extension $K / \mathbb{Q}_p$, and a
complete ultrametric normed $K$-vector space $E$, this module complements
`PaperLib.NumberTheory.Padics.FermionicQDistribution` and
`PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.PadicIntegral` on Kim's fermionic $p$-adic
$q$-integral (`PadicInt.fermionicQIntegral`) on $C(\mathbb{Z}_p, E)$ for $\lVert q - 1 \rVert < 1$
and develops Carlitz's $q$-Euler numbers and polynomials:
1. the **unnormalized odd-modulus limit** over $\{0, \dots, d p^N - 1\}$ and the **multiplicative
   odd-modulus fermionic $q$-distribution law** for every odd $d \in \mathbb{N}$ (including
   $p \mid d$);
2. **direct `tsum` rewrite** and **fermionic exponential moment series**
   $I_{-q}(\exp(f(\cdot)\,t)) = \sum_{m=0}^\infty I_{-q}(f^m) t^m / m!$ for purely continuous
   $f \in C(\mathbb{Z}_p, K)$ under $\lVert f \rVert \lVert t \rVert < r_p$, together with $p$-adic
   boundedness of the moment generating series on $\lVert f \rVert r \le r_p$;
3. **Carlitz's $q$-Euler numbers** $\mathcal{E}_{n, q}$ and **$q$-Euler polynomials**
   $\mathcal{E}_{n, q}(x)$, umbral uniqueness, closed-form fermionic $q$-integral representations
   $\int_{\mathbb{Z}_p} [x + y]_q^n\,\mathrm{d}\mu_{-q}(y) = \mathcal{E}_{n, q}(x)$, the
   $q$-Euler shift equation, and non-degenerate $\mathbb{C}_3$ witnesses at $q = 4$.

## Main definitions

* `Padic.qEuler`: Carlitz's $q$-Euler numbers $\mathcal{E}_{n, q}$ in a field `K`.
* `Padic.qEulerPoly`: Carlitz's $q$-Euler polynomials $\mathcal{E}_{n, q}(x)$ in a topological field
  `K`.

## Main results

* `PadicInt.tendsto_unnormalized_fermionicQSum_mul_odd`,
  `PadicInt.mul_fermionicQIntegral_distribution_odd`: unnormalized odd-modulus fermionic $q$-sums
  and multiplicative odd-modulus fermionic $q$-distribution relation.
* `PadicInt.fermionicQIntegral_tsum_apply`, `PadicInt.fermionicQIntegral_exp_mul_eq_tsum`,
  `PadicInt.isBoundedPadic_fermionicQIntegral_pow`: direct termwise `tsum` integration rewrite,
  continuous exponential moment series, and bounded generating series.
* `Padic.qEuler_def`, `Padic.qEuler_zero`, `Padic.qEuler_one_right`, `Padic.qEuler_one_left`,
  `Padic.qEuler_umbral`, `Padic.qEuler_unique`: recursion, specializations, umbral identity, and
  uniqueness for Carlitz's $q$-Euler numbers.
* `Padic.qEulerPoly_def`, `Padic.qEulerPoly_zero_deg`, `Padic.qEulerPoly_zero_arg`,
  `Padic.qEulerPoly_one_q`, `Padic.qEulerPoly_one_deg`, `Padic.qEulerPoly_eq_sum_qPow_mul`,
  `Padic.continuous_qBracket_add_coe_pow`, `Padic.mul_qEulerPoly_one_add_qEuler`: identities,
  continuity, and $q$-shift law for Carlitz's $q$-Euler polynomials.
* `PadicInt.fermionicQIntegral_padicQBracket_pow`, `PadicInt.fermionicQIntegral_qBracket_pow`,
  `PadicInt.fermionicQIntegral_qBracket_add_pow`,
  `PadicInt.fermionicQIntegral_qBracket_coe_add_pow`,
  `PadicInt.fermionicQIntegral_qBracket_add_one_pow_add`: Kim's fermionic $q$-integral formulas.
* `Padic.qEulerPoly_padicComplex_three_four`,
  `PadicInt.fermionicQIntegral_distribution_three_padicComplex_three_four`,
  `PadicInt.not_fermionicQIntegral_distribution_two_padicComplex_three_four`: $\mathbb{C}_3$
  witnesses at $q = 4$.

## Implementation notes

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* L. Carlitz, *$q$-Bernoulli numbers and polynomials*, Duke Math. J. **15** (1948), 987--1000,
  `doi:10.1215/s0012-7094-48-01588-9`.
* T. Kim, *Some identities on the $q$-Euler polynomials of higher order and $q$-Stirling numbers by
  the fermionic $p$-adic integral on $\mathbb{Z}_p$*, Russ. J. Math. Phys. **16** (2009),
  484--491, `doi:10.1134/s1061920809040037`.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Graduate Texts in
  Mathematics, Springer-Verlag, New York, 1984, `doi:10.1007/978-1-4612-1112-9`.
* Dmitry V. Dolgy, Dae San Kim, Taekyun Kim, *Some identities of symmetry for q-Euler
  polynomials under the symmetric group of degree n arising from fermionic p-adic q-integrals on
  Zp*, arXiv:1504.05801 (2015) (source licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped PowerSeries

/-! ### 1. Odd-modulus fermionic $q$-distribution extensions and exponential moments -/

namespace PadicInt

section Helpers

private lemma norm_pow_sub_one_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) : ‖u ^ m - 1‖ < 1 := by
  simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hu m

private lemma one_add_pow_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : 1 + u ^ n ≠ 0 := by
  simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu n

private lemma norm_pow_div_factorial_le_expRadius (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (t : K) (m : ℕ) :
    ‖t ^ m / (m.factorial : K)‖ ≤ (‖t‖ / Padic.expRadius p) ^ m := by
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖t‖ ^ m * ‖((m.factorial : K)⁻¹)‖ =
      (‖t‖ ^ m / Padic.expRadius p ^ m) * (‖((m.factorial : K)⁻¹)‖ * Padic.expRadius p ^ m) by
      field_simp [(Padic.expRadius_pos (p := p)).ne']]
  exact mul_le_of_le_one_right (div_nonneg (by positivity) (pow_nonneg Padic.expRadius_pos.le _))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m)

end Helpers

section OddQDistribution

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For an odd prime `p ≠ 2`, `‖q - 1‖ < 1`, and odd `d : ℕ`, the unnormalized fermionic sums
over `Finset.range (d * p ^ N)` converge to `(2 / (1 + q)) • fermionicQIntegral p hp2 q hq f`. -/
theorem tendsto_unnormalized_fermionicQSum_mul_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 ((2 / (1 + q)) • fermionicQIntegral p hp2 q hq f)) := by
  have hqd : ‖q ^ d - 1‖ < 1 := norm_pow_sub_one_lt_one hq d
  have hq1 : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hp2 hq 1
  have hlim : Tendsto (fun N ↦ (1 + q ^ (d * p ^ N)) / (1 + q)) atTop (𝓝 ((2 : K) / (1 + q))) := by
    have hpow : Tendsto (fun N : ℕ ↦ q ^ (d * p ^ N)) atTop (𝓝 1) := by
      simpa only [pow_mul] using tendsto_pow_pow_prime (p := p) hqd
    simpa only [one_add_one_eq_two] using
      ((tendsto_const_nhds (x := (1 : K))).add hpow).div_const (1 + q)
  refine (hlim.smul (tendsto_fermionicQSum_mul_odd hp2 hq hd f)).congr fun N ↦ ?_
  have hqdN : 1 + q ^ (d * p ^ N) ≠ 0 := one_add_pow_ne_zero hp2 hq (d * p ^ N)
  rw [smul_smul, div_mul_div_cancel₀ hq1, div_self hqdN, one_smul]

/-- Multiplicative **odd-modulus fermionic $q$-distribution relation**: for odd `p ≠ 2`,
`‖q - 1‖ < 1`, odd `d : ℕ` (including `p ∣ d`), and `f : C(ℤ_[p], E)`,
`(1 + q ^ d) • I_{-q}(f) = (1 + q) • ∑ a < d, (-q) ^ a • I_{-q^d}(f(a + d * ·))`. -/
theorem mul_fermionicQIntegral_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    (1 + q ^ d) • fermionicQIntegral p hp2 q hq f =
      (1 + q) • ∑ a ∈ Finset.range d, (-q) ^ a •
        fermionicQIntegral p hp2 (q ^ d)
          (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d)
          (f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  have hqd : ‖q ^ d - 1‖ < 1 := norm_pow_sub_one_lt_one hq d
  have hqd1 : 1 + q ^ d ≠ 0 := one_add_pow_ne_zero hp2 hq d
  rw [fermionicQIntegral_distribution_odd hp2 hq hd (hqd := hqd) f, smul_smul,
    mul_div_cancel₀ _ hqd1]

end OddQDistribution

section TermwiseAndExpMoments

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Direct rewrite form of termwise `tsum` integration when `‖f n‖ → 0` and continuity of
`x ↦ ∑' n, f n x` is supplied. -/
theorem fermionicQIntegral_tsum_apply (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {f : ℕ → C(ℤ_[p], E)} (hf : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0))
    (hc : Continuous fun x : ℤ_[p] ↦ ∑' n, f n x) :
    fermionicQIntegral p hp2 q hq ⟨fun x ↦ ∑' n, f n x, hc⟩ =
      ∑' n, fermionicQIntegral p hp2 q hq (f n) :=
  (PaperLib.PadicInt.fermionicQIntegral_tsum_of_tendsto_norm_zero hp2 hq hf).2.2.choose_spec

/-- **Fermionic exponential moment series**: for any purely continuous `f : C(ℤ_[p], K)`, odd
`p ≠ 2`, `‖q - 1‖ < 1`, and `‖f‖ * ‖t‖ < Padic.expRadius p`, `y ↦ Padic.exp (f y * t)` is
continuous, `m ↦ I_{-q}(f^m) * (t^m / m!)` is summable, and
`I_{-q}(exp (f(·) * t)) = ∑' m, I_{-q}(f^m) * (t^m / m!)`. -/
theorem fermionicQIntegral_exp_mul_eq_tsum (hp2 : p ≠ 2) [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], K)) {t : K} (ht : ‖f‖ * ‖t‖ < Padic.expRadius p) :
    Continuous (fun y : ℤ_[p] ↦ Padic.exp (f y * t)) ∧
      Summable (fun m : ℕ ↦
        fermionicQIntegral p hp2 q hq (f ^ m) * (t ^ m / (m.factorial : K))) ∧
      ∀ hc : Continuous (fun y : ℤ_[p] ↦ Padic.exp (f y * t)),
        fermionicQIntegral p hp2 q hq ⟨fun y ↦ Padic.exp (f y * t), hc⟩ =
          ∑' m : ℕ, fermionicQIntegral p hp2 q hq (f ^ m) * (t ^ m / (m.factorial : K)) := by
  let g : ℕ → C(ℤ_[p], K) := fun m ↦ (t ^ m / (m.factorial : K)) • (f ^ m)
  have hg_norm : Tendsto (fun m : ℕ ↦ ‖g m‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
      (norm_smul_le _ _).trans <|
        (mul_le_mul (norm_pow_div_factorial_le_expRadius p t m) (norm_pow_le f m)
          (norm_nonneg _) (pow_nonneg (div_nonneg (norm_nonneg t) Padic.expRadius_pos.le) m)
          ).trans_eq (by rw [← mul_pow]; congr 1; ring))
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg t)) Padic.expRadius_pos.le)
        ((div_lt_one Padic.expRadius_pos).mpr ht))
  obtain ⟨_, hsumm_g, hc_g, htsum_g⟩ :=
    PaperLib.PadicInt.fermionicQIntegral_tsum_of_tendsto_norm_zero hp2 hq hg_norm
  have hexp_eq : (fun y : ℤ_[p] ↦ ∑' m : ℕ, g m y) = fun y ↦ Padic.exp (f y * t) := by
    ext y; rw [Padic.exp_def]; refine tsum_congr fun m ↦ ?_
    simp only [g, smul_apply, FunLike.coe_pow, Pi.pow_apply, smul_eq_mul,
      mul_pow, div_eq_mul_inv]
    ring
  have hterm : ∀ m : ℕ, fermionicQIntegral p hp2 q hq (g m) =
      fermionicQIntegral p hp2 q hq (f ^ m) * (t ^ m / (m.factorial : K)) := fun m ↦ by
    simp only [g, map_smul, smul_eq_mul, mul_comm]
  refine ⟨hexp_eq ▸ hc_g, hsumm_g.congr hterm, fun hc ↦ ?_⟩
  rw [show (⟨fun y ↦ Padic.exp (f y * t), hc⟩ : C(ℤ_[p], K)) = ⟨fun y ↦ ∑' m, g m y, hc_g⟩ from
    ContinuousMap.ext fun y ↦ (congrFun hexp_eq y).symm, htsum_g]
  exact tsum_congr hterm

/-- Ultrametric boundedness of the fermionic exponential moment generating series
`∑ m, I_{-q}(f^m) * (m!)⁻¹ * X ^ m` at radius `r ≥ 0` whenever `‖f‖ * r ≤ Padic.expRadius p`. -/
theorem isBoundedPadic_fermionicQIntegral_pow (hp2 : p ≠ 2) [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], K)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ‖f‖ * r ≤ Padic.expRadius p) :
    PowerSeries.IsBoundedPadic r
      (PowerSeries.mk fun m : ℕ ↦ fermionicQIntegral p hp2 q hq (f ^ m) * (m.factorial : K)⁻¹) := by
  rw [PowerSeries.isBoundedPadic_def]; refine ⟨1, zero_le_one, fun m ↦ ?_⟩
  rw [PowerSeries.coeff_mk, norm_mul]
  have hint : ‖fermionicQIntegral p hp2 q hq (f ^ m)‖ ≤ ‖f‖ ^ m :=
    (norm_fermionicQIntegral_le hp2 hq (f ^ m)).trans (norm_pow_le f m)
  calc ‖fermionicQIntegral p hp2 q hq (f ^ m)‖ * ‖(m.factorial : K)⁻¹‖ * r ^ m
    _ ≤ ‖f‖ ^ m * ‖(m.factorial : K)⁻¹‖ * r ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hint (norm_nonneg _)) (pow_nonneg hr0 m)
    _ = ‖(m.factorial : K)⁻¹‖ * (‖f‖ * r) ^ m := by rw [mul_pow]; ring
    _ ≤ ‖(m.factorial : K)⁻¹‖ * Padic.expRadius p ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg f) hr0) hr m) (norm_nonneg _)
    _ ≤ 1 := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m

end TermwiseAndExpMoments

end PadicInt

/-! ### 2. Carlitz-type $q$-Euler numbers $\mathcal{E}_{n, q}$ and polynomials
$\mathcal{E}_{n, q}(x)$ -/

namespace Padic

section QEulerDefs

variable {K : Type*} [Field K]

/-- Carlitz's $q$-Euler numbers $\mathcal{E}_{n, q}$ in a field `K`, defined recursively by
$\mathcal{E}_{0, q} = 1$ and
$\mathcal{E}_{n+1, q} = -\frac{q \sum_{i=0}^n \binom{n+1}{i} q^i \mathcal{E}_{i, q}}
{1 + q^{n+2}}$. -/
@[expose] noncomputable def qEuler (q : K) : ℕ → K
  | 0 => 1
  | n + 1 => -(q * ∑ i : Fin (n + 1),
      have : i.val < n + 1 := i.isLt
      ((n + 1).choose i.val : K) * q ^ i.val * qEuler q i.val) / (1 + q ^ (n + 2))
termination_by m => m

/-- Recursive unfolding of `Padic.qEuler` over `Finset.range`. -/
theorem qEuler_def (q : K) (n : ℕ) : qEuler q n =
    match n with
    | 0 => 1
    | k + 1 => -(q * ∑ i ∈ Finset.range (k + 1),
        ((k + 1).choose i : K) * q ^ i * qEuler q i) / (1 + q ^ (k + 2)) := by
  cases n with
  | zero => rw [qEuler]
  | succ k => rw [qEuler]; dsimp only; rw [← Fin.sum_univ_eq_sum_range]

/-- Zeroth Carlitz $q$-Euler number $\mathcal{E}_{0, q} = 1$. -/
@[simp, grind =] theorem qEuler_zero (q : K) : qEuler q 0 = 1 := by rw [qEuler]

/-- First Carlitz $q$-Euler number $\mathcal{E}_{1, q} = -q / (1 + q ^ 2)$ when `1 + q ^ 2 ≠ 0`. -/
theorem qEuler_one_right {q : K} (hq : 1 + q ^ 2 ≠ 0) : qEuler q 1 = -q / (1 + q ^ 2) := by
  rw [eq_div_iff hq, show (1 : ℕ) = 0 + 1 from rfl, qEuler_def]
  simp [div_mul_cancel₀ _ hq]

/-- Specialization $\mathcal{E}_{n, 1} = E_n(0)$ at $q = 1$ in any `ℚ`-algebra field `K`. -/
@[simp, grind =] theorem qEuler_one_left [Algebra ℚ K] (n : ℕ) :
    qEuler (1 : K) n = algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [Polynomial.euler_zero]
    | succ k =>
      have h2 : (2 : K) ≠ 0 := by norm_num
      have hsh := Polynomial.aeval_euler_add_one_add (R := K) (k + 1) 0
      rw [zero_add, zero_pow (Nat.succ_ne_zero k), mul_zero] at hsh
      have happ := Polynomial.aeval_euler_add (R := K) (k + 1) 0 1
      rw [zero_add, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at happ
      simp only [one_pow, one_mul, mul_one] at happ
      have ha0 : ∀ m, Polynomial.aeval (0 : K) (Polynomial.euler m) =
          algebraMap ℚ K ((Polynomial.euler m).eval 0) := fun m ↦ by
        rw [← map_zero (algebraMap ℚ K), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      have hsum : ∑ i ∈ Finset.range (k + 1), ((k + 1).choose i : K) * qEuler (1 : K) i =
          ∑ i ∈ Finset.range (k + 1),
            ((k + 1).choose i : K) * Polynomial.aeval (0 : K) (Polynomial.euler i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), ha0 i]
      rw [qEuler_def]; dsimp only
      simp only [one_mul, one_pow, mul_one, one_add_one_eq_two]
      rw [hsum, ← ha0 (k + 1), div_eq_iff h2]
      rw [happ] at hsh; linear_combination -hsh

/-- Carlitz's $q$-Euler umbral recurrence: for `n = 0` or `1 + q ^ (n + 1) ≠ 0`,
`q * ∑ i ≤ n, (n.choose i) * q ^ i * qEuler q i + qEuler q n = if n = 0 then [2]_q else 0`. -/
theorem qEuler_umbral {q : K} {n : ℕ} (hq : n = 0 ∨ 1 + q ^ (n + 1) ≠ 0) :
    q * (∑ i ∈ Finset.range (n + 1), (n.choose i : K) * q ^ i * qEuler q i) + qEuler q n =
      if n = 0 then QAnalogue.qInt q 2 else 0 := by
  cases n with
  | zero =>
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    ring
  | succ k =>
    have hqk : 1 + q ^ (k + 2) ≠ 0 := hq.resolve_left (Nat.succ_ne_zero k)
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, mul_add, ← mul_assoc,
      ← pow_succ', qEuler_def]; dsimp only
    field_simp [hqk]; ring

/-- Uniqueness of Carlitz's $q$-Euler numbers whenever `1 + q ^ (k + 1) ≠ 0` for all `k ≥ 1`. -/
theorem qEuler_unique {q : K} (hq : ∀ k : ℕ, 1 ≤ k → 1 + q ^ (k + 1) ≠ 0) {b : ℕ → K}
    (hb0 : b 0 = 1) (humb : ∀ k : ℕ, 1 ≤ k →
      q * (∑ i ∈ Finset.range (k + 1), (k.choose i : K) * q ^ i * b i) + b k = 0) (n : ℕ) :
    b n = qEuler q n := by
  refine Nat.strong_induction_on n fun k ih ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hb0]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have h1 := humb k hk
  have h2 := qEuler_umbral (K := K) (n := k) (Or.inr (hq k hk))
  simp only [hk0, ↓reduceIte] at h2
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h1 h2
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]] at h1
  have hdiff : (1 + q ^ (k + 1)) * (b k - qEuler q k) = 0 := by
    linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hq k hk))

end QEulerDefs

section QEulerPolyDefs

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- Carlitz's $q$-Euler polynomial $\mathcal{E}_{n, q}(x) = \sum_{l=0}^n \binom{n}{l} (q^x)^l
\mathcal{E}_{l, q} [x]_q^{n-l}$. -/
@[expose] noncomputable def qEulerPoly (q : K) (n : ℕ) (x : K) : K :=
  ∑ l ∈ Finset.range (n + 1),
    (n.choose l : K) * qPow q x ^ l * qEuler q l * qBracket q x ^ (n - l)

/-- Definitional unfolding of `Padic.qEulerPoly`. -/
theorem qEulerPoly_def (q : K) (n : ℕ) (x : K) : qEulerPoly q n x =
    ∑ l ∈ Finset.range (n + 1),
      (n.choose l : K) * qPow q x ^ l * qEuler q l * qBracket q x ^ (n - l) := rfl

/-- Degree-zero Carlitz $q$-Euler polynomial $\mathcal{E}_{0, q}(x) = 1$. -/
@[simp, grind =] theorem qEulerPoly_zero_deg (q : K) (x : K) : qEulerPoly q 0 x = 1 := by
  simp [qEulerPoly_def]

/-- Evaluation at zero $\mathcal{E}_{n, q}(0) = \mathcal{E}_{n, q}$. -/
@[simp, grind =] theorem qEulerPoly_zero_arg (q : K) (n : ℕ) :
    qEulerPoly q n 0 = qEuler q n := by
  rw [qEulerPoly_def, Finset.sum_eq_single n]
  · simp
  · intro l hl _
    rw [qBracket_zero_right, zero_pow (Nat.sub_ne_zero_of_lt (by
      have := Finset.mem_range.mp hl; omega)), mul_zero]
  · simp

/-- At $q = 1$, `Padic.qEulerPoly` agrees with the classical Euler polynomial $E_n(x)$. -/
@[simp, grind =] theorem qEulerPoly_one_q [Algebra ℚ K] (n : ℕ) (x : K) :
    qEulerPoly (1 : K) n x = Polynomial.aeval x (Polynomial.euler n) := by
  have happ := Polynomial.aeval_euler_add n (0 : K) x
  rw [zero_add] at happ
  rw [qEulerPoly_def, happ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [qPow_one_left, one_pow, mul_one, qEuler_one_left, qBracket_one_left,
    ← map_zero (algebraMap ℚ K), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- Degree-one Carlitz $q$-Euler polynomial $\mathcal{E}_{1, q}(x) = [x]_q - q \cdot q^x / (1 +
q^2)$ when `1 + q ^ 2 ≠ 0`. -/
theorem qEulerPoly_one_deg {q : K} (hq : 1 + q ^ 2 ≠ 0) (x : K) :
    qEulerPoly q 1 x = qBracket q x - q * qPow q x / (1 + q ^ 2) := by
  rw [qEulerPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, qEuler_zero, Nat.sub_zero,
    pow_one, one_mul, Nat.choose_self, Nat.sub_self, qEuler_one_right hq]
  ring

end QEulerPolyDefs

section QEulerPolyAnalytic

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Power-scaling expansion
$\mathcal{E}_{n, q}(x) = \sum_{l=0}^n \binom{n}{l} q^{l x} \mathcal{E}_{l, q} [x]_q^{n-l}$ inside
`expRadius p`. -/
theorem qEulerPoly_eq_sum_qPow_mul {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) :
    qEulerPoly q n x = ∑ l ∈ Finset.range (n + 1),
      (n.choose l : K) * qPow q ((l : K) * x) * qEuler q l * qBracket q x ^ (n - l) := by
  rw [qEulerPoly_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [qPow_natCast_mul hq hx l]

/-- Continuity of `y ↦ qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n` on `ℤ_[p]`. -/
@[continuity, fun_prop]
theorem continuous_qBracket_add_coe_pow {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) :
    Continuous (fun y : ℤ_[p] ↦ qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) := by
  have hc : Continuous (fun y : ℤ_[p] ↦ qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
    simpa only [one_mul] using
      (contDiffOne_qBracket_affine (p := p) (z := x) (c := 1) hq hx (by simp)).continuous
  exact hc.pow n

end QEulerPolyAnalytic

end Padic

/-! ### 3. Fermionic $q$-integral moment formulas, shift laws, and $3$-adic witnesses -/

namespace PadicInt

section QEulerIntegral

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- On the entire open unit ball `‖q - 1‖ < 1`, the fermionic $q$-integral of `padicQBracket p q
hq ^ n` equals `Padic.qEuler q n`. -/
theorem fermionicQIntegral_padicQBracket_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    fermionicQIntegral p hp2 q hq (padicQBracket p q hq ^ n) = Padic.qEuler q n := by
  let B : C(ℤ_[p], K) := padicQBracket p q hq
  refine (Padic.qEuler_unique (b := fun r ↦ fermionicQIntegral p hp2 q hq (B ^ r))
    (fun k _ ↦ one_add_pow_ne_zero hp2 hq (k + 1))
    (by
      rw [pow_zero, show (1 : C(ℤ_[p], K)) = ContinuousMap.const ℤ_[p] (1 : K) from rfl,
        fermionicQIntegral_const])
    (fun k hk ↦ ?_) n)
  have hsh := fermionicQIntegral_shift_eq hp2 hq (B ^ k)
  rw [show (B ^ k) 0 = 0 by simp [B, zero_pow (by omega : k ≠ 0)], smul_zero] at hsh
  have hbinom : (B ^ k).comp ⟨fun y ↦ y + 1, by fun_prop⟩ =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : K) * q ^ i) • B ^ i := by
    ext y
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, FunLike.coe_pow,
      Pi.pow_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [show B (y + 1) = 1 + q * B y by simpa only [B] using padicQBracket_succ q hq y,
      add_comm (1 : K), add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  rw [hbinom, map_sum] at hsh
  simp only [map_smul, smul_eq_mul] at hsh
  rw [← hsh]

/-- Kim's fermionic $q$-integral representation
$\int_{\mathbb{Z}_p} [y]_q^n\,\mathrm{d}\mu_{-q}(y) = \mathcal{E}_{n, q}$ on
`‖1 - q‖ < Padic.expRadius p`. -/
theorem fermionicQIntegral_qBracket_pow (hp2 : p ≠ 2) {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) :
    fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)
        ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (by simp_rw [Padic.qBracket_eq_padicQBracket hq]; exact (padicQBracket p q
            (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)).continuous.pow n)⟩ =
      Padic.qEuler q n := by
  have hq1 : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  refine Eq.trans (congrArg (fermionicQIntegral p hp2 q hq1) (ContinuousMap.ext fun y ↦ ?_))
    (fermionicQIntegral_padicQBracket_pow hp2 hq1 n)
  simp only [ContinuousMap.coe_mk, FunLike.coe_pow, Pi.pow_apply,
    Padic.qBracket_eq_padicQBracket hq y]

/-- Kim's fermionic $q$-integral representation
$\int_{\mathbb{Z}_p} [x + y]_q^n\,\mathrm{d}\mu_{-q}(y) = \mathcal{E}_{n, q}(x)$ for
`‖1 - q‖ < Padic.expRadius p` and `‖x‖ * ‖1 - q‖ < Padic.expRadius p`. -/
theorem fermionicQIntegral_qBracket_add_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) :
    fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)
        ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          Padic.continuous_qBracket_add_coe_pow hq hx n⟩ =
      Padic.qEulerPoly q n x := by
  have hq1 : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  let B : C(ℤ_[p], K) := padicQBracket p q hq1
  have hy_lt : ∀ y : ℤ_[p], ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ * ‖1 - q‖ < Padic.expRadius p :=
    fun y ↦ (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y)).trans_lt hq
  have hexp :
      (⟨fun y : ℤ_[p] ↦ Padic.qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          Padic.continuous_qBracket_add_coe_pow hq hx n⟩ : C(ℤ_[p], K)) =
        ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : K) * Padic.qPow q x ^ l * Padic.qBracket q x ^ (n - l)) • B ^ l := by
    ext y
    simp only [ContinuousMap.coe_mk, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, FunLike.coe_pow, Pi.pow_apply, smul_eq_mul]
    rw [Padic.qBracket_add hq hx (hy_lt y), Padic.qBracket_eq_padicQBracket hq y,
      add_comm (Padic.qBracket q x), add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [B]; rw [mul_pow]; ring
  rw [hexp, map_sum, Padic.qEulerPoly_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicQIntegral_padicQBracket_pow hp2 hq1 l]; ring

/-- Symmetric form $\int_{\mathbb{Z}_p} [y + x]_q^n\,\mathrm{d}\mu_{-q}(y) =
\mathcal{E}_{n, q}(x)$. -/
theorem fermionicQIntegral_qBracket_coe_add_pow (hp2 : p ≠ 2) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) :
    fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)
        ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]) + x) ^ n,
          by simpa only [add_comm _ x] using Padic.continuous_qBracket_add_coe_pow hq hx n⟩ =
      Padic.qEulerPoly q n x := by
  have hq1 : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  refine Eq.trans (congrArg (fermionicQIntegral p hp2 q hq1) (ContinuousMap.ext fun y ↦ ?_))
    (fermionicQIntegral_qBracket_add_pow hp2 hq hx n)
  simp only [ContinuousMap.coe_mk, add_comm]

/-- Fermionic $q$-Euler shift equation
$q I_{-q}([y + 1]_q^n) + I_{-q}([y]_q^n) = [2]_q \delta_{n, 0}$ for all $n \in \mathbb{N}$ and
$\lVert 1 - q \rVert < r_p$. -/
theorem fermionicQIntegral_qBracket_add_one_pow_add (hp2 : p ≠ 2) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (n : ℕ) :
    q * fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)
        ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K ((y + 1 : ℤ_[p]) : ℚ_[p])) ^ n,
          (by simp_rw [Padic.qBracket_eq_padicQBracket hq]; exact ((padicQBracket p q
            (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)).continuous.comp
            (continuous_id.add continuous_const)).pow n)⟩ +
      fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)
        ⟨fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (by simp_rw [Padic.qBracket_eq_padicQBracket hq]; exact (padicQBracket p q
            (by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one)).continuous.pow n)⟩ =
      if n = 0 then QAnalogue.qInt q 2 else 0 := by
  have hq1 : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  let B : C(ℤ_[p], K) := padicQBracket p q hq1
  calc q * fermionicQIntegral p hp2 q hq1 _ + fermionicQIntegral p hp2 q hq1 _
    _ = q • fermionicQIntegral p hp2 q hq1 ((B ^ n).comp ⟨fun y ↦ y + 1, by fun_prop⟩) +
        fermionicQIntegral p hp2 q hq1 (B ^ n) := by
      rw [smul_eq_mul]; congr 1
      · congr 2; exact ContinuousMap.ext fun y ↦ by
          simp only [B, ContinuousMap.coe_mk, ContinuousMap.comp_apply, FunLike.coe_pow,
            Pi.pow_apply, Padic.qBracket_eq_padicQBracket hq]
      · congr 1; exact ContinuousMap.ext fun y ↦ by
          simp only [B, ContinuousMap.coe_mk, FunLike.coe_pow, Pi.pow_apply,
            Padic.qBracket_eq_padicQBracket hq]
    _ = (1 + q) • (B ^ n) 0 := fermionicQIntegral_shift_eq hp2 hq1 (B ^ n)
    _ = if n = 0 then QAnalogue.qInt q 2 else 0 := by
      simp only [FunLike.coe_pow, Pi.pow_apply, B, padicQBracket_zero, smul_eq_mul]
      cases n with
      | zero =>
        simp only [pow_zero, mul_one, ↓reduceIte, QAnalogue.qInt_def, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, pow_one]
      | succ k => simp

end QEulerIntegral
end PadicInt

namespace Padic
section QEulerShiftAndWitness

private lemma two_ne_zero_of_normedAlgebra {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] : (2 : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  norm_num

private lemma one_add_pow_ne_zero_of_lt_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) : 1 + q ^ m ≠ 0 := by
  have h2_le : expRadius p ≤ ‖(2 : K)‖ := by
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [show (2 : K) = ((2 : ℕ) : K) by norm_num,
        TauCeti.norm_natCast_eq_norm_padic (p := 2) 2, expRadius_two, Padic.norm_p]
      norm_num
    · rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact expRadius_lt_one.le
  have hlt : ‖1 - q ^ m‖ < ‖(2 : K)‖ := (norm_one_sub_pow_lt_expRadius hq m).trans_le h2_le
  have hnorm : ‖1 + q ^ m‖ = ‖(2 : K)‖ := by
    rw [show 1 + q ^ m = (2 : K) + (-(1 - q ^ m)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa only [norm_neg] using hlt.ne'),
      max_eq_left (by simpa only [norm_neg] using hlt.le)]
  exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr (two_ne_zero_of_normedAlgebra (p := p)))

/-- Shift law `q * qEulerPoly q n 1 + qEuler q n = if n = 0 then QAnalogue.qInt q 2 else 0`
inside `expRadius p` (for all primes `p`). -/
theorem mul_qEulerPoly_one_add_qEuler {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) (n : ℕ) :
    q * qEulerPoly q n 1 + qEuler q n = if n = 0 then QAnalogue.qInt q 2 else 0 := by
  have hpoly : qEulerPoly q n 1 =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * q ^ l * qEuler q l := by
    rw [qEulerPoly_def]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [qPow_one_right hq, qBracket_one_right hq, one_pow, mul_one]
  rw [hpoly]
  exact qEuler_umbral (Or.inr (one_add_pow_ne_zero_of_lt_expRadius (p := p) hq (n + 1)))

private lemma norm_three_padicComplex : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
    (by simpa using Padic.norm_p (p := 3))

private lemma norm_one_sub_four_padicComplex_three : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, norm_three_padicComplex]
  exact inv_lt_expRadius (p := 3) (by decide)

/-- Non-degenerate $3$-adic witness on `ℂ_[3]` at `q = 4`: `qEulerPoly 4 1 1 = 1 / 17` and
`qEuler 4 1 = -4 / 17`. -/
theorem qEulerPoly_padicComplex_three_four :
    qEulerPoly (4 : ℂ_[3]) 1 1 = 1 / 17 ∧ qEuler (4 : ℂ_[3]) 1 = -4 / 17 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h17 : (1 : ℂ_[3]) + 4 ^ 2 ≠ 0 := by norm_num
  refine ⟨?_, by rw [qEuler_one_right h17]; norm_num⟩
  rw [qEulerPoly_one_deg h17, qBracket_one_right (p := 3) norm_one_sub_four_padicComplex_three,
    qPow_one_right (p := 3) norm_one_sub_four_padicComplex_three]
  norm_num

end QEulerShiftAndWitness
end Padic

namespace PadicInt
section QEulerWitnesses

private lemma norm_four_sub_one_padicComplex_three : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℂ_[3]) - 1 = (3 : ℂ_[3]) by norm_num, Padic.norm_three_padicComplex]; norm_num

/-- Positive `ℂ_[3]` odd-modulus distribution witness at `q = 4`, `d = 3` (where `3 ∣ d`):
evaluating both sides of `fermionicQIntegral_distribution_odd` on `padicQBracket 3 4` gives
`-4 / 17`. -/
theorem fermionicQIntegral_distribution_three_padicComplex_three_four :
    ∃ (hq : ‖(4 : ℂ_[3]) - 1‖ < 1) (hq3 : ‖(4 : ℂ_[3]) ^ 3 - 1‖ < 1),
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq (padicQBracket 3 (4 : ℂ_[3]) hq) =
        -4 / 17 ∧
      ((1 + (4 : ℂ_[3])) / (1 + (4 : ℂ_[3]) ^ 3)) • ∑ a ∈ Finset.range 3,
          (-(4 : ℂ_[3])) ^ a • fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ 3) hq3
            ((padicQBracket 3 (4 : ℂ_[3]) hq).comp
              ⟨fun x ↦ (a : ℤ_[3]) + (3 : ℤ_[3]) * x, by fun_prop⟩) = -4 / 17 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(4 : ℂ_[3]) - 1‖ < 1 := norm_four_sub_one_padicComplex_three
  have hq3 : ‖(4 : ℂ_[3]) ^ 3 - 1‖ < 1 := norm_pow_sub_one_lt_one hq 3
  have hval : fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq (padicQBracket 3 (4 : ℂ_[3]) hq) =
      -4 / 17 := by
    rw [fermionicQIntegral_padicQBracket (p := 3) (by decide) hq hq]; norm_num
  have hdist := fermionicQIntegral_distribution_odd (p := 3) (by decide) hq (d := 3) (by decide)
    (hqd := hq3) (padicQBracket 3 (4 : ℂ_[3]) hq)
  exact ⟨hq, hq3, hval, by simpa only [Nat.cast_ofNat, ← hval] using hdist.symm⟩

/-- Sharpness witness in `ℂ_[3]` at `q = 4`, `d = 2`: on `ContinuousMap.const ℤ_[3] (1 : ℂ_[3])`,
the LHS equals `1` while the RHS equals `-15 / 17 ≠ 1`. -/
theorem not_fermionicQIntegral_distribution_two_padicComplex_three_four :
    let c1 : C(ℤ_[3], ℂ_[3]) := ContinuousMap.const ℤ_[3] (1 : ℂ_[3])
    ∃ (hq : ‖(4 : ℂ_[3]) - 1‖ < 1) (hq2 : ‖(4 : ℂ_[3]) ^ 2 - 1‖ < 1),
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq c1 = 1 ∧
      ((1 + (4 : ℂ_[3])) / (1 + (4 : ℂ_[3]) ^ 2)) • ∑ a ∈ Finset.range 2,
          (-(4 : ℂ_[3])) ^ a • fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ 2) hq2
            (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) = -15 / 17 ∧
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq c1 ≠
        ((1 + (4 : ℂ_[3])) / (1 + (4 : ℂ_[3]) ^ 2)) • ∑ a ∈ Finset.range 2,
          (-(4 : ℂ_[3])) ^ a • fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ 2) hq2
            (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(4 : ℂ_[3]) - 1‖ < 1 := norm_four_sub_one_padicComplex_three
  have hq2 : ‖(4 : ℂ_[3]) ^ 2 - 1‖ < 1 := norm_pow_sub_one_lt_one hq 2
  have hcomp : ∀ a : ℕ, (ContinuousMap.const ℤ_[3] (1 : ℂ_[3])).comp
      ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩ =
      ContinuousMap.const ℤ_[3] (1 : ℂ_[3]) := fun _ ↦ by ext; rfl
  refine ⟨hq, hq2, fermionicQIntegral_const (by decide) hq 1, ?_, ?_⟩
  · simp only [hcomp, fermionicQIntegral_const, smul_eq_mul, mul_one, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num
  · simpa only [Nat.cast_ofNat] using
      not_fermionicQIntegral_distribution_even (p := 3) (K := ℂ_[3]) (by decide) hq (d := 2)
        ⟨1, rfl⟩ (hqd := hq2)

end QEulerWitnesses

end PadicInt
