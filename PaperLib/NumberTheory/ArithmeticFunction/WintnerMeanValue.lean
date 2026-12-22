module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Group

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Wintner's Mean-Value Theorem and Discrete Partial Summation

This module develops `ArithmeticFunction.HasMeanValue` for complex-valued arithmetic functions,
discrete partial summation for mean values, and Wintner's mean-value theorem (Schwarz–Spilker
Corollary 2.3) under standard Lean axioms.

## Main declarations

- `ArithmeticFunction.HasMeanValue`, `ArithmeticFunction.hasMeanValue_def`,
  `ArithmeticFunction.hasMeanValue_iff`: asymptotic mean value $M \in \mathbb{C}$ of `f : ℕ → ℂ`,
  with uniqueness, positivity-congruence, linearity, natural-number limit, and real specialization.
- `ArithmeticFunction.HasMeanValue.tendsto_sum_mul_div_sq`,
  `ArithmeticFunction.HasMeanValue.tendsto_sum_mul_div_sq_nat`: discrete partial summation showing
  $\frac{1}{x^2} \sum_{1 \le n \le x} n a(n) \to M / 2$ whenever $a$ has mean value $M$.
- `ArithmeticFunction.IsMultiplicative.summable_dirichletEulerTerms`: absolute convergence of
  $\sum_{n=1}^\infty (f * \mu)(n) / n$ under Wintner's two prime-sum conditions.
- `ArithmeticFunction.IsMultiplicative.hasMeanValue_tsum_moebius_div`,
  `ArithmeticFunction.IsMultiplicative.hasMeanValue_eulerProduct`,
  `ArithmeticFunction.IsMultiplicative.hasMeanValue_eulerProduct_hasProd`,
  `ArithmeticFunction.IsMultiplicative.hasMeanValue_eulerProduct_tendsto_primesBelow`:
  Wintner's mean-value theorem establishing convergence of the Euler product
  $\prod_p (1 + (f(p) - 1)/p + \sum_{k \ge 0} (f(p^{k+2}) - f(p^{k+1})) / p^{k+2})$ to the
  asymptotic mean value of a multiplicative function $f : \mathbb{N} \to \mathbb{C}$.
- `ArithmeticFunction.hasMeanValue_one`, `ArithmeticFunction.hasMeanValue_squarefreeIndicator`,
  `ArithmeticFunction.tendsto_sum_mul_squarefreeIndicator_div_sq`: positive witnesses including
  the asymptotic density $6 / \pi^2$ of squarefree integers and weighted sum $3 / \pi^2$.
- `ArithmeticFunction.isMultiplicative_pow_I`, `ArithmeticFunction.summable_pow_I_prime_pow_ge_two`,
  `ArithmeticFunction.not_summable_pow_I_sub_one_div`,
  `ArithmeticFunction.not_exists_hasMeanValue_pow_I`,
  `ArithmeticFunction.exists_isMultiplicative_summable_prime_not_hasMeanValue`: sharpness witnesses
  establishing necessity and independence of both prime-sum hypotheses.

## References

* Mizan R. Khan, Riaz R. Khan, *To count clean triangles we count on $imph(n)$*,
  arXiv:2012.11081 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

section MeanValue

/-- An arithmetic sequence `f : ℕ → ℂ` has asymptotic mean value `M : ℂ` if
`(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x : ℂ)` converges to `M` as `x → ∞` along `ℝ`. -/
def HasMeanValue (f : ℕ → ℂ) (M : ℂ) : Prop :=
  Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x : ℂ)) atTop (𝓝 M)

/-- Definitional expansion of `ArithmeticFunction.HasMeanValue`. -/
theorem hasMeanValue_def (f : ℕ → ℂ) (M : ℂ) :
    HasMeanValue f M =
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x : ℂ)) atTop (𝓝 M) := by rfl

/-- Unfolding characterization of `ArithmeticFunction.HasMeanValue`. -/
@[simp, grind =]
theorem hasMeanValue_iff (f : ℕ → ℂ) (M : ℂ) :
    HasMeanValue f M ↔
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x : ℂ)) atTop (𝓝 M) := by
  exact Iff.rfl

/-- Asymptotic mean values are unique. -/
theorem HasMeanValue.unique {f : ℕ → ℂ} {M₁ M₂ : ℂ}
    (h₁ : HasMeanValue f M₁) (h₂ : HasMeanValue f M₂) : M₁ = M₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Congruence of `HasMeanValue` when two sequences agree on positive integers. -/
theorem HasMeanValue.congr_of_pos {f g : ℕ → ℂ} {M : ℂ}
    (hfg : ∀ n : ℕ, 1 ≤ n → f n = g n) (hf : HasMeanValue f M) : HasMeanValue g M := by
  rw [hasMeanValue_def] at hf ⊢
  exact hf.congr fun x ↦ by
    congr 1; exact Finset.sum_congr rfl fun n hn ↦ hfg n (Finset.mem_Icc.mp hn).1

/-- Equivalence of `HasMeanValue` for sequences agreeing on all positive integers. -/
theorem hasMeanValue_congr_of_pos {f g : ℕ → ℂ} {M : ℂ}
    (hfg : ∀ n : ℕ, 1 ≤ n → f n = g n) : HasMeanValue f M ↔ HasMeanValue g M :=
  ⟨HasMeanValue.congr_of_pos hfg, HasMeanValue.congr_of_pos fun n hn ↦ (hfg n hn).symm⟩

/-- The zero sequence has asymptotic mean value `0`. -/
theorem hasMeanValue_zero : HasMeanValue (fun _ ↦ (0 : ℂ)) 0 := by rw [hasMeanValue_def]; simp

private lemma tendsto_nat_floor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
  Filter.tendsto_atTop.mpr fun n ↦ (eventually_ge_atTop (n : ℝ)).mono fun _ hx ↦ Nat.le_floor hx

/-- The constant sequence `1` has asymptotic mean value `1`. -/
theorem hasMeanValue_one : HasMeanValue (fun _ ↦ (1 : ℂ)) 1 := by
  rw [hasMeanValue_def]
  have hc : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ : ℂ) / (x : ℂ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_nat_floor_div_atTop (R := ℝ))
  refine hc.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x _ ↦ ?_)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul, mul_one]

/-- Scaling an arithmetic sequence by `c : ℂ` scales its mean value by `c`. -/
theorem HasMeanValue.const_mul {f : ℕ → ℂ} {M : ℂ} (hf : HasMeanValue f M) (c : ℂ) :
    HasMeanValue (fun n ↦ c * f n) (c * M) := by
  rw [hasMeanValue_def] at hf ⊢
  exact (hf.const_mul c).congr fun x ↦ by rw [← Finset.mul_sum, mul_div_assoc]

/-- Sum of two sequences with mean values has the sum of their mean values. -/
theorem HasMeanValue.add {f g : ℕ → ℂ} {M N : ℂ}
    (hf : HasMeanValue f M) (hg : HasMeanValue g N) :
    HasMeanValue (fun n ↦ f n + g n) (M + N) := by
  rw [hasMeanValue_def] at hf hg ⊢
  exact (hf.add hg).congr fun x ↦ by rw [Finset.sum_add_distrib, add_div]

/-- Negation of a sequence with mean value `M` has mean value `-M`. -/
theorem HasMeanValue.neg {f : ℕ → ℂ} {M : ℂ} (hf : HasMeanValue f M) :
    HasMeanValue (fun n ↦ -f n) (-M) := by simpa using hf.const_mul (-1)

/-- Difference of two sequences with mean values has the difference of their mean values. -/
theorem HasMeanValue.sub {f g : ℕ → ℂ} {M N : ℂ}
    (hf : HasMeanValue f M) (hg : HasMeanValue g N) :
    HasMeanValue (fun n ↦ f n - g n) (M - N) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Restricting the continuous limit in `HasMeanValue` to natural numbers `N → ∞`. -/
theorem HasMeanValue.tendsto_nat {f : ℕ → ℂ} {M : ℂ} (hf : HasMeanValue f M) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)) atTop (𝓝 M) := by
  simpa only [Function.comp_def, Nat.floor_natCast, Complex.ofReal_natCast] using
    hf.comp tendsto_natCast_atTop_atTop

/-- Real-valued characterization of `HasMeanValue` for sequences `ℕ → ℝ`. -/
theorem hasMeanValue_ofReal_iff {f : ℕ → ℝ} {M : ℝ} :
    HasMeanValue (fun n ↦ (f n : ℂ)) (M : ℂ) ↔
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x) atTop (𝓝 M) := by
  rw [hasMeanValue_def, show (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n : ℂ)) / (x : ℂ)) =
      fun x : ℝ ↦ (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x : ℝ) : ℂ) from
    funext fun _ ↦ by simp [Complex.ofReal_div, Complex.ofReal_sum]]
  exact ⟨fun h ↦ by simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (M : ℂ)).comp h,
    fun h ↦ by simpa only [Function.comp_def] using (Complex.continuous_ofReal.tendsto M).comp h⟩

end MeanValue

section PartialSummation

private lemma sum_Icc_mul_eq_sub_sum_range (a : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℂ) * a n =
      (N : ℂ) * (∑ n ∈ Finset.Icc 1 N, a n) -
        ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 n, a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_range_succ, h1, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
    push_cast; ring

private lemma sum_range_partialSum_div_sq_tendsto {a : ℕ → ℂ} {M : ℂ} (ha : HasMeanValue a M) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 n, a k) / (N : ℂ) ^ 2)
      atTop (𝓝 (M / 2)) := by
  let A : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 k, a j
  have hb_mono : StrictMono (fun n : ℕ ↦ (n : ℝ) ^ 2) := fun m n hmn ↦
    pow_lt_pow_left₀ (Nat.cast_lt.mpr hmn) (Nat.cast_nonneg m) two_ne_zero
  have hb_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hwt : Tendsto (fun n : ℕ ↦ (((n : ℝ) / (2 * (n : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (1 / (2 : ℂ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 2) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 + 1 / (n : ℝ))) atTop (𝓝 (1 / 2)) :=
      tendsto_const_nhds.div h0 two_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) :=
      h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (2 : ℝ) * n + 1 ≠ 0 := by positivity
        field_simp [hn0, hd0])
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp h2
  have hstep : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)⁻¹ • (A (n + 1) - A n))
      atTop (𝓝 (M / 2)) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((∑ j ∈ Finset.Icc 1 n, a j) / (n : ℂ)) *
        (((n : ℝ) / (2 * (n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (M / 2)) := by
      simpa only [mul_one_div] using ha.tendsto_nat.mul hwt
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) = 2 * (n : ℝ) + 1 := by push_cast; ring
    have hA : A (n + 1) - A n = ∑ j ∈ Finset.Icc 1 n, a j := by
      simp only [A, Finset.sum_range_succ, add_sub_cancel_left]
    dsimp only; rw [hA, hdiff, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_natCast, div_mul_div_cancel₀ hn0, div_eq_inv_mul]
  refine (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hstep).congr fun N ↦ ?_
  dsimp only [A]; rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, inv_mul_eq_div]

/-- Discrete partial summation for mean values: if `a : ℕ → ℂ` has mean value `M`, then
`(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) * a n) / (x : ℂ) ^ 2 → M / 2` as `x → ∞`. -/
theorem HasMeanValue.tendsto_sum_mul_div_sq {a : ℕ → ℂ} {M : ℂ} (ha : HasMeanValue a M) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) * a n) / (x : ℂ) ^ 2)
      atTop (𝓝 (M / 2)) := by
  have hfloor_div : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℂ) / (x : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_nat_floor_div_atTop (R := ℝ))
  have hterm2 : Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.range ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 n, a k) / (x : ℂ) ^ 2)
      atTop (𝓝 ((M / 2) * 1 ^ 2)) := by
    refine (((sum_range_partialSum_div_sq_tendsto ha).comp tendsto_nat_floor_atTop).mul
      (hfloor_div.pow 2)).congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hfx : (⌊x⌋₊ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simp only [Function.comp_def]; field_simp [hfx, hx0]
  have hdiff := (hfloor_div.mul ha).sub hterm2
  rw [one_mul, one_pow, mul_one, show M - M / 2 = M / 2 by ring] at hdiff
  exact hdiff.congr fun x ↦ by rw [sum_Icc_mul_eq_sub_sum_range, sub_div]; ring

/-- Natural-number specialization of `ArithmeticFunction.HasMeanValue.tendsto_sum_mul_div_sq`. -/
theorem HasMeanValue.tendsto_sum_mul_div_sq_nat {a : ℕ → ℂ} {M : ℂ} (ha : HasMeanValue a M) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℂ) * a n) / (N : ℂ) ^ 2)
      atTop (𝓝 (M / 2)) := by
  simpa only [Function.comp_def, Nat.floor_natCast, Complex.ofReal_natCast] using
    ha.tendsto_sum_mul_div_sq.comp tendsto_natCast_atTop_atTop

end PartialSummation

section Wintner

private lemma mul_moebius_apply_prime {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : (f * (μ : ArithmeticFunction ℂ)) p = f p - 1 := by
  simp only [ArithmeticFunction.mul_apply, intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ f x * (μ y : ℂ)), hp.divisors,
    Finset.sum_pair hp.one_lt.ne]
  simp [hf.map_one, Nat.div_self hp.pos, moebius_apply_prime hp]; ring

private lemma mul_moebius_apply_prime_pow_succ_succ {f : ArithmeticFunction ℂ}
    {p k : ℕ} (hp : p.Prime) :
    (f * (μ : ArithmeticFunction ℂ)) (p ^ (k + 2)) = f (p ^ (k + 2)) - f (p ^ (k + 1)) := by
  simp only [ArithmeticFunction.mul_apply, intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ f x * (μ y : ℂ)),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]; rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrem : ∑ j ∈ Finset.range (k + 1), f (p ^ j) * (μ (p ^ (k + 2) / p ^ j) : ℂ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.pow_div (by omega : j ≤ k + 2) hp.pos, moebius_apply_prime_pow hp (by omega)]
      simp [show k + 2 - j ≠ 1 by omega]
  have h1 : p ^ (k + 2) / p ^ (k + 1) = p := by
    rw [Nat.pow_div (by omega : k + 1 ≤ k + 2) hp.pos]; simp
  rw [hrem, zero_add, h1, Nat.div_self (pow_pos hp.pos _),
    moebius_apply_prime hp, moebius_apply_one]; push_cast; ring

private lemma summable_prime_pow_div_shift {f : ArithmeticFunction ℂ}
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦ ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    Summable fun pk : Nat.Primes × ℕ ↦ ‖f (pk.1 ^ (pk.2 + 1))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  have hzeta : Summable fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ) ^ 2 :=
    (hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).congr fun p ↦ by simp
  have hk0 : Summable fun p : Nat.Primes ↦ ‖f p‖ / (p : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (hp1.add hzeta)
    have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
    have hnorm : ‖f p‖ ≤ ‖f p - 1‖ + 1 :=
      (congrArg norm (show f p = (f p - 1) + 1 by ring)).trans_le
        ((norm_add_le _ _).trans (by simp))
    have hdiv1 : ‖f p - 1‖ / (p : ℝ) ^ 2 ≤ ‖f p - 1‖ / (p : ℝ) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by nlinarith)
    exact (div_le_div_of_nonneg_right hnorm (by positivity)).trans
      ((add_div _ _ _).le.trans (add_le_add_left hdiv1 _))
  have hksucc : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 3) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨p, k⟩ ↦ ?_) hp2
    have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hp_ge)
  have hprod := (summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hksucc
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun p ↦ (summable_nat_add_iff 1).mp (by simpa only [Nat.add_assoc] using hprod.1 p), ?_⟩
  refine (hk0.add hprod.2).congr fun p ↦ ?_
  have hps : Summable fun k : ℕ ↦ ‖f (p ^ (k + 1))‖ / (p : ℝ) ^ (k + 2) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_assoc] using hprod.1 p)
  rw [hps.tsum_eq_zero_add]; simp

/-- Under Wintner's two prime-sum hypotheses on a multiplicative `f : ArithmeticFunction ℂ`,
the Dirichlet convolution coefficients `(f * μ)(n) / n` are absolutely summable. -/
theorem IsMultiplicative.summable_dirichletEulerTerms {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    Summable fun n : ℕ ↦ ‖(f * (μ : ArithmeticFunction ℂ)) n / (n : ℂ)‖ := by
  let g : ArithmeticFunction ℂ := f * (μ : ArithmeticFunction ℂ)
  have hg : g.IsMultiplicative := hf.mul isMultiplicative_moebius.intCast
  let a : ℕ → ℝ := fun n ↦ ‖g n / (n : ℂ)‖
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a, hg.map_one]
  have hamul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n := fun {m n} hmn ↦ by
    simp only [a, hg.map_mul_of_coprime hmn, Nat.cast_mul]; rw [← div_mul_div_comm, norm_mul]
  have hg_shift : Summable fun pk : Nat.Primes × ℕ ↦ a (pk.1 ^ (pk.2 + 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨p, k⟩ ↦ ?_)
      (hp2.add (summable_prime_pow_div_shift hp1 hp2))
    simp only [a, g, mul_moebius_apply_prime_pow_succ_succ p.prop, norm_div,
      Complex.norm_natCast, Nat.cast_pow]
    rw [← add_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hg_prime : Summable fun p : Nat.Primes ↦ a p := hp1.congr fun p ↦ by
    simp only [a, g, mul_moebius_apply_prime hf p.prop, norm_div, Complex.norm_natCast]
  have hg_slice : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ a (p ^ e) := fun {p} hp ↦
    (summable_nat_add_iff 2).mp (by
      simpa only [Nat.add_assoc] using
        ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hg_shift).1 (⟨p, hp⟩ : Nat.Primes))
  have hg_slice_norm : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ ‖a (p ^ e)‖ := fun {p} hp ↦
    (hg_slice hp).congr fun e ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  let b : Nat.Primes → ℝ := fun p ↦ a p + ∑' k : ℕ, a (p ^ (k + 2))
  have hb_sum : Summable b :=
    hg_prime.add ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hg_shift).2
  refine summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, b p))
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have hprod := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    ha1 hamul hg_slice_norm N
  have hfac : ∀ p ∈ N.primesBelow, ∑' e : ℕ, a (p ^ e) ≤
      Real.exp (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0) := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hsum_e := hg_slice hpp
    have hsum_e1 : Summable fun k : ℕ ↦ a (p ^ (k + 1)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum_e
    rw [hsum_e.tsum_eq_zero_add, pow_zero, ha1, hsum_e1.tsum_eq_zero_add, pow_one, ← add_assoc]
    simp only [hpp, ↓reduceDIte]
    simpa only [b, add_comm (1 : ℝ), add_assoc] using
      Real.add_one_le_exp (a p + ∑' k : ℕ, a (p ^ (k + 2)))
  let embP : {p // p ∈ N.primesBelow} ↪ Nat.Primes :=
    ⟨fun x ↦ ⟨x.val, Nat.prime_of_mem_primesBelow x.property⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩
  have hsmooth_le : ∑' m : N.smoothNumbers, a m ≤ Real.exp (∑' p : Nat.Primes, b p) := by
    rw [hprod.2.tsum_eq]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hfac).trans ?_
    rw [← Real.exp_sum]; gcongr
    calc ∑ p ∈ N.primesBelow, (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0)
        = ∑ x ∈ N.primesBelow.attach, b (embP x) := by
          rw [← Finset.sum_attach]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx : x.val.Prime := Nat.prime_of_mem_primesBelow x.property
          simp only [hx, ↓reduceDIte]; rfl
      _ = ∑ p ∈ N.primesBelow.attach.map embP, b p := (Finset.sum_map _ embP b).symm
      _ ≤ ∑' p : Nat.Primes, b p := hb_sum.sum_le_tsum _ fun _ _ ↦
          add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  let emb : {m // m ∈ (Finset.range N).erase 0} ↪ N.smoothNumbers :=
    ⟨fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1, fun p hp ↦
        (Nat.le_of_mem_primeFactorsList hp).trans_lt
          (Finset.mem_range.mp (Finset.mem_erase.mp x.property).2)⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun z : N.smoothNumbers ↦ z.val) h)⟩
  have hsum_erase : ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := by
    by_cases h0 : 0 ∈ Finset.range N
    · rw [← Finset.add_sum_erase (Finset.range N) a h0, ha0, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]
  have hsmooth_sum : Summable fun m : N.smoothNumbers ↦ a m :=
    hprod.1.congr fun m ↦ Real.norm_of_nonneg (norm_nonneg _)
  calc ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := hsum_erase
    _ = ∑ x ∈ ((Finset.range N).erase 0).attach, (fun z : N.smoothNumbers ↦ a z.val) (emb x) := by
        rw [← Finset.sum_attach]; rfl
    _ = ∑ y ∈ ((Finset.range N).erase 0).attach.map emb, a y.val :=
        (Finset.sum_map _ emb (fun z : N.smoothNumbers ↦ a z.val)).symm
    _ ≤ ∑' m : N.smoothNumbers, a m := hsmooth_sum.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
    _ ≤ Real.exp (∑' p : Nat.Primes, b p) := hsmooth_le

private lemma wintner_dirichlet_identity (f : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      ∑ d ∈ Finset.Icc 1 N, (f * (μ : ArithmeticFunction ℂ)) d * ((N / d : ℕ) : ℂ) := by
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hconv : f = (f * (μ : ArithmeticFunction ℂ)) * (ζ : ArithmeticFunction ℂ) := by
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  rw [hIcc]; conv_lhs => rw [hconv]
  simpa only [natCoe_apply] using ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (f * (μ : ArithmeticFunction ℂ)) N

/-- Wintner's mean-value theorem (Dirichlet-series limit form): under Wintner's two prime-sum
hypotheses on a multiplicative function `f : ArithmeticFunction ℂ`, `f` has asymptotic mean value
`∑' n : ℕ, (f * (μ : ArithmeticFunction ℂ)) n / (n : ℂ)`. -/
theorem IsMultiplicative.hasMeanValue_tsum_moebius_div {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    HasMeanValue (fun n ↦ f n)
      (∑' n : ℕ, (f * (μ : ArithmeticFunction ℂ)) n / (n : ℂ)) := by
  let g : ArithmeticFunction ℂ := f * (μ : ArithmeticFunction ℂ)
  have hbound : Summable fun d : ℕ ↦ ‖g d / (d : ℂ)‖ := hf.summable_dirichletEulerTerms hp1 hp2
  let F : ℝ → ℕ → ℂ := fun x d ↦
    if 1 ≤ d ∧ d ≤ ⌊x⌋₊ then (g d / (d : ℂ)) * ((((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x : ℝ) : ℂ) else 0
  have hF_lim : ∀ d : ℕ, Tendsto (fun x : ℝ ↦ F x d) atTop (𝓝 (g d / (d : ℂ))) := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [F]
    · have hweight : Tendsto (fun x : ℝ ↦ ((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun x : ℝ ↦ 1 - (d : ℝ) / x) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
        · have hd : Tendsto (fun x : ℝ ↦ (d : ℝ) / x) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop fun _ hs ↦ hs
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hdiv : ⌊x⌋₊ = d * (⌊x⌋₊ / d) + ⌊x⌋₊ % d := (Nat.div_add_mod ⌊x⌋₊ d).symm
          have hmod : ⌊x⌋₊ % d ≤ d - 1 :=
            Nat.le_pred_of_lt (Nat.mod_lt ⌊x⌋₊ (Nat.pos_of_ne_zero hd0))
          have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
          have h1 : (⌊x⌋₊ : ℝ) ≤ ((d * (⌊x⌋₊ / d) : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ⌊x⌋₊ ≤ d * (⌊x⌋₊ / d) + (d - 1))
          have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.pos_of_ne_zero hd0), Nat.cast_one]
          rw [le_div_iff₀ hx, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']; linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact (div_le_one hx).mpr
            ((Nat.cast_le.mpr (Nat.mul_div_le ⌊x⌋₊ d)).trans (Nat.floor_le hx.le))
      have hweightC : Tendsto (fun x : ℝ ↦
          (g d / (d : ℂ)) * ((((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x : ℝ) : ℂ))
          atTop (𝓝 (g d / (d : ℂ))) := by
        simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
          ((Complex.continuous_ofReal.tendsto 1).comp hweight).const_mul (g d / (d : ℂ))
      refine hweightC.congr' ((eventually_ge_atTop (max (d : ℝ) 1)).mono fun x hx ↦ ?_)
      simp only [F, Nat.one_le_iff_ne_zero.mpr hd0, Nat.le_floor ((le_max_left _ _).trans hx),
        and_self, ↓reduceIte]
  have hF_bound : ∀ᶠ x in atTop, ∀ d : ℕ, ‖F x d‖ ≤ ‖g d / (d : ℂ)‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    simp only [F]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hx).mpr
        ((Nat.cast_le.mpr (Nat.mul_div_le ⌊x⌋₊ d)).trans (Nat.floor_le hx.le)))
    · rw [norm_zero]; exact norm_nonneg _
  rw [hasMeanValue_def]
  refine (tendsto_tsum_of_dominated_convergence hbound hF_lim hF_bound).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have htsum : ∑' d : ℕ, F x d = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (g d / (d : ℂ)) * ((((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · exact Finset.sum_congr rfl fun d hd ↦ by simp [F, Finset.mem_Icc.mp hd]
    · intro d hd; rw [Finset.mem_Icc] at hd; exact ite_eq_right_iff.mpr fun h ↦ absurd h hd
  dsimp only; rw [htsum, wintner_dirichlet_identity f ⌊x⌋₊, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  dsimp only [g]
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul]; field_simp [hd0, hx0]

private noncomputable def dirichletEulerFun (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (f * (μ : ArithmeticFunction ℂ)) n / (n : ℂ), by simp⟩

private lemma isMultiplicative_dirichletEulerFun {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) : (dirichletEulerFun f).IsMultiplicative := by
  refine ⟨by simp [dirichletEulerFun, hf.map_one], fun {m n} hmn ↦ ?_⟩
  have hg := hf.mul isMultiplicative_moebius.intCast
  simp only [dirichletEulerFun, ArithmeticFunction.coe_mk, hg.map_mul_of_coprime hmn,
    Nat.cast_mul, div_mul_div_comm]

private lemma tsum_dirichletEulerFun_prime_pow {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2))
    {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, dirichletEulerFun f (p ^ e) =
      1 + (f p - 1) / (p : ℂ) +
        ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) := by
  have hsum : Summable fun e : ℕ ↦ dirichletEulerFun f (p ^ e) :=
    (hf.summable_dirichletEulerTerms hp1 hp2).of_norm.comp_injective
      (Nat.pow_right_injective hp.one_lt)
  have hsum1 : Summable fun k : ℕ ↦ dirichletEulerFun f (p ^ (k + 1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add, pow_zero, (isMultiplicative_dirichletEulerFun hf).map_one,
    hsum1.tsum_eq_zero_add, pow_one, ← add_assoc]
  congr 1
  · congr 1; simp only [dirichletEulerFun, ArithmeticFunction.coe_mk, mul_moebius_apply_prime hf hp]
  · refine tsum_congr fun k ↦ ?_
    simp only [dirichletEulerFun, ArithmeticFunction.coe_mk,
      show k + 1 + 1 = k + 2 by omega, mul_moebius_apply_prime_pow_succ_succ hp, Nat.cast_pow]

/-- Wintner's mean-value theorem (`HasProd` form): under Wintner's two prime-sum hypotheses on a
multiplicative function `f : ArithmeticFunction ℂ`, there exists `M : ℂ` that is both the
asymptotic mean value of `f` and the unconditional infinite Euler product over `Nat.Primes`. -/
theorem IsMultiplicative.hasMeanValue_eulerProduct_hasProd {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    ∃ M : ℂ, HasMeanValue (fun n ↦ f n) M ∧
      HasProd (fun p : Nat.Primes ↦
        1 + (f p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) M :=
  ⟨∑' n : ℕ, dirichletEulerFun f n, hf.hasMeanValue_tsum_moebius_div hp1 hp2,
    ((isMultiplicative_dirichletEulerFun hf).eulerProduct_hasProd
      (hf.summable_dirichletEulerTerms hp1 hp2)).congr_fun fun p ↦
      (tsum_dirichletEulerFun_prime_pow hf hp1 hp2 p.prop).symm⟩

/-- Wintner's mean-value theorem (`tprod` form, Schwarz–Spilker Corollary 2.3): under Wintner's two
prime-sum hypotheses on a multiplicative function `f : ArithmeticFunction ℂ`, `f` has mean value
equal to its convergent Euler product over `Nat.Primes`. -/
theorem IsMultiplicative.hasMeanValue_eulerProduct {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    HasMeanValue (fun n ↦ f n)
      (∏' p : Nat.Primes,
        (1 + (f p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2))) := by
  obtain ⟨M, hmean, hprod⟩ := hf.hasMeanValue_eulerProduct_hasProd hp1 hp2
  rwa [hprod.tprod_eq]

/-- Wintner's mean-value theorem (partial-product limit over `primesBelow N`): under Wintner's two
prime-sum hypotheses on a multiplicative function `f : ArithmeticFunction ℂ`, there exists `M : ℂ`
such that `f` has mean value `M` and the finite Euler products over `N.primesBelow` converge to `M`.
-/
theorem IsMultiplicative.hasMeanValue_eulerProduct_tendsto_primesBelow {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ))
    (hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) :
    ∃ M : ℂ, HasMeanValue (fun n ↦ f n) M ∧
      Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow,
        (1 + (f p - 1) / (p : ℂ) +
          ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)))
        atTop (𝓝 M) :=
  ⟨∑' n : ℕ, dirichletEulerFun f n, hf.hasMeanValue_tsum_moebius_div hp1 hp2,
    ((isMultiplicative_dirichletEulerFun hf).eulerProduct
      (hf.summable_dirichletEulerTerms hp1 hp2)).congr fun _ ↦
      Finset.prod_congr rfl fun _ hp ↦
        tsum_dirichletEulerFun_prime_pow hf hp1 hp2 (Nat.prime_of_mem_primesBelow hp)⟩

end Wintner

section PositiveWitnesses

private lemma not_squarefree_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ¬ Squarefree (p ^ k) := fun hsq ↦
  hp.ne_one (Nat.isUnit_iff.mp (hsq p (sq p ▸ Nat.pow_dvd_pow p hk)))

/-- The indicator function of squarefree integers has asymptotic mean value `6 / π ^ 2`. -/
theorem hasMeanValue_squarefreeIndicator :
    HasMeanValue (fun n : ℕ ↦ if Squarefree n then (1 : ℂ) else 0) (6 / (Real.pi : ℂ) ^ 2) := by
  let f : ArithmeticFunction ℂ := ⟨fun n ↦ if Squarefree n then (1 : ℂ) else 0, by simp⟩
  have hf_mult : f.IsMultiplicative := ⟨by simp [f], fun {m n} hmn ↦ by
    simp only [f, ArithmeticFunction.coe_mk]
    have hsq := Nat.squarefree_mul hmn; split_ifs <;> simp_all⟩
  have hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ) :=
    summable_zero.congr fun p ↦ by simp [f, p.prop.squarefree]
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) :=
    summable_zero.congr fun ⟨p, k⟩ ↦ by
      simp [f, not_squarefree_prime_pow p.prop (by omega : 2 ≤ k + 2)]
  let hsq : ArithmeticFunction ℂ := ⟨fun n ↦ (μ n : ℂ) / (n : ℂ) ^ 2, by simp⟩
  have hsq_mult : hsq.IsMultiplicative := ⟨by simp [hsq], fun {m n} hmn ↦ by
    simp only [hsq, ArithmeticFunction.coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn,
      Int.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]⟩
  have hsq_norm : Summable fun n : ℕ ↦ ‖hsq n‖ :=
    summable_norm_moebius_div_sq.congr fun n ↦ by simp [hsq]
  have hfactor : ∀ p : Nat.Primes,
      (1 + (f p - 1) / (p : ℂ) +
        ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2)) =
        ∑' e : ℕ, hsq (p ^ e) := fun p ↦ by
    have hsum_e : Summable fun e : ℕ ↦ hsq (p ^ e) :=
      hsq_norm.of_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt)
    have hsum_e1 : Summable fun k : ℕ ↦ hsq (p ^ (k + 1)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum_e
    rw [hsum_e.tsum_eq_zero_add, pow_zero, hsq_mult.map_one, hsum_e1.tsum_eq_zero_add, pow_one,
      tsum_congr fun k ↦ show hsq (p ^ (k + 2)) = 0 by
        simp [hsq, moebius_apply_prime_pow p.prop (by omega : k + 2 ≠ 0),
          show k + 2 ≠ 1 by omega], tsum_zero, add_zero]
    have hf_tail : ∀ k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2) =
        if k = 0 then -(1 / (p : ℂ) ^ 2) else 0 := fun k ↦ by
      rcases k with _ | k
      · simp [f, not_squarefree_prime_pow p.prop le_rfl, p.prop.squarefree, neg_div]
      · simp [f, not_squarefree_prime_pow p.prop (by omega : 2 ≤ k + 2),
          not_squarefree_prime_pow p.prop (by omega : 2 ≤ k + 3)]
    simp_rw [hf_tail, tsum_ite_eq]
    have hfp : f p = 1 := by simp [f, p.prop.squarefree]
    rw [hfp, sub_self, zero_div, add_zero]; simp [hsq, moebius_apply_prime p.prop, neg_div]
  have hprod_eq : (∏' p : Nat.Primes,
      (1 + (f p - 1) / (p : ℂ) +
        ∑' k : ℕ, (f (p ^ (k + 2)) - f (p ^ (k + 1))) / (p : ℂ) ^ (k + 2))) =
      6 / (Real.pi : ℂ) ^ 2 := by
    calc (∏' p : Nat.Primes, _) = ∏' p : Nat.Primes, ∑' e : ℕ, hsq (p ^ e) := tprod_congr hfactor
      _ = ∑' n : ℕ, hsq n := hsq_mult.eulerProduct_tprod hsq_norm
      _ = ((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by simp [hsq]
      _ = 6 / (Real.pi : ℂ) ^ 2 := by rw [tsum_moebius_div_sq]; push_cast; rfl
  have hmean := hf_mult.hasMeanValue_eulerProduct hp1 hp2
  rwa [hprod_eq] at hmean

/-- Weighted mean-value asymptotic for squarefree integers via discrete partial summation:
`(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Squarefree n then (n : ℂ) else 0) / (x : ℂ) ^ 2 → 3 / π ^ 2`. -/
theorem tendsto_sum_mul_squarefreeIndicator_div_sq :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Squarefree n then (n : ℂ) else 0) / (x : ℂ) ^ 2)
      atTop (𝓝 (3 / (Real.pi : ℂ) ^ 2)) := by
  have h := hasMeanValue_squarefreeIndicator.tendsto_sum_mul_div_sq
  rw [show (6 / (Real.pi : ℂ) ^ 2) / 2 = 3 / (Real.pi : ℂ) ^ 2 by ring] at h
  exact h.congr fun x ↦ by
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

end PositiveWitnesses

section NegativeWitnesses

private lemma cpow_I_re_of_pos {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ Complex.I).re = Real.cos (Real.log r) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, Complex.exp_ofReal_mul_I_re]

/-- The bounded completely multiplicative function `n ↦ (n : ℂ) ^ I` as an
`ArithmeticFunction ℂ`. -/
theorem isMultiplicative_pow_I :
    IsMultiplicative ⟨fun n : ℕ ↦ (n : ℂ) ^ Complex.I,
      by simp [Complex.zero_cpow Complex.I_ne_zero]⟩ :=
  ⟨by simp, fun {m n} _ ↦ by
    simp only [ArithmeticFunction.coe_mk, Nat.cast_mul]
    exact Complex.ofReal_mul_cpow (Nat.cast_nonneg m) (n : ℂ) Complex.I⟩

/-- The bounded multiplicative function `n ↦ (n : ℂ) ^ I` satisfies Wintner's second prime-power
summability condition. -/
theorem summable_pow_I_prime_pow_ge_two :
    Summable fun pk : Nat.Primes × ℕ ↦
      ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  have hnorm_eq : ∀ pk : Nat.Primes × ℕ,
      ‖((pk.1 ^ (pk.2 + 2) : ℕ) : ℂ) ^ Complex.I‖ = 1 := fun ⟨p, k⟩ ↦ by
    have hpos : (0 : ℝ) < ((p.val ^ (k + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos p.prop.pos _)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
  simp_rw [hnorm_eq]; rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  have hterm : ∀ (r : ℝ) (k : ℕ), (1 : ℝ) / r ^ (k + 2) = (r ^ 2)⁻¹ * (r⁻¹) ^ k := fun r k ↦ by
    rw [pow_add, one_div, mul_inv, ← inv_pow, mul_comm]
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hlt : ‖(p.val : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
    exact ((summable_geometric_of_norm_lt_one hlt).mul_left ((p.val : ℝ) ^ 2)⁻¹).congr
      (fun k ↦ (hterm (p.val : ℝ) k).symm)
  · have hzeta : Summable fun p : Nat.Primes ↦ (2 : ℝ) / (p.val : ℝ) ^ 2 :=
      ((hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).mul_left 2).congr
        (fun p ↦ by simp [div_eq_mul_inv])
    have hsum_p : Summable fun p : Nat.Primes ↦ (1 : ℝ) / ((p.val : ℝ) ^ 2 * (1 -
        (p.val : ℝ)⁻¹)) := by
      refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hzeta
      · have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
        have : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        positivity
      · have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
        have hhalf : (1 : ℝ) / 2 ≤ 1 - (p.val : ℝ)⁻¹ := by
          have : (p.val : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp2
          linarith
        exact (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hhalf (by positivity))).trans_eq (by ring)
    refine hsum_p.congr fun p ↦ ?_
    have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    have hp0 : (p.val : ℝ) ≠ 0 := by positivity
    simp_rw [hterm (p.val : ℝ)]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    field_simp [hp0]

/-- The bounded multiplicative function `n ↦ (n : ℂ) ^ I` has no asymptotic mean value. -/
theorem not_exists_hasMeanValue_pow_I :
    ¬ ∃ M : ℂ, HasMeanValue (fun n : ℕ ↦ (n : ℂ) ^ Complex.I) M := by
  rintro ⟨M, hM⟩
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ Complex.I
  have hnat : Tendsto (fun N : ℕ ↦ S N / (N : ℂ)) atTop (𝓝 M) := hM.tendsto_nat
  have h2N : Tendsto (fun N : ℕ ↦ (S (2 * N) - S N) / (N : ℂ)) atTop (𝓝 M) := by
    have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hcomb := ((hnat.comp hmul2).const_mul 2).sub hnat
    rw [show (2 : ℂ) * M - M = M by ring] at hcomb
    refine hcomb.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hN0]
  let A : ℕ → ℂ := fun N ↦ (∑ n ∈ Finset.Ioc N (2 * N), ((n : ℝ) / N : ℂ) ^ Complex.I) / (N : ℂ)
  have hfac : ∀ N : ℕ, 1 ≤ N → (S (2 * N) - S N) / (N : ℂ) = (N : ℂ) ^ Complex.I * A N := by
    intro N hN
    have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Ioc N (2 * N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N (2 * N)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    have hdiff : S (2 * N) - S N = ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ Complex.I := by
      simp only [S, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hdiff, mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod := (Complex.ofReal_mul_cpow (Nat.cast_nonneg N)
      (((n : ℝ) / N : ℝ) : ℂ) Complex.I).symm
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hN_ne, Complex.ofReal_natCast,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hprod
    exact hprod.symm
  have hAre : ∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) ≤ (A N).re := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hre_eq : (A N).re =
        (∑ n ∈ Finset.Ioc N (2 * N), Real.cos (Real.log ((n : ℝ) / N))) / (N : ℝ) := by
      dsimp only [A]; rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (0 : ℝ) < n :=
        Nat.cast_pos.mpr ((Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hn).1)
      rw [← Complex.ofReal_div, cpow_I_re_of_pos (div_pos hn0 hN_pos)]
    rw [hre_eq, le_div_iff₀ hN_pos]
    have hcos_ge : ∀ n ∈ Finset.Ioc N (2 * N), (1 / 2 : ℝ) ≤ Real.cos (Real.log ((n : ℝ) / N)) := by
      intro n hn; rw [Finset.mem_Ioc] at hn
      have h1 : 1 ≤ (n : ℝ) / N := (one_le_div hN_pos).mpr (by exact_mod_cast hn.1.le)
      have h2 : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hN_pos).mpr (by exact_mod_cast hn.2)
      have hlog_le : Real.log ((n : ℝ) / N) ≤ Real.pi / 3 :=
        (Real.log_le_log (by linarith) h2).trans
          ((Real.log_le_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le).trans
            (by rw [Real.log_exp]; linarith [Real.pi_gt_three]))
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.log_nonneg h1)
        (by linarith [Real.pi_pos, hlog_le]) hlog_le
    have hcard : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
    calc (1 / 2 : ℝ) * (N : ℝ) = ∑ _ ∈ Finset.Ioc N (2 * N), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hcos_ge
  have hre_theta : ∀ θ : ℝ, (1 / 2 : ℝ) ≤ (M / Complex.exp (Complex.I * θ)).re := fun θ ↦ by
    let x : ℕ → ℝ := fun k ↦ Real.exp (2 * Real.pi * k + θ)
    have hx_atTop : Tendsto x atTop atTop := Real.tendsto_exp_atTop.comp <|
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
        tendsto_const_nhds)
    have hN_atTop : Tendsto (fun k ↦ ⌊x k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hx_atTop
    have hlog_diff : Tendsto (fun k ↦ Real.log (⌊x k⌋₊ : ℝ) - (2 * Real.pi * k + θ))
        atTop (𝓝 0) := by
      have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hx_atTop)
      rw [Real.log_one] at hlog1
      refine hlog1.congr' ((hx_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono fun k hk ↦ ?_)
      have hfk_pos : (0 : ℝ) < ⌊x k⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hk)
      simp only [Function.comp_def]
      rw [Real.log_div hfk_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hpow : Tendsto (fun k : ℕ ↦ (⌊x k⌋₊ : ℂ) ^ Complex.I)
        atTop (𝓝 (Complex.exp (Complex.I * θ))) := by
      have h1 : Tendsto (fun k : ℕ ↦
          Complex.I * ((Real.log (⌊x k⌋₊ : ℝ) - (2 * Real.pi * k + θ) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
          ((Complex.continuous_ofReal.tendsto 0).comp hlog_diff).const_mul Complex.I
      have hexp_diff : Tendsto (fun k ↦
          Complex.exp (Complex.I * ((Real.log (⌊x k⌋₊ : ℝ) - (2 * Real.pi * k + θ) : ℝ) : ℂ)))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.exp_zero] using
          (Complex.continuous_exp.tendsto 0).comp h1
      have hmul : Tendsto (fun k ↦
          Complex.exp (Complex.I * ((Real.log (⌊x k⌋₊ : ℝ) - (2 * Real.pi * k + θ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * θ)) atTop (𝓝 (Complex.exp (Complex.I * θ))) := by
        simpa only [one_mul] using hexp_diff.mul_const (Complex.exp (Complex.I * θ))
      refine hmul.congr' ((hx_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono fun k hk ↦ ?_)
      have hfk_pos : (0 : ℝ) < ⌊x k⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hk)
      have hper : Complex.exp (Complex.I * ((2 * Real.pi * k + θ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * θ) := by
        rw [show Complex.I * ((2 * Real.pi * k + θ : ℝ) : ℂ) =
            Complex.I * θ + k * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      dsimp only; rw [← hper, ← Complex.exp_add, ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hfk_pos.ne'),
        ← Complex.ofReal_log hfk_pos.le]
      congr 1; push_cast; ring
    have hprod : Tendsto (fun k : ℕ ↦ (⌊x k⌋₊ : ℂ) ^ Complex.I * A ⌊x k⌋₊) atTop (𝓝 M) :=
      (h2N.comp hN_atTop).congr'
        ((hN_atTop.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ hfac ⌊x k⌋₊ hk)
    have hA_lim : Tendsto (fun k : ℕ ↦ A ⌊x k⌋₊)
        atTop (𝓝 (M / Complex.exp (Complex.I * θ))) :=
      (hprod.div hpow (Complex.exp_ne_zero _)).congr'
        ((hN_atTop.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
          mul_div_cancel_left₀ _
            (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))))
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hA_lim)
      ((hN_atTop.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ hAre ⌊x k⌋₊ hk)
  have h1 := hre_theta 0
  have h2 := hre_theta Real.pi
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_one] at h1
  rw [mul_comm Complex.I _, Complex.exp_pi_mul_I, div_neg, div_one] at h2
  linarith [h1, h2, Complex.neg_re M]

/-- The bounded multiplicative function `n ↦ (n : ℂ) ^ I` fails Wintner's first prime-sum
condition. -/
theorem not_summable_pow_I_sub_one_div :
    ¬ Summable fun p : Nat.Primes ↦ ‖(p : ℂ) ^ Complex.I - 1‖ / (p : ℝ) := fun hsum ↦ by
  obtain ⟨M, hM, _⟩ :=
    isMultiplicative_pow_I.hasMeanValue_eulerProduct_hasProd hsum summable_pow_I_prime_pow_ge_two
  exact not_exists_hasMeanValue_pow_I ⟨M, hM.congr_of_pos fun _ _ ↦ rfl⟩

/-- Sharpness witness for Wintner's second hypothesis: there exists a multiplicative arithmetic
function `f : ArithmeticFunction ℂ` satisfying `f p = 1` for every prime `p` (so the first
prime-sum hypothesis holds trivially) whose second prime-power sum diverges and which admits no
asymptotic mean value. -/
theorem exists_isMultiplicative_summable_prime_not_hasMeanValue :
    ∃ f : ArithmeticFunction ℂ, f.IsMultiplicative ∧
      (Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ)) ∧
      ¬ Summable (fun pk : Nat.Primes × ℕ ↦
        ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2)) ∧
      ¬ ∃ M : ℂ, HasMeanValue (fun n ↦ f n) M := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if 2 ≤ n.factorization 2 then ((2 ^ (2 * n.factorization 2) : ℕ) : ℂ) else
      if n = 0 then 0 else 1, by simp⟩
  have hfac_pow : ∀ k : ℕ, (2 ^ (k + 2)).factorization 2 = k + 2 := fun k ↦ by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hf_mult : f.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [f], fun {m n} hm hn hmn ↦ ?_⟩
    have hmn0 := mul_ne_zero hm hn
    have hfac : (m * n).factorization 2 = m.factorization 2 + n.factorization 2 := by
      rw [Nat.factorization_mul hm hn, add_apply]
    have h2_or : m.factorization 2 = 0 ∨ n.factorization 2 = 0 := by
      by_contra h; push Not at h
      exact Nat.Prime.not_dvd_one Nat.prime_two <| hmn ▸ Nat.dvd_gcd
        ((Nat.prime_two.dvd_iff_one_le_factorization hm).mpr (Nat.pos_of_ne_zero h.1))
        ((Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (Nat.pos_of_ne_zero h.2))
    simp only [f, ArithmeticFunction.coe_mk, hm, hn, hmn0, ↓reduceIte, hfac]
    rcases h2_or with hm0 | hn0 <;> [rw [hm0]; rw [hn0]] <;> split_ifs <;> simp_all
  have hp1 : Summable fun p : Nat.Primes ↦ ‖f p - 1‖ / (p : ℝ) :=
    summable_zero.congr fun p ↦ by
      have hlt : p.val.factorization 2 ≤ 1 := by
        rw [p.prop.factorization]; by_cases h : p.val = 2 <;> simp [h]
      simp [f, p.prop.ne_zero, show ¬ 2 ≤ p.val.factorization 2 by omega]
  have hno_mean : ¬ ∃ M : ℂ, HasMeanValue (fun n ↦ f n) M := by
    rintro ⟨M, hM⟩
    have hdiv : ∀ k : ℕ, (2 : ℝ) ^ (k + 2) ≤
        ‖(∑ n ∈ Finset.Icc 1 (2 ^ (k + 2)), f n) / ((2 ^ (k + 2) : ℕ) : ℂ)‖ := fun k ↦ by
      let N := 2 ^ (k + 2)
      have hNpos : 0 < N := pow_pos two_pos _
      have hre_nonneg : ∀ n : ℕ, 0 ≤ (f n).re := fun n ↦ by
        simp only [f, ArithmeticFunction.coe_mk]
        split_ifs <;> simp only [Complex.zero_re, Complex.one_re, Complex.natCast_re,
          le_refl, zero_le_one, Nat.cast_nonneg]
      have hfN_re : (N : ℝ) ^ 2 ≤ (f N).re := by
        dsimp only [N]
        simp only [f, ArithmeticFunction.coe_mk, hfac_pow k, show 2 ≤ k + 2 by omega, ↓reduceIte,
          Complex.natCast_re]
        norm_cast; rw [show 2 * (k + 2) = (k + 2) * 2 by ring, pow_mul]
      have hsum_re : (N : ℝ) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N, f n).re := by
        rw [Complex.re_sum]
        exact hfN_re.trans (Finset.single_le_sum (fun n _ ↦ hre_nonneg n)
          (Finset.mem_Icc.mpr ⟨hNpos, le_rfl⟩))
      have hre_div : (N : ℝ) ≤ ((∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)).re := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
        exact (show (N : ℝ) = (N : ℝ) ^ 2 / (N : ℝ) by
          field_simp [Nat.cast_ne_zero.mpr hNpos.ne']).trans_le
          (div_le_div_of_nonneg_right hsum_re (by positivity))
      exact (show (2 : ℝ) ^ (k + 2) = (N : ℝ) by norm_cast).trans_le
        (hre_div.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    have hpow_atTop : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 2)
    have hsub := hM.tendsto_nat.norm.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
        (tendsto_add_atTop_nat 2))
    exact not_tendsto_atTop_of_tendsto_nhds hsub (tendsto_atTop_mono hdiv hpow_atTop)
  have hp2 : ¬ Summable fun pk : Nat.Primes × ℕ ↦
      ‖f (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := fun hsum ↦
    hno_mean ⟨_, hf_mult.hasMeanValue_eulerProduct hp1 hsum⟩
  exact ⟨f, hf_mult, hp1, hp2, hno_mean⟩

end NegativeWitnesses

end ArithmeticFunction
