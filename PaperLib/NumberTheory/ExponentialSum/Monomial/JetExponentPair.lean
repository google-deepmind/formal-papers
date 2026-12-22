module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPair

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Jet Monomial Smooth Scales and Graham--Kolesnik Exponent Pairs

This module develops Graham--Kolesnik finite-jet $s$-monomial phase approximations, finite-jet
exponent pairs, shifted-reciprocal derivative scales, and discrete partial summation for phase
perturbations in `CircleMethod`:

- **Exact negative-power and shifted-reciprocal phase witnesses**
  (`CircleMethod.hasMonomialSmoothScale_const_mul_rpow_neg`,
  `CircleMethod.hasSmoothDerivScale_div_linear_add`,
  `CircleMethod.norm_sum_Ioc_stdExp_div_linear_add_le`): $c x^{-\beta}$ ($\beta > 0$, $c \ne 0$)
  satisfies `CircleMethod.HasMonomialSmoothScale` identically with $s = \beta + 1$, and
  $x \mapsto c / (m x + \delta)$ satisfies `CircleMethod.HasSmoothDerivScale` with explicit
  factorial constants, yielding an unconditional $(1/2, 1/2)$ exponential sum bound.
- **Graham--Kolesnik finite-jet monomial smooth scales and finite-jet exponent pairs**
  (`CircleMethod.HasMonomialSmoothScaleUpTo`, `CircleMethod.hasMonomialSmoothScaleUpTo_def`,
  `CircleMethod.hasMonomialSmoothScaleUpTo_iff`,
  `CircleMethod.HasMonomialSmoothScale.hasMonomialSmoothScaleUpTo`,
  `CircleMethod.HasMonomialSmoothScaleUpTo.mono_eps`,
  `CircleMethod.HasMonomialSmoothScaleUpTo.anti_order`,
  `CircleMethod.IsFiniteJetExponentPair`, `CircleMethod.isFiniteJetExponentPair_def`,
  `CircleMethod.isFiniteJetExponentPair_iff`,
  `CircleMethod.IsFiniteJetExponentPair.isExponentPair`,
  `CircleMethod.isFiniteJetExponentPair_zero_one`,
  `CircleMethod.isFiniteJetExponentPair_half_half`,
  `CircleMethod.not_isFiniteJetExponentPair_neg`): finite-order monomial derivative approximations
  up to order $P$ and the corresponding finite-jet exponent-pair interface.
- **Canonical open exponent-pair conjecture predicates**
  (`CircleMethod.ExponentPairConjecture`, `CircleMethod.exponentPairConjecture_def`,
  `CircleMethod.exponentPairConjecture_iff`, `CircleMethod.FiniteJetExponentPairConjecture`,
  `CircleMethod.finiteJetExponentPairConjecture_def`,
  `CircleMethod.finiteJetExponentPairConjecture_iff`,
  `CircleMethod.FiniteJetExponentPairConjecture.exponentPairConjecture`): Phillips's classical and
  Graham--Kolesnik finite-jet $(\varepsilon, 1/2 + \varepsilon)$ exponent-pair conjectures.
- **Discrete Abel partial summation for phase perturbations**
  (`CircleMethod.norm_sum_Ioc_stdExp_add_le_of_deriv_le`): stability of exponential sums under
  additive smooth perturbations $\Psi$ with bounded derivative.

## Main declarations

- `CircleMethod.hasMonomialSmoothScale_const_mul_rpow_neg`,
  `CircleMethod.hasSmoothDerivScale_div_linear_add`,
  `CircleMethod.norm_sum_Ioc_stdExp_div_linear_add_le`: negative-power and shifted-reciprocal
  witnesses and $(1/2, 1/2)$ sum bound.
- `CircleMethod.HasMonomialSmoothScaleUpTo`, `CircleMethod.hasMonomialSmoothScaleUpTo_def`,
  `CircleMethod.hasMonomialSmoothScaleUpTo_iff`,
  `CircleMethod.HasMonomialSmoothScale.hasMonomialSmoothScaleUpTo`,
  `CircleMethod.HasMonomialSmoothScaleUpTo.mono_eps`,
  `CircleMethod.HasMonomialSmoothScaleUpTo.anti_order`: finite-jet monomial phase predicate and
  monotonicity API.
- `CircleMethod.IsFiniteJetExponentPair`, `CircleMethod.isFiniteJetExponentPair_def`,
  `CircleMethod.isFiniteJetExponentPair_iff`,
  `CircleMethod.IsFiniteJetExponentPair.isExponentPair`,
  `CircleMethod.isFiniteJetExponentPair_zero_one`,
  `CircleMethod.isFiniteJetExponentPair_half_half`,
  `CircleMethod.not_isFiniteJetExponentPair_neg`: finite-jet exponent-pair predicate, bridge to
  `CircleMethod.IsExponentPair`, and witnesses.
- `CircleMethod.ExponentPairConjecture`, `CircleMethod.exponentPairConjecture_def`,
  `CircleMethod.exponentPairConjecture_iff`, `CircleMethod.FiniteJetExponentPairConjecture`,
  `CircleMethod.finiteJetExponentPairConjecture_def`,
  `CircleMethod.finiteJetExponentPairConjecture_iff`,
  `CircleMethod.FiniteJetExponentPairConjecture.exponentPairConjecture`: canonical open
  conjecture predicates.
- `CircleMethod.norm_sum_Ioc_stdExp_add_le_of_deriv_le`: discrete Abel partial summation for
  smooth phase perturbations.

## References

* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Negative-power and shifted-reciprocal smooth-scale witnesses -/

section NegativePowerAndShiftedReciprocal

private lemma iteratedDeriv_const_mul_rpow_of_pos (c θ : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) x =
        c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * x ^ (θ - (j : ℝ))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * t ^ (θ - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_of_pos c θ j ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := θ - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

private lemma prod_range_succ_neg_sub_eq {β : ℝ} :
    ∀ p : ℕ, ∏ i ∈ Finset.range (p + 1), (-β - (i : ℝ)) =
      -β * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))
  | 0 => by simp
  | p + 1 => by
    rw [Finset.prod_range_succ (fun i ↦ -β - (i : ℝ)) (p + 1), prod_range_succ_neg_sub_eq p,
      Finset.prod_range_succ (fun i ↦ β + 1 + (i : ℝ)) p, pow_succ, Nat.cast_succ]
    ring

/-- Exact negative-power witness for `CircleMethod.HasMonomialSmoothScale`: for $\beta > 0$,
$c \ne 0$, $B > 0$, and any $\varepsilon \ge 0$, the negative-power phase $x \mapsto c x^{-\beta}$
satisfies `HasMonomialSmoothScale` on $[B, B + h]$ with monomial exponent $s = \beta + 1$ and
derivative scale $A = |c| \beta B^{-(\beta + 1)}$. -/
theorem hasMonomialSmoothScale_const_mul_rpow_neg {c β B h ε : ℝ}
    (hβ : 0 < β) (hc : c ≠ 0) (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialSmoothScale (fun x ↦ c * x ^ (-β)) B h (β + 1) (|c| * β * B ^ (-(β + 1))) ε := by
  have hA_nn : 0 ≤ |c| * β * B ^ (-(β + 1)) :=
    mul_nonneg (mul_nonneg (abs_nonneg c) hβ.le) (Real.rpow_nonneg hB.le _)
  refine HasMonomialSmoothScale.mono hB hA_nn hε ?_
  rw [hasMonomialSmoothScale_iff]
  have hcd : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ c * x ^ (-β)) (Set.Icc B (B + h)) :=
    fun x hx ↦ (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hB hx.1).ne')).contDiffWithinAt
  set σ : ℝ := if 0 < c then -1 else 1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs with hc_pos
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hσ_mul_abs : σ * |c| = -c := by
    dsimp [σ]; split_ifs with hc_pos
    · rw [neg_one_mul, abs_of_pos hc_pos]
    · rw [one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hc_pos) hc)]
  have hAB : |c| * β * B ^ (-(β + 1)) * B ^ (β + 1) = |c| * β := by
    rw [mul_assoc (|c| * β), ← Real.rpow_add hB, show -(β + 1) + (β + 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine ⟨by linarith, hcd, σ, hσ, fun p x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  rw [iteratedDeriv_const_mul_rpow_of_pos c (-β) (p + 1) hx_pos, prod_range_succ_neg_sub_eq p,
    hAB, Nat.cast_succ, show -β - ((p : ℝ) + 1) = -(β + 1 + (p : ℝ)) by ring,
    zero_mul, zero_mul, zero_mul]
  have heq : c * (-β * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) =
      σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) * (|c| * β) := by
    calc c * (-β * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ)))
        = (-c) * (β * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) := by ring
      _ = (σ * |c|) * (β * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) := by
          rw [hσ_mul_abs]
      _ = σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) * (|c| * β) := by ring
  rw [heq, sub_self, abs_zero]

/-- Shifted-reciprocal witness for `CircleMethod.HasSmoothDerivScale`: for $c \ne 0$, $m > 0$,
$B \ge 1$, $0 \le h \le B$, and $0 \le \delta \le m B$, the shifted-reciprocal phase
$x \mapsto c / (m x + \delta)$ satisfies `HasSmoothDerivScale` on $[B, B + h]$ with derivative
scale $A = |c| / (m B^2)$, lower constants $c_1(j) = j! / 3^{j + 1}$, and upper constants
$c_2(j) = j!$. -/
theorem hasSmoothDerivScale_div_linear_add {c m δ B h : ℝ}
    (hc : c ≠ 0) (hm : 0 < m) (hB : 1 ≤ B) (hh0 : 0 ≤ h) (hhB : h ≤ B)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ m * B) :
    HasSmoothDerivScale (fun x ↦ c / (m * x + δ)) B h (|c| / (m * B ^ 2))
      (fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)) (fun j ↦ (j.factorial : ℝ)) := by
  have hB_pos : 0 < B := by linarith
  have hBh : B ≤ B + h := le_add_of_nonneg_right hh0
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hcd : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ c / (m * x + δ)) (Set.Icc B (B + h)) := by
    intro x hx
    have hden_pos : 0 < m * x + δ := by nlinarith [hx.1, hBh]
    have hlin : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ m * t + δ) x := by fun_prop
    exact (contDiffAt_const.div hlin hden_pos.ne').contDiffWithinAt
  rw [hasSmoothDerivScale_iff]
  refine ⟨hcd, fun j _hj ↦ ?_⟩
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  refine ⟨div_pos hfac_pos (by positivity),
    div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
  have hden_lo : m * B ≤ m * x + δ := by nlinarith [hx.1, hδ0]
  have hden_hi : m * x + δ ≤ 3 * (m * B) := by nlinarith [hx.2, hhB, hδ]
  have hden_pos : 0 < m * x + δ := lt_of_lt_of_le (mul_pos hm hB_pos) hden_lo
  have hiter : iteratedDeriv j (fun t : ℝ ↦ c / (m * t + δ)) x =
      c * ((-1 : ℝ) ^ j * (j.factorial : ℝ) * m ^ j * (m * x + δ) ^ (-1 - (j : ℤ))) := by
    rw [show (fun t : ℝ ↦ c / (m * t + δ)) = fun t : ℝ ↦ c * (m * t + δ)⁻¹ by
      ext t; rw [div_eq_mul_inv]]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_inv_linear]
  have habs : |iteratedDeriv j (fun t : ℝ ↦ c / (m * t + δ)) x| =
      |c| * (j.factorial : ℝ) * m ^ j / (m * x + δ) ^ (j + 1) := by
    rw [hiter, show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hfac_pos, abs_of_pos (pow_pos hm j), abs_inv, abs_of_pos (pow_pos hden_pos _),
      ← mul_assoc, ← mul_assoc, div_eq_mul_inv]
  rw [habs]
  have hrhs_scale : |c| / (m * B ^ 2) * B ^ (1 - (j : ℤ)) =
      |c| * m ^ j / (m * B) ^ (j + 1) := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hBzpow : B ^ (1 - (j : ℤ)) = B ^ 2 / B ^ (j + 1) := by
      rw [div_eq_mul_inv, ← zpow_natCast B 2, ← zpow_natCast B (j + 1), ← zpow_neg,
        ← zpow_add₀ hB_ne]
      congr 1; push_cast; ring
    rw [hBzpow, mul_pow, pow_succ m j]
    field_simp
  rw [hrhs_scale]
  have hnum_pos : 0 < |c| * (j.factorial : ℝ) * m ^ j :=
    mul_pos (mul_pos hc_pos hfac_pos) (pow_pos hm j)
  refine ⟨?_, ?_⟩
  · calc (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1) * (|c| * m ^ j / (m * B) ^ (j + 1))
        = |c| * (j.factorial : ℝ) * m ^ j / (3 * (m * B)) ^ (j + 1) := by
          rw [mul_pow]; ring
      _ ≤ |c| * (j.factorial : ℝ) * m ^ j / (m * x + δ) ^ (j + 1) :=
          div_le_div_of_nonneg_left hnum_pos.le (pow_pos hden_pos _)
            (pow_le_pow_left₀ hden_pos.le hden_hi _)
  · calc |c| * (j.factorial : ℝ) * m ^ j / (m * x + δ) ^ (j + 1)
        ≤ |c| * (j.factorial : ℝ) * m ^ j / (m * B) ^ (j + 1) :=
          div_le_div_of_nonneg_left hnum_pos.le (pow_pos (mul_pos hm hB_pos) _)
            (pow_le_pow_left₀ (mul_pos hm hB_pos).le hden_lo _)
      _ = (j.factorial : ℝ) * (|c| * m ^ j / (m * B) ^ (j + 1)) := by ring

/-- Van der Corput $(1/2, 1/2)$ exponential sum bound for shifted-reciprocal phases: for $c > 0$,
$m > 0$, $B \ge 1$, $1 \le h \le B$, and $0 \le \delta \le m B$,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e\!\left(\frac{c}{m n + \delta}
\right)\right| \le 5000 \left(\Bigl(\frac{c}{m B}\Bigr)^{1/2} + \frac{m B^2}{c}\right).$$ -/
theorem norm_sum_Ioc_stdExp_div_linear_add_le {c m δ B h : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ m * B) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (c / (m * (n : ℝ) + δ))‖ ≤
      5000 * ((c / (m * B)) ^ (1 / 2 : ℝ) + m * B ^ 2 / c) := by
  have hB_pos : 0 < B := by linarith
  have hscale := hasSmoothDerivScale_div_linear_add hc.ne' hm hB (by linarith) hhB hδ0 hδ
  rw [abs_of_pos hc] at hscale
  have hA_pos : 0 < c / (m * B ^ 2) := div_pos hc (mul_pos hm (pow_pos hB_pos 2))
  have hvdc := norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale hB hh1 hhB hA_pos hscale
  set c₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)
  set c₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
  have hsqrt_gt : (1 / 4 : ℝ) < Real.sqrt (c₁ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; dsimp [c₁]; norm_num
  have hconst_le : (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3 ≤ 5000 := by
    have hc1_1 : c₁ 1 = 1 / 9 := by dsimp [c₁]; norm_num
    have hc2_1 : c₂ 1 = 1 := by dsimp [c₂]; norm_num
    have hc2_2 : c₂ 2 = 2 := by dsimp [c₂]
    rw [hc1_1, hc2_1, hc2_2]
    have hdiv : (18 * 2 + 112 * 1 : ℝ) / Real.sqrt (c₁ 2) ≤ (18 * 2 + 112 * 1) / (1 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_gt.le
    calc (18 * 2 + 112 * 1 : ℝ) / Real.sqrt (c₁ 2) + 1 / (1 / 9 : ℝ) + 3
        ≤ (18 * 2 + 112 * 1 : ℝ) / (1 / 4) + 1 / (1 / 9 : ℝ) + 3 := by linarith
      _ ≤ 5000 := by norm_num
  have hterm_eq : (c / (m * B ^ 2)) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + (c / (m * B ^ 2))⁻¹ =
      (c / (m * B)) ^ (1 / 2 : ℝ) + m * B ^ 2 / c := by
    have hinv : (c / (m * B ^ 2))⁻¹ = m * B ^ 2 / c := inv_div c (m * B ^ 2)
    have hrpow : (c / (m * B ^ 2)) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) =
        (c / (m * B)) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hA_pos.le hB_pos.le]
      congr 1
      field_simp
    rw [hrpow, hinv]
  have hsum_pos : 0 ≤ (c / (m * B)) ^ (1 / 2 : ℝ) + m * B ^ 2 / c := by positivity
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (c / (m * (n : ℝ) + δ))‖
      ≤ ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
          ((c / (m * B ^ 2)) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + (c / (m * B ^ 2))⁻¹) := hvdc
    _ = ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
          ((c / (m * B)) ^ (1 / 2 : ℝ) + m * B ^ 2 / c) := by rw [hterm_eq]
    _ ≤ 5000 * ((c / (m * B)) ^ (1 / 2 : ℝ) + m * B ^ 2 / c) :=
        mul_le_mul_of_nonneg_right hconst_le hsum_pos

end NegativePowerAndShiftedReciprocal

/-! ### Finite-jet monomial smooth scales and finite-jet exponent pairs -/

section FiniteJetExponentPair

/-- Graham--Kolesnik finite-jet $s$-monomial phase condition up to order $P$ on $[B, B + h]$:
$s > 0$, $g$ is $C^\infty$ on $[B, B + h]$, and there exists a sign $\sigma \in \{1, -1\}$ such
that for every integer $0 \le p < P$ and every $x \in [B, B + h]$,
$$\left|g^{(p + 1)}(x) - \sigma (-1)^p \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s
x^{-(s + p)}\right| \le \varepsilon \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s x^{-(s + p)}.$$
-/
def HasMonomialSmoothScaleUpTo (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) : Prop :=
  0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))

/-- Definitional equality for `CircleMethod.HasMonomialSmoothScaleUpTo`. -/
theorem hasMonomialSmoothScaleUpTo_def (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) :
    HasMonomialSmoothScaleUpTo P g B h s A ε =
      (0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))) := by
  rfl

/-- Unfolding equivalence for `CircleMethod.HasMonomialSmoothScaleUpTo`. -/
theorem hasMonomialSmoothScaleUpTo_iff {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ} :
    HasMonomialSmoothScaleUpTo P g B h s A ε ↔
      0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by
  rfl

/-- Every full-order $s$-monomial phase (`CircleMethod.HasMonomialSmoothScale`) satisfies the
finite-jet $s$-monomial condition `CircleMethod.HasMonomialSmoothScaleUpTo` for every order
$P \in \mathbb{N}$. -/
theorem HasMonomialSmoothScale.hasMonomialSmoothScaleUpTo {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hg : HasMonomialSmoothScale g B h s A ε) (P : ℕ) :
    HasMonomialSmoothScaleUpTo P g B h s A ε := by
  rcases hasMonomialSmoothScale_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialSmoothScaleUpTo_iff.mpr ⟨hs, hcd, σ, hσ, fun p _ x hx ↦ hbd p x hx⟩

/-- Monotonicity of `CircleMethod.HasMonomialSmoothScaleUpTo` in the relative tolerance
$\varepsilon$ when $B > 0$ and $A \ge 0$. -/
theorem HasMonomialSmoothScaleUpTo.mono_eps {P : ℕ} {g : ℝ → ℝ} {B h s A ε₁ ε₂ : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hle : ε₁ ≤ ε₂)
    (hg : HasMonomialSmoothScaleUpTo P g B h s A ε₁) :
    HasMonomialSmoothScaleUpTo P g B h s A ε₂ := by
  rcases hasMonomialSmoothScaleUpTo_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  refine hasMonomialSmoothScaleUpTo_iff.mpr
    ⟨hs, hcd, σ, hσ, fun p hp x hx ↦ (hbd p hp x hx).trans ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  have hrhs_nn :
      0 ≤ (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) :=
    mul_nonneg (mul_nonneg hprod_nn (mul_nonneg hA (Real.rpow_nonneg hB.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  nlinarith

/-- Antitonicity of `CircleMethod.HasMonomialSmoothScaleUpTo` in the jet truncation order
$P_1 \le P_2$. -/
theorem HasMonomialSmoothScaleUpTo.anti_order {P₁ P₂ : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : P₁ ≤ P₂) (hg : HasMonomialSmoothScaleUpTo P₂ g B h s A ε) :
    HasMonomialSmoothScaleUpTo P₁ g B h s A ε := by
  rcases hasMonomialSmoothScaleUpTo_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialSmoothScaleUpTo_iff.mpr
    ⟨hs, hcd, σ, hσ, fun p hp x hx ↦ hbd p (lt_of_lt_of_le hp hP) x hx⟩

/-- Graham--Kolesnik finite-jet exponent pair predicate (S. W. Graham and G. Kolesnik, *Van der
Corput's Method of Exponential Sums*, Cambridge Univ. Press, 1991, Section 3.2):
$(\kappa, \lambda) \in [0, 1/2] \times [1/2, 1]$ is a *finite-jet exponent pair* if for every
monomial parameter $s > 0$ there exist a derivative truncation order $P \in \mathbb{N}$, a
relative tolerance $\varepsilon \in (0, 1/2)$, and a constant $C > 0$ such that for all $B \ge 1$,
$1 \le h \le B$, $A > 0$, and every phase $g$ satisfying
`CircleMethod.HasMonomialSmoothScaleUpTo P g B h s A ε`,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
C\bigl(A^\kappa B^\lambda + A^{-1}\bigr).$$ -/
def IsFiniteJetExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ s : ℝ, 0 < s →
      ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
          1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleUpTo P g B h s A ε →
            ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
              C * (A ^ κ * B ^ lam + A⁻¹)

/-- Definitional equality for `CircleMethod.IsFiniteJetExponentPair`. -/
theorem isFiniteJetExponentPair_def (κ lam : ℝ) :
    IsFiniteJetExponentPair κ lam =
      (0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleUpTo P g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹)) := by rfl

/-- Unfolding equivalence for `CircleMethod.IsFiniteJetExponentPair`. -/
theorem isFiniteJetExponentPair_iff {κ lam : ℝ} :
    IsFiniteJetExponentPair κ lam ↔
      0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleUpTo P g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹) := by rfl

/-- Every finite-jet exponent pair (`CircleMethod.IsFiniteJetExponentPair`) is a classical
all-order exponent pair (`CircleMethod.IsExponentPair`). -/
theorem IsFiniteJetExponentPair.isExponentPair {κ lam : ℝ}
    (h : IsFiniteJetExponentPair κ lam) : IsExponentPair κ lam := by
  rcases isFiniteJetExponentPair_iff.mp h with ⟨hκ0, hκ1, hlam0, hlam1, hjet⟩
  refine isExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, ε, hε0, hε1, C, hC, hbd⟩ := hjet s hs
  exact ⟨ε, hε0, hε1, C, hC, fun B h A g hB hh1 hhB hA hg ↦
    hbd B h A g hB hh1 hhB hA (hg.hasMonomialSmoothScaleUpTo P)⟩

/-- Positive witness for `CircleMethod.IsFiniteJetExponentPair`: the trivial pair $(0, 1)$ is a
finite-jet exponent pair (requiring $P = 0$ derivative bounds). -/
theorem isFiniteJetExponentPair_zero_one : IsFiniteJetExponentPair 0 1 := by
  rw [isFiniteJetExponentPair_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ⟨0, 1 / 4, by norm_num, by norm_num, 2, two_pos, ?_⟩⟩
  intro B h A g hB hh1 hhB hA _
  have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
  have hcard_le : ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
      ≤ 2 * B := htriv.trans hcard_le
    _ ≤ 2 * (A ^ (0 : ℝ) * B ^ (1 : ℝ) + A⁻¹) := by
        rw [Real.rpow_zero, Real.rpow_one, one_mul]; linarith [inv_nonneg.mpr hA.le]

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hlt0 : f x < 0 := by
      by_contra! hge0
      have hgt0 : 0 < f x := lt_of_le_of_ne hge0 (hne x hx).symm
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rw [abs_of_neg hlt0] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hgt0 : 0 < f x := by
      by_contra! hle0
      have hlt0 : f x < 0 := lt_of_le_of_ne hle0 (hne x hx)
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rwa [abs_of_pos hgt0] at hb

private lemma exists_second_deriv_eq_second_diff {M N m : ℕ} {g : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1))
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (g ((m + 2 : ℕ) : ℝ) - g ((m + 1 : ℕ) : ℝ)) -
        (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) = deriv (deriv g) c := by
  rw [Finset.mem_Ico] at hm
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hm_lt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hm1_le_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ g (t + 1) - g t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcont_g.comp (f := fun t : ℝ ↦ t + 1) (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_le_N]⟩).sub (hcont_g.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (show M ≤ m by omega))
          (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ g (x + 1) - g x) (deriv g (t + 1) - deriv g t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
        lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    have ht1 : t + 1 ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨by linarith [ht0.1], by linarith [ht.2, hm1_le_N]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by simp)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by simp)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
    (fun t ↦ deriv g (t + 1) - deriv g t) hm_lt1 hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun y hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_le_N])⟩
  have hcont_d1 : ContinuousOn (deriv g) (Set.Icc ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub hx))
      (by simp)).continuousAt).continuousWithinAt
  have hdiff_d1 : DifferentiableOn ℝ (deriv g) (Set.Ioo ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub ⟨hx.1.le, hx.2.le⟩))
      (by simp)).differentiableAt one_ne_zero).differentiableWithinAt
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv g) (by linarith : ξ < ξ + 1)
    hcont_d1 hdiff_d1
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  linarith

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo := hstep_lo (n₁ + r) hmem
      have hhi := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := by
    have hlt : Real.sqrt lam2 * Real.sqrt lam2 < 1 * Real.sqrt lam2 := by
      rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
    exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋
  set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1) hN_mem (by omega)).1
    have hd1 : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hd2 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le (Δ (M + 1))).trans (by linarith),
      (by linarith : Δ n ≤ Δ (N - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiff := (hmono_pair (M + 1) hM_mem (N - 1) hN_mem (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt : Δ (M + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_quarter]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_pos]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk_range n hn
      set m : ℤ := ⌊Δ n⌋
      have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      have hm_k₀ : k₀ ≤ m := by
        by_contra! hlt
        have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
      by_cases hleft : Δ n ≤ (m : ℝ) + θ
      · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
      · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
        · have hm1_k₁ : m + 1 ≤ k₁ := by
            by_contra! hgt
            have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
            linarith [hθ_quarter]
          exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
    · rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne; set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne; have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
        (le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 5 + 2 / Real.sqrt lam2 := fun k _ ↦ by
    have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
      rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
      · rw [show θ = 1 / 4 from min_eq_left hle]
        have : (0 : ℝ) ≤ 2 / Real.sqrt lam2 := by positivity
        linarith
      · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
          show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
        linarith
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have h := (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
      have : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 := by positivity
      linarith
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem : u₀ ∈ Gopen k := Finset.min'_mem (Gopen k) hne
      have hv_mem : v ∈ Gopen k := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico : M + 1 ≤ u₀ ∧ u₀ < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico : M + 1 ≤ v ∧ v < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine (norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_)
          (Or.inl ?_)).trans (by linarith)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by
    have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
      rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
        2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2
        by rw [Real.mul_self_sqrt hlam2.le]]
      exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam2 + 1) := Finset.sum_le_sum fun k hk ↦
          (hB_card k hk).trans (by linarith)
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ hG_sum k hk)
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hk₀_le_k₁ : k₀ ≤ k₁ := by
      have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      exact_mod_cast h.1.trans h.2
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    have : 6 ≤ 6 / Real.sqrt lam2 := by
      rw [show 6 / Real.sqrt lam2 = 6 * (1 / Real.sqrt lam2) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) +
        ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))‖ ≤
      1 + (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) + (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) =
        (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam2) ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
    linarith [show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring]
  linarith [hone_le_inv_sqrt, show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 =
    28 / Real.sqrt lam2 by ring]

private lemma norm_sum_stdExp_le_first_deriv {M N : ℕ} {g : ℝ → ℝ} {lam1 U1 lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam1 : 0 < lam1) (hU1_le : U1 ≤ 1 / 4) (hlam2 : 0 < lam2)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hd1 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam1 ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ U1)
    (hd2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ 1 + 1 / lam1 := by
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hcont_d1 : ContinuousOn (deriv g) (Set.Ioo (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x hx)
      (by simp)).continuousAt).continuousWithinAt
  have hcont_d2 : ContinuousOn (deriv (deriv g)) (Set.Ioo (M : ℝ) (N : ℝ)) := fun x hx ↦ by
    have h1 : ContDiffAt ℝ ⊤ (deriv g) x := ContDiffAt.derivWithin (m := ⊤) (hcd_at x hx) (by simp)
    exact (ContDiffAt.derivWithin (m := (1 : ℕ)) h1 (by simp)).continuousAt.continuousWithinAt
  have hlam1_le_quarter : lam1 ≤ 1 / 4 := by
    have hM_bd := hd1 M ⟨le_rfl, hMN_lt.le⟩; linarith [hM_bd.1, hM_bd.2]
  have hd1_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam1 hcont_d1
    (fun x hx ↦ by simpa [iteratedDeriv_one] using hd1 x ⟨hx.1.le, hx.2.le⟩)
  have hd2_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam2 hcont_d2
    (fun x hx ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2 x ⟨hx.1.le, hx.2.le⟩)
  have hmono_Δ : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ)) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) ≤ g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ)) := by
    rcases hd2_sign with hd2_pos | hd2_neg
    · refine Or.inl ?_
      have hinc_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤
            g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_pos c hc).1
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hinc_step d n₁ hn₁.1 hn₂.2
    · refine Or.inr ?_
      have hdec_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) ≤
            g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_neg c hc).2
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hdec_step d n₁ hn₁.1 hn₂.2
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Ioo (M : ℝ) (N : ℝ), g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = deriv g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    have hdiff_on : DifferentiableOn ℝ g (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ ((hcd_at x ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hx.1,
        lt_of_lt_of_le hx.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩).differentiableAt
        (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt (hcont_g.mono hsub) hdiff_on
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨ξ, ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hξ.1,
      lt_of_lt_of_le hξ.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩, hslope.symm⟩
  rcases hd1_sign with hd1_pos | hd1_neg
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam1 (hlam1_le_quarter.trans (by norm_num))
      (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
    rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam1
      (hlam1_le_quarter.trans (by norm_num)) (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
    rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩

private lemma norm_sum_stdExp_le_half_half_of_two_derivs {g : ℝ → ℝ} {B h A c₁_1 c₂_1 c₁_2 c₂_2 : ℝ}
    (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hc1_1_pos : 0 < c₁_1) (hc1_le_c2_1 : c₁_1 ≤ c₂_1)
    (hc1_2_pos : 0 < c₁_2) (hc1_le_c2_2 : c₁_2 ≤ c₂_2)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)))
    (hd1_bd : ∀ x ∈ Set.Icc B (B + h),
      c₁_1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂_1 * A)
    (hd2_bd : ∀ x ∈ Set.Icc B (B + h),
      c₁_2 * (A * B⁻¹) ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ c₂_2 * (A * B⁻¹)) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      ((18 * c₂_2 + 112 * c₂_1) / Real.sqrt c₁_2 + 1 / c₁_1 + 3) *
        (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
  have hc2_1_pos : 0 < c₂_1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hc2_2_pos : 0 < c₂_2 := lt_of_lt_of_le hc1_2_pos hc1_le_c2_2
  have hB_pos : 0 < B := by linarith
  set C_vdc : ℝ := (18 * c₂_2 + 112 * c₂_1) / Real.sqrt c₁_2
  have hCvdc_nn : 0 ≤ C_vdc := by dsimp [C_vdc]; positivity
  set C₀ : ℝ := C_vdc + 1 / c₁_1 + 3
  have hC₀_ge3 : 3 ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 1 / c₁_1 by positivity]
  have hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · have : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 (by norm_num))
          (Real.one_le_rpow hB (by norm_num))
      linarith [inv_nonneg.mpr hA.le]
    · linarith [(one_le_inv₀ hA).mpr hA1.le,
        show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    exact ((norm_sum_le _ _).trans_eq (by simp)).trans
      (hcard.trans ((by linarith : (3 : ℝ) ≤ C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hsum_ge_one (by linarith))))
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  set lam2 : ℝ := c₁_2 * (A * B⁻¹); set U2 : ℝ := c₂_2 * (A * B⁻¹)
  have hlam2_pos : 0 < lam2 := by positivity
  have hd2_on_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2 :=
    fun x hx ↦ hd2_bd x (hsub_Icc hx)
  by_cases hA_small : c₂_1 * A ≤ 1 / 4
  · have hd1_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        c₁_1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂_1 * A :=
      fun x hx ↦ hd1_bd x (hsub_Icc hx)
    have hkl := norm_sum_stdExp_le_first_deriv hMN (mul_pos hc1_1_pos hA) hA_small hlam2_pos
      (hcd.mono hsub_Icc) hd1_MN hd2_on_MN
    have hinv_eq : 1 / (c₁_1 * A) = (1 / c₁_1) * A⁻¹ := by field_simp [hc1_1_pos.ne', hA.ne']
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 2 + (1 / c₁_1) * A⁻¹ := by linarith [htri_M, hkl, hinv_eq]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]
          nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁_1 by positivity,
            show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  push Not at hA_small
  have hNM_le : ((N - M : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.cast_sub (R := ℝ) (show M ≤ N by omega), hhB]
  have hsqrt_lam2 : Real.sqrt lam2 = Real.sqrt c₁_2 * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [lam2]
    rw [Real.sqrt_mul hc1_2_pos.le, Real.sqrt_mul hA.le, Real.sqrt_eq_rpow A, Real.sqrt_inv,
      Real.sqrt_eq_rpow B, ← Real.rpow_neg hB_pos.le, mul_assoc]
  have hU_div : U2 / Real.sqrt lam2 =
      (c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [U2]; rw [hsqrt_lam2]
    have hA_half : A / A ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_sub hA]; norm_num
    have hB_half : B⁻¹ / B ^ (-(1 / 2 : ℝ)) = B ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_sub hB_pos]; norm_num
    rw [show c₂_2 * (A * B⁻¹) / (Real.sqrt c₁_2 * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (c₂_2 / Real.sqrt c₁_2) * (A / A ^ (1 / 2 : ℝ)) * (B⁻¹ / B ^ (-(1 / 2 : ℝ))) by ring,
      hA_half, hB_half]
  have hB_prod : B * B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos]; norm_num
  by_cases hU2_big : Real.sqrt lam2 ≤ U2
  · have hratio : 1 ≤ U2 / Real.sqrt lam2 := (one_le_div (Real.sqrt_pos.mpr hlam2_pos)).mpr hU2_big
    have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        (2 * c₂_2 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
      calc ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
          ≤ ((N - M : ℕ) : ℝ) * (U2 / Real.sqrt lam2) :=
            ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans
              (le_mul_of_one_le_right (Nat.cast_nonneg _) hratio)
        _ ≤ (2 * B) * ((c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) := by
            rw [hU_div]; exact mul_le_mul_of_nonneg_right hNM_le (by positivity)
        _ = (2 * c₂_2 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
            rw [show (2 * B) * ((c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
              (2 * c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
              hB_prod, mul_assoc]
    have hc_le : 2 * c₂_2 / Real.sqrt c₁_2 ≤ C_vdc :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          linarith [htri_M, htriv.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]; nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁_1 by positivity]
  push Not at hU2_big
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hcont_d2 : ContinuousOn (deriv (deriv g)) (Set.Ioo (M : ℝ) (N : ℝ)) := fun x hx ↦ by
    have h1 : ContDiffAt ℝ ⊤ (deriv g) x :=
      ContDiffAt.derivWithin (m := ⊤) ((hcd.mono hsub_Icc).contDiffAt (Icc_mem_nhds hx.1 hx.2))
        (by simp)
    exact (ContDiffAt.derivWithin (m := (1 : ℕ)) h1 (by simp)).continuousAt.continuousWithinAt
  have hsign := const_sign_of_continuousOn_Ioo hMN_lt hlam2_pos hcont_d2
    (fun x hx ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2_on_MN x ⟨hx.1.le, hx.2.le⟩)
  have hMN_bound : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
    rcases hsign with hpos | hneg
    · exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n)
        (Δ := fun n ↦ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).1)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).2)
    · rw [show ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ = ‖∑ n ∈ Finset.Ioc M N, stdExp (-g n)‖ by
        rw [← norm_star, star_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (g n)]
      exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ -g n)
        (Δ := fun n ↦ (-g ((n + 1 : ℕ) : ℝ)) - (-g (n : ℝ))) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).2])
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).1])
  have hterm1 : 9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
      (18 * c₂_2 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [mul_div_assoc, hU_div]
    calc 9 * ((N - M : ℕ) : ℝ) *
          ((c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))
        ≤ 9 * (2 * B) * ((c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_le (by norm_num))
            (by positivity)
      _ = (18 * c₂_2 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          rw [show 9 * (2 * B) *
              ((c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
            (18 * c₂_2 / Real.sqrt c₁_2) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
            hB_prod, mul_assoc]
  have hterm2 : 28 / Real.sqrt lam2 ≤
      (112 * c₂_1 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    have hA_inv_le : 1 / A ^ (1 / 2 : ℝ) ≤ 4 * c₂_1 * A ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hA _), mul_assoc, ← Real.rpow_add hA,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      linarith [hA_small]
    have hB_inv_eq : 1 / B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hB_pos.le, neg_neg]
    rw [hsqrt_lam2, show 28 / (Real.sqrt c₁_2 * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (28 / Real.sqrt c₁_2) * (1 / A ^ (1 / 2 : ℝ)) * (1 / B ^ (-(1 / 2 : ℝ))) by ring, hB_inv_eq]
    calc (28 / Real.sqrt c₁_2) * (1 / A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)
        ≤ (28 / Real.sqrt c₁_2) * (4 * c₂_1 * A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by gcongr
      _ = (112 * c₂_1 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by ring
  calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
      ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
        linarith [htri_M, hMN_bound, hterm1, hterm2,
          show (18 * c₂_2 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) +
            (112 * c₂_1 / Real.sqrt c₁_2) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) =
            C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) by dsimp [C_vdc]; ring]
    _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
        dsimp [C₀]
        nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁_1 by positivity]

private lemma deriv_bounds_of_hasMonomialSmoothScaleUpTo_two {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hB : 1 ≤ B) (hhB : h ≤ B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleUpTo 2 g B h s A ε) {p : ℕ} (hp : p < 2) :
    ∀ x ∈ Set.Icc B (B + h),
      ((1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * ∏ i ∈ Finset.range p, (s + (i : ℝ))) *
          (A * B ^ (1 - ((p + 1 : ℕ) : ℤ))) ≤ |iteratedDeriv (p + 1) g x| ∧
        |iteratedDeriv (p + 1) g x| ≤
          ((1 + ε) * ∏ i ∈ Finset.range p, (s + (i : ℝ))) *
            (A * B ^ (1 - ((p + 1 : ℕ) : ℤ))) := by
  rcases hasMonomialSmoothScaleUpTo_iff.mp hg with ⟨hs, _, σ, hσ, hbd⟩
  have hB_pos : 0 < B := by linarith
  have hprod_pos : 0 < ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by positivity
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
  have hx_le : x ≤ 2 * B := by linarith [hx.2, hhB]
  set P_val : ℝ := ∏ i ∈ Finset.range p, (s + (i : ℝ))
  set M : ℝ := P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ)))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  have hσ_abs : |σ * (-1 : ℝ) ^ p| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases hσ with rfl | rfl <;> simp
  have hmain_abs : |σ * (-1 : ℝ) ^ p * P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| = M := by
    rw [show σ * (-1 : ℝ) ^ p * P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ))) =
      (σ * (-1 : ℝ) ^ p) * M by dsimp [M]; ring, abs_mul, hσ_abs, one_mul, abs_of_nonneg hM_nn]
  have hp_bd : |iteratedDeriv (p + 1) g x -
      σ * (-1 : ℝ) ^ p * P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤ ε * M := by
    simpa only [P_val, M, mul_assoc] using hbd p hp x hx
  have htri_lo : (1 - ε) * M ≤ |iteratedDeriv (p + 1) g x| := by
    have h1 := abs_sub_abs_le_abs_sub
      (σ * (-1 : ℝ) ^ p * P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
      (iteratedDeriv (p + 1) g x)
    rw [abs_sub_comm] at hp_bd
    linarith [h1.trans hp_bd, hmain_abs]
  have htri_hi : |iteratedDeriv (p + 1) g x| ≤ (1 + ε) * M := by
    have h1 := abs_sub_abs_le_abs_sub (iteratedDeriv (p + 1) g x)
      (σ * (-1 : ℝ) ^ p * P_val * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
    linarith [h1.trans hp_bd, hmain_abs]
  have hexp_neg : -(s + (p : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hx_pow_lo :
      (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))) ≤ x ^ (-(s + (p : ℝ))) := by
    rw [← Real.mul_rpow zero_le_two hB_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le hexp_neg
  have hx_pow_hi : x ^ (-(s + (p : ℝ))) ≤ B ^ (-(s + (p : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hB_pos hx.1 hexp_neg
  have hB_zpow : B ^ s * B ^ (-(s + (p : ℝ))) = B ^ (1 - ((p + 1 : ℕ) : ℤ)) := by
    rw [← Real.rpow_add hB_pos, ← Real.rpow_intCast B (1 - ((p + 1 : ℕ) : ℤ))]
    congr 1; push_cast; ring
  have hPA_nn : 0 ≤ P_val * (A * B ^ s) :=
    mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s))
  refine ⟨?_, ?_⟩
  · calc (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * P_val * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ)))
        = (1 - ε) * (P_val * (A * B ^ s) *
            ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))))) := by
          rw [← hB_zpow]; ring
      _ ≤ (1 - ε) * M :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_lo hPA_nn) (by linarith)
      _ ≤ |iteratedDeriv (p + 1) g x| := htri_lo
  · calc |iteratedDeriv (p + 1) g x|
        ≤ (1 + ε) * M := htri_hi
      _ ≤ (1 + ε) * (P_val * (A * B ^ s) * B ^ (-(s + (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_hi hPA_nn) (by linarith)
      _ = (1 + ε) * P_val * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ))) := by rw [← hB_zpow]; ring

/-- Non-trivial positive witness for `CircleMethod.IsFiniteJetExponentPair`: van der Corput's pair
$(1/2, 1/2)$ is a finite-jet exponent pair (requiring only $P = 2$ derivatives), proved
unconditionally via Kusmin--Landau and second-derivative bounds. -/
theorem isFiniteJetExponentPair_half_half : IsFiniteJetExponentPair (1 / 2) (1 / 2) := by
  rw [isFiniteJetExponentPair_iff]
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, fun s hs ↦ ?_⟩
  set c₁_1 : ℝ := (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + (0 : ℝ))) *
    ∏ i ∈ Finset.range 0, (s + (i : ℝ))
  set c₂_1 : ℝ := (1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range 0, (s + (i : ℝ))
  set c₁_2 : ℝ := (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + (1 : ℝ))) *
    ∏ i ∈ Finset.range 1, (s + (i : ℝ))
  set c₂_2 : ℝ := (1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range 1, (s + (i : ℝ))
  set C : ℝ := (18 * c₂_2 + 112 * c₂_1) / Real.sqrt c₁_2 + 1 / c₁_1 + 3
  have hc1_1_pos : 0 < c₁_1 := by dsimp [c₁_1]; positivity
  have hc1_2_pos : 0 < c₁_2 := by
    dsimp [c₁_2]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _))
      (Finset.prod_pos fun i _ ↦ by positivity)
  have hc2_1_pos : 0 < c₂_1 := by dsimp [c₂_1]; positivity
  have hc2_2_pos : 0 < c₂_2 := by
    dsimp [c₂_2]; exact mul_pos (by norm_num) (Finset.prod_pos fun i _ ↦ by positivity)
  have hc1_le_c2_1 : c₁_1 ≤ c₂_1 := by
    dsimp [c₁_1, c₂_1]
    have h2 : (2 : ℝ) ^ (-(s + 0)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hp : 0 ≤ ∏ i ∈ Finset.range 0, (s + (i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by norm_num) h2).trans (by norm_num)) hp
  have hc1_le_c2_2 : c₁_2 ≤ c₂_2 := by
    dsimp [c₁_2, c₂_2]
    have h2 : (2 : ℝ) ^ (-(s + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hp : 0 ≤ ∏ i ∈ Finset.range 1, (s + (i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by norm_num) h2).trans (by norm_num)) hp
  refine ⟨2, 1 / 4, by norm_num, by norm_num, C, by positivity, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hd0 := deriv_bounds_of_hasMonomialSmoothScaleUpTo_two hB hhB hA.le (by norm_num)
    (by norm_num) hg (p := 0) (by decide)
  have hd1 := deriv_bounds_of_hasMonomialSmoothScaleUpTo_two hB hhB hA.le (by norm_num)
    (by norm_num) hg (p := 1) (by decide)
  exact norm_sum_stdExp_le_half_half_of_two_derivs hB hh1 hhB hA hc1_1_pos hc1_le_c2_1
    hc1_2_pos hc1_le_c2_2 (hasMonomialSmoothScaleUpTo_iff.mp hg).2.1
    (fun x hx ↦ by simpa [c₁_1, c₂_1] using hd0 x hx)
    (fun x hx ↦ by
      simpa [c₁_2, c₂_2, show (1 - ((1 + 1 : ℕ) : ℤ) : ℤ) = -1 by decide, zpow_neg_one] using
        hd1 x hx)

/-- Negative witness for `CircleMethod.IsFiniteJetExponentPair`: $(-1, 1)$ is not a finite-jet
exponent pair because $\kappa = -1 < 0$. -/
theorem not_isFiniteJetExponentPair_neg : ¬ IsFiniteJetExponentPair (-1) 1 := by
  intro h; rw [isFiniteJetExponentPair_iff] at h; linarith [h.1]

end FiniteJetExponentPair


/-! ### Open exponent-pair conjectures -/

section Conjectures

/-- **Classical Exponent Pair Conjecture** (E. Phillips, *The zeta-function of Riemann; further
developments of van der Corput's method*, Quart. J. Math. Oxford **4** (1933), 209--225;
S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge Univ.
Press, 1991, Chapter 3, p. 58): for every $\varepsilon \in (0, 1/2]$, $(\varepsilon, 1/2 +
\varepsilon)$ is a Graham--Kolesnik exponent pair (`CircleMethod.IsExponentPair`). -/
def ExponentPairConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsExponentPair ε (1 / 2 + ε)

/-- Definitional equality for `CircleMethod.ExponentPairConjecture`. -/
theorem exponentPairConjecture_def :
    ExponentPairConjecture =
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsExponentPair ε (1 / 2 + ε)) := by rfl

/-- Unfolding equivalence for `CircleMethod.ExponentPairConjecture`. -/
@[simp, grind =]
theorem exponentPairConjecture_iff :
    ExponentPairConjecture ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsExponentPair ε (1 / 2 + ε) := by rfl

/-- **Finite-Jet Exponent Pair Conjecture** (E. Phillips, *Quart. J. Math. Oxford* **4** (1933),
209--225; S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge
Univ. Press, 1991, Chapter 3, p. 58): for every $\varepsilon \in (0, 1/2]$,
$(\varepsilon, 1/2 + \varepsilon)$ is a finite-jet exponent pair
(`CircleMethod.IsFiniteJetExponentPair`), i.e., its exponential sum estimate requires monomial
derivative control only up to some finite order $P(\varepsilon, s) \in \mathbb{N}$. -/
def FiniteJetExponentPairConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsFiniteJetExponentPair ε (1 / 2 + ε)

/-- Definitional equality for `CircleMethod.FiniteJetExponentPairConjecture`. -/
theorem finiteJetExponentPairConjecture_def :
    FiniteJetExponentPairConjecture =
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsFiniteJetExponentPair ε (1 / 2 + ε)) := by rfl

/-- Unfolding equivalence for `CircleMethod.FiniteJetExponentPairConjecture`. -/
@[simp, grind =]
theorem finiteJetExponentPairConjecture_iff :
    FiniteJetExponentPairConjecture ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsFiniteJetExponentPair ε (1 / 2 + ε) := by rfl

/-- The finite-jet exponent pair conjecture (`CircleMethod.FiniteJetExponentPairConjecture`)
implies the classical all-order exponent pair conjecture (`CircleMethod.ExponentPairConjecture`). -/
theorem FiniteJetExponentPairConjecture.exponentPairConjecture
    (h : FiniteJetExponentPairConjecture) : ExponentPairConjecture :=
  fun ε hε0 hε_half ↦ (h ε hε0 hε_half).isExponentPair

end Conjectures

/-! ### Discrete Abel partial summation for smooth phase perturbations -/

section PhasePerturbation

/-- **Discrete Abel partial summation for additive phase perturbations**: if $M \le N$, $\Psi$ is
differentiable with $|\Psi'(x)| \le L$ on $[M, N]$, and all partial exponential sums
$\sum_{M < m \le K} e(g(m))$ ($M \le K \le N$) have norm at most $S \ge 0$, then
$$\left|\sum_{M < m \le N} e(g(m) + \Psi(m))\right| \le
\bigl(1 + 2\pi L (N - M)\bigr) S.$$ -/
theorem norm_sum_Ioc_stdExp_add_le_of_deriv_le {M N : ℕ} {g : ℕ → ℝ} {Ψ : ℝ → ℝ} {L S : ℝ}
    (hMN : M ≤ N) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hdiff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), DifferentiableAt ℝ Ψ x ∧ |deriv Ψ x| ≤ L)
    (hsum : ∀ K ∈ Finset.Icc M N, ‖∑ m ∈ Finset.Ioc M K, stdExp (g m)‖ ≤ S) :
    ‖∑ m ∈ Finset.Ioc M N, stdExp (g m + Ψ m)‖ ≤
      (1 + 2 * Real.pi * L * ((N - M : ℕ) : ℝ)) * S := by
  set T : ℕ → ℂ := fun K ↦ ∑ m ∈ Finset.Ioc M K, stdExp (g m)
  have hT_M : T M = 0 := by simp [T]
  have hT_step : ∀ m : ℕ, M < m → stdExp (g m) = T m - T (m - 1) := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have hins : Finset.Ioc M (M + k + 1) = insert (M + k + 1) (Finset.Ioc M (M + k)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : M + k + 1 ∉ Finset.Ioc M (M + k) := by simp
    change stdExp (g (M + k + 1)) = T (M + k + 1) - T (M + k + 1 - 1)
    have hsub_eq : M + k + 1 - 1 = M + k := by omega
    rw [hsub_eq]
    dsimp [T]
    rw [hins, Finset.sum_insert hnotmem]
    ring
  have habel : ∀ K : ℕ, M ≤ K →
      ∑ m ∈ Finset.Ioc M K, stdExp (g m) * stdExp (Ψ m) =
        T K * stdExp (Ψ K) -
          ∑ k ∈ Finset.Ico (M + 1) K, T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k)) := by
    intro K hK
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    induction d with
    | zero => simp [hT_M]
    | succ r ih =>
      have hins1 : Finset.Ioc M (M + (r + 1)) = insert (M + r + 1) (Finset.Ioc M (M + r)) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hins1, Finset.sum_insert (by simp), ih (Nat.le_add_right M r)]
      rcases eq_or_ne r 0 with rfl | hr
      · simp [hT_M, hT_step (M + 1) (by omega)]
      · have hins2 : Finset.Ico (M + 1) (M + (r + 1)) =
            insert (M + r) (Finset.Ico (M + 1) (M + r)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins2, Finset.sum_insert (by simp), hT_step (M + r + 1) (by omega)]
        simp only [Nat.add_sub_cancel, show (M + (r + 1) : ℕ) = M + r + 1 by omega]
        push_cast
        ring
  have hsum_eq : ∑ m ∈ Finset.Ioc M N, stdExp (g m + Ψ m) =
      ∑ m ∈ Finset.Ioc M N, stdExp (g m) * stdExp (Ψ m) :=
    Finset.sum_congr rfl fun m _ ↦ stdExp_add (g m) (Ψ m)
  rw [hsum_eq, habel N hMN]
  have hTK_bd : ∀ k ∈ Finset.Icc M N, ‖T k‖ ≤ S := hsum
  have hstep_lip : ∀ k ∈ Finset.Ico (M + 1) N,
      ‖stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k)‖ ≤ 2 * Real.pi * L := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ k by omega))
        (by exact_mod_cast (show k + 1 ≤ N by omega))
    have hcont : ContinuousOn Ψ (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ (hdiff x (hsub hx)).1.continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ Ψ (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ (hdiff x (hsub ⟨hx.1.le, hx.2.le⟩)).1.differentiableWithinAt
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Ψ hlt hcont hdiff_on
    rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
    have hξ_mem : ξ ∈ Set.Icc (M : ℝ) (N : ℝ) := hsub ⟨hξ.1.le, hξ.2.le⟩
    calc ‖stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k)‖
        ≤ 2 * Real.pi * |Ψ ((k + 1 : ℕ) : ℝ) - Ψ k| := norm_stdExp_sub_stdExp_le _ _
      _ = 2 * Real.pi * |deriv Ψ ξ| := by rw [← hslope]
      _ ≤ 2 * Real.pi * L :=
          mul_le_mul_of_nonneg_left (hdiff ξ hξ_mem).2 (mul_nonneg zero_le_two Real.pi_pos.le)
  have hmain_bd : ‖T N * stdExp (Ψ N)‖ ≤ S := by
    rw [norm_mul, norm_stdExp, mul_one]
    exact hTK_bd N (Finset.mem_Icc.mpr ⟨hMN, le_rfl⟩)
  have htail_bd :
      ‖∑ k ∈ Finset.Ico (M + 1) N, T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k))‖ ≤
        ((N - M : ℕ) : ℝ) * (S * (2 * Real.pi * L)) := by
    calc ‖∑ k ∈ Finset.Ico (M + 1) N, T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k))‖
        ≤ ∑ k ∈ Finset.Ico (M + 1) N,
            ‖T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico (M + 1) N, S * (2 * Real.pi * L) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul]
          have hk_Icc : k ∈ Finset.Icc M N := by
            rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact mul_le_mul (hTK_bd k hk_Icc) (hstep_lip k hk) (norm_nonneg _) hS
      _ = ((Finset.Ico (M + 1) N).card : ℝ) * (S * (2 * Real.pi * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N - M : ℕ) : ℝ) * (S * (2 * Real.pi * L)) := by
          have hcard : (Finset.Ico (M + 1) N).card ≤ N - M := by rw [Nat.card_Ico]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg hS (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL))
  calc ‖T N * stdExp (Ψ N) -
          ∑ k ∈ Finset.Ico (M + 1) N, T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k))‖
      ≤ ‖T N * stdExp (Ψ N)‖ +
          ‖∑ k ∈ Finset.Ico (M + 1) N, T k * (stdExp (Ψ ((k + 1 : ℕ) : ℝ)) - stdExp (Ψ k))‖ :=
        norm_sub_le _ _
    _ ≤ S + ((N - M : ℕ) : ℝ) * (S * (2 * Real.pi * L)) := add_le_add hmain_bd htail_bd
    _ = (1 + 2 * Real.pi * L * ((N - M : ℕ) : ℝ)) * S := by ring

end PhasePerturbation

end CircleMethod
