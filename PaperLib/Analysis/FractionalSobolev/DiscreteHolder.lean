module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Generalized Discrete Hölder, Dyadic Level-Set, and Weighted Integral Hölder Inequalities

This module provides three reusable analytic inequalities in `ℝ≥0∞` and `ℝ` used in fractional
Sobolev and fractional Hardy–Sobolev embeddings:

1. **Generalized discrete Hölder inequality**: for `t₁, t₂ ≥ 0` with `1 ≤ t₁ + t₂` and
   nonnegative families `x, y : ι → ℝ≥0∞` (or summable nonnegative `x, y : ι → ℝ`),
   $$\sum_k x_k^{t_1} y_k^{t_2} \le \left(\sum_k x_k\right)^{t_1} \left(\sum_k y_k\right)^{t_2},$$
   together with the single-sequence superadditivity inequality $\sum_k x_k^t \le (\sum_k x_k)^t$
   for `1 ≤ t`, summability certificates, and a sharpness counterexample for `t₁ + t₂ < 1`.
2. **Dyadic level-set sum inequality**: with the critical fractional Sobolev exponent
   `PaperLib.Real.fractionalSobolevExp n s p = n * p / (n - s * p)`, for `0 < s`, `0 < p`,
   `s * p < n`, an upper cutoff `N : ℤ`, and a bounded, nonnegative, non-increasing sequence
   `a : ℤ → ℝ≥0∞` (or `ℝ`) vanishing for `i ≥ N`,
   $$\sum_{i \in \mathbb{Z}} 2^{p i} a_i^{(n - s p)/n}
     \le 2^{p_s^*} \sum_{i \in \mathbb{Z},\, a_i \neq 0} 2^{p i} a_i^{-s p / n} a_{i+1},$$
   together with its re-indexed `i - 1` form (with prefactor `2 ^ (p_s^* - p)`) and summability
   certificates.
3. **Two-exponent weighted Hölder integral inequality**: on a normed Borel space `E` with a
   measure `μ` satisfying `μ {0} = 0`, for `0 < τ < α`, real exponents `γ, β`, a set `s : Set E`,
   and an a.e. measurable `u : E → ℝ`,
   $$\int_s \|x\|^{\tau\gamma} |u(x)|^\tau \, d\mu
     \le \left(\int_s \|x\|^{\beta\alpha} |u(x)|^\alpha \, d\mu\right)^{\tau/\alpha}
         \left(\int_s \|x\|^{\tau\alpha(\gamma - \beta)/(\alpha - \tau)} \, d\mu\right)^{
           (\alpha - \tau)/\alpha},$$
   in Lebesgue (`ℝ≥0∞`) and Bochner (`ℝ`) formulations, plus a sharpness counterexample.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `PaperLib.ENNReal.tsum_rpow_le_rpow_tsum`: superadditivity `∑' k, x k ^ t ≤ (∑' k, x k) ^ t`
  for `1 ≤ t`.
* `PaperLib.ENNReal.tsum_rpow_mul_rpow_le`: generalized discrete Hölder inequality in `ℝ≥0∞`.
* `PaperLib.Real.summable_rpow_of_one_le`, `PaperLib.Real.tsum_rpow_le_rpow_tsum`:
  `ℝ` superadditivity for `1 ≤ t`.
* `PaperLib.Real.summable_rpow_mul_rpow`, `PaperLib.Real.tsum_rpow_mul_rpow_le`:
  generalized discrete Hölder inequality in `ℝ`.
* `PaperLib.Real.not_tsum_rpow_mul_rpow_le_of_add_lt_one`: sharpness counterexample on `Fin 2`.
* `PaperLib.Real.fractionalSobolevExp`: critical fractional Sobolev exponent `n * p / (n - s * p)`
  with `PaperLib.Real.fractionalSobolevExp_def`, `PaperLib.Real.fractionalSobolevExp_pos`,
  `PaperLib.Real.one_div_fractionalSobolevExp`, and `PaperLib.Real.div_fractionalSobolevExp`.
* `PaperLib.ENNReal.tsum_two_pow_mul_rpow_ne_top`,
  `PaperLib.ENNReal.tsum_two_pow_mul_rpow_le_shifted`,
  `PaperLib.ENNReal.tsum_two_pow_mul_rpow_le_prev`:
  dyadic level-set finiteness and inequalities in `ℝ≥0∞`.
* `PaperLib.Real.summable_two_pow_mul_rpow`, `PaperLib.Real.summable_two_pow_mul_rpow_shifted`,
  `PaperLib.Real.summable_two_pow_mul_rpow_prev`: summability certificates in `ℝ`.
* `PaperLib.Real.tsum_two_pow_mul_rpow_le_shifted`,
  `PaperLib.Real.tsum_two_pow_mul_rpow_le_prev`: dyadic level-set sum inequalities in `ℝ`.
* `PaperLib.MeasureTheory.lintegral_norm_rpow_mul_abs_rpow_le`: two-exponent weighted Hölder
  inequality for Lebesgue integrals on normed Borel spaces with `μ {0} = 0`.
* `PaperLib.MeasureTheory.integrableOn_norm_rpow_mul_abs_rpow`,
  `PaperLib.MeasureTheory.setIntegral_norm_rpow_mul_abs_rpow_le`:
  Bochner integral counterparts in `ℝ`.
* `PaperLib.MeasureTheory.not_lintegral_norm_rpow_mul_abs_rpow_le_of_atom_zero`:
  sharpness counterexample on `ℝ` showing necessity of `μ {0} = 0`.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev spaces",
  *Bulletin des Sciences Mathématiques* **136** (2012), no. 5, 521–573,
  doi:10.1016/j.bulsci.2011.12.004.
* R. L. Frank, R. Seiringer, "Non-linear ground state representations and sharp Hardy
  inequalities", *Journal of Functional Analysis* **255** (2008), no. 12, 3407–3430,
  doi:10.1016/j.jfa.2008.05.015.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017, doi:10.1090/gsm/181.
* V. Maz'ya, *Sobolev Spaces with Applications to Elliptic Partial Differential Equations*,
  2nd ed., Grundlehren der mathematischen Wissenschaften 342, Springer, 2011,
  doi:10.1007/978-3-642-15564-2.
* G. Palatucci, A. Pisante, "Improved Sobolev embeddings, profile decomposition, and
  concentration-compactness for fractional Sobolev spaces", *Calculus of Variations and Partial
  Differential Equations* **50** (2014), 799–829, doi:10.1007/s00526-013-0656-y.
* Gyula Csató, Prosenjit Roy, *A fractional Hardy-Sobolev inequality of Michael-Simon type on
  convex hypersurfaces*, arXiv:2407.12439 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset _root_.MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Generalized discrete Hölder inequality -/

namespace PaperLib.ENNReal

private lemma finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞)
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ k ∈ s, x k ^ t ≤ (∑ k ∈ s, x k) ^ t := by
  classical
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  induction s using Finset.induction_on with
  | empty => simp [ht_pos]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add (x i) (∑ k ∈ s, x k) ht)

private lemma finset_sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ≥0∞)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : 1 ≤ t₁ + t₂) :
    ∑ k ∈ s, x k ^ t₁ * y k ^ t₂ ≤ (∑ k ∈ s, x k) ^ t₁ * (∑ k ∈ s, y k) ^ t₂ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp only [ENNReal.rpow_zero, one_mul]
    exact finset_sum_rpow_le_rpow_sum s y (by linarith)
  rcases ht₂.eq_or_lt with rfl | ht₂_pos
  · simp only [ENNReal.rpow_zero, mul_one]
    exact finset_sum_rpow_le_rpow_sum s x (by linarith)
  set r : ℝ := t₁ + t₂
  have hr_pos : 0 < r := zero_lt_one.trans_le ht
  set p : ℝ := t₁ / r
  set q : ℝ := t₂ / r
  have hp_pos : 0 < p := div_pos ht₁_pos hr_pos
  have hq_pos : 0 < q := div_pos ht₂_pos hr_pos
  have hpq_sum : p + q = 1 := by
    simp only [p, q, ← add_div]
    exact div_self hr_pos.ne'
  have hconj : (1 / p).HolderConjugate (1 / q) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_div, one_lt_inv₀ hp_pos]; linarith
    · simp [hpq_sum]
  have hrewrite : ∀ k, x k ^ t₁ * y k ^ t₂ = (x k ^ p * y k ^ q) ^ r := fun k ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    simp [p, q, div_mul_cancel₀ _ hr_pos.ne']
  calc ∑ k ∈ s, x k ^ t₁ * y k ^ t₂
      = ∑ k ∈ s, (x k ^ p * y k ^ q) ^ r := Finset.sum_congr rfl fun k _ ↦ hrewrite k
    _ ≤ (∑ k ∈ s, x k ^ p * y k ^ q) ^ r :=
        finset_sum_rpow_le_rpow_sum s (fun k ↦ x k ^ p * y k ^ q) ht
    _ ≤ ((∑ k ∈ s, (x k ^ p) ^ (1 / p)) ^ (1 / (1 / p)) *
          (∑ k ∈ s, (y k ^ q) ^ (1 / q)) ^ (1 / (1 / q))) ^ r := by
        gcongr
        exact ENNReal.inner_le_Lp_mul_Lq s (fun k ↦ x k ^ p) (fun k ↦ y k ^ q) hconj
    _ = (∑ k ∈ s, x k) ^ t₁ * (∑ k ∈ s, y k) ^ t₂ := by
        simp only [← ENNReal.rpow_mul, one_div_div, mul_one_div_cancel hp_pos.ne',
          mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        simp [p, q, div_mul_cancel₀ _ hr_pos.ne']

/-- Superadditivity of `t`-th powers for infinite series in `ℝ≥0∞`: if `1 ≤ t`, then
`∑' k, x k ^ t ≤ (∑' k, x k) ^ t`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (x : ι → ℝ≥0∞) {t : ℝ} (ht : 1 ≤ t) :
    ∑' k : ι, x k ^ t ≤ (∑' k : ι, x k) ^ t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (finset_sum_rpow_le_rpow_sum s x ht).trans ?_
  exact ENNReal.rpow_le_rpow (sum_le_tsum s) ht_pos.le

/-- **Generalized discrete Hölder inequality** in `ℝ≥0∞`: for any index type `ι`,
`x y : ι → ℝ≥0∞`, and `t₁ t₂ : ℝ` with `0 ≤ t₁`, `0 ≤ t₂`, and `1 ≤ t₁ + t₂`,
`∑' k, x k ^ t₁ * y k ^ t₂ ≤ (∑' k, x k) ^ t₁ * (∑' k, y k) ^ t₂`. -/
theorem tsum_rpow_mul_rpow_le {ι : Type*} (x y : ι → ℝ≥0∞) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : 1 ≤ t₁ + t₂) :
    ∑' k : ι, x k ^ t₁ * y k ^ t₂ ≤ (∑' k : ι, x k) ^ t₁ * (∑' k : ι, y k) ^ t₂ := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (finset_sum_rpow_mul_rpow_le s x y ht₁ ht₂ ht).trans ?_
  gcongr
  · exact sum_le_tsum s
  · exact sum_le_tsum s

end PaperLib.ENNReal

namespace PaperLib.Real

private lemma tsum_ofReal_rpow_le {ι : Type*} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hxs : Summable x) {t : ℝ} (ht : 1 ≤ t) :
    ∑' k : ι, ENNReal.ofReal (x k ^ t) ≤ ENNReal.ofReal ((∑' k : ι, x k) ^ t) := by
  have ht_nn : 0 ≤ t := zero_le_one.trans ht
  have hsum_x : 0 ≤ ∑' k : ι, x k := tsum_nonneg hx
  have hlhs : (fun k ↦ ENNReal.ofReal (x k ^ t)) = fun k ↦ ENNReal.ofReal (x k) ^ t := by
    ext k; exact (ENNReal.ofReal_rpow_of_nonneg (hx k) ht_nn).symm
  rw [hlhs]
  refine (ENNReal.tsum_rpow_le_rpow_tsum (fun k ↦ ENNReal.ofReal (x k)) ht).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hx hxs, ENNReal.ofReal_rpow_of_nonneg hsum_x ht_nn]

/-- Summability of `k ↦ x k ^ t` for nonnegative summable `x : ι → ℝ` when `1 ≤ t`. -/
theorem summable_rpow_of_one_le {ι : Type*} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hxs : Summable x) {t : ℝ} (ht : 1 ≤ t) :
    Summable fun k : ι ↦ x k ^ t := by
  have hne : ∑' k : ι, ENNReal.ofReal (x k ^ t) ≠ ⊤ :=
    ((tsum_ofReal_rpow_le hx hxs ht).trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.summable_toReal hne).congr fun k ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hx k) t)

/-- Superadditivity of `t`-th powers for summable nonnegative real families: if `1 ≤ t`, then
`∑' k, x k ^ t ≤ (∑' k, x k) ^ t`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hxs : Summable x) {t : ℝ} (ht : 1 ≤ t) :
    ∑' k : ι, x k ^ t ≤ (∑' k : ι, x k) ^ t := by
  have hpow_nn : ∀ k, 0 ≤ x k ^ t := fun k ↦ Real.rpow_nonneg (hx k) t
  have hle := tsum_ofReal_rpow_le hx hxs ht
  rw [← ENNReal.ofReal_tsum_of_nonneg hpow_nn (summable_rpow_of_one_le hx hxs ht)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (tsum_nonneg hx) t)).mp hle

private lemma tsum_ofReal_rpow_mul_rpow_le {ι : Type*} {x y : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (hxs : Summable x) (hys : Summable y)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : 1 ≤ t₁ + t₂) :
    ∑' k : ι, ENNReal.ofReal (x k ^ t₁ * y k ^ t₂) ≤
      ENNReal.ofReal ((∑' k : ι, x k) ^ t₁ * (∑' k : ι, y k) ^ t₂) := by
  have hsum_x : 0 ≤ ∑' k : ι, x k := tsum_nonneg hx
  have hsum_y : 0 ≤ ∑' k : ι, y k := tsum_nonneg hy
  have h_enn := ENNReal.tsum_rpow_mul_rpow_le
    (fun k ↦ ENNReal.ofReal (x k)) (fun k ↦ ENNReal.ofReal (y k)) ht₁ ht₂ ht
  have hlhs : (fun k ↦ ENNReal.ofReal (x k ^ t₁ * y k ^ t₂)) =
      fun k ↦ ENNReal.ofReal (x k) ^ t₁ * ENNReal.ofReal (y k) ^ t₂ := by
    ext k
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hx k) t₁),
      ENNReal.ofReal_rpow_of_nonneg (hx k) ht₁, ENNReal.ofReal_rpow_of_nonneg (hy k) ht₂]
  rw [hlhs]
  refine h_enn.trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hx hxs, ← ENNReal.ofReal_tsum_of_nonneg hy hys,
    ENNReal.ofReal_rpow_of_nonneg hsum_x ht₁, ENNReal.ofReal_rpow_of_nonneg hsum_y ht₂,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hsum_x t₁)]

/-- Summability of `k ↦ x k ^ t₁ * y k ^ t₂` for nonnegative summable `x, y : ι → ℝ` when
`0 ≤ t₁`, `0 ≤ t₂`, and `1 ≤ t₁ + t₂`. -/
theorem summable_rpow_mul_rpow {ι : Type*} {x y : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (hxs : Summable x) (hys : Summable y)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : 1 ≤ t₁ + t₂) :
    Summable fun k : ι ↦ x k ^ t₁ * y k ^ t₂ := by
  have hne : ∑' k : ι, ENNReal.ofReal (x k ^ t₁ * y k ^ t₂) ≠ ⊤ :=
    ((tsum_ofReal_rpow_mul_rpow_le hx hy hxs hys ht₁ ht₂ ht).trans_lt ENNReal.ofReal_lt_top).ne
  refine (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal ?_
  exact mul_nonneg (Real.rpow_nonneg (hx k) t₁) (Real.rpow_nonneg (hy k) t₂)

/-- **Generalized discrete Hölder inequality** in `ℝ`: for nonnegative summable families
`x y : ι → ℝ` and exponents `0 ≤ t₁`, `0 ≤ t₂` with `1 ≤ t₁ + t₂`,
`∑' k, x k ^ t₁ * y k ^ t₂ ≤ (∑' k, x k) ^ t₁ * (∑' k, y k) ^ t₂`. -/
theorem tsum_rpow_mul_rpow_le {ι : Type*} {x y : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (hxs : Summable x) (hys : Summable y)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : 1 ≤ t₁ + t₂) :
    ∑' k : ι, x k ^ t₁ * y k ^ t₂ ≤ (∑' k : ι, x k) ^ t₁ * (∑' k : ι, y k) ^ t₂ := by
  have hprod_nn : ∀ k, 0 ≤ x k ^ t₁ * y k ^ t₂ := fun k ↦
    mul_nonneg (Real.rpow_nonneg (hx k) t₁) (Real.rpow_nonneg (hy k) t₂)
  have hle := tsum_ofReal_rpow_mul_rpow_le hx hy hxs hys ht₁ ht₂ ht
  rw [← ENNReal.ofReal_tsum_of_nonneg hprod_nn
    (summable_rpow_mul_rpow hx hy hxs hys ht₁ ht₂ ht)] at hle
  have hrhs_nn : 0 ≤ (∑' k : ι, x k) ^ t₁ * (∑' k : ι, y k) ^ t₂ :=
    mul_nonneg (Real.rpow_nonneg (tsum_nonneg hx) t₁) (Real.rpow_nonneg (tsum_nonneg hy) t₂)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle

/-- Nontrivial positive witness for the generalized discrete Hölder inequality on `Fin 2`:
for `x = ![1, 2]`, `y = ![2, 1]`, and `t₁ = t₂ = 1`, all hypotheses hold and the inequality
evaluates strictly to `4 ≤ 9`. -/
private theorem tsum_rpow_mul_rpow_witness :
    let x : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![2, 1]
    (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ Summable x ∧ Summable y ∧
      (∑' k : Fin 2, x k ^ (1 : ℝ) * y k ^ (1 : ℝ)) = 4 ∧
      ((∑' k : Fin 2, x k) ^ (1 : ℝ) * (∑' k : Fin 2, y k) ^ (1 : ℝ)) = 9 := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num,
    Summable.of_finite, Summable.of_finite, ?_, ?_⟩
  · simp [tsum_fintype, Fin.sum_univ_two]; norm_num
  · simp [tsum_fintype, Fin.sum_univ_two]; norm_num

/-- Sharpness counterexample for the generalized discrete Hölder inequality: whenever
`t₁ + t₂ < 1`, constant-`1` sequences on the nontrivial carrier `Fin 2` strictly violate
`∑' k, x k ^ t₁ * y k ^ t₂ ≤ (∑' k, x k) ^ t₁ * (∑' k, y k) ^ t₂`. -/
theorem not_tsum_rpow_mul_rpow_le_of_add_lt_one {t₁ t₂ : ℝ} (ht : t₁ + t₂ < 1) :
    ∃ x y : Fin 2 → ℝ, (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧
      (∑' k : Fin 2, x k) ^ t₁ * (∑' k : Fin 2, y k) ^ t₂ <
        ∑' k : Fin 2, x k ^ t₁ * y k ^ t₂ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, ?_⟩
  simp only [tsum_fintype, Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Real.rpow_add two_pos]
  calc (2 : ℝ) ^ (t₁ + t₂)
      < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ht
    _ = 2 := Real.rpow_one 2

end PaperLib.Real

/-! ### 2. Critical fractional Sobolev exponent and dyadic level-set sum inequality -/

namespace PaperLib.Real

/-- Critical fractional Sobolev exponent `p_s^* = n * p / (n - s * p)` in dimension `n` for
order `s` and integrability exponent `p`. -/
def fractionalSobolevExp (n : ℕ) (s p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) - s * p)

theorem fractionalSobolevExp_def (n : ℕ) (s p : ℝ) :
    fractionalSobolevExp n s p = (n : ℝ) * p / ((n : ℝ) - s * p) := by
  rw [fractionalSobolevExp]

@[simp, grind =]
theorem fractionalSobolevExp_zero_left (s p : ℝ) :
    fractionalSobolevExp 0 s p = 0 := by
  simp [fractionalSobolevExp]

@[simp, grind =]
theorem fractionalSobolevExp_zero_right (n : ℕ) (s : ℝ) :
    fractionalSobolevExp n s 0 = 0 := by
  simp [fractionalSobolevExp]

/-- Positivity of `PaperLib.Real.fractionalSobolevExp n s p` when `0 < n`, `0 < p`, and
`s * p < n`. -/
theorem fractionalSobolevExp_pos {n : ℕ} {s p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hsp : s * p < n) :
    0 < fractionalSobolevExp n s p := by
  rw [fractionalSobolevExp_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hp) (sub_pos.mpr hsp)

/-- Reciprocal identity `1 / p_s^* = 1 / p - s / n` for `n ≠ 0` and `p ≠ 0`. -/
theorem one_div_fractionalSobolevExp {n : ℕ} {s p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) :
    1 / fractionalSobolevExp n s p = 1 / p - s / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [fractionalSobolevExp_def, one_div_div, sub_div]
  field_simp [hn', hp]

/-- Ratio identity `p / p_s^* = (n - s * p) / n` for `p ≠ 0`. -/
theorem div_fractionalSobolevExp {n : ℕ} {s p : ℝ} (hp : p ≠ 0) :
    p / fractionalSobolevExp n s p = ((n : ℝ) - s * p) / (n : ℝ) := by
  rw [fractionalSobolevExp_def, div_div_eq_mul_div]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn', hp]

end PaperLib.Real

namespace PaperLib.ENNReal

private lemma ofReal_two_rpow (x : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ x) = (2 : ℝ≥0∞) ^ x := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma tsum_dyadic_ne_top {p : ℝ} (hp : 0 < p) (N : ℤ) :
    (∑' i : ℤ, if i < N then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) ≠ ⊤ := by
  let f : ℕ → ℤ := fun k ↦ N - 1 - (k : ℤ)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by dsimp only [f] at h; omega
  have htsum_eq :
      (∑' i : ℤ, if i < N then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) =
        ∑' k : ℕ, (2 : ℝ≥0∞) ^ (p * ((f k : ℤ) : ℝ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ f k.val) ?_ ?_ ?_
    · intro k₁ k₂ h; exact Subtype.ext (hf_inj h)
    · intro i hi
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      refine ⟨⟨(N - 1 - i).toNat, ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq]
        exact (ENNReal.rpow_pos (by positivity) ENNReal.ofNat_ne_top).ne'
      · dsimp only [f]; omega
    · intro k
      have hlt : f k.val < N := by dsimp only [f]; omega
      simp [hlt, ofReal_two_rpow]
  rw [htsum_eq]
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞) ^ (p * ((f k : ℤ) : ℝ)) =
      (2 : ℝ≥0∞) ^ (p * ((N - 1 : ℤ) : ℝ)) * ((2 : ℝ≥0∞) ^ (-p)) ^ k := fun k ↦ by
    have hexp : p * ((f k : ℤ) : ℝ) = p * ((N - 1 : ℤ) : ℝ) + (-p) * (k : ℝ) := by
      dsimp only [f]; push_cast; ring
    rw [hexp, ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg' (by positivity) ENNReal.ofNat_ne_top) ?_
  rw [ENNReal.inv_ne_top]
  have hlt1 : (2 : ℝ≥0∞) ^ (-p) < 1 := by
    calc (2 : ℝ≥0∞) ^ (-p)
        < (2 : ℝ≥0∞) ^ (0 : ℝ) :=
          ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
            (neg_lt_zero.mpr hp)
      _ = 1 := ENNReal.rpow_zero
  exact (tsub_pos_of_lt hlt1).ne'

/-- Finiteness of the dyadic level-set series
`∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * i)) * (a i) ^ (((n : ℝ) - s * p) / n)` in `ℝ≥0∞`
for any bounded sequence `a : ℤ → ℝ≥0∞` vanishing for `i ≥ N`. -/
theorem tsum_two_pow_mul_rpow_ne_top {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M)
    (hzero : ∀ i ≥ N, a i = 0) :
    (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
      (a i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ≠ ⊤ := by
  have hn : (0 : ℝ) < n := (_root_.mul_pos hs hp).trans hsp
  have hθ0 : 0 < ((n : ℝ) - s * p) / (n : ℝ) := div_pos (sub_pos.mpr hsp) hn
  obtain ⟨M, hMlt, hMle⟩ := hM
  have hle :
      (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (a i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ≤
      (∑' i : ℤ, if i < N then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) *
        M ^ (((n : ℝ) - s * p) / (n : ℝ)) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    by_cases hi : i < N
    · simp only [hi, ↓reduceIte]; gcongr; exact hMle i
    · have hge : i ≥ N := not_lt.mp hi
      simp [hi, hzero i hge, ENNReal.zero_rpow_of_pos hθ0]
  have hrhs_ne_top :
      (∑' i : ℤ, if i < N then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) *
        M ^ (((n : ℝ) - s * p) / (n : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (tsum_dyadic_ne_top hp N) (ENNReal.rpow_ne_top_of_nonneg hθ0.le hMlt.ne)
  exact ne_top_of_le_ne_top hrhs_ne_top hle

/-- **Dyadic level-set sum inequality** (`i + 1` form) in `ℝ≥0∞`: for `0 < s`, `0 < p`,
`s * p < n`, and a bounded non-increasing sequence `a : ℤ → ℝ≥0∞` vanishing for `i ≥ N`,
the weighted `a_i ^ ((n - s * p) / n)` series is bounded by `2 ^ (fractionalSobolevExp n s p)`
times the shifted `a_i ^ (-(s * p) / n) * a_{i + 1}` series. -/
theorem tsum_two_pow_mul_rpow_le_shifted {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (a i) ^ (((n : ℝ) - s * p) / (n : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Real.fractionalSobolevExp n s p) *
        ∑' i : ℤ, if a i ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
            (a i) ^ (-(s * p) / (n : ℝ)) * a (i + 1)
        else 0 := by
  have hn : (0 : ℝ) < n := (_root_.mul_pos hs hp).trans hsp
  set θ : ℝ := ((n : ℝ) - s * p) / (n : ℝ)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hsp) hn
  have hθ1 : θ < 1 := (div_lt_one hn).mpr (by linarith [_root_.mul_pos hs hp])
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set S : ℝ≥0∞ := ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ θ
  set T : ℝ≥0∞ := ∑' i : ℤ, if a i ≠ 0 then
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ (-(s * p) / (n : ℝ)) * a (i + 1)
  else 0
  rcases eq_or_ne S 0 with hS0 | hS0
  · rw [hS0]; exact bot_le
  have hStop : S ≠ ⊤ := tsum_two_pow_mul_rpow_ne_top hs hp hsp hM hzero
  obtain ⟨M, hMlt, hMle⟩ := hM
  have hshift :
      S = (2 : ℝ≥0∞) ^ p *
        ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i + 1)) ^ θ := by
    calc S = ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * ((i + 1 : ℤ) : ℝ))) * (a (i + 1)) ^ θ :=
            ((Equiv.addRight (1 : ℤ)).tsum_eq
              fun i ↦ ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ θ).symm
      _ = ∑' i : ℤ, (2 : ℝ≥0∞) ^ p *
            (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i + 1)) ^ θ) := by
            congr 1 with i
            rw [ofReal_two_rpow, ofReal_two_rpow]
            have hexp : p * ((i + 1 : ℤ) : ℝ) = p + p * (i : ℝ) := by push_cast; ring
            rw [hexp, ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, mul_assoc]
      _ = (2 : ℝ≥0∞) ^ p *
            ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i + 1)) ^ θ :=
            ENNReal.tsum_mul_left
  let x : ℤ → ℝ≥0∞ := fun i ↦ if a i ≠ 0 then
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ (-(s * p) / (n : ℝ)) * a (i + 1)
  else 0
  let y : ℤ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ θ
  have hfactor : ∀ i : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i + 1)) ^ θ =
        x i ^ θ * y i ^ (1 - θ) := fun i ↦ by
    by_cases hai : a i = 0
    · have hai1 : a (i + 1) = 0 :=
        le_antisymm ((hanti (by omega : i ≤ i + 1)).trans_eq hai) bot_le
      simp [x, hai, hai1, ENNReal.zero_rpow_of_pos hθ0]
    · have haitop : a i ≠ ⊤ := ne_top_of_le_ne_top hMlt.ne (hMle i)
      simp only [x, y, ne_eq, hai, not_false_eq_true, ↓reduceIte, ofReal_two_rpow]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
        ENNReal.mul_rpow_of_nonneg _ _ h1θ.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have h2exp : p * (i : ℝ) * θ + p * (i : ℝ) * (1 - θ) = p * (i : ℝ) := by ring
      have haexp : -(s * p) / (n : ℝ) * θ + θ * (1 - θ) = 0 := by
        simp only [θ]; field_simp [hn.ne']; ring
      calc (2 : ℝ≥0∞) ^ (p * (i : ℝ)) * a (i + 1) ^ θ
          = ((2 : ℝ≥0∞) ^ (p * (i : ℝ) * θ) * (2 : ℝ≥0∞) ^ (p * (i : ℝ) * (1 - θ))) *
              ((a i ^ (-(s * p) / (n : ℝ) * θ) * a i ^ (θ * (1 - θ))) * a (i + 1) ^ θ) := by
            rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, h2exp,
              ← ENNReal.rpow_add _ _ hai haitop, haexp, ENNReal.rpow_zero, one_mul]
        _ = (2 : ℝ≥0∞) ^ (p * (i : ℝ) * θ) * a i ^ (-(s * p) / (n : ℝ) * θ) * a (i + 1) ^ θ *
              ((2 : ℝ≥0∞) ^ (p * (i : ℝ) * (1 - θ)) * a i ^ (θ * (1 - θ))) := by ring
  have hholder : S ≤ ((2 : ℝ≥0∞) ^ p * T ^ θ) * S ^ (1 - θ) := by
    conv_lhs => rw [hshift]
    calc (2 : ℝ≥0∞) ^ p * ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i + 1)) ^ θ
        = (2 : ℝ≥0∞) ^ p * ∑' i : ℤ, x i ^ θ * y i ^ (1 - θ) := by
          congr 1; exact tsum_congr hfactor
      _ ≤ (2 : ℝ≥0∞) ^ p * (T ^ θ * S ^ (1 - θ)) := by
          gcongr
          exact ENNReal.tsum_rpow_mul_rpow_le x y hθ0.le h1θ.le (by linarith)
      _ = ((2 : ℝ≥0∞) ^ p * T ^ θ) * S ^ (1 - θ) := by ring
  have hS_split : S = S ^ θ * S ^ (1 - θ) := by
    rw [← ENNReal.rpow_add _ _ hS0 hStop, add_sub_cancel, ENNReal.rpow_one]
  have hS1θ_ne0 : S ^ (1 - θ) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hStop).ne'
  have hS1θ_netop : S ^ (1 - θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h1θ.le hStop
  have hSθ_le : S ^ θ ≤ (2 : ℝ≥0∞) ^ p * T ^ θ := by
    calc S ^ θ = S ^ θ * S ^ (1 - θ) * (S ^ (1 - θ))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS1θ_ne0 hS1θ_netop, mul_one]
      _ = S * (S ^ (1 - θ))⁻¹ := by rw [← hS_split]
      _ ≤ ((2 : ℝ≥0∞) ^ p * T ^ θ) * S ^ (1 - θ) * (S ^ (1 - θ))⁻¹ := by gcongr
      _ = (2 : ℝ≥0∞) ^ p * T ^ θ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS1θ_ne0 hS1θ_netop, mul_one]
  have hrpow := ENNReal.rpow_le_rpow hSθ_le (inv_nonneg.mpr hθ0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hθ0.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one] at hrpow
  have hexp_eq : p * θ⁻¹ = Real.fractionalSobolevExp n s p := by
    simp only [θ, Real.fractionalSobolevExp_def]
    field_simp [hn.ne', (sub_pos.mpr hsp).ne']
  rw [ofReal_two_rpow, ← hexp_eq]
  exact hrpow

/-- Re-indexed (`i - 1` form) **dyadic level-set sum inequality** in `ℝ≥0∞`: for `0 < s`,
`0 < p`, `s * p < n`, and a bounded non-increasing sequence `a : ℤ → ℝ≥0∞` vanishing for `i ≥ N`,
the weighted `a_i ^ ((n - s * p) / n)` series is bounded by
`2 ^ (fractionalSobolevExp n s p - p)` times the `a_{i - 1} ^ (-(s * p) / n) * a_i` series. -/
theorem tsum_two_pow_mul_rpow_le_prev {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ≥0∞} {N : ℤ} (hM : ∃ M < ⊤, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (a i) ^ (((n : ℝ) - s * p) / (n : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Real.fractionalSobolevExp n s p - p)) *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
            (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0 := by
  refine (tsum_two_pow_mul_rpow_le_shifted hs hp hsp hM hanti hzero).trans_eq ?_
  have hshift :
      (∑' i : ℤ, if a i ≠ 0 then
        ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a i) ^ (-(s * p) / (n : ℝ)) * a (i + 1)
      else 0) =
      (2 : ℝ≥0∞) ^ (-p) * ∑' i : ℤ, if a (i - 1) ≠ 0 then
        ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
      else 0 := by
    rw [← ENNReal.tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    congr 1 with i
    simp only [Equiv.subRight_apply, sub_add_cancel]
    split_ifs with h
    · rw [ofReal_two_rpow, ofReal_two_rpow]
      have hexp : p * ((i - 1 : ℤ) : ℝ) = -p + p * (i : ℝ) := by push_cast; ring
      rw [hexp, ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]; ring
    · simp
  rw [hshift, ofReal_two_rpow, ofReal_two_rpow, ← mul_assoc,
    ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_eq_add_neg]

end PaperLib.ENNReal

namespace PaperLib.Real

private lemma ofReal_dyadic_lhs_eq {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (hsp : s * p < n)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ))) =
      ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (ENNReal.ofReal (a i)) ^ (((n : ℝ) - s * p) / (n : ℝ)) := by
  have hn : (0 : ℝ) < n := (mul_pos hs hp).trans hsp
  have hθ0 : 0 ≤ ((n : ℝ) - s * p) / (n : ℝ) := (div_pos (sub_pos.mpr hsp) hn).le
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ENNReal.ofReal_rpow_of_nonneg (ha i) hθ0]

private lemma ofReal_dyadic_rhs_eq {n : ℕ} {s p : ℝ} {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℤ) :
    ENNReal.ofReal (if a i ≠ 0 then
        (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
      else 0) =
      if ENNReal.ofReal (a i) ≠ 0 then
        ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          (ENNReal.ofReal (a i)) ^ (-(s * p) / (n : ℝ)) * ENNReal.ofReal (a (i + 1))
      else 0 := by
  by_cases hai : a i = 0
  · simp [hai]
  · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
    have hof_ne : ENNReal.ofReal (a i) ≠ 0 := (ENNReal.ofReal_pos.mpr hai_pos).ne'
    simp only [ne_eq, hai, hof_ne, not_false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (ha i) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_rpow_of_pos hai_pos]

/-- Summability of the left-hand dyadic level-set series
`i ↦ 2 ^ (p * i) * a i ^ ((n - s * p) / n)` in `ℝ`. -/
theorem summable_two_pow_mul_rpow {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (hsp : s * p < n)
    {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M)
    (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ)) := by
  obtain ⟨M, hMle⟩ := hM
  have hMb : ∃ M' < (⊤ : ℝ≥0∞), ∀ i, ENNReal.ofReal (a i) ≤ M' :=
    ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun i ↦ ENNReal.ofReal_le_ofReal (hMle i)⟩
  have hzb : ∀ i ≥ N, ENNReal.ofReal (a i) = 0 := fun i hi ↦ by simp [hzero i hi]
  have hne :
      (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ)) *
        a i ^ (((n : ℝ) - s * p) / (n : ℝ)))) ≠ ⊤ := by
    simp_rw [ofReal_dyadic_lhs_eq hs hp hsp ha]
    exact ENNReal.tsum_two_pow_mul_rpow_ne_top hs hp hsp hMb hzb
  refine (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal ?_
  exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (ha i) _)

/-- Summability of the shifted right-hand dyadic level-set series
`i ↦ if a i ≠ 0 then 2 ^ (p * i) * a i ^ (-(s * p) / n) * a (i + 1) else 0` in `ℝ`. -/
theorem summable_two_pow_mul_rpow_shifted {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ if a i ≠ 0 then
      (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
    else 0 := by
  have hn : (0 : ℝ) < n := (mul_pos hs hp).trans hsp
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
    (summable_two_pow_mul_rpow hs hp hsp ha hM hzero)
  · split_ifs
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (ha i) _)) (ha (i + 1))
    · exact le_rfl
  · by_cases hai : a i = 0
    · simp only [ne_eq, hai, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg le_rfl _)
    · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
      simp only [ne_eq, hai, not_false_eq_true, ↓reduceIte]
      calc (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
          ≤ (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a i := by
            gcongr; exact hanti (by omega : i ≤ i + 1)
        _ = (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add_one hai_pos.ne']
            congr 2; field_simp [hn.ne']; ring

/-- Summability of the re-indexed (`i - 1`) right-hand dyadic level-set series
`i ↦ if a (i - 1) ≠ 0 then 2 ^ (p * i) * a (i - 1) ^ (-(s * p) / n) * a i else 0` in `ℝ`. -/
theorem summable_two_pow_mul_rpow_prev {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    Summable fun i : ℤ ↦ if a (i - 1) ≠ 0 then
      (2 : ℝ) ^ (p * (i : ℝ)) * a (i - 1) ^ (-(s * p) / (n : ℝ)) * a i
    else 0 := by
  have hbase :=
    (summable_two_pow_mul_rpow_shifted hs hp hsp ha hM hanti hzero).mul_left ((2 : ℝ) ^ p)
  have hcomp := hbase.comp_injective (Equiv.subRight (1 : ℤ)).injective
  refine hcomp.congr fun i ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel]
  split_ifs
  · have hexp : p + p * ((i - 1 : ℤ) : ℝ) = p * (i : ℝ) := by push_cast; ring
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, hexp]
  · simp

/-- **Dyadic level-set sum inequality** (`i + 1` form) in `ℝ`: for `0 < s`, `0 < p`,
`s * p < n`, and a nonnegative, bounded, non-increasing sequence `a : ℤ → ℝ` vanishing for
`i ≥ N`, the weighted `a_i ^ ((n - s * p) / n)` series is bounded by
`2 ^ (fractionalSobolevExp n s p)` times the shifted `a_i ^ (-(s * p) / n) * a_{i + 1}` series. -/
theorem tsum_two_pow_mul_rpow_le_shifted {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ)) ≤
      (2 : ℝ) ^ Real.fractionalSobolevExp n s p *
        ∑' i : ℤ, if a i ≠ 0 then
          (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
        else 0 := by
  obtain ⟨M, hMle⟩ := hM
  have hMb : ∃ M' < (⊤ : ℝ≥0∞), ∀ i, ENNReal.ofReal (a i) ≤ M' :=
    ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun i ↦ ENNReal.ofReal_le_ofReal (hMle i)⟩
  have hantib : Antitone fun i ↦ ENNReal.ofReal (a i) :=
    fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (hanti hij)
  have hzb : ∀ i ≥ N, ENNReal.ofReal (a i) = 0 := fun i hi ↦ by simp [hzero i hi]
  have h_enn := ENNReal.tsum_two_pow_mul_rpow_le_shifted hs hp hsp hMb hantib hzb
  have hlhs_nn : ∀ i : ℤ,
      0 ≤ (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ)) := fun i ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (ha i) _)
  have hrhs_nn : ∀ i : ℤ, 0 ≤ if a i ≠ 0 then
      (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
    else 0 := fun i ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (ha i) _)) (ha (i + 1))
    · exact le_rfl
  have hlhs_sum := summable_two_pow_mul_rpow hs hp hsp ha ⟨M, hMle⟩ hzero
  have hrhs_sum := summable_two_pow_mul_rpow_shifted hs hp hsp ha ⟨M, hMle⟩ hanti hzero
  simp_rw [← ofReal_dyadic_lhs_eq hs hp hsp ha, ← ofReal_dyadic_rhs_eq ha] at h_enn
  rw [← ENNReal.ofReal_tsum_of_nonneg hlhs_nn hlhs_sum,
    ← ENNReal.ofReal_tsum_of_nonneg hrhs_nn hrhs_sum,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (tsum_nonneg hrhs_nn))).mp h_enn

/-- Re-indexed (`i - 1` form) **dyadic level-set sum inequality** in `ℝ`: for `0 < s`, `0 < p`,
`s * p < n`, and a nonnegative, bounded, non-increasing sequence `a : ℤ → ℝ` vanishing for
`i ≥ N`, the weighted `a_i ^ ((n - s * p) / n)` series is bounded by
`2 ^ (fractionalSobolevExp n s p - p)` times the `a_{i - 1} ^ (-(s * p) / n) * a_i` series. -/
theorem tsum_two_pow_mul_rpow_le_prev {n : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < n) {a : ℤ → ℝ} {N : ℤ} (ha : ∀ i, 0 ≤ a i) (hM : ∃ M, ∀ i, a i ≤ M)
    (hanti : Antitone a) (hzero : ∀ i ≥ N, a i = 0) :
    ∑' i : ℤ, (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (((n : ℝ) - s * p) / (n : ℝ)) ≤
      (2 : ℝ) ^ (Real.fractionalSobolevExp n s p - p) *
        ∑' i : ℤ, if a (i - 1) ≠ 0 then
          (2 : ℝ) ^ (p * (i : ℝ)) * a (i - 1) ^ (-(s * p) / (n : ℝ)) * a i
        else 0 := by
  refine (tsum_two_pow_mul_rpow_le_shifted hs hp hsp ha hM hanti hzero).trans_eq ?_
  have hshift :
      (∑' i : ℤ, if a i ≠ 0 then
        (2 : ℝ) ^ (p * (i : ℝ)) * a i ^ (-(s * p) / (n : ℝ)) * a (i + 1)
      else 0) =
      (2 : ℝ) ^ (-p) * ∑' i : ℤ, if a (i - 1) ≠ 0 then
        (2 : ℝ) ^ (p * (i : ℝ)) * a (i - 1) ^ (-(s * p) / (n : ℝ)) * a i
      else 0 := by
    rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    congr 1 with i
    simp only [Equiv.subRight_apply, sub_add_cancel]
    split_ifs
    · have hexp : p * ((i - 1 : ℤ) : ℝ) = -p + p * (i : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add two_pos]; ring
    · simp
  rw [hshift, ← mul_assoc, ← Real.rpow_add two_pos, sub_eq_add_neg]

/-- Nontrivial witness for the dyadic level-set sum inequality on `ℤ`: for `n = 1`, `s = 1 / 2`,
`p = 1`, `N = 1`, and the step sequence `a i = 1` (`i ≤ 0`), `a i = 0` (`i > 0`), all hypotheses
hold, `fractionalSobolevExp 1 (1 / 2) 1 = 2`, the left-hand sum equals `2`, and the right-hand
bound equals `4`. -/
private theorem tsum_two_pow_mul_rpow_witness :
    let a : ℤ → ℝ := fun i ↦ if i ≤ 0 then 1 else 0
    (∀ i, 0 ≤ a i) ∧ (∃ M, ∀ i, a i ≤ M) ∧ Antitone a ∧ (∀ i ≥ (1 : ℤ), a i = 0) ∧
      fractionalSobolevExp 1 (1 / 2) 1 = 2 ∧
      (∑' i : ℤ, (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
        a i ^ (((1 : ℕ) - (1 / 2 : ℝ) * 1) / (1 : ℕ))) = 2 ∧
      ((2 : ℝ) ^ fractionalSobolevExp 1 (1 / 2) 1 *
        ∑' i : ℤ, if a i ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
            a i ^ (-((1 / 2 : ℝ) * 1) / (1 : ℕ)) * a (i + 1)
        else 0) = 4 := by
  intro a
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hM : ∃ M, ∀ i, a i ≤ M := ⟨1, fun i ↦ by dsimp only [a]; split_ifs <;> norm_num⟩
  have hanti : Antitone a := fun i j hij ↦ by
    dsimp only [a]; split_ifs <;> first | omega | norm_num
  have hzero : ∀ i ≥ (1 : ℤ), a i = 0 := fun i hi ↦ by
    dsimp only [a]
    have hni : ¬ i ≤ 0 := by omega
    simp [hni]
  have hexp : fractionalSobolevExp 1 (1 / 2) 1 = 2 := by rw [fractionalSobolevExp_def]; norm_num
  have hgeom : (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hlhs :
      (∑' i : ℤ, (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
        a i ^ (((1 : ℕ) - (1 / 2 : ℝ) * 1) / (1 : ℕ))) = 2 := by
    have hbij :
        (∑' i : ℤ, (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
          a i ^ (((1 : ℕ) - (1 / 2 : ℝ) * 1) / (1 : ℕ))) =
        ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ -(k.val : ℤ)) ?_ ?_ ?_
      · intro k₁ k₂ h; dsimp only at h; exact Subtype.ext (by omega)
      · intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        have hi0 : i ≤ 0 := by
          by_contra h
          have hai : a i = 0 := by simp [a, h]
          apply hi; norm_num [hai]
        refine ⟨⟨(-i).toNat, ?_⟩, ?_⟩
        · simp only [Function.mem_support, ne_eq]; positivity
        · dsimp only; omega
      · intro k
        have hk : -(k.val : ℤ) ≤ 0 := by omega
        simp only [a, hk, ↓reduceIte, one_mul, Real.one_rpow, mul_one, Int.cast_neg,
          Int.cast_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    rw [hbij, hgeom]
  have hrhs :
      ((2 : ℝ) ^ fractionalSobolevExp 1 (1 / 2) 1 *
        ∑' i : ℤ, if a i ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
            a i ^ (-((1 / 2 : ℝ) * 1) / (1 : ℕ)) * a (i + 1)
        else 0) = 4 := by
    have hbij :
        (∑' i : ℤ, if a i ≠ 0 then
          (2 : ℝ) ^ ((1 : ℝ) * (i : ℝ)) *
            a i ^ (-((1 / 2 : ℝ) * 1) / (1 : ℕ)) * a (i + 1)
        else 0) = (2 : ℝ)⁻¹ * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k := by
      rw [← tsum_mul_left]
      refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ -(k.val : ℤ) - 1) ?_ ?_ ?_
      · intro k₁ k₂ h; dsimp only at h; exact Subtype.ext (by omega)
      · intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        have hi1 : i ≤ -1 := by
          by_contra h
          have hgt : ¬ i + 1 ≤ 0 := by omega
          have hai1 : a (i + 1) = 0 := by simp [a, hgt]
          apply hi; split_ifs <;> simp [hai1]
        refine ⟨⟨(-i - 1).toNat, ?_⟩, ?_⟩
        · simp only [Function.mem_support, ne_eq]; positivity
        · dsimp only; omega
      · intro k
        have hk0 : -(k.val : ℤ) - 1 ≤ 0 := by omega
        have hk1 : -(k.val : ℤ) - 1 + 1 ≤ 0 := by omega
        simp only [a, hk0, hk1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, one_mul,
          Real.one_rpow, mul_one]
        have hexp' : ((-(k.val : ℤ) - 1 : ℤ) : ℝ) = -1 + -(k.val : ℝ) := by push_cast; ring
        rw [hexp', Real.rpow_add two_pos, Real.rpow_neg_one, Real.rpow_neg zero_le_two,
          Real.rpow_natCast, inv_pow]
    rw [hexp, hbij, hgeom]; norm_num
  exact ⟨ha, hM, hanti, hzero, hexp, hlhs, hrhs⟩

end PaperLib.Real

/-! ### 3. Two-exponent weighted Hölder integral inequality -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma ae_ne_zero_of_measure_singleton_zero {E : Type*} [Zero E] [MeasurableSpace E]
    {μ : Measure E} (hμ0 : μ {0} = 0) (s : Set E) :
    ∀ᵐ x ∂(μ.restrict s), x ≠ 0 := by
  rw [ae_iff]
  have hsub : {x : E | ¬ x ≠ 0} = {0} := by ext x; simp
  rw [hsub]
  exact le_antisymm ((Measure.restrict_apply_le s {0}).trans_eq hμ0) bot_le

/-- **Two-exponent weighted Hölder inequality** for Lebesgue integrals on a normed Borel space:
if `μ {0} = 0`, `u : E → ℝ` is a.e. measurable on `s`, and `0 < τ < α`, then
`∫⁻ x in s, (ENNReal.ofReal ‖x‖) ^ (τ * γ) * (ENNReal.ofReal |u x|) ^ τ ∂μ` is bounded by the
product of the `(β * α, α)`-weighted integral raised to `τ / α` and the
`τ * α * (γ - β) / (α - τ)`-weighted norm integral raised to `(α - τ) / α`. -/
theorem lintegral_norm_rpow_mul_abs_rpow_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (hμ0 : μ {0} = 0)
    (s : Set E) (u : E → ℝ) (hu : AEMeasurable u (μ.restrict s))
    {τ γ α β : ℝ} (hτ : 0 < τ) (hτα : τ < α) :
    ∫⁻ x in s, (ENNReal.ofReal ‖x‖) ^ (τ * γ) * (ENNReal.ofReal |u x|) ^ τ ∂μ ≤
      (∫⁻ x in s, (ENNReal.ofReal ‖x‖) ^ (β * α) * (ENNReal.ofReal |u x|) ^ α ∂μ) ^ (τ / α) *
        (∫⁻ x in s, (ENNReal.ofReal ‖x‖) ^ (τ * α * (γ - β) / (α - τ)) ∂μ) ^
          ((α - τ) / α) := by
  have hα : 0 < α := hτ.trans hτα
  have hατ : 0 < α - τ := sub_pos.mpr hτα
  have hp : 0 ≤ τ / α := div_nonneg hτ.le hα.le
  have hq : 0 ≤ (α - τ) / α := div_nonneg hατ.le hα.le
  have hpq : τ / α + (α - τ) / α = 1 := by field_simp [hα.ne']; ring
  have hw : AEMeasurable (fun x : E ↦ ENNReal.ofReal ‖x‖) (μ.restrict s) :=
    continuous_norm.measurable.ennreal_ofReal.aemeasurable
  have hu_abs : AEMeasurable (fun x : E ↦ ENNReal.ofReal |u x|) (μ.restrict s) :=
    (continuous_abs.measurable.comp_aemeasurable hu).ennreal_ofReal
  let f : E → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal ‖x‖) ^ (β * α) * (ENNReal.ofReal |u x|) ^ α
  let g : E → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal ‖x‖) ^ (τ * α * (γ - β) / (α - τ))
  have hf : AEMeasurable f (μ.restrict s) := (hw.pow_const (β * α)).mul (hu_abs.pow_const α)
  have hg : AEMeasurable g (μ.restrict s) := hw.pow_const (τ * α * (γ - β) / (α - τ))
  have hne0 : ∀ᵐ x ∂(μ.restrict s), x ≠ 0 := ae_ne_zero_of_measure_singleton_zero hμ0 s
  have hae :
      (fun x ↦ (ENNReal.ofReal ‖x‖) ^ (τ * γ) * (ENNReal.ofReal |u x|) ^ τ) =ᵐ[μ.restrict s]
        fun x ↦ f x ^ (τ / α) * g x ^ ((α - τ) / α) := by
    filter_upwards [hne0] with x hx
    have hx0 : ENNReal.ofReal ‖x‖ ≠ 0 := (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx)).ne'
    have hxtop : ENNReal.ofReal ‖x‖ ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [f, g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    have he1 : β * α * (τ / α) = τ * β := by field_simp [hα.ne']
    have he2 : α * (τ / α) = τ := by field_simp [hα.ne']
    have he3 : τ * α * (γ - β) / (α - τ) * ((α - τ) / α) = τ * (γ - β) := by
      field_simp [hα.ne', hατ.ne']
    rw [he1, he2, he3]
    calc (ENNReal.ofReal ‖x‖) ^ (τ * γ) * (ENNReal.ofReal |u x|) ^ τ
        = (ENNReal.ofReal ‖x‖) ^ (τ * β + τ * (γ - β)) * (ENNReal.ofReal |u x|) ^ τ := by
            congr 2; ring
      _ = (ENNReal.ofReal ‖x‖) ^ (τ * β) * (ENNReal.ofReal ‖x‖) ^ (τ * (γ - β)) *
            (ENNReal.ofReal |u x|) ^ τ := by rw [ENNReal.rpow_add _ _ hx0 hxtop]
      _ = (ENNReal.ofReal ‖x‖) ^ (τ * β) * (ENNReal.ofReal |u x|) ^ τ *
            (ENNReal.ofReal ‖x‖) ^ (τ * (γ - β)) := by ring
  rw [lintegral_congr_ae hae]
  exact ENNReal.lintegral_mul_norm_pow_le hf hg hp hq hpq

private lemma lintegral_ofReal_norm_rpow_mul_abs_rpow_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (hμ0 : μ {0} = 0)
    (s : Set E) (u : E → ℝ) (hu : AEMeasurable u (μ.restrict s))
    {τ γ α β : ℝ} (hτ : 0 < τ) (hτα : τ < α)
    (h1 : IntegrableOn (fun x ↦ ‖x‖ ^ (β * α) * |u x| ^ α) s μ)
    (h2 : IntegrableOn (fun x ↦ ‖x‖ ^ (τ * α * (γ - β) / (α - τ))) s μ) :
    ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ (τ * γ) * |u x| ^ τ) ∂μ ≤
      ENNReal.ofReal
        ((∫ x in s, ‖x‖ ^ (β * α) * |u x| ^ α ∂μ) ^ (τ / α) *
          (∫ x in s, ‖x‖ ^ (τ * α * (γ - β) / (α - τ)) ∂μ) ^ ((α - τ) / α)) := by
  have hα : 0 < α := hτ.trans hτα
  have hατ : 0 < α - τ := sub_pos.mpr hτα
  have hp : 0 ≤ τ / α := div_nonneg hτ.le hα.le
  have hq : 0 ≤ (α - τ) / α := div_nonneg hατ.le hα.le
  have hne0 : ∀ᵐ x ∂(μ.restrict s), x ≠ 0 := ae_ne_zero_of_measure_singleton_zero hμ0 s
  have h_enn := lintegral_norm_rpow_mul_abs_rpow_le μ hμ0 s u hu (γ := γ) (β := β) hτ hτα
  have hlhs_ae : (fun x ↦ ENNReal.ofReal (‖x‖ ^ (τ * γ) * |u x| ^ τ)) =ᵐ[μ.restrict s]
      fun x ↦ (ENNReal.ofReal ‖x‖) ^ (τ * γ) * (ENNReal.ofReal |u x|) ^ τ := by
    filter_upwards [hne0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ENNReal.ofReal_rpow_of_pos hpos,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hτ.le]
  have hrhs1_ae : (fun x ↦ ENNReal.ofReal (‖x‖ ^ (β * α) * |u x| ^ α)) =ᵐ[μ.restrict s]
      fun x ↦ (ENNReal.ofReal ‖x‖) ^ (β * α) * (ENNReal.ofReal |u x|) ^ α := by
    filter_upwards [hne0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ENNReal.ofReal_rpow_of_pos hpos,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα.le]
  have hrhs2_ae : (fun x ↦ ENNReal.ofReal (‖x‖ ^ (τ * α * (γ - β) / (α - τ)))) =ᵐ[μ.restrict s]
      fun x ↦ (ENNReal.ofReal ‖x‖) ^ (τ * α * (γ - β) / (α - τ)) := by
    filter_upwards [hne0] with x hx
    exact (ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx)).symm
  have h1_nn : 0 ≤ᵐ[μ.restrict s] fun x ↦ ‖x‖ ^ (β * α) * |u x| ^ α :=
    ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have h2_nn : 0 ≤ᵐ[μ.restrict s] fun x ↦ ‖x‖ ^ (τ * α * (γ - β) / (α - τ)) :=
    ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h1_int_nn : 0 ≤ ∫ x in s, ‖x‖ ^ (β * α) * |u x| ^ α ∂μ := integral_nonneg_of_ae h1_nn
  have h2_int_nn : 0 ≤ ∫ x in s, ‖x‖ ^ (τ * α * (γ - β) / (α - τ)) ∂μ :=
    integral_nonneg_of_ae h2_nn
  rw [lintegral_congr_ae hlhs_ae]
  refine h_enn.trans_eq ?_
  rw [← lintegral_congr_ae hrhs1_ae, ← lintegral_congr_ae hrhs2_ae,
    ← ofReal_integral_eq_lintegral_ofReal h1 h1_nn,
    ← ofReal_integral_eq_lintegral_ofReal h2 h2_nn,
    ENNReal.ofReal_rpow_of_nonneg h1_int_nn hp,
    ENNReal.ofReal_rpow_of_nonneg h2_int_nn hq,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h1_int_nn _)]

/-- Integrability certificate for the two-exponent weighted Hölder integrand
`x ↦ ‖x‖ ^ (τ * γ) * |u x| ^ τ` on `s`. -/
theorem integrableOn_norm_rpow_mul_abs_rpow {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (hμ0 : μ {0} = 0)
    (s : Set E) (u : E → ℝ) (hu : AEMeasurable u (μ.restrict s))
    {τ γ α β : ℝ} (hτ : 0 < τ) (hτα : τ < α)
    (h1 : IntegrableOn (fun x ↦ ‖x‖ ^ (β * α) * |u x| ^ α) s μ)
    (h2 : IntegrableOn (fun x ↦ ‖x‖ ^ (τ * α * (γ - β) / (α - τ))) s μ) :
    IntegrableOn (fun x ↦ ‖x‖ ^ (τ * γ) * |u x| ^ τ) s μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖ ^ (τ * γ) * |u x| ^ τ) (μ.restrict s) :=
    ((continuous_norm.measurable.aemeasurable.pow_const (τ * γ)).mul
      ((continuous_abs.measurable.comp_aemeasurable hu).pow_const τ)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact (lintegral_ofReal_norm_rpow_mul_abs_rpow_le μ hμ0 s u hu hτ hτα h1 h2).trans_lt
      ENNReal.ofReal_lt_top
  · exact ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Two-exponent weighted Hölder inequality** for Bochner set integrals on a normed Borel
space: if `μ {0} = 0`, `u : E → ℝ` is a.e. measurable on `s`, `0 < τ < α`, and both right-hand
integrands are integrable on `s`, then `∫ x in s, ‖x‖ ^ (τ * γ) * |u x| ^ τ ∂μ` is bounded by
the product of the `(β * α, α)`-weighted integral raised to `τ / α` and the
`τ * α * (γ - β) / (α - τ)`-weighted norm integral raised to `(α - τ) / α`. -/
theorem setIntegral_norm_rpow_mul_abs_rpow_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (hμ0 : μ {0} = 0)
    (s : Set E) (u : E → ℝ) (hu : AEMeasurable u (μ.restrict s))
    {τ γ α β : ℝ} (hτ : 0 < τ) (hτα : τ < α)
    (h1 : IntegrableOn (fun x ↦ ‖x‖ ^ (β * α) * |u x| ^ α) s μ)
    (h2 : IntegrableOn (fun x ↦ ‖x‖ ^ (τ * α * (γ - β) / (α - τ))) s μ) :
    ∫ x in s, ‖x‖ ^ (τ * γ) * |u x| ^ τ ∂μ ≤
      (∫ x in s, ‖x‖ ^ (β * α) * |u x| ^ α ∂μ) ^ (τ / α) *
        (∫ x in s, ‖x‖ ^ (τ * α * (γ - β) / (α - τ)) ∂μ) ^ ((α - τ) / α) := by
  have hint := integrableOn_norm_rpow_mul_abs_rpow μ hμ0 s u hu hτ hτα h1 h2
  have hlhs_nn : 0 ≤ᵐ[μ.restrict s] fun x ↦ ‖x‖ ^ (τ * γ) * |u x| ^ τ :=
    ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have h1_int_nn : 0 ≤ ∫ x in s, ‖x‖ ^ (β * α) * |u x| ^ α ∂μ :=
    integral_nonneg_of_ae <| ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have h2_int_nn : 0 ≤ ∫ x in s, ‖x‖ ^ (τ * α * (γ - β) / (α - τ)) ∂μ :=
    integral_nonneg_of_ae <| ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hle := lintegral_ofReal_norm_rpow_mul_abs_rpow_le μ hμ0 s u hu hτ hτα h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hlhs_nn] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg h1_int_nn _) (Real.rpow_nonneg h2_int_nn _))).mp hle

/-- Nontrivial positive witness for the two-exponent weighted Hölder integral inequality on `ℝ`
with the two-point measure `μ = Measure.dirac 1 + Measure.dirac 2`, `s = univ`, `u = id`,
`τ = 1`, `α = 2`, `γ = 0`, `β = 0`: `μ {0} = 0`, the left-hand integral equals `3`, and the
right-hand product equals `5 ^ (1 / 2) * 2 ^ (1 / 2)`. -/
private theorem lintegral_norm_rpow_mul_abs_rpow_witness :
    let μ : Measure ℝ := Measure.dirac (1 : ℝ) + Measure.dirac (2 : ℝ)
    let u : ℝ → ℝ := id
    μ {0} = 0 ∧ AEMeasurable u (μ.restrict univ) ∧
      (∫⁻ x in (univ : Set ℝ), (ENNReal.ofReal ‖x‖) ^ ((1 : ℝ) * 0) *
        (ENNReal.ofReal |u x|) ^ (1 : ℝ) ∂μ) = 3 ∧
      ((∫⁻ x in (univ : Set ℝ), (ENNReal.ofReal ‖x‖) ^ ((0 : ℝ) * 2) *
          (ENNReal.ofReal |u x|) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
        (∫⁻ x in (univ : Set ℝ),
          (ENNReal.ofReal ‖x‖) ^ ((1 : ℝ) * 2 * (0 - 0) / (2 - 1)) ∂μ) ^
          (((2 : ℝ) - 1) / 2)) = (5 : ℝ≥0∞) ^ ((1 : ℝ) / 2) * (2 : ℝ≥0∞) ^ ((1 : ℝ) / 2) := by
  intro μ u
  refine ⟨?_, measurable_id.aemeasurable, ?_, ?_⟩
  · simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [μ, u, Measure.restrict_univ, lintegral_add_measure, lintegral_dirac]; norm_num
  · simp only [μ, u, Measure.restrict_univ, lintegral_add_measure, lintegral_dirac, id_eq,
      zero_mul, sub_self, mul_zero, zero_div, ENNReal.rpow_zero, one_mul, Real.norm_eq_abs]
    have h2 : ((2 : ℝ≥0∞) ^ (2 : ℝ)) = 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
    norm_num [h2]

/-- Sharpness counterexample showing that the hypothesis `μ {0} = 0` cannot be dropped in
`PaperLib.MeasureTheory.lintegral_norm_rpow_mul_abs_rpow_le`: on `(ℝ, Measure.dirac 0)` with
`s = univ`, `u = fun _ ↦ 1`, `τ = 1`, `α = 2`, `γ = 0`, and `β = 1`, the right-hand side equals `0`
while the left-hand side equals `1`. -/
theorem not_lintegral_norm_rpow_mul_abs_rpow_le_of_atom_zero :
    let μ : Measure ℝ := Measure.dirac (0 : ℝ)
    let u : ℝ → ℝ := fun _ ↦ 1
    (∫⁻ x in (univ : Set ℝ), (ENNReal.ofReal ‖x‖) ^ ((1 : ℝ) * 2) *
        (ENNReal.ofReal |u x|) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
      (∫⁻ x in (univ : Set ℝ),
        (ENNReal.ofReal ‖x‖) ^ ((1 : ℝ) * 2 * (0 - 1) / (2 - 1)) ∂μ) ^
        (((2 : ℝ) - 1) / 2) <
      ∫⁻ x in (univ : Set ℝ), (ENNReal.ofReal ‖x‖) ^ ((1 : ℝ) * 0) *
        (ENNReal.ofReal |u x|) ^ (1 : ℝ) ∂μ := by
  simp [Measure.restrict_univ, lintegral_dirac]

end PaperLib.MeasureTheory

end
end
