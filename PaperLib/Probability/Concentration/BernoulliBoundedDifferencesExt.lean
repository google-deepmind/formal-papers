module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExtra
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Bernstein-Type Bounded-Differences Concentration on Bernoulli Product Spaces

This module provides the Bernstein–McDiarmid exponential concentration inequalities for
bounded-differences functionals $f \colon (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on finite
Bernoulli product spaces carrying `ProbabilityTheory.bernoulliProdMeasure p` or homogeneous
`ProbabilityTheory.bernoulliHomMeasure ι p`, factored directly onto the sharper Bennett-remainder
bounded-differences bounds in `PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExtra`.
All results are proved under standard Lean axioms.

When changing coordinate $i$ moves $f$ by at most $c_i \ge 0$ with $c_i \le b$ and each coordinate
is $\mathrm{Ber}(p_i)$, combining the product-space Bennett MGF inequality with Bernstein's
exponential bound (`Real.exp_le_one_add_add_sq_div_of_le`) yields the variance-dependent
sub-exponential MGF estimate and two-sided tail bound
\[
  \mathbb{P}\!\left[\bigl|f(X) - \mathbb{E}[f(X)]\bigr| \ge \varepsilon\right]
  \le 2 \exp\!\left(
    -\frac{\varepsilon^2}{2 \bigl(\sum_i c_i^2 p_i (1 - p_i) + b \varepsilon / 3\bigr)}
  \right)
\]
for all $\varepsilon \ge 0$ and $b \ge 0$ with $c_i \le b$.

## Main declarations

* `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom`
* `ProbabilityTheory.exists_bernoulliBoundedDifferences_without_linear_term_fails`

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, 1989,
  Cambridge University Press, pp. 148–188, doi:10.1017/CBO9781107359949.008.
* F. Chung and L. Lu, *Concentration Inequalities and Martingale Inequalities: A Survey*,
  Internet Mathematics 3(1) (2006), 79–127, doi:10.1080/15427951.2006.10129115.
* L. Warnke, *On the Method of Typical Bounded Differences*, Combinatorics, Probability and
  Computing 25(2) (2016), 269–299, doi:10.1017/S0963548315000103.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, doi:10.1017/CBO9780511581274.
* Sahar Diskin, Joshua Erde, Mihyun Kang, Michael Krivelevich, *Large matchings and nearly
  spanning, nearly regular subgraphs of random subgraphs*, arXiv:2407.16458 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Bernstein MGF and Concentration Tails on Finite Bernoulli Products -/

private lemma hasBoundedDifferences_eq_const_of_nonpos {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    (hc0 : ∀ i, c i ≤ 0) (ω : ι → Bool) :
    f ω = f (fun _ ↦ false) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hle := hbd.abs_sub_le_sum ω (fun _ ↦ false)
  have hsum : ∑ i, c i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hc0 i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hle.trans hsum))

section MainTheorems

variable {ι : Type*} [Fintype ι]

/-- **Bernstein-type moment-generating function bound** for bounded-differences observables on a
finite Bernoulli product space `bernoulliProdMeasure p`: if `HasBoundedDifferences f c` and
`c i ≤ b` for all `i`, then for `0 ≤ t` with `t * b < 3`,
`∫ ω, exp (t * (f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)) ∂bernoulliProdMeasure p ≤`
`exp (t ^ 2 * (∑ i, c i ^ 2 * p i * (1 - p i)) / (2 * (1 - t * b / 3)))`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b t : ℝ} (hcb : ∀ i, c i ≤ b) (ht : 0 ≤ t) (htb : t * b < 3) :
    ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)) ∂bernoulliProdMeasure p ≤
      Real.exp (t ^ 2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
        (2 * (1 - t * b / 3))) := by
  rcases le_or_gt b 0 with hb0 | hb_pos
  · have hc0 : ∀ i, c i = 0 := fun i ↦ le_antisymm ((hcb i).trans hb0) (hbd.nonneg i)
    let c₀ : ℝ := f (fun _ ↦ false)
    have hf : f = fun _ ↦ c₀ :=
      funext (hasBoundedDifferences_eq_const_of_nonpos hbd fun i ↦ (hc0 i).le)
    rw [hf]
    simp [hc0]
  · rw [bernoulliProdMeasure_eq_pi]
    refine (hbd.integral_exp_mul_sub_integral_le_bernoulli p hb_pos hcb ht).trans
      (Real.exp_le_exp.mpr ?_)
    have hphi : bennettPhi (t * b) ≤ (t * b) ^ 2 / (2 * (1 - t * b / 3)) := by
      rw [bennettPhi_def]
      linarith [Real.exp_le_one_add_add_sq_div_of_le le_rfl (mul_nonneg ht hb_pos.le) htb]
    have hV_nonneg : 0 ≤ (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / b ^ 2 := by
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2)) (sq_nonneg _)
    have hsum : (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) =
        ∑ i : ι, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      ((∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / b ^ 2) * bennettPhi (t * b)
        ≤ ((∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / b ^ 2) *
            ((t * b) ^ 2 / (2 * (1 - t * b / 3))) :=
          mul_le_mul_of_nonneg_left hphi hV_nonneg
      _ = t ^ 2 * (∑ i : ι, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
            (2 * (1 - t * b / 3)) := by
          rw [hsum]
          field_simp [hb_pos.ne']

/-- **One-sided upper Bernstein bounded-differences tail bound** on finite Bernoulli product
spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} ≤`
`exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} ≤
      Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
    · have hf : f = fun _ ↦ f (fun _ ↦ false) :=
        funext (hasBoundedDifferences_eq_const_of_nonpos hbd hcb)
      have hempty : {ω : ι → Bool | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hf]
        simpa using hε_pos
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · rw [bernoulliProdMeasure_eq_pi]
    refine (hbd.measureReal_sub_integral_ge_le_bernoulli p hb_pos hcb hε).trans_eq ?_
    congr 2
    have hsum : (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) =
        ∑ i : ι, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

/-- **One-sided lower Bernstein bounded-differences tail bound** on finite Bernoulli product
spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} ≤`
`exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  have hset : {ω : ι → Bool | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} =
      {ω : ι → Bool | ε ≤ (-f ω) - ∫ ω', (-f ω') ∂bernoulliProdMeasure p} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hbd.neg.measureReal_sub_integral_ge_le_bernstein p hb0 hcb hε

/-- **Two-sided Bernstein bounded-differences concentration inequality** on finite Bernoulli
product spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤`
`2 * exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have h1 : (bernoulliProdMeasure p).real
          {ω | (0 : ℝ) ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
      simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith
    · have hf : f = fun _ ↦ f (fun _ ↦ false) :=
        funext (hasBoundedDifferences_eq_const_of_nonpos hbd hcb)
      have hempty : {ω : ι → Bool | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hf]
        simpa using hε_pos
      rw [hempty, measureReal_empty]
      positivity
  · rw [bernoulliProdMeasure_eq_pi]
    refine (hbd.measureReal_abs_sub_integral_ge_le_bernoulli p hb_pos hcb hε).trans_eq ?_
    congr 3
    have hsum : (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) =
        ∑ i : ι, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

/-- **Homogeneous Bernoulli Bernstein bounded-differences inequality**: for
`bernoulliHomMeasure ι p` and a uniform coordinate bound `K ≥ 0`
(`HasBoundedDifferences f (fun _ ↦ K)`), for every `ε ≥ 0`,
`(bernoulliHomMeasure ι p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤`
`2 * exp (-ε ^ 2 / (2 * (K ^ 2 * (Fintype.card ι : ℝ) * p + K * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom
    (p : unitInterval) {f : (ι → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : HasBoundedDifferences f (fun _ ↦ K)) {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliHomMeasure ι p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) + K * ε / 3))) := by
  rw [bernoulliHomMeasure_def]
  refine (hbd.measureReal_abs_sub_integral_ge_le_bernstein
    (fun _ ↦ p) hK (fun _ ↦ le_rfl) hε).trans ?_
  have hsum_nonneg : 0 ≤ ∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) p.property.1) (sub_nonneg.mpr p.property.2)
  have hsum : ∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤
      K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤ K ^ 2 * (p : ℝ) := by
      calc K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤ K ^ 2 * (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [p.property.1]) (mul_nonneg
                (sq_nonneg _) p.property.1)
        _ = K ^ 2 * (p : ℝ) := mul_one _
    calc (Fintype.card ι : ℝ) * (K ^ 2 * (p : ℝ) * (1 - (p : ℝ)))
        ≤ (Fintype.card ι : ℝ) * (K ^ 2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) := by ring
  gcongr 2 * Real.exp ?_
  have hKε0 : 0 ≤ K * ε / 3 := by positivity
  rcases eq_or_lt_of_le (add_nonneg hsum_nonneg hKε0) with h0 | hpos
  · have h2 : K * ε / 3 = 0 := by linarith
    have hKε : K = 0 ∨ ε = 0 := by
      rcases mul_eq_zero.mp (by linarith : K * ε = 0) with rfl | rfl <;> simp
    rcases hKε with rfl | rfl
    · simp
    · simp
  · have hden1 : 0 < 2 * (∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) + K * ε / 3) := by linarith
    have hden2 : 0 < 2 * (K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) + K * ε / 3) := by linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by linarith)

end MainTheorems

/-! ### 2. Nontriviality and Sharpness Witnesses -/

section Witnesses

-- Nontrivial witness for `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom`
-- on `Fin 2 → Bool` with parameter `p = 1 / 2` and non-constant Hamming weight observable.
private theorem exists_nontrivial_bernoulliBoundedDifferences_bernstein_witness :
    ∃ (p : unitInterval) (f : (Fin 2 → Bool) → ℝ),
      (∃ x x', f x ≠ f x') ∧
      HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) ∧
      (bernoulliHomMeasure (Fin 2) p).real
          {ω | (1 : ℝ) ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 2) p|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * ((1 : ℝ) ^ 2 * (2 : ℝ) * (p : ℝ) + 1 * 1 / 3))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : (Fin 2 → Bool) → ℝ := fun ω ↦ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0)
  have hne : ∃ x x', f x ≠ f x' :=
    ⟨fun _ ↦ false, fun _ ↦ true, by simp [f]; norm_num⟩
  have hbd : HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    fin_cases i
    · have h1 : x 1 = x' 1 := hxx' 1 (by decide)
      cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h1, h0, h0']
    · have h0 : x 0 = x' 0 := hxx' 0 (by decide)
      cases h1 : x 1 <;> cases h1' : x' 1 <;> simp [f, h0, h1, h1']
  refine ⟨p, f, hne, hbd, ?_⟩
  simpa using hbd.measureReal_abs_sub_integral_ge_le_bernoulliHom p zero_le_one zero_le_one

/-- Necessity of the linear Bernstein term `K * ε / 3` in the denominator: on `Fin 1 → Bool` with
`p = 1 / 10`, `f x = if x 0 then 1 else 0`, `K = 1`, and `ε = 9 / 10`, the hypotheses of
`HasBoundedDifferences` hold with constant `1`, yet dropping `K * ε / 3` yields the false bound
`1 / 10 ≤ 2 * exp (- (9 / 10)^2 / (2 * 1^2 * 1 * (1 / 10)))`. -/
theorem exists_bernoulliBoundedDifferences_without_linear_term_fails :
    ∃ (p : unitInterval) (f : (Fin 1 → Bool) → ℝ) (ε : ℝ),
      0 ≤ ε ∧
      HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) ∧
      2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ))) <
        (bernoulliHomMeasure (Fin 1) p).real
          {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} := by
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let f : (Fin 1 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else 0
  let ε : ℝ := 9 / 10
  have hbd : HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' _
    cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h0, h0']
  have hint : ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p = 1 / 10 := by
    rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b ↦ (if b then (p : ℝ) else 1 - (p : ℝ)) * (if b then 1 else 0))
      (fun ω ↦ by simp [f])]
    simp [p]
  have hev : {ω : Fin 1 → Bool | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} =
      {fun _ ↦ true} := by
    rw [hint]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      fin_cases i
      by_cases h0 : ω 0
      · exact h0
      · simp [f, h0, ε] at h
        norm_num at h
    · rintro rfl
      simp [f, ε]
      norm_num
  have hmeas : (bernoulliHomMeasure (Fin 1) p).real
      {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} = 1 / 10 := by
    rw [hev, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    simp [p]
  have hexp : 2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ))) < 1 / 10 := by
    have hpow : -ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ)) = -(81 / 20 : ℝ) := by
      simp [ε, p]; norm_num
    rw [hpow, Real.exp_neg]
    have h4 : (20 : ℝ) < Real.exp 4 := by
      have h1b : (5 / 2 : ℝ) < Real.exp 1 := by
        have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
        norm_num at ht
        linarith
      have hsq : ((5 / 2 : ℝ) ^ 4) < (Real.exp 1) ^ 4 := by gcongr
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    have hlt : Real.exp 4 ≤ Real.exp (81 / 20 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have h20 : (20 : ℝ) < Real.exp (81 / 20 : ℝ) := h4.trans_le hlt
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨p, f, ε, by norm_num, hbd, hmeas ▸ hexp⟩

end Witnesses

end ProbabilityTheory
