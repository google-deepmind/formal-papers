module

public import PaperLib.Probability.Combinatorics.RandomHypergraph.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Two-Sided Binomial Chernoff Bounds and Uniform Codegree Concentration

This module establishes two-sided multiplicative Chernoff inequalities for binomial random
variables, asymptotic product expansions of `(n - 2).choose (k - 2)`, and uniform concentration of
all pairwise codegrees in the binomial random `k`-uniform hypergraph (`k ≥ 3`) under standard Lean
axioms:

1. **Two-sided binomial multiplicative Chernoff bounds and `ε ≤ 1` sharpness**:
   unconditionally over all `M : ℕ` and `p : unitInterval`, any real-cast or `ℕ`-valued binomial
   variable satisfies the weak (`≤`) and strict (`<`) two-sided `2 * exp (-ε ^ 2 * μ / 3)`
   relative-deviation bounds for `ε ∈ (0, 1]`, complemented by a sharpness counterexample at
   `ε > 1` (`M = 1`, `p = 1 / 100`, `ε = 50`).
2. **Binomial falling-ratio product expansion and asymptotic equivalence**:
   exact falling-ratio product identity for `(n - 2).choose (k - 2)` (`2 < n`, `3 ≤ k`), `O(1 / n)`
   relative asymptotic expansion, ratio limit to `1`, and asymptotic equivalence to
   `n ^ (k - 2) / (k - 2)!` as `n → ∞`.
3. **Uniform pairwise codegree concentration on `Fin n`**:
   for fixed `3 ≤ k`, `0 < p`, and `0 < δ`, with `binomialRandomMeasure k (Fin n) p`-probability
   tending to `1` as `n → ∞`, all distinct vertex pairs `i ≠ j` in `Fin n` simultaneously satisfy
   `|(H.codegree {i, j} : ℝ) - p * (n - 2).choose (k - 2)| ≤ δ * (p * (n - 2).choose (k - 2))`.

## Main declarations

- `ProbabilityTheory.measureReal_abs_sub_ge_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_abs_sub_ge_le_two_mul_exp_of_hasLaw_binomial`,
  `ProbabilityTheory.exists_binomial_abs_sub_gt_gt_two_mul_exp_of_one_lt`.
- `Real.choose_sub_two_eq_pow_div_factorial_mul_prod`,
  `Real.isBigO_choose_sub_two_div_sub_one`,
  `Real.tendsto_choose_sub_two_div_pow_div_factorial`,
  `Real.isEquivalent_choose_sub_two`.
- `TauCeti.UniformHypergraph.tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le`.

## References

* Alexander Guterman, Shib Sankar Saha, *Characterizing uniform hypergraphs via Seidel matrix
  and Seidel energy*, arXiv:2606.17817 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset Nat ProbabilityTheory TauCeti.UniformHypergraph Topology unitInterval

/-! ### 1. Two-sided multiplicative Chernoff inequality for binomial laws -/

namespace ProbabilityTheory

section TwoSidedBinomialChernoff

/-- **Two-sided multiplicative Chernoff inequality (`≤`) for real-cast binomial variables**: for
every `M : ℕ`, `p : unitInterval`, `ε ∈ (0, 1]`, and `X : Ω → ℝ` with law
`(binomial M p).map Nat.cast` under `P`,
`P.real {ω | ε * (p * M) ≤ |X ω - p * M|} ≤ 2 * exp (-ε ^ 2 * (p * M) / 3)`. -/
theorem measureReal_abs_sub_ge_le_of_hasLaw_map_cast_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X ((binomial M p).map Nat.cast) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ε * ((p : ℝ) * (M : ℝ)) ≤ |X ω - (p : ℝ) * (M : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * (M : ℝ)) / 3) := by
  have hprob : IsProbabilityMeasure P :=
    ⟨by
      have hmap := Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ
      rw [hX.map_eq, measure_univ] at hmap
      simpa using hmap.symm⟩
  set μ : ℝ := (p : ℝ) * (M : ℝ)
  have hμ : 0 ≤ μ := mul_nonneg p.property.1 (Nat.cast_nonneg M)
  have hsub : {ω | ε * μ ≤ |X ω - μ|} ⊆
      {ω | (1 + ε) * μ ≤ X ω} ∪ {ω | X ω ≤ (1 - ε) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hup := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_map_cast_binomial
    hX hε0.le hε1
  have hlow := measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial hX hε0.le
  have hlow' : Real.exp (-μ * ε ^ 2 / 2) ≤ Real.exp (-ε ^ 2 * μ / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ ε ^ 2 * μ := mul_nonneg (sq_nonneg ε) hμ
    linarith
  have hup' : Real.exp (-μ * ε ^ 2 / 3) = Real.exp (-ε ^ 2 * μ / 3) := by
    congr 1; ring
  calc P.real {ω | ε * μ ≤ |X ω - μ|}
      ≤ P.real ({ω | (1 + ε) * μ ≤ X ω} ∪ {ω | X ω ≤ (1 - ε) * μ}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + ε) * μ ≤ X ω} + P.real {ω | X ω ≤ (1 - ε) * μ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-μ * ε ^ 2 / 3) + Real.exp (-μ * ε ^ 2 / 2) := add_le_add hup hlow
    _ ≤ Real.exp (-ε ^ 2 * μ / 3) + Real.exp (-ε ^ 2 * μ / 3) := by
        rw [hup']; exact add_le_add_right hlow' _
    _ = 2 * Real.exp (-ε ^ 2 * μ / 3) := by ring

/-- **Two-sided multiplicative Chernoff inequality (`<`) for real-cast binomial variables**: for
every `M : ℕ`, `p : unitInterval`, `ε ∈ (0, 1]`, and `X : Ω → ℝ` with law
`(binomial M p).map Nat.cast` under `P`,
`P.real {ω | ε * (p * M) < |X ω - p * M|} ≤ 2 * exp (-ε ^ 2 * (p * M) / 3)`. -/
theorem measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X ((binomial M p).map Nat.cast) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ε * ((p : ℝ) * (M : ℝ)) < |X ω - (p : ℝ) * (M : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * (M : ℝ)) / 3) := by
  have : IsProbabilityMeasure P :=
    ⟨by
      have hmap := Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ
      rw [hX.map_eq, measure_univ] at hmap
      simpa using hmap.symm⟩
  have hmono : {ω | ε * ((p : ℝ) * (M : ℝ)) < |X ω - (p : ℝ) * (M : ℝ)|} ⊆
      {ω | ε * ((p : ℝ) * (M : ℝ)) ≤ |X ω - (p : ℝ) * (M : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  exact (measureReal_mono hmono).trans
    (measureReal_abs_sub_ge_le_of_hasLaw_map_cast_binomial hX hε0 hε1)

/-- **Two-sided multiplicative Chernoff inequality (`<`) for `ℕ`-valued binomial variables**: for
every `M : ℕ`, `p : unitInterval`, `ε ∈ (0, 1]`, and `X : Ω → ℕ` with law `binomial M p` under
`P`, `P.real {ω | ε * (p * M) < |(X ω : ℝ) - p * M|} ≤ 2 * exp (-ε ^ 2 * (p * M) / 3)`. -/
theorem measureReal_abs_sub_gt_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (binomial M p) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ε * ((p : ℝ) * (M : ℝ)) < |(X ω : ℝ) - (p : ℝ) * (M : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * (M : ℝ)) / 3) :=
  measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial
    ((⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) ((binomial M p).map Nat.cast) (binomial M p)).fun_comp hX)
    hε0 hε1

/-- **Two-sided multiplicative Chernoff inequality (`≤`) for `ℕ`-valued binomial variables**: for
every `M : ℕ`, `p : unitInterval`, `ε ∈ (0, 1]`, and `X : Ω → ℕ` with law `binomial M p` under
`P`, `P.real {ω | ε * (p * M) ≤ |(X ω : ℝ) - p * M|} ≤ 2 * exp (-ε ^ 2 * (p * M) / 3)`. -/
theorem measureReal_abs_sub_ge_le_two_mul_exp_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (binomial M p) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ε * ((p : ℝ) * (M : ℝ)) ≤ |(X ω : ℝ) - (p : ℝ) * (M : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * (M : ℝ)) / 3) :=
  measureReal_abs_sub_ge_le_of_hasLaw_map_cast_binomial
    ((⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) ((binomial M p).map Nat.cast) (binomial M p)).fun_comp hX)
    hε0 hε1

/-- **Sharpness of `ε ≤ 1` in the two-sided quadratic Chernoff bound**: at `M = 1`, `p = 1 / 100`,
and `ε = 50 > 1`, the deviation probability `1 / 100` strictly exceeds the quadratic bound
`2 * exp (-ε ^ 2 * (p * M) / 3) = 2 * exp (-25 / 3)`. -/
theorem exists_binomial_abs_sub_gt_gt_two_mul_exp_of_one_lt :
    ∃ (M : ℕ) (p : unitInterval) (ε : ℝ), 1 ≤ M ∧ (p : ℝ) ∈ Set.Ioo 0 1 ∧ 1 < ε ∧
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * (M : ℝ)) / 3) <
        ((binomial M p).map (Nat.cast : ℕ → ℝ)).real
          {x : ℝ | ε * ((p : ℝ) * (M : ℝ)) < |x - (p : ℝ) * (M : ℝ)|} := by
  let p : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 100 := rfl
  refine ⟨1, p, 50, le_rfl, ⟨by rw [hp]; norm_num, by rw [hp]; norm_num⟩, by norm_num, ?_⟩
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hmeas : MeasurableSet
      {x : ℝ | (50 : ℝ) * ((p : ℝ) * ((1 : ℕ) : ℝ)) < |x - (p : ℝ) * ((1 : ℕ) : ℝ)|} := by
    have hcont : Continuous (fun x : ℝ ↦ |x - (p : ℝ) * ((1 : ℕ) : ℝ)|) :=
      (continuous_id.sub continuous_const).abs
    exact isOpen_lt continuous_const hcont |>.measurableSet
  rw [map_measureReal_apply hm_cast hmeas]
  have h1mem : (1 : ℕ) ∈ (Nat.cast : ℕ → ℝ) ⁻¹'
      {x : ℝ | (50 : ℝ) * ((p : ℝ) * ((1 : ℕ) : ℝ)) < |x - (p : ℝ) * ((1 : ℕ) : ℝ)|} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp, Nat.cast_one]
    norm_num
  have hprob_ge : (1 / 100 : ℝ) ≤ (binomial 1 p).real
      ((Nat.cast : ℕ → ℝ) ⁻¹'
        {x : ℝ | (50 : ℝ) * ((p : ℝ) * ((1 : ℕ) : ℝ)) < |x - (p : ℝ) * ((1 : ℕ) : ℝ)|}) := by
    calc (1 / 100 : ℝ)
        = (binomial 1 p).real ({1} : Set ℕ) := by
            rw [binomial_real_self]
            simp [hp]
      _ ≤ (binomial 1 p).real _ :=
            measureReal_mono (Set.singleton_subset_iff.mpr h1mem)
  have hexp_lt : 2 * Real.exp (-(50 : ℝ) ^ 2 * ((p : ℝ) * ((1 : ℕ) : ℝ)) / 3) < 1 / 100 := by
    rw [hp, Nat.cast_one]
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ)
          = (2 : ℝ) ^ (8 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
        _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
    have hexp_neg8 : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h256
    have hexp_lt8 : Real.exp (-(50 : ℝ) ^ 2 * (1 / 100 * 1) / 3) < Real.exp (-8 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact hexp_lt.trans_le hprob_ge

end TwoSidedBinomialChernoff

end ProbabilityTheory

/-! ### 2. Binomial falling-ratio product expansion and asymptotic equivalence -/

namespace Real

section BinomialExpansion

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧ ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨hx0, hx1⟩ := ha x (Finset.mem_insert_self x t)
    have hprod_nn : 0 ≤ ∏ i ∈ t, (1 - a i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (ha i (Finset.mem_insert_of_mem hi)).2
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    refine ⟨?_, ?_⟩
    · have hmul : a x * ∏ i ∈ t, (1 - a i) ≤ a x := by nlinarith
      nlinarith
    · nlinarith

private lemma cast_descFactorial_eq_prod_range (N m : ℕ) :
    (N.descFactorial m : ℝ) = ∏ j ∈ Finset.range m, ((N : ℝ) - (j : ℝ)) := by
  rcases le_or_gt m N with hmN | hNm
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hmN)
  · rw [Nat.descFactorial_of_lt hNm, Nat.cast_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hNm) ?_
    ring

/-- **Exact factorial-product identity for `(n - 2).choose (k - 2)`**: for `2 < n` and `3 ≤ k`,
`((n - 2).choose (k - 2) : ℝ) = n ^ (k - 2) / (k - 2)! * ∏ r ∈ Icc 2 (k - 1), (1 - r / n)`. -/
theorem choose_sub_two_eq_pow_div_factorial_mul_prod {n k : ℕ} (hn : 2 < n) (hk : 3 ≤ k) :
    ((n - 2).choose (k - 2) : ℝ) =
      (n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ) *
        ∏ r ∈ Finset.Icc 2 (k - 1), (1 - (r : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hfac0 : ((k - 2).factorial : ℝ) ≠ 0 := by positivity
  have hcardIcc : #(Finset.Icc 2 (k - 1)) = k - 2 := by
    rw [Nat.card_Icc]
    omega
  have hpow_prod : (n : ℝ) ^ (k - 2) * ∏ r ∈ Finset.Icc 2 (k - 1), (1 - (r : ℝ) / (n : ℝ)) =
      ∏ r ∈ Finset.Icc 2 (k - 1), ((n : ℝ) - (r : ℝ)) := by
    rw [← hcardIcc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    field_simp [hn0]
  have hbij : ∏ r ∈ Finset.Icc 2 (k - 1), ((n : ℝ) - (r : ℝ)) =
      ∏ j ∈ Finset.range (k - 2), (((n - 2 : ℕ) : ℝ) - (j : ℝ)) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro _ _ _ _ hEq; omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact ⟨r - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [Nat.cast_sub hn.le, Nat.cast_add, Nat.cast_ofNat]
      ring
  have hdesc : (((n - 2).descFactorial (k - 2) : ℕ) : ℝ) =
      ((k - 2).factorial : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - 2) (k - 2)
  rw [div_mul_eq_mul_div, hpow_prod, hbij, ← cast_descFactorial_eq_prod_range, hdesc,
    mul_div_cancel_left₀ _ hfac0]

/-- **`O(1 / n)` relative asymptotic expansion of `(n - 2).choose (k - 2)`**: for fixed `k ≥ 3`,
`(n - 2).choose (k - 2) / (n ^ (k - 2) / (k - 2)!) - 1 = O(1 / n)` as `n → ∞`. -/
theorem isBigO_choose_sub_two_div_sub_one {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ ((n - 2).choose (k - 2) : ℝ) /
        ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (∑ r ∈ Finset.Icc 2 (k - 1), (r : ℝ)) ?_
  filter_upwards [eventually_ge_atTop k] with n hnk
  have hn2 : 2 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_ne : (n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ) ≠ 0 := by positivity
  rw [choose_sub_two_eq_pow_div_factorial_mul_prod hn2 hk, mul_div_cancel_left₀ _ hden_ne]
  have hbds := one_sub_sum_le_prod_one_sub (Finset.Icc 2 (k - 1))
    (a := fun r : ℕ ↦ (r : ℝ) / (n : ℝ)) fun r hr ↦ by
      have hrk : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (by omega)
      exact ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hrk)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hbds.2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)), neg_sub]
  calc 1 - ∏ r ∈ Finset.Icc 2 (k - 1), (1 - (r : ℝ) / (n : ℝ))
      ≤ ∑ r ∈ Finset.Icc 2 (k - 1), (r : ℝ) / (n : ℝ) := by linarith [hbds.1]
    _ = (∑ r ∈ Finset.Icc 2 (k - 1), (r : ℝ)) * (1 / (n : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ div_eq_mul_one_div (r : ℝ) (n : ℝ)

/-- Ratio limit `(n - 2).choose (k - 2) / (n ^ (k - 2) / (k - 2)!) → 1` as `n → ∞` (`k ≥ 3`). -/
theorem tendsto_choose_sub_two_div_pow_div_factorial {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n - 2).choose (k - 2) : ℝ) /
        ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsub := (isBigO_choose_sub_two_div_sub_one hk).trans_tendsto h0
  simpa using hsub.add_const (1 : ℝ)

/-- Asymptotic equivalence `(n - 2).choose (k - 2) ~ n ^ (k - 2) / (k - 2)!` as `n → ∞` (`k ≥ 3`).
-/
theorem isEquivalent_choose_sub_two {k : ℕ} (hk : 3 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ((n - 2).choose (k - 2) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_choose_sub_two_div_pow_div_factorial hk)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < (n : ℝ) := by positivity
  positivity

end BinomialExpansion

end Real

/-! ### 3. Uniform pairwise codegree concentration -/

namespace TauCeti.UniformHypergraph

section UniformCodegreeConcentration

/-- **Uniform pairwise codegree concentration in `binomialRandomMeasure k (Fin n) p`**: for fixed
`k ≥ 3`, `p ∈ (0, 1]`, and `δ > 0`, with probability tending to `1` as `n → ∞`, every pair of
distinct vertices `i ≠ j` in `Fin n` satisfies
`|(H.codegree {i, j} : ℝ) - p * (n - 2).choose (k - 2)| ≤ δ * (p * (n - 2).choose (k - 2))`. -/
theorem tendsto_binomialRandomMeasure_forall_abs_codegree_sub_le {k : ℕ} (hk : 3 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ ↦
        (binomialRandomMeasure k (Fin n) p).real
          {H : UniformHypergraph k (Fin n) |
            ∀ i j : Fin n, i ≠ j →
              |(H.codegree {i, j} : ℝ) - (p : ℝ) * ((n - 2).choose (k - 2) : ℝ)| ≤
                δ * ((p : ℝ) * ((n - 2).choose (k - 2) : ℝ))})
      atTop (𝓝 1) := by
  set ε : ℝ := min δ 1
  have hε0 : 0 < ε := lt_min hδ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right δ 1
  have hεδ : ε ≤ δ := min_le_left δ 1
  let M : ℕ → ℕ := fun n ↦ (n - 2).choose (k - 2)
  let μ : ℕ → ℝ := fun n ↦ (p : ℝ) * (M n : ℝ)
  let good : ∀ n : ℕ, Set (UniformHypergraph k (Fin n)) := fun n ↦
    {H | ∀ i j : Fin n, i ≠ j → |(H.codegree {i, j} : ℝ) - μ n| ≤ δ * μ n}
  have hcompl : ∀ n : ℕ, (binomialRandomMeasure k (Fin n) p).real (good n) =
      1 - (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ := fun n ↦ by
    have hm : MeasurableSet (good n) := (Set.toFinite (good n)).measurableSet
    rw [probReal_compl_eq_one_sub hm]
    ring
  have hEq : (fun n : ℕ ↦ (binomialRandomMeasure k (Fin n) p).real
        {H : UniformHypergraph k (Fin n) |
          ∀ i j : Fin n, i ≠ j → |(H.codegree {i, j} : ℝ) - μ n| ≤ δ * μ n}) =
      fun n : ℕ ↦ 1 - (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ :=
    funext hcompl
  rw [hEq]
  suffices hbad : Tendsto (fun n : ℕ ↦ (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ)
      atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub hbad
  have hub : ∀ n : ℕ, (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-ε ^ 2 * μ n / 3) := fun n ↦ by
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
    have hμ_nn : 0 ≤ μ n := mul_nonneg p.property.1 (Nat.cast_nonneg _)
    have hsub : (good n)ᶜ ⊆ ⋃ q ∈ pairs,
        {H : UniformHypergraph k (Fin n) |
          ε * μ n < |(H.codegree {q.1, q.2} : ℝ) - μ n|} := by
      intro H hH
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hH
      obtain ⟨i, j, hij, hgt⟩ := hH
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
        ((mul_le_mul_of_nonneg_right hεδ hμ_nn).trans_lt hgt)
    have hcard_pairs : (#pairs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : #pairs ≤ #(Finset.univ : Finset (Fin n × Fin n)) :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
      exact_mod_cast hle
    calc (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ
        ≤ (binomialRandomMeasure k (Fin n) p).real
            (⋃ q ∈ pairs, {H : UniformHypergraph k (Fin n) |
              ε * μ n < |(H.codegree {q.1, q.2} : ℝ) - μ n|}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ q ∈ pairs, (binomialRandomMeasure k (Fin n) p).real
            {H : UniformHypergraph k (Fin n) |
              ε * μ n < |(H.codegree {q.1, q.2} : ℝ) - μ n|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ pairs, 2 * Real.exp (-ε ^ 2 * μ n / 3) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hlaw := hasLaw_cast_codegree_pair_binomialRandomMeasure (V := Fin n)
            (by omega : 2 ≤ k) p (Finset.mem_filter.mp hq).2
          rw [Fintype.card_fin] at hlaw
          exact ProbabilityTheory.measureReal_abs_sub_gt_le_of_hasLaw_map_cast_binomial
            hlaw hε0 hε1
      _ = (#pairs : ℝ) * (2 * Real.exp (-ε ^ 2 * μ n / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-ε ^ 2 * μ n / 3)) :=
          mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * Real.exp (-ε ^ 2 * μ n / 3) := by ring
  let c : ℝ := ε ^ 2 * (p : ℝ) / (6 * ((k - 2).factorial : ℝ))
  have hc : 0 < c := by positivity
  have hratio := (Real.tendsto_choose_sub_two_div_pow_div_factorial hk).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hdecay : Tendsto (fun n : ℕ ↦ (12 / c ^ 3) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12 / c ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hratio, eventually_ge_atTop 1] with n hn_half hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) := by
    simpa using pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ k - 2)
  have hM_ge : (n : ℝ) / (2 * ((k - 2).factorial : ℝ)) ≤ (M n : ℝ) := by
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ) := by positivity
    have h1 : (1 / 2 : ℝ) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) ≤ (M n : ℝ) :=
      (le_div_iff₀ hden_pos).mp hn_half
    have h2 : (n : ℝ) / (2 * ((k - 2).factorial : ℝ)) ≤
        (1 / 2 : ℝ) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
      calc (n : ℝ) / (2 * ((k - 2).factorial : ℝ))
          = (1 / 2 : ℝ) * ((n : ℝ) / ((k - 2).factorial : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by gcongr
    exact h2.trans h1
  have hcn_le : c * (n : ℝ) ≤ ε ^ 2 * μ n / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ ε ^ 2 * (p : ℝ) / 3)
    calc c * (n : ℝ)
        = (ε ^ 2 * (p : ℝ) / 3) * ((n : ℝ) / (2 * ((k - 2).factorial : ℝ))) := by
            dsimp only [c]; ring
      _ ≤ (ε ^ 2 * (p : ℝ) / 3) * (M n : ℝ) := hmul
      _ = ε ^ 2 * μ n / 3 := by dsimp only [μ]; ring
  have hexp_le : Real.exp (-ε ^ 2 * μ n / 3) ≤ Real.exp (-(c * (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow3 : (c * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ)) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) 3
  have hexp_inv : Real.exp (-(c * (n : ℝ))) ≤ 6 / (c * (n : ℝ)) ^ 3 := by
    rw [Real.exp_neg]
    have hpos3 : 0 < (c * (n : ℝ)) ^ 3 / 6 := by positivity
    calc (Real.exp (c * (n : ℝ)))⁻¹
        ≤ ((c * (n : ℝ)) ^ 3 / 6)⁻¹ := inv_anti₀ hpos3 hpow3
      _ = 6 / (c * (n : ℝ)) ^ 3 := by rw [inv_div]
  calc (binomialRandomMeasure k (Fin n) p).real (good n)ᶜ
      ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-ε ^ 2 * μ n / 3) := hub n
    _ ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ))) := by gcongr
    _ ≤ 2 * (n : ℝ) ^ 2 * (6 / (c * (n : ℝ)) ^ 3) := by gcongr
    _ = (12 / c ^ 3) * (1 / (n : ℝ)) := by
        have hc0 : c ≠ 0 := hc.ne'
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hc0, hn0]
        ring

end UniformCodegreeConcentration

end TauCeti.UniformHypergraph
