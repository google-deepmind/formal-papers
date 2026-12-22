module

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Exchangeability.Family
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

/-!
# Empirical Quantiles and the Exchangeable Conformal Quantile Lemma

This module develops finite-sample empirical quantiles `ProbabilityTheory.empiricalQuantile` for
tuples `r : Fin L → ℝ`, connecting `MeasureTheory.Measure.quantile` on
`TauCeti.Probability.empiricalFiniteMeasure` directly to `TauCeti.orderStatistic`, and proves the
distribution-free marginal coverage bounds of split/exchangeable conformal prediction under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.empiricalQuantile`, `ProbabilityTheory.empiricalQuantile_def`: empirical
  `α`-quantile of a finite real sample `r : Fin L → ℝ`, defined via `MeasureTheory.Measure.quantile`
  of `TauCeti.Probability.empiricalFiniteMeasure r`.
- `ProbabilityTheory.empiricalQuantile_eq_sInf`,
  `ProbabilityTheory.empiricalQuantile_eq_orderStatistic`,
  `ProbabilityTheory.empiricalQuantile_le_iff`,
  `ProbabilityTheory.lt_empiricalQuantile_iff`: cumulative-count infimum representation, exact
  order-statistic identity at rank `⌈L * α⌉₊ - 1` for `α ∈ (0, 1]` and `L > 0`, and threshold
  equivalences.
- `ProbabilityTheory.empiricalQuantile_comp_equiv`,
  `ProbabilityTheory.empiricalQuantile_mono_level`,
  `ProbabilityTheory.empiricalQuantile_mono_sample`,
  `ProbabilityTheory.measurable_empiricalQuantile`: permutation invariance, monotonicity in level
  and sample, and Borel measurability.
- `ProbabilityTheory.conformalLevel`, `ProbabilityTheory.conformalLevel_def`,
  `ProbabilityTheory.delta_pos_of_ceil_conformal_le`,
  `ProbabilityTheory.pos_of_ceil_conformal_le`, `ProbabilityTheory.conformalLevel_pos`,
  `ProbabilityTheory.conformalLevel_le_one`: the finite-sample conformal quantile level
  `(1 + 1 / L) * (1 - δ)` and its `(0, 1]` bounds whenever `⌈(L + 1) * (1 - δ)⌉₊ ≤ L`.
- `ProbabilityTheory.card_le_delete_orderStatistic_ge`,
  `ProbabilityTheory.card_le_delete_orderStatistic_eq_of_injective`: deterministic leave-one-out
  rank counting identities on `Fin (L + 1) → ℝ`.
- `ProbabilityTheory.measureReal_le_empiricalQuantile_ge`,
  `ProbabilityTheory.measureReal_le_empiricalQuantile_le_of_ae_injective`,
  `ProbabilityTheory.ae_injective_of_exchangeableFamily_succ`: the exchangeable conformal quantile
  lemma (Vovk, Gammerman & Shafer 2005; Lei et al. 2018; Tibshirani et al. 2019, Lemma 1),
  establishing both the universal lower bound `1 - δ` and the tie-free upper bound
  `1 - δ + 1 / (L + 1)`, together with propagation of almost-sure tie-freeness from `L ≥ 2`
  calibration variables to all `L + 1` exchangeable variables.
- `ProbabilityTheory.exists_bernoulli_tie_exceeds_upper_bound`: $L = 1$ tie-sharpness witness
  under standard Lean axioms.

## References

* Yiqi Zhao, Xinyi Yu, Matteo Sesia, Jyotirmoy V. Deshmukh, Lars Lindemann, *Conformal
  Predictive Programming for Chance Constrained Optimization*, arXiv:2402.07407 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Empirical quantile and order-statistic characterization -/

section EmpiricalQuantile

/-- Empirical `α`-quantile of a finite real sample `r : Fin L → ℝ`, defined as the generalized
inverse cumulative distribution function `MeasureTheory.Measure.quantile` of the empirical law
`TauCeti.Probability.empiricalFiniteMeasure r`. -/
noncomputable def empiricalQuantile {L : ℕ} (α : ℝ) (r : Fin L → ℝ) : ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure r : Measure ℝ).quantile α

/-- Definitional unfolding of `ProbabilityTheory.empiricalQuantile`. -/
theorem empiricalQuantile_def {L : ℕ} (α : ℝ) (r : Fin L → ℝ) :
    empiricalQuantile α r =
      (TauCeti.Probability.empiricalFiniteMeasure r : Measure ℝ).quantile α := by
  rfl

/-- At `L = 0`, the empirical measure is zero so `empiricalQuantile` evaluates to `0`. -/
@[simp]
theorem empiricalQuantile_zero_len (α : ℝ) (r : Fin 0 → ℝ) :
    empiricalQuantile α r = 0 := by
  rw [empiricalQuantile_def, TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty]
  simp

private lemma cdf_empiricalFiniteMeasure_eq {L : ℕ} (hL : 0 < L) (r : Fin L → ℝ) (z : ℝ) :
    (cdf (TauCeti.Probability.empiricalFiniteMeasure r : Measure ℝ)) z =
      ((Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card : ℝ) / (L : ℝ) := by
  classical
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [cdf_eq_real, Measure.real_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply measurableSet_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hsum : (∑ i : Fin L, (Iic z).indicator (1 : ℝ → ℝ≥0∞) (r i)).toReal =
      ((Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card : ℝ) := by
    rw [ENNReal.toReal_sum (fun i _ ↦ by by_cases h : r i ≤ z <;> simp [h])]
    have h1 : ∀ i : Fin L, ((Iic z).indicator (1 : ℝ → ℝ≥0∞) (r i)).toReal =
        if r i ≤ z then (1 : ℝ) else 0 := fun i ↦ by
      by_cases h : r i ≤ z <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_boole]
  rw [hsum, div_eq_inv_mul]

/-- For `0 < L`, `empiricalQuantile α r` equals the infimum of thresholds `z : ℝ` at which the
empirical cumulative proportion of `{i | r i ≤ z}` is at least `α`. -/
theorem empiricalQuantile_eq_sInf {L : ℕ} (hL : 0 < L) (α : ℝ) (r : Fin L → ℝ) :
    empiricalQuantile α r =
      sInf {z : ℝ | α ≤ ((Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card : ℝ) / (L : ℝ)} := by
  classical
  rw [empiricalQuantile_def, Measure.quantile_def]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, cdf_empiricalFiniteMeasure_eq hL r z]

/-- For `0 < L` and `α ∈ (0, 1]`, `empiricalQuantile α r` equals the `(⌈L * α⌉₊ - 1)`-th
0-indexed order statistic `TauCeti.orderStatistic` of `r`. -/
theorem empiricalQuantile_eq_orderStatistic {L : ℕ} (hL : 0 < L) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (r : Fin L → ℝ) :
    empiricalQuantile α r =
      TauCeti.orderStatistic ⟨⌈(L : ℝ) * α⌉₊ - 1, by
        have hpos : 0 < ⌈(L : ℝ) * α⌉₊ := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hL) hα0)
        have hle : ⌈(L : ℝ) * α⌉₊ ≤ L :=
          Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg L) hα1)
        omega⟩ r := by
  classical
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set k : ℕ := ⌈(L : ℝ) * α⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos hLreal hα0)
  have hk_le : k ≤ L := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg L) hα1)
  let idx : Fin L := ⟨k - 1, by omega⟩
  rw [empiricalQuantile_eq_sInf hL]
  have hset :
      {z : ℝ | α ≤ ((Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card : ℝ) / (L : ℝ)} =
        Ici (TauCeti.orderStatistic idx r) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_Ici]
    rw [le_div_iff₀ hLreal, mul_comm α (L : ℝ), ← Nat.ceil_le,
      TauCeti.orderStatistic_le_iff idx r z]
    change k ≤ (Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card ↔
      k - 1 < (Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card
    omega
  rw [hset, csInf_Ici]

/-- Threshold characterization of `empiricalQuantile`: for `0 < L` and `α ∈ (0, 1]`,
`empiricalQuantile α r ≤ z` holds if and only if at least `⌈L * α⌉₊` sample entries satisfy
`r i ≤ z`. -/
theorem empiricalQuantile_le_iff {L : ℕ} (hL : 0 < L) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : Fin L → ℝ) (z : ℝ) :
    empiricalQuantile α r ≤ z ↔
      ⌈(L : ℝ) * α⌉₊ ≤ (by classical exact (Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card) := by
  classical
  have hk_pos : 0 < ⌈(L : ℝ) * α⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hL) hα0)
  rw [empiricalQuantile_eq_orderStatistic hL hα0 hα1 r, TauCeti.orderStatistic_le_iff]
  dsimp only
  omega

/-- Strict lower-bound characterization of `empiricalQuantile` for `0 < L` and `α ∈ (0, 1]`. -/
theorem lt_empiricalQuantile_iff {L : ℕ} (hL : 0 < L) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : Fin L → ℝ) (z : ℝ) :
    z < empiricalQuantile α r ↔
      (by classical exact (Finset.univ.filter fun i : Fin L ↦ r i ≤ z).card) <
        ⌈(L : ℝ) * α⌉₊ := by
  rw [← not_le, empiricalQuantile_le_iff hL hα0 hα1, not_le]

/-- Permutation invariance of `empiricalQuantile` along any index equivalence `Fin L ≃ Fin L`. -/
@[simp, grind =]
theorem empiricalQuantile_comp_equiv {L : ℕ} (α : ℝ) (r : Fin L → ℝ) (σ : Fin L ≃ Fin L) :
    empiricalQuantile α (r ∘ σ) = empiricalQuantile α r := by
  rw [empiricalQuantile_def, empiricalQuantile_def,
    TauCeti.Probability.empiricalFiniteMeasure_comp_equiv]

/-- Monotonicity of `empiricalQuantile` in the quantile level on `(0, 1]`. -/
theorem empiricalQuantile_mono_level {L : ℕ} (hL : 0 < L) {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (r : Fin L → ℝ) :
    empiricalQuantile α r ≤ empiricalQuantile β r := by
  classical
  rw [empiricalQuantile_le_iff hL hα0 (hαβ.trans hβ1)]
  have hself : ⌈(L : ℝ) * β⌉₊ ≤ (Finset.univ.filter fun i : Fin L ↦
      r i ≤ empiricalQuantile β r).card :=
    (empiricalQuantile_le_iff hL (hα0.trans_le hαβ) hβ1 r (empiricalQuantile β r)).mp le_rfl
  exact (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg L))).trans hself

/-- Pointwise sample monotonicity of `empiricalQuantile` for `α ∈ (0, 1]`. -/
theorem empiricalQuantile_mono_sample {L : ℕ} (hL : 0 < L) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {r₁ r₂ : Fin L → ℝ} (h : ∀ i, r₁ i ≤ r₂ i) :
    empiricalQuantile α r₁ ≤ empiricalQuantile α r₂ := by
  classical
  rw [empiricalQuantile_le_iff hL hα0 hα1]
  have h₂ : ⌈(L : ℝ) * α⌉₊ ≤ (Finset.univ.filter fun i : Fin L ↦
      r₂ i ≤ empiricalQuantile α r₂).card :=
    (empiricalQuantile_le_iff hL hα0 hα1 r₂ (empiricalQuantile α r₂)).mp le_rfl
  exact h₂.trans (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi)

/-- Borel measurability of `r ↦ empiricalQuantile α r` on `Fin L → ℝ` for every `α : ℝ`. -/
@[fun_prop]
theorem measurable_empiricalQuantile {L : ℕ} (α : ℝ) :
    Measurable (empiricalQuantile α : (Fin L → ℝ) → ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hconst : (empiricalQuantile α : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 0 := by
      ext r; exact empiricalQuantile_zero_len α r
    rw [hconst]; exact measurable_const
  · by_cases hα0 : 0 < α
    · by_cases hα1 : α ≤ 1
      · have heq : (empiricalQuantile α : (Fin L → ℝ) → ℝ) =
            TauCeti.orderStatistic ⟨⌈(L : ℝ) * α⌉₊ - 1, by
              have := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hL) hα0)
              have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg L) hα1)
              omega⟩ := by
          ext r; exact empiricalQuantile_eq_orderStatistic hL hα0 hα1 r
        rw [heq]; exact TauCeti.measurable_orderStatistic _
      · push Not at hα1
        have heq : (empiricalQuantile α : (Fin L → ℝ) → ℝ) = fun _ ↦ 0 := by
          ext r; rw [empiricalQuantile_def]; exact Measure.quantile_of_one_lt _ hα1
        rw [heq]; exact measurable_const
    · push Not at hα0
      have heq : (empiricalQuantile α : (Fin L → ℝ) → ℝ) = fun _ ↦ 0 := by
        ext r; rw [empiricalQuantile_def]; exact Measure.quantile_of_nonpos _ hα0
      rw [heq]; exact measurable_const

end EmpiricalQuantile

/-! ### Conformal quantile level and rank arithmetic -/

section ConformalLevel

/-- Finite-sample conformal quantile level `(1 + 1 / L) * (1 - δ)` associated with calibration
sample size `L : ℕ` and target miscoverage rate `δ : ℝ`. -/
noncomputable def conformalLevel (L : ℕ) (δ : ℝ) : ℝ :=
  (1 + 1 / (L : ℝ)) * (1 - δ)

/-- Definitional unfolding of `ProbabilityTheory.conformalLevel`. -/
theorem conformalLevel_def (L : ℕ) (δ : ℝ) :
    conformalLevel L δ = (1 + 1 / (L : ℝ)) * (1 - δ) := by
  rfl

/-- Whenever `⌈(L + 1) * (1 - δ)⌉₊ ≤ L`, the miscoverage rate `δ` is strictly positive. -/
theorem delta_pos_of_ceil_conformal_le {L : ℕ} {δ : ℝ}
    (hL : ⌈((L : ℝ) + 1) * (1 - δ)⌉₊ ≤ L) : 0 < δ := by
  by_contra hle
  push Not at hle
  have h1 : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) * (1 - δ) := by nlinarith
  have h2 : ((L : ℝ) + 1) * (1 - δ) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hL)
  linarith

/-- Whenever `δ < 1` and `⌈(L + 1) * (1 - δ)⌉₊ ≤ L`, the calibration size `L` is strictly
positive (`1 ≤ L`). -/
theorem pos_of_ceil_conformal_le {L : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hL : ⌈((L : ℝ) + 1) * (1 - δ)⌉₊ ≤ L) : 0 < L := by
  have hpos : 0 < ((L : ℝ) + 1) * (1 - δ) := mul_pos (by positivity) (sub_pos.mpr hδ1)
  exact (Nat.ceil_pos.mpr hpos).trans_le hL

/-- For `δ < 1` and `0 < L`, `conformalLevel L δ` is strictly positive. -/
theorem conformalLevel_pos {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ1 : δ < 1) :
    0 < conformalLevel L δ := by
  rw [conformalLevel_def]
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  exact mul_pos (by positivity) (sub_pos.mpr hδ1)

/-- Whenever `δ < 1` and `⌈(L + 1) * (1 - δ)⌉₊ ≤ L`, `conformalLevel L δ ≤ 1`. -/
theorem conformalLevel_le_one {L : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hL : ⌈((L : ℝ) + 1) * (1 - δ)⌉₊ ≤ L) :
    conformalLevel L δ ≤ 1 := by
  have hLp : 0 < L := pos_of_ceil_conformal_le hδ1 hL
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLp
  have hle : ((L : ℝ) + 1) * (1 - δ) ≤ (L : ℝ) := Nat.ceil_le.mp hL
  rw [conformalLevel_def]
  have hmul : (L : ℝ) * ((1 + 1 / (L : ℝ)) * (1 - δ)) = ((L : ℝ) + 1) * (1 - δ) := by
    field_simp
  nlinarith

/-- Product identity `(L : ℝ) * conformalLevel L δ = (L + 1) * (1 - δ)` for `0 < L`. -/
theorem mul_conformalLevel {L : ℕ} (hL : 0 < L) (δ : ℝ) :
    (L : ℝ) * conformalLevel L δ = ((L : ℝ) + 1) * (1 - δ) := by
  rw [conformalLevel_def]
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp

end ConformalLevel

/-! ### Leave-one-out rank counting and the exchangeable conformal quantile lemma -/

section ConformalQuantileLemma

private lemma le_delete_orderStatistic_iff {L : ℕ} (k : Fin L) (v : Fin (L + 1) → ℝ)
    (j : Fin (L + 1)) :
    v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove) ↔
      (by classical exact (Finset.univ.filter fun m : Fin (L + 1) ↦ v m < v j).card) ≤
        (k : ℕ) := by
  classical
  rw [← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
  have hcard :
      (Finset.univ.filter fun i : Fin L ↦ (v ∘ j.succAbove) i < v j).card =
        (Finset.univ.filter fun m : Fin (L + 1) ↦ v m < v j).card := by
    refine Finset.card_bij (fun i _ ↦ j.succAbove i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
      (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · exact j.succAbove_right_injective h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmj : m ≠ j := fun h ↦ lt_irrefl (v j) (h ▸ hm)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      exact ⟨i, by simp [hm], rfl⟩
  rw [hcard]

/-- Deterministic leave-one-out rank lower bound: for any tuple `v : Fin (L + 1) → ℝ` and any
0-indexed order-statistic rank `k : Fin L`, at least `(k : ℕ) + 1` indices `j : Fin (L + 1)`
satisfy `v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove)`. -/
theorem card_le_delete_orderStatistic_ge {L : ℕ} (k : Fin L) (v : Fin (L + 1) → ℝ) :
    (k : ℕ) + 1 ≤
      (by classical exact (Finset.univ.filter fun j : Fin (L + 1) ↦
        v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove)).card) := by
  classical
  let σ : Fin (L + 1) ≃ Fin (L + 1) := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  let A : Finset (Fin (L + 1)) :=
    (Finset.univ.filter fun r : Fin (L + 1) ↦ (r : ℕ) ≤ (k : ℕ)).map σ.toEmbedding
  have hA_card : A.card = (k : ℕ) + 1 := by
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun r : Fin (L + 1) ↦ (r : ℕ) ≤ (k : ℕ)).card =
        (Finset.range ((k : ℕ) + 1)).card := by
      refine Finset.card_bij (fun r _ ↦ (r : ℕ)) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
      · rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          rfl⟩
    rw [hbij, Finset.card_range]
  rw [← hA_card]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply] at hj ⊢
  obtain ⟨r, hr, rfl⟩ := hj
  rw [le_delete_orderStatistic_iff]
  have hsub : (Finset.univ.filter fun m : Fin (L + 1) ↦ v m < v (σ r)).card ≤
      (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card := by
    refine Finset.card_le_card_of_injOn σ.symm (fun m hm ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    by_contra hge
    push Not at hge
    have hle : v (σ r) ≤ v (σ (σ.symm m)) := hmono hge
    rw [σ.apply_symm_apply] at hle
    exact not_lt_of_ge hle hm
  have hrcard : (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card = (r : ℕ) := by
    have hbij : (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card =
        (Finset.range (r : ℕ)).card := by
      refine Finset.card_bij (fun s _ ↦ (s : ℕ)) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_range.mpr hs
      · rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn,
          rfl⟩
    rw [hbij, Finset.card_range]
  omega

/-- Deterministic leave-one-out rank identity under injectivity (no ties): when
`Function.Injective v`, exactly `(k : ℕ) + 1` indices `j : Fin (L + 1)` satisfy
`v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove)`. -/
theorem card_le_delete_orderStatistic_eq_of_injective {L : ℕ} (k : Fin L) {v : Fin (L + 1) → ℝ}
    (hinj : Function.Injective v) :
    (by classical exact (Finset.univ.filter fun j : Fin (L + 1) ↦
      v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove)).card) = (k : ℕ) + 1 := by
  classical
  apply le_antisymm _ (card_le_delete_orderStatistic_ge k v)
  let σ : Fin (L + 1) ≃ Fin (L + 1) := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hstrict : StrictMono (v ∘ σ) := hmono.strictMono_of_injective (hinj.comp σ.injective)
  let A : Finset (Fin (L + 1)) :=
    (Finset.univ.filter fun r : Fin (L + 1) ↦ (r : ℕ) ≤ (k : ℕ)).map σ.toEmbedding
  have hsub : (Finset.univ.filter fun j : Fin (L + 1) ↦
      v j ≤ TauCeti.orderStatistic k (v ∘ j.succAbove)) ⊆ A := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [le_delete_orderStatistic_iff] at hj
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    set r := σ.symm j
    have heq : (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card ≤
        (Finset.univ.filter fun m : Fin (L + 1) ↦ v m < v j).card := by
      refine Finset.card_le_card_of_injOn σ (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hlt : (v ∘ σ) s < (v ∘ σ) r := hstrict hs
      simpa [Function.comp_apply, r, σ.apply_symm_apply] using hlt
    have hrcard :
        (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card = (r : ℕ) := by
      have hbij : (Finset.univ.filter fun s : Fin (L + 1) ↦ (s : ℕ) < (r : ℕ)).card =
          (Finset.range (r : ℕ)).card := by
        refine Finset.card_bij (fun s _ ↦ (s : ℕ)) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun n hn ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_range.mpr hs
        · rw [Finset.mem_range] at hn
          exact ⟨⟨n, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn, rfl⟩
      rw [hbij, Finset.card_range]
    omega
  have hA_card : A.card = (k : ℕ) + 1 := by
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun r : Fin (L + 1) ↦ (r : ℕ) ≤ (k : ℕ)).card =
        (Finset.range ((k : ℕ) + 1)).card := by
      refine Finset.card_bij (fun r _ ↦ (r : ℕ)) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
      · rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          rfl⟩
    rw [hbij, Finset.card_range]
  exact (Finset.card_le_card hsub).trans_eq hA_card

private lemma orderStatistic_swap_zero_succ_eq_succAbove {L : ℕ} (k : Fin L)
    (v : Fin (L + 1) → ℝ) (j : Fin (L + 1)) :
    TauCeti.orderStatistic k (fun i : Fin L ↦ v (Equiv.swap 0 j i.succ)) =
      TauCeti.orderStatistic k (v ∘ j.succAbove) := by
  classical
  have hbij : Function.Bijective (fun i : Fin L ↦
      (⟨Equiv.swap 0 j i.succ, fun h ↦ Fin.succ_ne_zero i ((Equiv.swap 0 j).injective
        (by simpa using h))⟩ : {m : Fin (L + 1) // m ≠ j})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ ?_, ?_⟩
    · apply Fin.succ_injective
      exact (Equiv.swap 0 j).injective (Subtype.ext_iff.mp h)
    · rw [Fintype.card_subtype_compl]
      simp [Fintype.card_fin]
  have hbij₂ : Function.Bijective (fun i : Fin L ↦
      (⟨j.succAbove i, j.succAbove_ne i⟩ : {m : Fin (L + 1) // m ≠ j})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ ?_, ?_⟩
    · exact j.succAbove_right_injective (Subtype.ext_iff.mp h)
    · rw [Fintype.card_subtype_compl]
      simp [Fintype.card_fin]
  let e₁ := Equiv.ofBijective _ hbij
  let e₂ := Equiv.ofBijective _ hbij₂
  let π : Fin L ≃ Fin L := e₁.trans e₂.symm
  have hcomp : (fun i : Fin L ↦ v (Equiv.swap 0 j i.succ)) = (v ∘ j.succAbove) ∘ π := by
    ext i
    simp only [Function.comp_apply, π, Equiv.trans_apply]
    have hval : (e₂ (e₂.symm (e₁ i))).val = (e₁ i).val := by rw [e₂.apply_symm_apply]
    exact congrArg v hval.symm
  rw [hcomp, TauCeti.orderStatistic_comp_perm]

private lemma lintegral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∑ i ∈ s, ∫⁻ ω, f i ω ∂P = ∫⁻ ω, ∑ i ∈ s, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ s, f i ω) :=
      Finset.measurable_sum s fun i hi ↦ hfs i hi
    simp only [Finset.sum_insert ha]
    rw [ih hfs, ← lintegral_add_left hfa]

private lemma lintegral_leave_one_out {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} (k : Fin L)
    {R : Fin (L + 1) → Ω → ℝ} (hExch : TauCeti.Probability.ExchangeableFamily P R)
    (hMeas : ∀ i, Measurable (R i)) :
    ((L + 1 : ℕ) : ℝ≥0∞) * P {ω | R 0 ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω)} =
      ∫⁻ ω, (by classical exact ((Finset.univ.filter fun j : Fin (L + 1) ↦
        R j ω ≤ TauCeti.orderStatistic k
          (fun i : Fin L ↦ R (j.succAbove i) ω)).card : ℝ≥0∞)) ∂P := by
  classical
  let E : Fin (L + 1) → Set Ω := fun j ↦
    {ω | R j ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R (j.succAbove i) ω)}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_le (hMeas j)
      ((TauCeti.measurable_orderStatistic k).comp
        (Measurable.of_eval fun i : Fin L ↦ hMeas (j.succAbove i)))
  have hE0 : E 0 = {ω | R 0 ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω)} := by
    ext ω; simp [E]
  have hEj_eq : ∀ j : Fin (L + 1), P (E j) = P (E 0) := by
    intro j
    let S : Set (Fin (L + 1) → ℝ) :=
      {v | v 0 ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ v i.succ)}
    have hS_meas : MeasurableSet S :=
      measurableSet_le (measurable_pi_apply 0)
        ((TauCeti.measurable_orderStatistic k).comp
          (Measurable.of_eval fun i : Fin L ↦ measurable_pi_apply i.succ))
    have hmap_eq := hExch.map_eq_of_injective (fun i ↦ (hMeas i).aemeasurable)
      (Equiv.swap (0 : Fin (L + 1)) j).injective Function.injective_id
    simp only [id_eq] at hmap_eq
    have h0 : P (E 0) = (P.map (fun ω m ↦ R m ω)) S := by
      rw [Measure.map_apply (Measurable.of_eval hMeas) hS_meas, hE0]; rfl
    have hj : P (E j) = (P.map (fun ω m ↦ R (Equiv.swap 0 j m) ω)) S := by
      rw [Measure.map_apply (Measurable.of_eval fun m ↦ hMeas _) hS_meas]
      congr 1
      ext ω
      simp only [E, S, Set.mem_ofPred_eq, mem_preimage, Equiv.swap_apply_left]
      have hord := orderStatistic_swap_zero_succ_eq_succAbove k (fun m ↦ R m ω) j
      dsimp only [Function.comp_def] at hord
      rw [hord]
    rw [hj, hmap_eq, ← h0]
  have hsum_prob : ∑ j : Fin (L + 1), P (E j) = ((L + 1 : ℕ) : ℝ≥0∞) * P (E 0) := by
    simp_rw [hEj_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hE0, ← hsum_prob]
  have hl : ∀ j : Fin (L + 1), P (E j) = ∫⁻ ω, (E j).indicator (1 : Ω → ℝ≥0∞) ω ∂P := fun j ↦
    (lintegral_indicator_one (hE_meas j)).symm
  simp_rw [hl]
  rw [lintegral_sum_finset P Finset.univ (fun j ω ↦ (E j).indicator (1 : Ω → ℝ≥0∞) ω)
    fun j _ ↦ measurable_const.indicator (hE_meas j)]
  refine lintegral_congr fun ω ↦ ?_
  have h1 : ∀ j : Fin (L + 1), (E j).indicator (1 : Ω → ℝ≥0∞) ω =
      if R j ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R (j.succAbove i) ω)
      then (1 : ℝ≥0∞) else 0 := fun j ↦ by
    by_cases h : R j ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R (j.succAbove i) ω)
    · rw [Set.indicator_of_mem h, Pi.one_apply, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h)]
    · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
  simp_rw [h1]
  rw [Finset.sum_boole]

/-- **Exchangeable conformal quantile lemma (lower bound)** (Vovk, Gammerman & Shafer 2005;
Lei et al. 2018; Tibshirani et al. 2019, Lemma 1): for any exchangeable `(L + 1)`-tuple of real
random variables `R : Fin (L + 1) → Ω → ℝ` on a probability space `(Ω, P)` and miscoverage level
`δ < 1` with `⌈(L + 1) * (1 - δ)⌉₊ ≤ L` (so `δ ∈ (0, 1)`), the marginal probability that `R 0` is
bounded above by the empirical quantile of `(R 1, …, R L)` at level `conformalLevel L δ` is at
least `1 - δ`. -/
theorem measureReal_le_empiricalQuantile_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} {δ : ℝ}
    (hδ1 : δ < 1) (hL : ⌈((L : ℝ) + 1) * (1 - δ)⌉₊ ≤ L)
    {R : Fin (L + 1) → Ω → ℝ} (hExch : TauCeti.Probability.ExchangeableFamily P R)
    (hMeas : ∀ i, Measurable (R i)) :
    1 - δ ≤ P.real {ω | R 0 ω ≤
      empiricalQuantile (conformalLevel L δ) (fun i : Fin L ↦ R i.succ ω)} := by
  classical
  have hLp : 0 < L := pos_of_ceil_conformal_le hδ1 hL
  have hα0 : 0 < conformalLevel L δ := conformalLevel_pos hLp hδ1
  have hα1 : conformalLevel L δ ≤ 1 := conformalLevel_le_one hδ1 hL
  set p : ℕ := ⌈((L : ℝ) + 1) * (1 - δ)⌉₊
  have hp_pos : 0 < p := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hδ1))
  let k : Fin L := ⟨p - 1, by omega⟩
  have hq_eq : ∀ ω, empiricalQuantile (conformalLevel L δ) (fun i : Fin L ↦ R i.succ ω) =
      TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω) := by
    intro ω
    rw [empiricalQuantile_eq_orderStatistic hLp hα0 hα1]
    congr 1
    ext
    simp only [k, p, mul_conformalLevel hLp]
  simp_rw [hq_eq]
  have hid := lintegral_leave_one_out P k hExch hMeas
  have hpt : ∀ ω, ((p : ℕ) : ℝ≥0∞) ≤
      ((Finset.univ.filter fun j : Fin (L + 1) ↦
        R j ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R (j.succAbove i) ω)).card : ℝ≥0∞) := by
    intro ω
    have hge := card_le_delete_orderStatistic_ge k (fun j ↦ R j ω)
    have hpk : (k : ℕ) + 1 = p := by dsimp [k]; omega
    exact_mod_cast hpk ▸ hge
  have hlint_ge : ((p : ℕ) : ℝ≥0∞) ≤
      ((L + 1 : ℕ) : ℝ≥0∞) *
        P {ω | R 0 ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω)} := by
    rw [hid]
    calc ((p : ℕ) : ℝ≥0∞)
      _ = ∫⁻ _ : Ω, ((p : ℕ) : ℝ≥0∞) ∂P := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono hpt
  have hfin : ((L + 1 : ℕ) : ℝ≥0∞) *
      P {ω | R 0 ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω)} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top P _)
  have hreal_ge := ENNReal.toReal_mono hfin hlint_ge
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one, ← Measure.real_def] at hreal_ge
  have hp_ge : ((L : ℝ) + 1) * (1 - δ) ≤ (p : ℝ) := Nat.le_ceil _
  exact le_of_mul_le_mul_left (hp_ge.trans hreal_ge) (by positivity)

/-- **Exchangeable conformal quantile lemma (tie-free upper bound)** (Tibshirani et al. 2019,
Lemma 1): if `R : Fin (L + 1) → Ω → ℝ` is exchangeable on `(Ω, P)` and almost surely has no ties
across all `L + 1` coordinates (`Function.Injective (fun i ↦ R i ω)` for `P`-a.e. `ω`), then for
`δ < 1` and `⌈(L + 1) * (1 - δ)⌉₊ ≤ L` (so `δ ∈ (0, 1)`), the marginal coverage probability is at
most `1 - δ + 1 / (L + 1)`. -/
theorem measureReal_le_empiricalQuantile_le_of_ae_injective {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} {δ : ℝ}
    (hδ1 : δ < 1) (hL : ⌈((L : ℝ) + 1) * (1 - δ)⌉₊ ≤ L)
    {R : Fin (L + 1) → Ω → ℝ} (hExch : TauCeti.Probability.ExchangeableFamily P R)
    (hMeas : ∀ i, Measurable (R i))
    (hNoTies : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin (L + 1) ↦ R i ω)) :
    P.real {ω | R 0 ω ≤
      empiricalQuantile (conformalLevel L δ) (fun i : Fin L ↦ R i.succ ω)} ≤
      1 - δ + 1 / ((L : ℝ) + 1) := by
  classical
  have hLp : 0 < L := pos_of_ceil_conformal_le hδ1 hL
  have hα0 : 0 < conformalLevel L δ := conformalLevel_pos hLp hδ1
  have hα1 : conformalLevel L δ ≤ 1 := conformalLevel_le_one hδ1 hL
  set p : ℕ := ⌈((L : ℝ) + 1) * (1 - δ)⌉₊
  have hp_pos : 0 < p := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hδ1))
  let k : Fin L := ⟨p - 1, by omega⟩
  have hq_eq : ∀ ω, empiricalQuantile (conformalLevel L δ) (fun i : Fin L ↦ R i.succ ω) =
      TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω) := by
    intro ω
    rw [empiricalQuantile_eq_orderStatistic hLp hα0 hα1]
    congr 1
    ext
    simp only [k, p, mul_conformalLevel hLp]
  simp_rw [hq_eq]
  have hid := lintegral_leave_one_out P k hExch hMeas
  have hae_eq :
      (fun ω ↦ ((Finset.univ.filter fun j : Fin (L + 1) ↦
        R j ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R (j.succAbove i) ω)).card : ℝ≥0∞)) =ᵐ[P]
      fun _ ↦ ((p : ℕ) : ℝ≥0∞) := by
    filter_upwards [hNoTies] with ω hinj
    have heq := card_le_delete_orderStatistic_eq_of_injective k hinj
    have hpk : (k : ℕ) + 1 = p := by dsimp [k]; omega
    exact_mod_cast heq.trans hpk
  rw [lintegral_congr_ae hae_eq, lintegral_const, measure_univ, mul_one] at hid
  have hreal_eq := congrArg ENNReal.toReal hid
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one, ← Measure.real_def] at hreal_eq
  have hp_lt : (p : ℝ) ≤ ((L : ℝ) + 1) * (1 - δ) + 1 := by
    have hpos : 0 < ((L : ℝ) + 1) * (1 - δ) := mul_pos (by positivity) (sub_pos.mpr hδ1)
    exact (Nat.ceil_lt_add_one hpos.le).le
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hcalc : ((L : ℝ) + 1) * (1 - δ + 1 / ((L : ℝ) + 1)) = ((L : ℝ) + 1) * (1 - δ) + 1 := by
    field_simp
  have hmul_le : ((L : ℝ) + 1) *
      P.real {ω | R 0 ω ≤ TauCeti.orderStatistic k (fun i : Fin L ↦ R i.succ ω)} ≤
      ((L : ℝ) + 1) * (1 - δ + 1 / ((L : ℝ) + 1)) := by
    linarith [hreal_eq, hp_lt, hcalc]
  exact le_of_mul_le_mul_left hmul_le hL1_pos

/-- For `2 ≤ L`, almost-sure pairwise distinctness among the `L` calibration variables
`R 1, …, R L` of an exchangeable family `R : Fin (L + 1) → Ω → ℝ` automatically implies
almost-sure pairwise distinctness across all `L + 1` variables `R 0, R 1, …, R L`. -/
theorem ae_injective_of_exchangeableFamily_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {L : ℕ} (hL2 : 2 ≤ L)
    {R : Fin (L + 1) → Ω → ℝ} (hExch : TauCeti.Probability.ExchangeableFamily P R)
    (hMeas : ∀ i, Measurable (R i))
    (hCal : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin L ↦ R i.succ ω)) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin (L + 1) ↦ R i ω) := by
  let i₀ : Fin L := ⟨0, by omega⟩
  let i₁ : Fin L := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hpair_base : P {ω | R i₀.succ ω = R i₁.succ ω} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hCal)
    intro ω (hω : R i₀.succ ω = R i₁.succ ω)
    change ¬ Function.Injective (fun i : Fin L ↦ R i.succ ω)
    exact fun hinj ↦ hi₀₁ (hinj hω)
  have hpair : ∀ a b : Fin (L + 1), a ≠ b → P {ω | R a ω = R b ω} = 0 := by
    intro a b hab
    let e : Fin 2 → Fin (L + 1) := ![a, b]
    let f : Fin 2 → Fin (L + 1) := ![i₀.succ, i₁.succ]
    have he : Function.Injective e := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact False.elim (hab hxy)
      · exact False.elim (hab hxy.symm)
      · rfl
    have hf : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact False.elim (hi₀₁ (Fin.succ_injective _ hxy))
      · exact False.elim (hi₀₁ (Fin.succ_injective _ hxy.symm))
      · rfl
    have hmap := hExch.map_eq_of_injective (fun i ↦ (hMeas i).aemeasurable) he hf
    let D : Set (Fin 2 → ℝ) := {u | u 0 = u 1}
    have hD : MeasurableSet D :=
      measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
    have ha_eq : {ω | R a ω = R b ω} = (fun ω k ↦ R (e k) ω) ⁻¹' D := by
      ext ω; simp [D, e]
    have hf_eq : {ω | R i₀.succ ω = R i₁.succ ω} = (fun ω k ↦ R (f k) ω) ⁻¹' D := by
      ext ω; simp [D, f]
    rw [ha_eq, ← Measure.map_apply (Measurable.of_eval fun k ↦ hMeas _) hD, hmap,
      Measure.map_apply (Measurable.of_eval fun k ↦ hMeas _) hD, ← hf_eq]
    exact hpair_base
  have hall : ∀ p : Fin (L + 1) × Fin (L + 1),
      ∀ᵐ ω ∂P, p.1 ≠ p.2 → R p.1 ω ≠ R p.2 ω := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h rfl)
    · have h0 : ∀ᵐ ω ∂P, R a ω ≠ R b ω := by
        rw [ae_iff]
        have heq : {ω | ¬ R a ω ≠ R b ω} = {ω | R a ω = R b ω} := by
          ext ω; simp
        rw [heq]
        exact hpair a b hab
      filter_upwards [h0] with ω hω _ using hω
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with ω hω a b hab
  by_contra hne
  exact hω (a, b) hne hab

end ConformalQuantileLemma

/-! ### Non-degenerate sharpness and benchmark witnesses -/

section Witnesses

private lemma exists_perm_extending_inj {n m : ℕ} (k l : Fin m → Fin n)
    (hk : Function.Injective k) (hl : Function.Injective l) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, π (k j) = l j := by
  classical
  let ek : Fin m ↪ Fin n := ⟨k, hk⟩
  let el : Fin m ↪ Fin n := ⟨l, hl⟩
  let sk : Finset (Fin n) := Finset.univ \ Finset.univ.map ek
  let sl : Finset (Fin n) := Finset.univ \ Finset.univ.map el
  have hcard : sk.card = sl.card := by
    dsimp [sk, sl]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map, Finset.card_map]
  let ec : sk ≃ sl := Finset.equivOfCardEq hcard
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ Finset.univ.map ek then
      l (Classical.choose (Finset.mem_map.mp hx))
    else
      (ec ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val
  have hfinj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy
    · have hxk := (Classical.choose_spec (Finset.mem_map.mp hx)).2
      have hyk := (Classical.choose_spec (Finset.mem_map.mp hy)).2
      exact hxk.symm.trans ((congrArg k (hl hxy)).trans hyk)
    · have hmem : (ec ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).val ∈ sl := (ec _).property
      rw [← hxy] at hmem
      exact False.elim ((Finset.mem_sdiff.mp hmem).2
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    · have hmem : (ec ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val ∈ sl := (ec _).property
      rw [hxy] at hmem
      exact False.elim ((Finset.mem_sdiff.mp hmem).2
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    · exact congrArg Subtype.val (ec.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
    fun j ↦ ?_⟩
  have hmem : k j ∈ Finset.univ.map ek := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [Equiv.ofBijective_apply]
  dsimp only [f]
  split_ifs
  exact congrArg l (hk (Classical.choose_spec (Finset.mem_map.mp hmem)).2)

private lemma map_uniformOn_univ_equiv {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (e : Ω ≃ Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).map e =
      ProbabilityTheory.uniformOn (Set.univ : Set Ω) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS, ProbabilityTheory.uniformOn_univ,
    ProbabilityTheory.uniformOn_univ]
  congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  · simpa using hx
  · simpa using hy

/-- Non-degenerate intended-domain witness on the 6-element symmetric group `Equiv.Perm (Fin 3)`
(parameterized over `Fin 6` with the uniform probability law): the coordinate projections
`R i ω = (σ_ω i : ℝ)` form a tie-free exchangeable triple satisfying both bounds of the conformal
quantile lemma at `L = 2` and `δ = 1 / 2`. -/
private theorem exists_exchangeable_empiricalQuantile_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (R : Fin 3 → Ω → ℝ),
      TauCeti.Probability.ExchangeableFamily P R ∧
      (∀ i, Measurable (R i)) ∧
      (∀ᵐ ω ∂P, Function.Injective (fun i : Fin 3 ↦ R i ω)) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | R 0 ω ≤
        empiricalQuantile (conformalLevel 2 (1 / 2)) (fun i : Fin 2 ↦ R i.succ ω)} ∧
      P.real {ω | R 0 ω ≤
        empiricalQuantile (conformalLevel 2 (1 / 2)) (fun i : Fin 2 ↦ R i.succ ω)} ≤
        1 - (1 / 2 : ℝ) + 1 / ((2 : ℝ) + 1) := by
  classical
  let e6 : Fin 6 ≃ Equiv.Perm (Fin 3) := (Fintype.equivFin (Equiv.Perm (Fin 3))).symm
  let P : Measure (Fin 6) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))
  have hProb : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let R : Fin 3 → Fin 6 → ℝ := fun i ω ↦ ((e6 ω i : ℕ) : ℝ)
  have hMeas : ∀ i, Measurable (R i) := fun _ ↦ measurable_of_countable _
  have hExch : TauCeti.Probability.ExchangeableFamily P R := by
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
    obtain ⟨π, hπ⟩ := exists_perm_extending_inj k l hk hl
    let τ : Fin 6 ≃ Fin 6 :=
      { toFun := fun ω ↦ e6.symm (π.trans (e6 ω))
        invFun := fun ω ↦ e6.symm (π.symm.trans (e6 ω))
        left_inv := fun ω ↦ by
          apply e6.injective
          simp only [Equiv.apply_symm_apply]
          ext x; simp
        right_inv := fun ω ↦ by
          apply e6.injective
          simp only [Equiv.apply_symm_apply]
          ext x; simp }
    have hmul : P.map τ = P := map_uniformOn_univ_equiv τ
    have hcomp : (fun ω : Fin 6 ↦ fun j : Fin m ↦ R (l j) ω) =
        (fun ω : Fin 6 ↦ fun j : Fin m ↦ R (k j) ω) ∘ τ := by
      ext ω j
      simp only [Function.comp_apply, R, τ, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
        Equiv.trans_apply, hπ j]
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hmul]
  have hNoTies : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin 3 ↦ R i ω) :=
    Filter.Eventually.of_forall fun ω _ _ h ↦ (e6 ω).injective (Fin.ext (Nat.cast_injective h))
  have hL : ⌈((2 : ℝ) + 1) * (1 - (1 / 2 : ℝ))⌉₊ ≤ 2 := by
    have hval : ((2 : ℝ) + 1) * (1 - (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    rw [hval]
    exact Nat.ceil_le.mpr (by norm_num)
  exact ⟨Fin 6, inferInstance, inferInstance, P, hProb, R, hExch, hMeas, hNoTies,
    measureReal_le_empiricalQuantile_ge P (by norm_num) hL hExch hMeas,
    measureReal_le_empiricalQuantile_le_of_ae_injective P (by norm_num) hL hExch hMeas hNoTies⟩

/-- Sharpness of full `(L + 1)`-variable tie-freeness at `L = 1`: on the non-degenerate 4-element
product space `Bool × Bool` with uniform coin-flip measure `P`, the independent fair Bernoulli
pair `R : Fin 2 → Bool × Bool → ℝ` is exchangeable and vacuously satisfies calibration-only
injectivity on `Fin 1`, yet at `δ = 4 / 5` (`⌈2 * (1 - 4 / 5)⌉₊ = 1 ≤ 1`) its coverage probability
is `3 / 4 > 7 / 10 = 1 - δ + 1 / (L + 1)`. -/
theorem exists_bernoulli_tie_exceeds_upper_bound :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (R : Fin 2 → Ω → ℝ),
      TauCeti.Probability.ExchangeableFamily P R ∧
      (∀ i, Measurable (R i)) ∧
      (∀ᵐ ω ∂P, Function.Injective (fun i : Fin 1 ↦ R i.succ ω)) ∧
      1 - (4 / 5 : ℝ) + 1 / ((1 : ℝ) + 1) <
        P.real {ω | R 0 ω ≤
          empiricalQuantile (conformalLevel 1 (4 / 5)) (fun i : Fin 1 ↦ R i.succ ω)} := by
  let Ω := Bool × Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := ProbabilityTheory.uniformOn (Set.univ : Set Ω)
  have hProb : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_uniformOn
    Set.finite_univ Set.univ_nonempty
  let R : Fin 2 → Ω → ℝ :=
    ![fun ω ↦ if ω.1 then 1 else 0, fun ω ↦ if ω.2 then 1 else 0]
  have hMeas : ∀ i, Measurable (R i) := fun _ ↦ measurable_of_countable _
  have hExch : TauCeti.Probability.ExchangeableFamily P R := by
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
    obtain ⟨π, hπ⟩ := exists_perm_extending_inj k l hk hl
    by_cases hπ1 : π = 1
    · subst hπ1
      have hkl : k = l := funext fun j ↦ by simpa using hπ j
      rw [hkl]
    · have hπ_swap : π = Equiv.swap 0 1 := by
        apply Equiv.ext
        intro x
        rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h0
        · exfalso
          apply hπ1
          apply Equiv.ext
          intro y
          rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
          · exact h0
          · rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1 | h1
            · exact False.elim (zero_ne_one (π.injective (h0.trans h1.symm)))
            · exact h1
        · rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
          · simp [h0]
          · rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1 | h1
            · simp [h1]
            · exact False.elim (zero_ne_one (π.injective (h0.trans h1.symm)))
      subst hπ_swap
      have hswap_P : P.map (Equiv.prodComm Bool Bool) = P :=
        map_uniformOn_univ_equiv (Equiv.prodComm Bool Bool)
      have hcomp : (fun ω : Ω ↦ fun j : Fin m ↦ R (l j) ω) =
          (fun ω : Ω ↦ fun j : Fin m ↦ R (k j) ω) ∘ (Equiv.prodComm Bool Bool) := by
        ext ω j
        rw [← hπ j]
        rcases Fin.exists_fin_two.mp ⟨k j, rfl⟩ with hkj | hkj <;>
          simp [hkj, R, Function.comp_apply]
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hswap_P]
  have hCal : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin 1 ↦ R i.succ ω) :=
    Filter.Eventually.of_forall fun _ a b _ ↦ Subsingleton.elim a b
  refine ⟨Ω, inferInstance, mΩ, P, hProb, R, hExch, hMeas, hCal, ?_⟩
  have hα0 : 0 < conformalLevel 1 (4 / 5) := conformalLevel_pos (by omega) (by norm_num)
  have hα1 : conformalLevel 1 (4 / 5) ≤ 1 := by rw [conformalLevel_def]; norm_num
  have hq : ∀ ω : Ω,
      empiricalQuantile (conformalLevel 1 (4 / 5)) (fun i : Fin 1 ↦ R i.succ ω) = R 1 ω := by
    intro ω
    have h1pos : 0 < (1 : ℕ) := by omega
    rw [empiricalQuantile_eq_orderStatistic h1pos hα0 hα1]
    have hidx := Subsingleton.elim
      (⟨⌈((1 : ℕ) : ℝ) * conformalLevel 1 (4 / 5)⌉₊ - 1, by
        have := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr h1pos) hα0)
        have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg 1) hα1)
        omega⟩ : Fin 1) 0
    rw [hidx, TauCeti.orderStatistic_def]
    have hs : Tuple.sort (fun i : Fin 1 ↦ R i.succ ω) 0 = 0 := Subsingleton.elim _ _
    rw [hs]; rfl
  simp_rw [hq]
  have hset : {ω : Ω | R 0 ω ≤ R 1 ω} =
      (({(false, false), (false, true), (true, true)} : Finset Ω) : Set Ω) := by
    ext ⟨a, b⟩
    rcases a with _ | _ <;> rcases b with _ | _
    · simp [R]
    · simp [R]
    · simp only [R, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one, reduceCtorEq]
      norm_num
      decide
    · simp [R]
  have hPval : P.real {ω : Ω | R 0 ω ≤ R 1 ω} = 3 / 4 := by
    rw [hset, Measure.real_def]
    dsimp only [P]
    have hfin := Set.toFinite (({(false, false), (false, true), (true, true)} : Finset Ω) : Set Ω)
    rw [ProbabilityTheory.uniformOn_univ, ENNReal.toReal_div, Measure.count_apply_finite _ hfin]
    have htf : hfin.toFinset = {(false, false), (false, true), (true, true)} := by
      ext x; simp
    have hcard : ({(false, false), (false, true), (true, true)} : Finset Ω).card = 3 := by decide
    have hΩ : Fintype.card Ω = 4 := by decide
    rw [htf, hcard, hΩ]
    norm_num
  rw [hPval]
  norm_num

end Witnesses

end ProbabilityTheory
