module

public import PaperLib.Order.Filter.Stationary

import Mathlib.Analysis.PSeries

/-!
# Summable Filters and Series-Divergence Criteria

This module develops the summable filter `Filter.summableFilter s` associated with a real-valued
family `s : α → ℝ`, consisting of those subsets `A ⊆ α` whose complement `Aᶜ` supports a summable
subseries of `s`. We establish its cofinite refinement, properness and freeness equivalences via
`¬ Summable s`, positive-set characterization via divergent subseries, extended nonnegative
`ENNReal.ofReal` characterizations for nonnegative series, filter-comparison and monotonicity laws,
freeness and strict cofinite refinement for the power-series family `((n : ℝ) + 1) ^ (-α)`
($0 < \alpha \le 1$), and concrete positive and negative witnesses on `ℕ`.

## Main declarations

- `Filter.summableFilter`, `Filter.mem_summableFilter_iff`,
  `Filter.mem_summableFilter_iff_indicator`, `Filter.mem_summableFilter_iff_summable_ite`,
  `Filter.summableFilter_abs`: the summable filter `{A : Set α | Summable (fun k : ↥Aᶜ ↦ s k)}`,
  its indicator and `ite` membership criteria, and invariance under replacing `s` by `|s ·|`.
- `Filter.summableFilter_le_cofinite`, `Filter.neBot_summableFilter_iff`,
  `Filter.summableFilter_eq_bot_iff`, `Filter.isFree_summableFilter_iff`,
  `Filter.isPositiveSet_summableFilter_iff`: cofinite bound, properness/freeness equivalence with
  `¬ Summable s`, and $F$-positivity equivalence with non-summability on `D`.
- `Filter.mem_summableFilter_iff_tsum_ofReal_lt_top`,
  `Filter.isPositiveSet_summableFilter_iff_tsum_ofReal_eq_top`, `Filter.le_summableFilter_iff`,
  `Filter.le_summableFilter_iff_tsum_ofReal_eq_top`, `Filter.summableFilter_mono`:
  extended nonnegative series characterizations via `ENNReal.ofReal`, comparison
  `F ≤ summableFilter s`, and weight monotonicity.
- `Filter.summableFilter_nat_rpow_neg_isFree`, `Filter.summableFilter_nat_rpow_neg_lt_cofinite`:
  freeness for $0 < \alpha \le 1$ and strict refinement of `Filter.cofinite` for $0 < \alpha$.
- `Filter.summableFilter_const_one_eq_cofinite`, `Filter.isFree_summableFilter_const_one`,
  `Filter.isFree_summableFilter_harmonic`, `Filter.summableFilter_harmonic_lt_cofinite`,
  `Filter.summableFilter_half_pow_eq_bot`, `Filter.not_isFree_summableFilter_half_pow`:
  concrete positive and negative witnesses (`1`, `1/(n+1)`, and `(1/2)^n`).

## References

* V. Kadets, M. Manskova, *Norms of partial sums operators for a basis with respect to a
  filter*, arXiv:2509.20002 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace Filter

section SummableFilter

variable {α : Type*}

/-- The *summable filter* `Filter.summableFilter s` associated with `s : α → ℝ`: the filter of
subsets `A ⊆ α` whose complements `Aᶜ` support an unconditionally summable subseries of `s`. -/
@[expose] def summableFilter (s : α → ℝ) : Filter α where
  sets := {A : Set α | Summable (fun k : ↥Aᶜ ↦ s k)}
  univ_sets := by
    change Summable (fun k : ↥(Set.univ : Set α)ᶜ ↦ s k)
    simp [Set.compl_univ]
  sets_of_superset := fun {A B} hA hAB ↦
    hA.comp_injective (Set.inclusion_injective (Set.compl_subset_compl.mpr hAB))
  inter_sets := fun {A B} hA hB ↦ by
    change Summable (s ∘ (↑) : ↥Aᶜ → ℝ) at hA
    change Summable (s ∘ (↑) : ↥Bᶜ → ℝ) at hB
    change Summable (s ∘ (↑) : ↥(A ∩ B)ᶜ → ℝ)
    rw [summable_subtype_iff_indicator] at hA hB ⊢
    have hEq : (A ∩ B)ᶜ = Aᶜ ∪ (Bᶜ \ Aᶜ) := by rw [Set.compl_inter, Set.union_sdiff_self]
    have hBdiff : Summable ((Bᶜ \ Aᶜ).indicator s) := by
      rw [← summable_subtype_iff_indicator]
      exact (summable_subtype_iff_indicator.mpr hB).comp_injective
        (Set.inclusion_injective Set.sdiff_subset)
    rw [hEq, Set.indicator_union_of_disjoint disjoint_sdiff_self_right]
    exact hA.add hBdiff

/-- Definitional membership characterization for `Filter.summableFilter`. -/
theorem mem_summableFilter_iff {s : α → ℝ} {A : Set α} :
    A ∈ summableFilter s ↔ Summable (fun k : ↥Aᶜ ↦ s k) :=
  Iff.rfl

/-- Indicator membership characterization for `Filter.summableFilter`. -/
theorem mem_summableFilter_iff_indicator {s : α → ℝ} {A : Set α} :
    A ∈ summableFilter s ↔ Summable (Aᶜ.indicator s) :=
  summable_subtype_iff_indicator

/-- Conditional `ite` membership characterization for `Filter.summableFilter`. -/
@[simp]
theorem mem_summableFilter_iff_summable_ite {s : α → ℝ} {A : Set α} [DecidablePred (· ∈ A)] :
    A ∈ summableFilter s ↔ Summable (fun k : α ↦ if k ∈ A then (0 : ℝ) else s k) := by
  rw [mem_summableFilter_iff_indicator]
  refine summable_congr fun k ↦ ?_
  by_cases hk : k ∈ A <;> simp [hk]

/-- Replacing `s` by `fun k ↦ |s k|` leaves `Filter.summableFilter s` unchanged. -/
theorem summableFilter_abs (s : α → ℝ) :
    summableFilter (fun k ↦ |s k|) = summableFilter s := by
  ext A
  simp only [mem_summableFilter_iff, summable_abs_iff]

/-- Every summable filter `Filter.summableFilter s` refines `Filter.cofinite`. -/
theorem summableFilter_le_cofinite (s : α → ℝ) : summableFilter s ≤ Filter.cofinite := by
  intro A hA
  rw [mem_summableFilter_iff]
  exact (Filter.mem_cofinite.mp hA).summable s

/-- `Filter.summableFilter s` is proper (`Filter.NeBot`) if and only if `s` is not summable. -/
theorem neBot_summableFilter_iff {s : α → ℝ} :
    (summableFilter s).NeBot ↔ ¬ Summable s := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, mem_summableFilter_iff_indicator,
    Set.compl_empty, Set.indicator_univ]

/-- `Filter.summableFilter s` equals `⊥` if and only if `s` is summable. -/
theorem summableFilter_eq_bot_iff {s : α → ℝ} :
    summableFilter s = ⊥ ↔ Summable s := by
  rw [← not_iff_not, ← ne_eq, ← Filter.neBot_iff, neBot_summableFilter_iff]

/-- `Filter.summableFilter s` is free (`Filter.IsFree`) if and only if `s` is not summable. -/
theorem isFree_summableFilter_iff {s : α → ℝ} :
    (summableFilter s).IsFree ↔ ¬ Summable s := by
  rw [isFree_iff, neBot_summableFilter_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, summableFilter_le_cofinite s⟩⟩

/-- A subset `D ⊆ α` is positive modulo `Filter.summableFilter s` if and only if `s` is not
summable on `D`. -/
theorem isPositiveSet_summableFilter_iff {s : α → ℝ} {D : Set α} :
    (summableFilter s).IsPositiveSet D ↔ ¬ Summable (fun k : ↥D ↦ s k) := by
  rw [isPositiveSet_iff, mem_summableFilter_iff, compl_compl]

/-- For a nonnegative family `s : α → ℝ`, `A ∈ summableFilter s` holds if and only if the
`ENNReal.ofReal` series over `Aᶜ` is strictly less than `⊤`. -/
theorem mem_summableFilter_iff_tsum_ofReal_lt_top {s : α → ℝ} (hs : ∀ k, 0 ≤ s k) {A : Set α} :
    A ∈ summableFilter s ↔ (∑' k : ↥Aᶜ, ENNReal.ofReal (s k)) < ⊤ := by
  lift s to α → ℝ≥0 using hs
  rw [mem_summableFilter_iff, lt_top_iff_ne_top]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun k : ↥Aᶜ ↦ s k)).symm

/-- For a nonnegative family `s : α → ℝ`, a subset `D ⊆ α` is positive modulo
`Filter.summableFilter s` if and only if the `ENNReal.ofReal` series over `D` diverges to `⊤`. -/
theorem isPositiveSet_summableFilter_iff_tsum_ofReal_eq_top {s : α → ℝ} (hs : ∀ k, 0 ≤ s k)
    {D : Set α} :
    (summableFilter s).IsPositiveSet D ↔ (∑' k : ↥D, ENNReal.ofReal (s k)) = ⊤ := by
  lift s to α → ℝ≥0 using hs
  rw [isPositiveSet_summableFilter_iff]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.tsum_coe_eq_top_iff_not_summable_coe (f := fun k : ↥D ↦ s k)).symm

/-- A filter `F` refines `Filter.summableFilter s` if and only if `s` fails to be summable on every
$F$-positive subset `I`. -/
theorem le_summableFilter_iff {F : Filter α} {s : α → ℝ} :
    F ≤ summableFilter s ↔ ∀ I : Set α, F.IsPositiveSet I → ¬ Summable (fun k : ↥I ↦ s k) := by
  refine ⟨fun h I hI hsum ↦ ?_, fun h A hA ↦ ?_⟩
  · have hIc : Iᶜ ∈ summableFilter s := by
      rw [mem_summableFilter_iff, compl_compl]
      exact hsum
    exact (isPositiveSet_iff.mp hI) (h hIc)
  · by_contra hAn
    have hpos : F.IsPositiveSet Aᶜ := by
      rw [isPositiveSet_iff, compl_compl]
      exact hAn
    exact h Aᶜ hpos (mem_summableFilter_iff.mp hA)

/-- For a nonnegative family `s : α → ℝ`, `F ≤ Filter.summableFilter s` holds if and only if
`∑' k : ↥I, ENNReal.ofReal (s k) = ⊤` for every $F$-positive subset `I`. -/
theorem le_summableFilter_iff_tsum_ofReal_eq_top {F : Filter α} {s : α → ℝ} (hs : ∀ k, 0 ≤ s k) :
    F ≤ summableFilter s ↔
      ∀ I : Set α, F.IsPositiveSet I → (∑' k : ↥I, ENNReal.ofReal (s k)) = ⊤ := by
  rw [le_summableFilter_iff]
  refine forall₂_congr fun I _ ↦ ?_
  rw [← isPositiveSet_summableFilter_iff (s := s),
    isPositiveSet_summableFilter_iff_tsum_ofReal_eq_top hs]

/-- Monotonicity of `Filter.summableFilter` for pointwise ordered nonnegative series: if
`0 ≤ s k ≤ t k`, then `summableFilter s ≤ summableFilter t`. -/
theorem summableFilter_mono {s t : α → ℝ} (hs : ∀ k, 0 ≤ s k) (hst : ∀ k, s k ≤ t k) :
    summableFilter s ≤ summableFilter t := fun _ hA ↦
  mem_summableFilter_iff.mpr <|
    Summable.of_nonneg_of_le (fun k ↦ hs k) (fun k ↦ hst k) (mem_summableFilter_iff.mp hA)

/-- Monotonicity of `Filter.summableFilter` under pointwise absolute-value domination. -/
theorem summableFilter_mono_abs {s t : α → ℝ} (hst : ∀ k, |s k| ≤ |t k|) :
    summableFilter s ≤ summableFilter t := by
  rw [← summableFilter_abs s, ← summableFilter_abs t]
  exact summableFilter_mono (fun k ↦ abs_nonneg (s k)) hst

end SummableFilter

section NatWitnesses

private lemma not_summable_nat_rpow_neg_of_le_one {α : ℝ} (hα : α ≤ 1) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) = fun n : ℕ ↦ 1 / |((n : ℝ) + 1)| ^ α := by
    ext n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hpos.le, one_div, abs_of_pos hpos]
  rw [heq, Real.summable_one_div_nat_add_rpow 1 α]
  exact not_lt.mpr hα

/-- For $0 < \alpha \le 1$, the summable filter of `n ↦ ((n : ℝ) + 1) ^ (-α)` on `ℕ` is free. -/
theorem summableFilter_nat_rpow_neg_isFree {α : ℝ} (_hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))).IsFree :=
  isFree_summableFilter_iff.mpr (not_summable_nat_rpow_neg_of_le_one hα₁)

/-- For every $\alpha > 0$, the summable filter of `n ↦ ((n : ℝ) + 1) ^ (-α)` on `ℕ` is strictly
finer than `Filter.cofinite`. -/
theorem summableFilter_nat_rpow_neg_lt_cofinite {α : ℝ} (hα : 0 < α) :
    summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) < Filter.cofinite := by
  refine lt_of_le_of_ne (summableFilter_le_cofinite _) fun heq ↦ ?_
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (1 / α)
  have hk_pos : 0 < k := by
    have h0 : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
    exact_mod_cast h0.trans hk
  have hkα : 1 < (k : ℝ) * α := by
    have := mul_lt_mul_of_pos_right hk hα
    rwa [one_div_mul_cancel hα.ne'] at this
  let f : ℕ → ℕ := fun m ↦ (m + 1) ^ k - 1
  have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
    have hpos₁ : 1 ≤ (m₁ + 1) ^ k := Nat.one_le_pow k (m₁ + 1) (Nat.succ_pos m₁)
    have hpos₂ : 1 ≤ (m₂ + 1) ^ k := Nat.one_le_pow k (m₂ + 1) (Nat.succ_pos m₂)
    dsimp [f] at hm
    have hpow : (m₁ + 1) ^ k = (m₂ + 1) ^ k := by omega
    have hbase : m₁ + 1 = m₂ + 1 := Nat.pow_left_injective hk_pos.ne' hpow
    omega
  have hsum_sub : Summable (fun m : ℕ ↦ ((f m : ℝ) + 1) ^ (-α)) := by
    have hsimp : (fun m : ℕ ↦ ((f m : ℝ) + 1) ^ (-α)) =
        fun m : ℕ ↦ 1 / |((m : ℝ) + 1)| ^ ((k : ℝ) * α) := by
      ext m
      have hpos_pow : 1 ≤ (m + 1) ^ k := Nat.one_le_pow k (m + 1) (Nat.succ_pos m)
      have hcast : ((f m : ℝ) + 1) = ((m : ℝ) + 1) ^ k := by
        have : f m + 1 = (m + 1) ^ k := Nat.sub_add_cancel hpos_pow
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_neg,
        Real.rpow_neg hm_pos.le, one_div, abs_of_pos hm_pos]
    rw [hsimp, Real.summable_one_div_nat_add_rpow 1 ((k : ℝ) * α)]
    exact hkα
  have hmem_range : (Set.range f)ᶜ ∈ summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
    rw [mem_summableFilter_iff, compl_compl]
    exact (Equiv.ofInjective f hf_inj).summable_iff.mp hsum_sub
  rw [heq, Filter.mem_cofinite, compl_compl] at hmem_range
  exact (Set.infinite_range_of_injective hf_inj) hmem_range

/-- The summable filter of the constant sequence `1` on `ℕ` equals `Filter.cofinite`. -/
theorem summableFilter_const_one_eq_cofinite :
    summableFilter (fun _ : ℕ ↦ (1 : ℝ)) = Filter.cofinite := by
  ext A
  rw [mem_summableFilter_iff, Filter.mem_cofinite]
  refine ⟨fun h ↦ ?_, fun h ↦ h.summable (fun _ : ℕ ↦ (1 : ℝ))⟩
  have : Finite ↥Aᶜ := Finite.of_summable_const one_pos h
  exact Set.finite_coe_iff.mp this

/-- Positive witness: `Filter.summableFilter` of `fun _ : ℕ ↦ (1 : ℝ)` is free. -/
theorem isFree_summableFilter_const_one :
    (summableFilter (fun _ : ℕ ↦ (1 : ℝ))).IsFree := by
  rw [summableFilter_const_one_eq_cofinite]
  exact isFree_cofinite

/-- Positive witness: `Filter.summableFilter` of the harmonic series `1 / (n + 1)` is free. -/
theorem isFree_summableFilter_harmonic :
    (summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).IsFree := by
  have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 : ℝ) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  rw [heq]
  exact summableFilter_nat_rpow_neg_isFree zero_lt_one le_rfl

/-- The summable filter of the harmonic series `1 / (n + 1)` is strictly finer than
`Filter.cofinite`. -/
theorem summableFilter_harmonic_lt_cofinite :
    summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) < Filter.cofinite := by
  have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 : ℝ) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  rw [heq]
  exact summableFilter_nat_rpow_neg_lt_cofinite zero_lt_one

/-- Negative witness: for `s n = (1 / 2) ^ n`, `Filter.summableFilter s = ⊥`. -/
theorem summableFilter_half_pow_eq_bot :
    summableFilter (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) = ⊥ :=
  summableFilter_eq_bot_iff.mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))

/-- Negative witness: `Filter.summableFilter (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)` is not free. -/
theorem not_isFree_summableFilter_half_pow :
    ¬ (summableFilter (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)).IsFree := by
  rw [summableFilter_half_pow_eq_bot]
  exact not_isFree_bot

end NatWitnesses

end Filter
