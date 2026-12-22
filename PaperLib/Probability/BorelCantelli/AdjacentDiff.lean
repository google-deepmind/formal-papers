module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Barndorff-Nielsen Adjacent-Difference Refinements and Prefix-Parent Union Bounds

This module develops telescoping set decompositions of tail and finite-window unions, the forward
and backward Barndorff-Nielsen refinements of the first Borel–Cantelli lemma (together with a
strict separation witness from the classical first Borel–Cantelli hypothesis), and the finite
union upper bounds of Kounias and Hunter–Worsley on finite measure spaces:

- Infinite forward first-entry telescoping `(⋃ k ≥ m, E k) = E m ∪ ⋃ k ≥ m, (E (k + 1) \ E k)`,
  finite-window forward and backward decompositions over `Finset.Icc m N`, and general
  prefix-parent spanning-tree union decompositions over `Finset.Iic n` (`π k < k` for
  `1 ≤ k ≤ n`), proved classically via `Nat.find` without decidability assumptions in signatures.
- Forward Barndorff-Nielsen outer-measure refinements (`OuterMeasureClass F Ω`), bounding
  `μ (⋃ k ≥ m, E k) ≤ μ (E m) + ∑' k : {k // m ≤ k}, μ (E (k.1 + 1) \ E k.1)` and deducing
  `μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop`, nullity `μ (limsup E atTop) = 0`, and
  almost-everywhere finite membership `{n | ω ∈ E n}.Finite` whenever
  `liminf (fun n ↦ μ (E n)) atTop = 0` and `(∑' k, μ (E (k + 1) \ E k)) ≠ ∞`.
- Backward Barndorff-Nielsen measure-space refinements (`Measure Ω`, with zero measurability
  assumptions on `E k` via monotone continuity along finite-window unions), bounding
  `μ (⋃ k ≥ m, E k) ≤ liminf (fun N ↦ μ (E N)) atTop + ∑' k : {k // m ≤ k}, μ (E k.1 \ E (k.1 + 1))`
  and deducing `μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop` whenever
  `(∑' k, μ (E k \ E (k + 1))) ≠ ∞`.
- Strict separation from the classical first Borel–Cantelli lemma on `ℝ` equipped with restricted
  Lebesgue measure `volume.restrict (Set.Icc 0 1)` and nested intervals
  `E n = Set.Ioc 0 (1 / (n + 1))`, where `∑' n, μ (E n) = ∞` diverges harmonically while
  `Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0)`, `∑' n, μ (E (n + 1) \ E n) = 0`,
  `∑' n, μ (E n \ E (n + 1)) = 1`, and `μ (limsup E atTop) = 0`.
- Kounias anchor-subtracted finite union bounds (both `[DecidableEq ι]` `s.erase r` forms and
  decidability-free `s.sup' hs` maximum-anchor forms) and Hunter–Worsley prefix-parent spanning-tree
  and adjacent-overlap union bounds on finite measure spaces, together with exact equality for
  monotone event chains and a nontrivial concrete witness on `Bool`.

## Main declarations

- `Set.biUnion_Ici_eq_union_iUnion_diff_succ`,
  `Set.biUnion_Icc_eq_left_union_biUnion_Ico_diff_succ`,
  `Set.biUnion_Icc_eq_right_union_biUnion_Ico_diff_pred`,
  `Set.biUnion_Iic_eq_zero_union_biUnion_Icc_diff_parent`: telescoping set identities for infinite
  tail unions, finite windows, and prefix-parent trees.
- `MeasureTheory.measure_biUnion_Ici_le_add_tsum_diff_succ`,
  `MeasureTheory.measure_biUnion_Ici_le_add_tsum_add_diff_succ`,
  `MeasureTheory.measure_limsup_le_liminf_of_tsum_diff_succ_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_succ_ne_top`,
  `MeasureTheory.ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_succ_ne_top`: forward
  Barndorff-Nielsen outer-measure theorems.
- `MeasureTheory.measure_biUnion_Ici_le_liminf_add_tsum_diff_pred`,
  `MeasureTheory.measure_biUnion_Ici_le_liminf_add_tsum_add_diff_pred`,
  `MeasureTheory.measure_limsup_le_liminf_of_tsum_diff_pred_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_pred_ne_top`,
  `MeasureTheory.ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_pred_ne_top`: backward
  Barndorff-Nielsen measure-space theorems.
- `MeasureTheory.tsum_restrict_unitIcc_Ioc_inv_succ_eq_top`,
  `MeasureTheory.tendsto_restrict_unitIcc_Ioc_inv_succ_zero`,
  `MeasureTheory.tsum_restrict_unitIcc_Ioc_inv_succ_diff_succ_eq_zero`,
  `MeasureTheory.tsum_restrict_unitIcc_Ioc_inv_succ_diff_pred_eq_one`,
  `MeasureTheory.measure_limsup_restrict_unitIcc_Ioc_inv_succ_eq_zero`: strict separation witness
  on `[0, 1]` from the classical first Borel–Cantelli lemma.
- `ProbabilityTheory.measureReal_biUnion_le_sum_sub_sum_erase_inter`,
  `ProbabilityTheory.measureReal_biUnion_add_sup_sum_inter_sub_le_sum`,
  `ProbabilityTheory.measureReal_biUnion_add_sup_sum_erase_inter_le_sum`,
  `ProbabilityTheory.measureReal_biUnion_Iic_le_sum_sub_sum_inter_parent`,
  `ProbabilityTheory.measureReal_biUnion_Iic_le_sum_sub_sum_inter_adj`,
  `ProbabilityTheory.measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotoneOn`,
  `ProbabilityTheory.measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotone`: Kounias and
  Hunter–Worsley finite union upper bounds and monotone chain sharpness.

## References

* Alexei Stepanov, *Note on the First Part of Borel-Cantelli Lemma*, arXiv:2301.12123 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

/-! ### Telescoping tail-union and finite-window set identities -/

namespace Set

/-- Infinite forward first-entry decomposition of a tail union: for every sequence of subsets
`E : ℕ → Set Ω` and starting index `m : ℕ`,
`(⋃ k ≥ m, E k) = E m ∪ ⋃ k ≥ m, (E (k + 1) \ E k)`. -/
theorem biUnion_Ici_eq_union_iUnion_diff_succ {Ω : Type*} (E : ℕ → Set Ω) (m : ℕ) :
    (⋃ k ≥ m, E k) = E m ∪ ⋃ k ≥ m, (E (k + 1) \ E k) := by
  classical
  ext ω
  simp only [mem_iUnion, mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨k, hmk, hω⟩
    have hex : ∃ j, m ≤ j ∧ ω ∈ E j := ⟨k, hmk, hω⟩
    let k₀ := Nat.find hex
    have hk₀ : m ≤ k₀ ∧ ω ∈ E k₀ := Nat.find_spec hex
    rcases eq_or_lt_of_le hk₀.1 with h_eq | hlt
    · exact Or.inl (h_eq ▸ hk₀.2)
    · refine Or.inr ⟨k₀ - 1, Nat.le_sub_one_of_lt hlt, ?_⟩
      have hsucc : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel (Nat.one_le_of_lt hlt)
      rw [hsucc]
      exact ⟨hk₀.2, fun hprev ↦
        Nat.find_min hex (Nat.sub_one_lt_of_lt hlt) ⟨Nat.le_sub_one_of_lt hlt, hprev⟩⟩
  · rintro (hω | ⟨k, hmk, hω1, _⟩)
    · exact ⟨m, le_rfl, hω⟩
    · exact ⟨k + 1, Nat.le_succ_of_le hmk, hω1⟩

/-- Finite-window forward first-entry decomposition: for `m ≤ N`,
`(⋃ k ∈ Finset.Icc m N, E k) = E m ∪ ⋃ k ∈ Finset.Ico m N, (E (k + 1) \ E k)`. -/
theorem biUnion_Icc_eq_left_union_biUnion_Ico_diff_succ {Ω : Type*} (E : ℕ → Set Ω) {m N : ℕ}
    (hmN : m ≤ N) :
    (⋃ k ∈ Finset.Icc m N, E k) = E m ∪ ⋃ k ∈ Finset.Ico m N, (E (k + 1) \ E k) := by
  classical
  ext ω
  simp only [Finset.mem_Icc, Finset.mem_Ico, mem_iUnion, mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨k, ⟨hmk, hkN⟩, hω⟩
    have hex : ∃ j, (m ≤ j ∧ j ≤ N) ∧ ω ∈ E j := ⟨k, ⟨hmk, hkN⟩, hω⟩
    let k₀ := Nat.find hex
    have hk₀ : (m ≤ k₀ ∧ k₀ ≤ N) ∧ ω ∈ E k₀ := Nat.find_spec hex
    rcases eq_or_lt_of_le hk₀.1.1 with h_eq | hlt
    · exact Or.inl (h_eq ▸ hk₀.2)
    · refine Or.inr ⟨k₀ - 1, ⟨by omega, by omega⟩, ?_⟩
      have hsucc : k₀ - 1 + 1 = k₀ := by omega
      rw [hsucc]
      exact ⟨hk₀.2, fun hprev ↦
        Nat.find_min hex (by omega) ⟨⟨by omega, by omega⟩, hprev⟩⟩
  · rintro (hω | ⟨k, ⟨hmk, hkN⟩, hω1, _⟩)
    · exact ⟨m, ⟨le_rfl, hmN⟩, hω⟩
    · exact ⟨k + 1, ⟨Nat.le_succ_of_le hmk, hkN⟩, hω1⟩

/-- Finite-window backward last-exit decomposition: for `m ≤ N`,
`(⋃ k ∈ Finset.Icc m N, E k) = E N ∪ ⋃ k ∈ Finset.Ico m N, (E k \ E (k + 1))`. -/
theorem biUnion_Icc_eq_right_union_biUnion_Ico_diff_pred {Ω : Type*} (E : ℕ → Set Ω) {m N : ℕ}
    (hmN : m ≤ N) :
    (⋃ k ∈ Finset.Icc m N, E k) = E N ∪ ⋃ k ∈ Finset.Ico m N, (E k \ E (k + 1)) := by
  classical
  ext ω
  simp only [Finset.mem_Icc, Finset.mem_Ico, mem_iUnion, mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨k, ⟨hmk, hkN⟩, hω⟩
    by_cases hωN : ω ∈ E N
    · exact Or.inl hωN
    · have hex : ∃ j, j ≤ N - m ∧ ω ∈ E (N - j) :=
        ⟨N - k, Nat.sub_le_sub_left hmk N, by rwa [Nat.sub_sub_self hkN]⟩
      let j₀ := Nat.find hex
      have hj₀ : j₀ ≤ N - m ∧ ω ∈ E (N - j₀) := Nat.find_spec hex
      have hj₀_ne : j₀ ≠ 0 := fun h0 ↦ hωN (by simpa [h0] using hj₀.2)
      refine Or.inr ⟨N - j₀, ⟨by omega, by omega⟩, hj₀.2, ?_⟩
      have hsucc : N - j₀ + 1 = N - (j₀ - 1) := by omega
      rw [hsucc]
      exact fun hnext ↦ Nat.find_min hex (by omega) ⟨by omega, hnext⟩
  · rintro (hω | ⟨k, ⟨hmk, hkN⟩, hωk, _⟩)
    · exact ⟨N, ⟨hmN, le_rfl⟩, hω⟩
    · exact ⟨k, ⟨hmk, hkN.le⟩, hωk⟩

/-- Prefix-parent spanning-tree union decomposition: if `π k < k` for every `1 ≤ k ≤ n`, then
`(⋃ k ∈ Finset.Iic n, E k) = E 0 ∪ ⋃ k ∈ Finset.Icc 1 n, (E k \ E (π k))`. -/
theorem biUnion_Iic_eq_zero_union_biUnion_Icc_diff_parent {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ)
    {π : ℕ → ℕ} (hπ : ∀ k, 1 ≤ k → k ≤ n → π k < k) :
    (⋃ k ∈ Finset.Iic n, E k) = E 0 ∪ ⋃ k ∈ Finset.Icc 1 n, (E k \ E (π k)) := by
  classical
  ext ω
  simp only [Finset.mem_Iic, Finset.mem_Icc, mem_iUnion, mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨k, hkn, hω⟩
    have hex : ∃ j, j ≤ n ∧ ω ∈ E j := ⟨k, hkn, hω⟩
    let k₀ := Nat.find hex
    have hk₀ : k₀ ≤ n ∧ ω ∈ E k₀ := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · exact Or.inl (h0 ▸ hk₀.2)
    · refine Or.inr ⟨k₀, ⟨hpos, hk₀.1⟩, hk₀.2, ?_⟩
      have hlt : π k₀ < k₀ := hπ k₀ hpos hk₀.1
      exact fun hprev ↦ Nat.find_min hex hlt ⟨hlt.le.trans hk₀.1, hprev⟩
  · rintro (hω | ⟨k, ⟨_, hkn⟩, hωk, _⟩)
    · exact ⟨0, Nat.zero_le n, hω⟩
    · exact ⟨k, hkn, hωk⟩

end Set

/-! ### Forward and backward Barndorff-Nielsen first Borel–Cantelli theorems -/

namespace MeasureTheory

private lemma tsum_subtype_ge_eq_tsum_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k : {k // m ≤ k}, f k.val) = ∑' k : ℕ, f (m + k) := by
  let e : ℕ ≃ {k // m ≤ k} :=
    { toFun := fun k ↦ ⟨m + k, Nat.le_add_right m k⟩
      invFun := fun k ↦ k.val - m
      left_inv := fun k ↦ Nat.add_sub_cancel_left m k
      right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Nat.add_sub_of_le hk) }
  exact (Equiv.tsum_eq e (fun k : {k // m ≤ k} ↦ f k.val)).symm

private lemma tendsto_tsum_subtype_ge_atTop_zero {f : ℕ → ℝ≥0∞} (hf : (∑' k, f k) ≠ ∞) :
    Tendsto (fun m : ℕ ↦ ∑' k : {k // m ≤ k}, f k.val) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_tsum_compl_atTop_zero hf).comp tendsto_finset_range
  refine h1.congr fun m ↦ ?_
  let e : {k // k ∉ Finset.range m} ≃ {k // m ≤ k} :=
    Equiv.subtypeEquivRight fun k ↦ by simp
  exact Equiv.tsum_eq e (fun k : {k // m ≤ k} ↦ f k.val)

private lemma measure_limsup_le_biUnion_Ici {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞]
    [OuterMeasureClass F Ω] (μ : F) (E : ℕ → Set Ω) (m : ℕ) :
    μ (limsup E atTop) ≤ μ (⋃ k ≥ m, E k) := by
  refine measure_mono ?_
  calc limsup E atTop
      = ⋂ j : ℕ, ⋃ i ≥ j, E i := by
        rw [limsup_eq_iInf_iSup_of_nat]
        simp only [iInf_eq_iInter, iSup_eq_iUnion]
    _ ⊆ ⋃ k ≥ m, E k := iInter_subset (fun j ↦ ⋃ i ≥ j, E i) m

private lemma ae_finite_of_measure_limsup_eq_zero {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞]
    [OuterMeasureClass F Ω] {μ : F} {E : ℕ → Set Ω} (h : μ (limsup E atTop) = 0) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite := by
  have hcof : μ (limsup E cofinite) = 0 := by rwa [Nat.cofinite_eq_atTop]
  rw [ae_iff, ← hcof]
  congr 1 with ω
  simp [mem_limsup_iff_frequently_mem, Filter.Frequently]

section OuterMeasureForward

variable {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞] [OuterMeasureClass F Ω] {μ : F}

/-- Forward Barndorff-Nielsen tail-union bound for any outer measure `μ`:
`μ (⋃ k ≥ m, E k) ≤ μ (E m) + ∑' k : {k // m ≤ k}, μ (E (k.1 + 1) \ E k.1)`. -/
theorem measure_biUnion_Ici_le_add_tsum_diff_succ (μ : F) (E : ℕ → Set Ω) (m : ℕ) :
    μ (⋃ k ≥ m, E k) ≤ μ (E m) + ∑' k : {k // m ≤ k}, μ (E (k.val + 1) \ E k.val) := by
  have hunion : (⋃ k ≥ m, (E (k + 1) \ E k)) = ⋃ k : {k // m ≤ k}, (E (k.val + 1) \ E k.val) :=
    (iUnion_subtype (fun k ↦ m ≤ k) (fun k ↦ E (k.val + 1) \ E k.val)).symm
  rw [Set.biUnion_Ici_eq_union_iUnion_diff_succ E m, hunion]
  exact (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)

/-- Shifted-index form of the forward Barndorff-Nielsen tail-union bound for any outer measure `μ`:
`μ (⋃ k ≥ m, E k) ≤ μ (E m) + ∑' k : ℕ, μ (E (m + k + 1) \ E (m + k))`. -/
theorem measure_biUnion_Ici_le_add_tsum_add_diff_succ (μ : F) (E : ℕ → Set Ω) (m : ℕ) :
    μ (⋃ k ≥ m, E k) ≤ μ (E m) + ∑' k : ℕ, μ (E (m + k + 1) \ E (m + k)) := by
  rw [← tsum_subtype_ge_eq_tsum_add (fun k ↦ μ (E (k + 1) \ E k)) m]
  exact measure_biUnion_Ici_le_add_tsum_diff_succ μ E m

/-- Forward Barndorff-Nielsen inequality for any outer measure `μ`: whenever the forward entry
transition series `∑' k, μ (E (k + 1) \ E k)` is finite,
`μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop`. -/
theorem measure_limsup_le_liminf_of_tsum_diff_succ_ne_top {E : ℕ → Set Ω}
    (hsum : (∑' k, μ (E (k + 1) \ E k)) ≠ ∞) :
    μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop := by
  have htail : Tendsto (fun m : ℕ ↦ ∑' k : {k // m ≤ k}, μ (E (k.val + 1) \ E k.val)) atTop (𝓝 0) :=
    tendsto_tsum_subtype_ge_atTop_zero hsum
  have hbound : ∀ m : ℕ, μ (limsup E atTop) ≤
      μ (E m) + ∑' k : {k // m ≤ k}, μ (E (k.val + 1) \ E k.val) := fun m ↦
    (measure_limsup_le_biUnion_Ici μ E m).trans
      (measure_biUnion_Ici_le_add_tsum_diff_succ μ E m)
  have hlim : μ (limsup E atTop) ≤ liminf
      ((fun m ↦ μ (E m)) + fun m ↦ ∑' k : {k // m ≤ k}, μ (E (k.val + 1) \ E k.val)) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hbound)
  rwa [ENNReal.liminf_add_of_right_tendsto_zero htail (fun m ↦ μ (E m))] at hlim

/-- Forward Barndorff-Nielsen first Borel–Cantelli theorem: if `liminf (fun n ↦ μ (E n)) atTop = 0`
and `(∑' k, μ (E (k + 1) \ E k)) ≠ ∞` for an outer measure `μ`, then `μ (limsup E atTop) = 0`. -/
theorem measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_succ_ne_top {E : ℕ → Set Ω}
    (hlim : liminf (fun n ↦ μ (E n)) atTop = 0)
    (hsum : (∑' k, μ (E (k + 1) \ E k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  nonpos_iff_eq_zero.mp
    ((measure_limsup_le_liminf_of_tsum_diff_succ_ne_top hsum).trans_eq hlim)

/-- Forward Barndorff-Nielsen first Borel–Cantelli corollary under `Tendsto (fun n ↦ μ (E n)) atTop
(𝓝 0)` and `(∑' k, μ (E (k + 1) \ E k)) ≠ ∞`. -/
theorem measure_limsup_eq_zero_of_tendsto_zero_of_tsum_diff_succ_ne_top {E : ℕ → Set Ω}
    (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (E (k + 1) \ E k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_succ_ne_top htend.liminf_eq hsum

/-- Almost-everywhere finite membership form of the forward Barndorff-Nielsen first Borel–Cantelli
theorem: if `liminf (fun n ↦ μ (E n)) atTop = 0` and `(∑' k, μ (E (k + 1) \ E k)) ≠ ∞`, then
`∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite`. -/
theorem ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_succ_ne_top {E : ℕ → Set Ω}
    (hlim : liminf (fun n ↦ μ (E n)) atTop = 0)
    (hsum : (∑' k, μ (E (k + 1) \ E k)) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_of_measure_limsup_eq_zero
    (measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_succ_ne_top hlim hsum)

/-- Almost-everywhere finite membership under `Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0)` and
`(∑' k, μ (E (k + 1) \ E k)) ≠ ∞`. -/
theorem ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_diff_succ_ne_top {E : ℕ → Set Ω}
    (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (E (k + 1) \ E k)) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_succ_ne_top htend.liminf_eq hsum

end OuterMeasureForward

section MeasureBackward

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Backward Barndorff-Nielsen tail-union bound on any measure space `(Ω, μ)` (requiring no
measurability hypotheses on the sets `E k`):
`μ (⋃ k ≥ m, E k) ≤ liminf (fun N ↦ μ (E N)) atTop + ∑' k : {k // m ≤ k}, μ (E k.1 \ E (k.1 + 1))`.
-/
theorem measure_biUnion_Ici_le_liminf_add_tsum_diff_pred (μ : Measure Ω) (E : ℕ → Set Ω)
    (m : ℕ) :
    μ (⋃ k ≥ m, E k) ≤
      liminf (fun N ↦ μ (E N)) atTop + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)) := by
  let W : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Finset.Icc m (m + n), E k
  have hW_mono : Monotone W := fun a b hab ↦
    biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right (Nat.add_le_add_left hab m))
  have hW_union : (⋃ n : ℕ, W n) = ⋃ k ≥ m, E k := by
    ext ω
    simp only [W, mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨n, k, ⟨hmk, _⟩, hω⟩ ↦ ⟨k, hmk, hω⟩,
      fun ⟨k, hmk, hω⟩ ↦ ⟨k - m, k, ⟨hmk, by omega⟩, hω⟩⟩
  have htend : Tendsto (fun n ↦ μ (W n)) atTop (𝓝 (μ (⋃ k ≥ m, E k))) := by
    rw [← hW_union]
    exact tendsto_measure_iUnion_atTop hW_mono
  have hbound : ∀ n : ℕ, μ (W n) ≤
      μ (E (m + n)) + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)) := fun n ↦ by
    calc μ (W n)
        = μ (E (m + n) ∪ ⋃ k ∈ Finset.Ico m (m + n), (E k \ E (k + 1))) := by
          dsimp only [W]
          rw [Set.biUnion_Icc_eq_right_union_biUnion_Ico_diff_pred E (Nat.le_add_right m n)]
      _ ≤ μ (E (m + n)) + ∑ k ∈ Finset.Ico m (m + n), μ (E k \ E (k + 1)) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _)
      _ ≤ μ (E (m + n)) + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)) := by
          refine add_le_add_right ?_ _
          rw [tsum_subtype_ge_eq_tsum_add (fun k ↦ μ (E k \ E (k + 1))) m]
          have hsum_eq : ∑ k ∈ Finset.Ico m (m + n), μ (E k \ E (k + 1)) =
              ∑ j ∈ Finset.range (m + n - m), μ (E (m + j) \ E (m + j + 1)) := by
            simpa only [add_comm m] using
              Finset.sum_Ico_eq_sum_range (fun k ↦ μ (E k \ E (k + 1))) m (m + n)
          rw [hsum_eq, Nat.add_sub_cancel_left]
          exact sum_le_tsum (Finset.range n)
  have hliminf_W : μ (⋃ k ≥ m, E k) ≤
      liminf (fun n ↦ μ (E (m + n)) + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1))) atTop := by
    rw [← htend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  rcases eq_top_or_lt_top (∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1))) with htop | hR_lt
  · rw [htop]
    simp
  · have hadd_cont : Continuous (fun x : ℝ≥0∞ ↦ x + ∑' k : {k // m ≤
    k}, μ (E k.val \ E (k.val + 1))) :=
      by fun_prop
    have h_shift : liminf (fun n ↦ μ (E (m + n))) atTop = liminf (fun N ↦ μ (E N)) atTop := by
      simpa only [add_comm m] using Filter.liminf_nat_add (fun N ↦ μ (E N)) m
    have h_comm : liminf (fun n ↦ μ (E (m + n)) + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)))
          atTop =
        liminf (fun n ↦ μ (E (m + n))) atTop + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)) :=
      (Monotone.map_limsInf_of_continuousAt (F := atTop.map (fun n ↦ μ (E (m + n))))
        (f := fun x : ℝ≥0∞ ↦ x + ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1)))
        (fun _ _ h ↦ add_le_add_left h _) hadd_cont.continuousAt).symm
    rw [h_comm, h_shift] at hliminf_W
    exact hliminf_W

/-- Shifted-index form of the backward Barndorff-Nielsen tail-union bound on any measure space:
`μ (⋃ k ≥ m, E k) ≤ liminf (fun N ↦ μ (E N)) atTop + ∑' k : ℕ, μ (E (m + k) \ E (m + k + 1))`. -/
theorem measure_biUnion_Ici_le_liminf_add_tsum_add_diff_pred (μ : Measure Ω) (E : ℕ → Set Ω)
    (m : ℕ) :
    μ (⋃ k ≥ m, E k) ≤
      liminf (fun N ↦ μ (E N)) atTop + ∑' k : ℕ, μ (E (m + k) \ E (m + k + 1)) := by
  rw [← tsum_subtype_ge_eq_tsum_add (fun k ↦ μ (E k \ E (k + 1))) m]
  exact measure_biUnion_Ici_le_liminf_add_tsum_diff_pred μ E m

/-- Backward Barndorff-Nielsen inequality on any measure space `(Ω, μ)`: whenever the backward
exit transition series `∑' k, μ (E k \ E (k + 1))` is finite,
`μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop`. -/
theorem measure_limsup_le_liminf_of_tsum_diff_pred_ne_top {E : ℕ → Set Ω}
    (hsum : (∑' k, μ (E k \ E (k + 1))) ≠ ∞) :
    μ (limsup E atTop) ≤ liminf (fun n ↦ μ (E n)) atTop := by
  have htail : Tendsto (fun m : ℕ ↦ ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1))) atTop (𝓝 0) :=
    tendsto_tsum_subtype_ge_atTop_zero hsum
  have hlim : Tendsto (fun m : ℕ ↦ liminf (fun N ↦ μ (E N)) atTop +
      ∑' k : {k // m ≤ k}, μ (E k.val \ E (k.val + 1))) atTop
      (𝓝 (liminf (fun N ↦ μ (E N)) atTop)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  refine ge_of_tendsto' hlim fun m ↦
    (measure_limsup_le_biUnion_Ici μ E m).trans
      (measure_biUnion_Ici_le_liminf_add_tsum_diff_pred μ E m)

/-- Backward Barndorff-Nielsen first Borel–Cantelli theorem: if `liminf (fun n ↦ μ (E n)) atTop = 0`
and `(∑' k, μ (E k \ E (k + 1))) ≠ ∞` on a measure space `(Ω, μ)`, then
`μ (limsup E atTop) = 0`. -/
theorem measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_pred_ne_top {E : ℕ → Set Ω}
    (hlim : liminf (fun n ↦ μ (E n)) atTop = 0)
    (hsum : (∑' k, μ (E k \ E (k + 1))) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  nonpos_iff_eq_zero.mp
    ((measure_limsup_le_liminf_of_tsum_diff_pred_ne_top hsum).trans_eq hlim)

/-- Backward Barndorff-Nielsen first Borel–Cantelli corollary under `Tendsto (fun n ↦ μ (E n)) atTop
(𝓝 0)` and `(∑' k, μ (E k \ E (k + 1))) ≠ ∞`. -/
theorem measure_limsup_eq_zero_of_tendsto_zero_of_tsum_diff_pred_ne_top {E : ℕ → Set Ω}
    (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (E k \ E (k + 1))) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_pred_ne_top htend.liminf_eq hsum

/-- Almost-everywhere finite membership form of the backward Barndorff-Nielsen first Borel–Cantelli
theorem: if `liminf (fun n ↦ μ (E n)) atTop = 0` and `(∑' k, μ (E k \ E (k + 1))) ≠ ∞`, then
`∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite`. -/
theorem ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_pred_ne_top {E : ℕ → Set Ω}
    (hlim : liminf (fun n ↦ μ (E n)) atTop = 0)
    (hsum : (∑' k, μ (E k \ E (k + 1))) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_of_measure_limsup_eq_zero
    (measure_limsup_eq_zero_of_liminf_eq_zero_of_tsum_diff_pred_ne_top hlim hsum)

/-- Almost-everywhere finite membership under `Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0)` and
`(∑' k, μ (E k \ E (k + 1))) ≠ ∞`. -/
theorem ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_diff_pred_ne_top {E : ℕ → Set Ω}
    (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (E k \ E (k + 1))) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_setOfPred_mem_of_liminf_eq_zero_of_tsum_diff_pred_ne_top htend.liminf_eq hsum

end MeasureBackward

/-! ### Strict separation witness from the classical first Borel–Cantelli lemma -/

section SeparationWitness

private lemma unitIoc_subset_unitIcc (n : ℕ) :
    Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x ⟨hx0, hx1⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hx0.le, hx1.trans (div_le_one_of_le₀ hn1 (by positivity))⟩

private lemma restrict_unitIcc_apply_unitIoc (n : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (unitIoc_subset_unitIcc n), Real.volume_Ioc, sub_zero]

/-- Strict separation witness (part i): for restricted Lebesgue measure `μ = volume.restrict [0, 1]`
and nested shrinking intervals `E n = (0, 1 / (n + 1)]`, the classical first Borel–Cantelli series
`∑' n, μ (E n)` diverges to `∞`. -/
theorem tsum_restrict_unitIcc_Ioc_inv_succ_eq_top :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)))) = ∞ := by
  simp_rw [restrict_unitIcc_apply_unitIoc]
  by_contra hne
  have hsum : Summable (fun n : ℕ ↦ (ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal) :=
    ENNReal.summable_toReal hne
  have hsum' : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) :=
    hsum.congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
  have h_harm : Summable (fun n : ℕ ↦ (1 / (n : ℝ) : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hsum')
  exact Real.not_summable_one_div_natCast h_harm

/-- Strict separation witness (part ii): on `[0, 1]` with `μ = volume.restrict [0, 1]`, the
individual measures `μ (Set.Ioc 0 (1 / (n + 1)))` converge to `0` as `n → ∞`. -/
theorem tendsto_restrict_unitIcc_Ioc_inv_succ_zero :
    Tendsto (fun n : ℕ ↦
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
  simp_rw [restrict_unitIcc_apply_unitIoc]
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Strict separation witness (part iii, forward transitions): for the nested intervals
`E n = (0, 1 / (n + 1)]` under `μ = volume.restrict [0, 1]`, the forward adjacent-difference series
satisfies `∑' n, μ (E (n + 1) \ E n) = 0`. -/
theorem tsum_restrict_unitIcc_Ioc_inv_succ_diff_succ_eq_zero :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1)) \
        Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)))) = 0 := by
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hsub : Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1)) ⊆
      Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) :=
    Set.Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-- Strict separation witness (part iii, backward transitions): for the nested intervals
`E n = (0, 1 / (n + 1)]` under `μ = volume.restrict [0, 1]`, the backward adjacent-difference
series telescopes to `∑' n, μ (E n \ E (n + 1)) = 1`. -/
theorem tsum_restrict_unitIcc_Ioc_inv_succ_diff_pred_eq_one :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) \
        Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1)))) = 1 := by
  have hterm : ∀ n : ℕ,
      (volume.restrict (Set.Icc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) \
          Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1))) =
        ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hsdiff : Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) \
        Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1)) =
        Set.Ioc (1 / (((n + 1 : ℕ) : ℝ) + 1)) (1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, hx2⟩, hnot⟩ ↦ ⟨not_le.mp fun hx1 ↦ hnot ⟨by linarith, hx1⟩, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith, hx2⟩, fun ⟨_, hx1'⟩ ↦ hx1.not_ge hx1'⟩⟩
    have hsub_unit : Set.Ioc (1 / (((n + 1 : ℕ) : ℝ) + 1)) (1 / ((n : ℝ) + 1)) ⊆
        Set.Icc (0 : ℝ) 1 :=
      (Set.Ioc_subset_Ioc_left hpos.le).trans (unitIoc_subset_unitIcc n)
    rw [hsdiff, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub_unit, Real.volume_Ioc]
  simp_rw [hterm]
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1))) =
        ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1)) := fun N ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) N
    · intro n _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have htend1 := ENNReal.tendsto_nat_tsum
    (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)))
  simp_rw [hpartial] at htend1
  have htend2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_nhds_unique htend1 htend2

/-- Strict separation witness (part iv): for `E n = (0, 1 / (n + 1)]` under
`μ = volume.restrict [0, 1]`, the limit superior has measure `0` (as guaranteed by both forward and
backward Barndorff-Nielsen theorems despite `∑' n, μ (E n) = ∞`). -/
theorem measure_limsup_restrict_unitIcc_Ioc_inv_succ_eq_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1))
      (limsup (fun n : ℕ ↦ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) atTop) = 0 :=
  measure_limsup_eq_zero_of_tendsto_zero_of_tsum_diff_succ_ne_top
    tendsto_restrict_unitIcc_Ioc_inv_succ_zero
    (by rw [tsum_restrict_unitIcc_Ioc_inv_succ_diff_succ_eq_zero]; exact ENNReal.zero_ne_top)

end SeparationWitness

end MeasureTheory

/-! ### Kounias and Hunter–Worsley finite union upper bounds -/

namespace ProbabilityTheory

section KouniasHunter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma measureReal_sdiff_eq_sub_inter {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real (A \ B) = μ.real A - μ.real (A ∩ B) := by
  have h := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  linarith

/-- Kounias anchor-subtracted union bound on a finite measure space (erased-finset form): for any
finite index set `s`, anchor `r ∈ s`, and measurable events `E i` (`i ∈ s`),
`μ.real (⋃ i ∈ s, E i) ≤ (∑ i ∈ s, μ.real (E i)) - ∑ i ∈ s.erase r, μ.real (E i ∩ E r)`. -/
theorem measureReal_biUnion_le_sum_sub_sum_erase_inter {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {E : ι → Set Ω} {r : ι} (hr : r ∈ s) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ s, E i) ≤
      (∑ i ∈ s, μ.real (E i)) - ∑ i ∈ s.erase r, μ.real (E i ∩ E r) := by
  have hunion : (⋃ i ∈ s, E i) = E r ∪ ⋃ i ∈ s.erase r, (E i \ E r) := by
    ext ω
    simp only [mem_iUnion, mem_union, Finset.mem_erase, Set.mem_sdiff]
    constructor
    · rintro ⟨i, his, hω⟩
      by_cases hωr : ω ∈ E r
      · exact Or.inl hωr
      · exact Or.inr ⟨i, ⟨fun hir ↦ hωr (hir ▸ hω), his⟩, hω, hωr⟩
    · rintro (hωr | ⟨i, ⟨_, his⟩, hωi, _⟩)
      · exact ⟨r, hr, hωr⟩
      · exact ⟨i, his, hωi⟩
  have h1 : μ.real (⋃ i ∈ s, E i) ≤
      μ.real (E r) + ∑ i ∈ s.erase r, μ.real (E i \ E r) := by
    rw [hunion]
    exact (measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_biUnion_finset_le _ _) _)
  have h2 : ∑ i ∈ s.erase r, μ.real (E i \ E r) =
      (∑ i ∈ s.erase r, μ.real (E i)) - ∑ i ∈ s.erase r, μ.real (E i ∩ E r) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ measureReal_sdiff_eq_sub_inter (hE r hr)
  have h3 : μ.real (E r) + ∑ i ∈ s.erase r, μ.real (E i) = ∑ i ∈ s, μ.real (E i) :=
    Finset.add_sum_erase s (fun i ↦ μ.real (E i)) hr
  linarith

/-- Decidability-free Kounias anchor union bound on a finite measure space: for `r ∈ s` and
measurable events `E i` (`i ∈ s`),
`μ.real (⋃ i ∈ s, E i) ≤ (∑ i ∈ s, μ.real (E i)) - ((∑ i ∈ s, μ.real (E i ∩ E r)) - μ.real (E r))`.
-/
theorem measureReal_biUnion_le_sum_sub_sum_inter_add {ι : Type*}
    {s : Finset ι} {E : ι → Set Ω} {r : ι} (hr : r ∈ s) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ s, E i) ≤
      (∑ i ∈ s, μ.real (E i)) - ((∑ i ∈ s, μ.real (E i ∩ E r)) - μ.real (E r)) := by
  classical
  have h := measureReal_biUnion_le_sum_sub_sum_erase_inter (μ := μ) hr hE
  have herase : (∑ i ∈ s, μ.real (E i ∩ E r)) - μ.real (E r) =
      ∑ i ∈ s.erase r, μ.real (E i ∩ E r) := by
    have hadd := Finset.add_sum_erase s (fun i ↦ μ.real (E i ∩ E r)) hr
    rw [Set.inter_self] at hadd
    linarith
  linarith

/-- Decidability-free Kounias maximum-anchor union bound on a finite measure space: for any
nonempty `s : Finset ι` and measurable events `E i` (`i ∈ s`),
`μ.real (⋃ i ∈ s, E i) + s.sup' hs (fun r ↦ (∑ i ∈ s, μ.real (E i ∩ E r)) - μ.real (E r))`
is at most `∑ i ∈ s, μ.real (E i)`. -/
theorem measureReal_biUnion_add_sup_sum_inter_sub_le_sum {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {E : ι → Set Ω} (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ s, E i) +
      s.sup' hs (fun r ↦ (∑ i ∈ s, μ.real (E i ∩ E r)) - μ.real (E r)) ≤
      ∑ i ∈ s, μ.real (E i) := by
  rw [← le_sub_iff_add_le', Finset.sup'_le_iff]
  intro r hr
  have h := measureReal_biUnion_le_sum_sub_sum_inter_add (μ := μ) hr hE
  linarith

/-- Erased-finset Kounias maximum-anchor union bound on a finite measure space: for any nonempty
`s : Finset ι` and measurable events `E i` (`i ∈ s`),
`μ.real (⋃ i ∈ s, E i) + s.sup' hs (fun r ↦ ∑ i ∈ s.erase r, μ.real (E i ∩ E r))`
is at most `∑ i ∈ s, μ.real (E i)`. -/
theorem measureReal_biUnion_add_sup_sum_erase_inter_le_sum {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {E : ι → Set Ω} (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ s, E i) +
      s.sup' hs (fun r ↦ ∑ i ∈ s.erase r, μ.real (E i ∩ E r)) ≤
      ∑ i ∈ s, μ.real (E i) := by
  rw [← le_sub_iff_add_le', Finset.sup'_le_iff]
  intro r hr
  have h := measureReal_biUnion_le_sum_sub_sum_erase_inter (μ := μ) hr hE
  linarith

/-- Hunter–Worsley prefix-parent spanning-tree union bound on a finite measure space: if `E k` is
measurable for `k ≤ n` and `π k < k` for `1 ≤ k ≤ n`, then
`μ.real (⋃ k ∈ Finset.Iic n, E k) ≤ (∑ k ∈ Finset.Iic n, μ.real (E k)) -
  ∑ k ∈ Finset.Icc 1 n, μ.real (E k ∩ E (π k))`. -/
theorem measureReal_biUnion_Iic_le_sum_sub_sum_inter_parent (E : ℕ → Set Ω) (n : ℕ)
    (hE : ∀ k ≤ n, MeasurableSet (E k)) {π : ℕ → ℕ}
    (hπ : ∀ k, 1 ≤ k → k ≤ n → π k < k) :
    μ.real (⋃ k ∈ Finset.Iic n, E k) ≤
      (∑ k ∈ Finset.Iic n, μ.real (E k)) - ∑ k ∈ Finset.Icc 1 n, μ.real (E k ∩ E (π k)) := by
  have h1 : μ.real (⋃ k ∈ Finset.Iic n, E k) ≤
      μ.real (E 0) + ∑ k ∈ Finset.Icc 1 n, μ.real (E k \ E (π k)) := by
    rw [Set.biUnion_Iic_eq_zero_union_biUnion_Icc_diff_parent E n hπ]
    exact (measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_biUnion_finset_le _ _) _)
  have h2 : ∑ k ∈ Finset.Icc 1 n, μ.real (E k \ E (π k)) =
      (∑ k ∈ Finset.Icc 1 n, μ.real (E k)) - ∑ k ∈ Finset.Icc 1 n, μ.real (E k ∩ E (π k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact measureReal_sdiff_eq_sub_inter (hE (π k) ((hπ k hk1 hkn).le.trans hkn))
  have hIic : Finset.Iic n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h3 : μ.real (E 0) + ∑ k ∈ Finset.Icc 1 n, μ.real (E k) =
      ∑ k ∈ Finset.Iic n, μ.real (E k) := by
    rw [hIic, Finset.sum_insert (by simp)]
  linarith

/-- Adjacent-overlap Hunter–Worsley union bound (`π k = k - 1`) on a finite measure space: if `E k`
is measurable for `k ≤ n`, then
`μ.real (⋃ k ∈ Finset.Iic n, E k) ≤ (∑ k ∈ Finset.Iic n, μ.real (E k)) -
  ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k)`. -/
theorem measureReal_biUnion_Iic_le_sum_sub_sum_inter_adj (E : ℕ → Set Ω) (n : ℕ)
    (hE : ∀ k ≤ n, MeasurableSet (E k)) :
    μ.real (⋃ k ∈ Finset.Iic n, E k) ≤
      (∑ k ∈ Finset.Iic n, μ.real (E k)) - ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k) := by
  have h := measureReal_biUnion_Iic_le_sum_sub_sum_inter_parent (μ := μ) E n hE
    (π := fun k ↦ k - 1) (fun k hk1 _ ↦ Nat.sub_lt hk1 zero_lt_one)
  have hreindex : ∑ k ∈ Finset.Icc 1 n, μ.real (E k ∩ E (k - 1)) =
      ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k) := by
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (1 + n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  rwa [hreindex] at h

end KouniasHunter

section MonotoneChainSharpness

/-- Nested-chain sharpness of the adjacent-overlap union bound on a finite measure space `(Ω, μ)`:
whenever `E_0 ⊆ ⋯ ⊆ E_n` is monotone on `Set.Iic n`, both sides of the adjacent-overlap bound equal
`μ.real (E n)`:
`μ.real (⋃ k ∈ Finset.Iic n, E k) = (∑ k ∈ Finset.Iic n, μ.real (E k)) -
  ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k)`. Requiring `[IsFiniteMeasure μ]` guards against
the totalized default `μ.real s = 0` on infinite-measure sets. -/
@[nolint unusedArguments]
theorem measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotoneOn {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω} {n : ℕ}
    (hmono : MonotoneOn E (Set.Iic n)) :
    μ.real (⋃ k ∈ Finset.Iic n, E k) =
      (∑ k ∈ Finset.Iic n, μ.real (E k)) - ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k) := by
  have hunion : (⋃ k ∈ Finset.Iic n, E k) = E n := by
    refine Subset.antisymm (iUnion₂_subset fun k hk ↦ ?_) ?_
    · have hkn : k ≤ n := Finset.mem_Iic.mp hk
      exact hmono (Set.mem_Iic.mpr hkn) (Set.mem_Iic.mpr le_rfl) hkn
    · exact subset_biUnion_of_mem (u := E) (Finset.mem_Iic.mpr le_rfl)
  have hinter : ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k) =
      ∑ k ∈ Finset.range n, μ.real (E k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [Set.inter_eq_self_of_subset_right
      (hmono (Set.mem_Iic.mpr (Nat.le_of_succ_le hkn)) (Set.mem_Iic.mpr hkn) (Nat.le_succ k))]
  have hIic : Finset.Iic n = insert n (Finset.range n) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]
    omega
  rw [hunion, hinter, hIic, Finset.sum_insert Finset.notMem_range_self]
  ring

/-- Nested-chain sharpness of the adjacent-overlap union bound on a finite measure space `(Ω, μ)`
for a globally monotone sequence `E : ℕ → Set Ω` (`E 0 ⊆ E 1 ⊆ ⋯`). Requiring `[IsFiniteMeasure μ]`
guards against the totalized default `μ.real s = 0` on infinite-measure sets. -/
@[nolint unusedArguments]
theorem measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotone {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    (hmono : Monotone E) (n : ℕ) :
    μ.real (⋃ k ∈ Finset.Iic n, E k) =
      (∑ k ∈ Finset.Iic n, μ.real (E k)) - ∑ k ∈ Finset.range n, μ.real (E (k + 1) ∩ E k) :=
  measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotoneOn (hmono.monotoneOn (Set.Iic n))

/-- Nontrivial sharpness witness on the two-point space `Bool` equipped with the fair Bernoulli
probability measure: for every `n : ℕ`, there exist a probability measure `μ` on `Bool` and a
strictly increasing initial step `E 0 = {true} ⊂ E 1 = Set.univ` of measurable events with
`0 < μ.real (E 0) < μ.real (E (n + 1))` achieving equality in the adjacent-overlap Hunter–Worsley
bound. -/
theorem exists_monotone_measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj (n : ℕ) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (E : ℕ → Set Bool),
      (∀ k, MeasurableSet (E k)) ∧ Monotone E ∧
        0 < μ.real (E 0) ∧ μ.real (E 0) < μ.real (E (n + 1)) ∧
        μ.real (⋃ k ∈ Finset.Iic (n + 1), E k) =
          (∑ k ∈ Finset.Iic (n + 1), μ.real (E k)) -
            ∑ k ∈ Finset.range (n + 1), μ.real (E (k + 1) ∩ E k) := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let E : ℕ → Set Bool := fun k ↦ if k = 0 then {true} else Set.univ
  have hmono : Monotone E := by
    intro a b hab ω hω
    by_cases hb : b = 0
    · have ha : a = 0 := Nat.eq_zero_of_le_zero (hb ▸ hab)
      simpa [E, ha, hb] using hω
    · simp [E, hb]
  have hE0 : μ.real (E 0) = 1 / 2 := by
    simp only [E, μ, ↓reduceIte]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (mem_singleton true) (by decide)
  have hEn : μ.real (E (n + 1)) = 1 := by
    simp [E, μ]
  refine ⟨μ, inferInstance, E, fun k ↦ ?_, hmono, by linarith, by linarith,
    measureReal_biUnion_Iic_eq_sum_sub_sum_inter_adj_of_monotone hmono (n + 1)⟩
  by_cases hk : k = 0
  · simp [E, hk]
  · simp [E, hk]

end MonotoneChainSharpness

end ProbabilityTheory
