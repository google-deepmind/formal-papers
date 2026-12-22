module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# m-Order Window-Difference Refinements of the First Borel–Cantelli Lemma

This module develops `m`-order forward and backward window-difference refinements of the
first Borel–Cantelli lemma together with finite-horizon last-occurrence partitions and a strict
`m`-order separation witness on `[0, 1]`:

- `m`-order forward window differences
  `Set.forwardWindow E m n = E (n + m) ∩ ⋂ j ∈ Finset.range m, (E (n + j))ᶜ`,
  `m`-order backward window differences
  `Set.backwardWindow E m n = E n ∩ ⋂ j ∈ Finset.Icc 1 m, (E (n + j))ᶜ`, and finite-horizon
  last-occurrence partition events
  `Set.lastOccur E N i = E i ∩ ⋂ j ∈ Finset.Ioc i N, (E j)ᶜ`, together with their membership
  equivalences, base/recursive identities, `m`-order inclusion monotonicity, tail-union
  decomposition, and pairwise-disjoint finite-horizon partition identity.
- Forward `m`-order outer-measure Borel–Cantelli refinements (`OuterMeasureClass F Ω`), bounding
  `μ (⋃ k ≥ n, E k) ≤ (∑ j ∈ Finset.range m, μ (E (n + j))) + ∑' k : {k // n ≤ k},`
  `μ (forwardWindow E m k.1)` and deducing
  `μ (limsup E atTop) ≤ liminf (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) atTop`,
  nullity `μ (limsup E atTop) = 0`, and almost-everywhere finite membership `{n | ω ∈ E n}.Finite`
  whenever `(∑' k, μ (forwardWindow E m k)) ≠ ∞` and either the `m`-window `liminf` vanishes or
  `μ (E n) → 0`.
- Backward `m`-order Borel–Cantelli refinements: an outer-measure finite-window bound
  (`OuterMeasureClass F Ω`), an exact finite-horizon partition sum equality
  `μ (⋃ i ∈ Finset.Icc n N, E i) = ∑ i ∈ Finset.Icc n N, μ (lastOccur E N i)` for measurable
  events under `Measure Ω`, and tail-union and `limsup` bounds on `Measure Ω` requiring no
  measurability hypotheses, together with `m`-order monotonicity of both backward and forward
  window-difference series under any outer measure.
- Strict `m`-order separation witness `MeasureTheory.periodicHarmonicInterval` on `[0, 1]` under
  `volume.restrict (Set.Icc (0 : ℝ) 1)`, where `E n = (0, 1 / (n / m + 1)]` when `m ∣ n` and `∅`
  otherwise satisfies `μ (E n) → 0` and `μ (limsup E atTop) = 0`, while both the forward and
  backward `m'`-order window-difference series diverge to `∞` for every `m' < m`, yet the
  `m`-order backward series equals `1` and the `m`-order forward series equals `0`.

## Main declarations

- `Set.forwardWindow`, `Set.backwardWindow`, `Set.lastOccur`: `m`-order forward/backward window
  differences and finite-horizon last-occurrence events, with `_def`, `mem_*_iff`, `*_zero`,
  `*_one`, `*_succ`, inclusion/disjointness, and `MeasurableSet` lemmas.
- `Set.biUnion_Ici_eq_biUnion_range_union_iUnion_forwardWindow`,
  `Set.biUnion_Icc_eq_biUnion_lastOccur`: infinite tail-union and finite-horizon last-occurrence
  set identities.
- `MeasureTheory.measure_biUnion_Ici_le_sum_range_add_tsum_forwardWindow`,
  `MeasureTheory.measure_limsup_le_liminf_sum_range_of_tsum_forwardWindow_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_forwardWindow_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_tendsto_zero_of_tsum_forwardWindow_ne_top`,
  `MeasureTheory.ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_forwardWindow_ne_top`: forward
  `m`-order outer-measure Borel–Cantelli theorems.
- `MeasureTheory.measure_biUnion_Icc_eq_sum_lastOccur`,
  `MeasureTheory.measure_biUnion_Icc_le_sum_backwardWindow_add`,
  `MeasureTheory.measure_biUnion_Ici_le_liminf_sum_range_add_tsum_backwardWindow`,
  `MeasureTheory.measure_limsup_le_liminf_sum_range_of_tsum_backwardWindow_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_backwardWindow_ne_top`,
  `MeasureTheory.measure_limsup_eq_zero_of_tendsto_zero_of_tsum_backwardWindow_ne_top`,
  `MeasureTheory.ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_backwardWindow_ne_top`,
  `MeasureTheory.tsum_backwardWindow_le_of_le`, `MeasureTheory.tsum_forwardWindow_le_of_le`:
  backward `m`-order measure-space Borel–Cantelli theorems and `m`-order window monotonicity.
- `MeasureTheory.periodicHarmonicInterval`,
  `MeasureTheory.tendsto_restrict_unitIcc_periodicHarmonicInterval_zero`,
  `MeasureTheory.tsum_backwardWindow_periodicHarmonicInterval_eq_top_of_lt`,
  `MeasureTheory.tsum_forwardWindow_periodicHarmonicInterval_eq_top_of_lt`,
  `MeasureTheory.tsum_backwardWindow_periodicHarmonicInterval_eq_one`,
  `MeasureTheory.tsum_forwardWindow_periodicHarmonicInterval_eq_zero`,
  `MeasureTheory.measure_limsup_periodicHarmonicInterval_eq_zero`: strict `m`-order separation
  witness on `[0, 1]`.

## References

* Alexei Stepanov, *Note on the First Part of Borel-Cantelli Lemma*, arXiv:2301.12123 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

/-! ### Window-difference events and finite-horizon last-occurrence partitions -/

namespace Set

/-- `m`-order forward window difference `E (n + m) ∩ ⋂ j < m, (E (n + j))ᶜ`: elements entering
`E (n + m)` after avoiding the preceding `m` events `E n, …, E (n + m - 1)`. -/
def forwardWindow {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) : Set Ω :=
  E (n + m) ∩ ⋂ j ∈ Finset.range m, (E (n + j))ᶜ

/-- Definitional equality unfolding `Set.forwardWindow`. -/
theorem forwardWindow_def {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    forwardWindow E m n = E (n + m) ∩ ⋂ j ∈ Finset.range m, (E (n + j))ᶜ := by rfl

/-- Membership characterization for `Set.forwardWindow`. -/
theorem mem_forwardWindow_iff {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) (ω : Ω) :
    ω ∈ forwardWindow E m n ↔ ω ∈ E (n + m) ∧ ∀ j < m, ω ∉ E (n + j) := by
  simp only [forwardWindow, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]

/-- Zero-order forward window `Set.forwardWindow E 0 n` reduces to `E n`. -/
@[simp]
theorem forwardWindow_zero {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) :
    forwardWindow E 0 n = E n := by
  ext ω
  simp [mem_forwardWindow_iff]

/-- First-order forward window `Set.forwardWindow E 1 n` equals `E (n + 1) \ E n`. -/
theorem forwardWindow_one {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) :
    forwardWindow E 1 n = E (n + 1) \ E n := by
  ext ω
  simp only [mem_forwardWindow_iff, Nat.lt_one_iff, forall_eq, add_zero, mem_sdiff]

/-- Recursive step `Set.forwardWindow E (m + 1) n = forwardWindow (fun k ↦ E (k + 1)) m n \ E n`.
-/
theorem forwardWindow_succ {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    forwardWindow E (m + 1) n = forwardWindow (fun k ↦ E (k + 1)) m n \ E n := by
  ext ω
  simp only [mem_forwardWindow_iff, mem_sdiff]
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨⟨by simpa [Nat.add_assoc] using hmem, fun j hj ↦ ?_⟩, ?_⟩
    · simpa [Nat.add_assoc] using hnot (j + 1) (Nat.succ_lt_succ hj)
    · simpa using hnot 0 (Nat.zero_lt_succ m)
  · rintro ⟨⟨hmem, hnot⟩, h0⟩
    refine ⟨by simpa [Nat.add_assoc] using hmem, fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa using h0
    | succ k => simpa [Nat.add_assoc] using hnot k (Nat.lt_of_succ_lt_succ hj)

/-- Every `m`-order forward window event `Set.forwardWindow E m n` is contained in `E (n + m)`. -/
theorem forwardWindow_subset_target {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    forwardWindow E m n ⊆ E (n + m) :=
  inter_subset_left

/-- Window-order monotonicity with tail alignment for `Set.forwardWindow`: if `m₁ ≤ m₂`, then
`forwardWindow E m₂ n ⊆ forwardWindow E m₁ (n + (m₂ - m₁))`. -/
theorem forwardWindow_shift_subset_of_le {Ω : Type*} (E : ℕ → Set Ω) {m₁ m₂ : ℕ} (n : ℕ)
    (hm : m₁ ≤ m₂) :
    forwardWindow E m₂ n ⊆ forwardWindow E m₁ (n + (m₂ - m₁)) := by
  intro ω hω
  rw [mem_forwardWindow_iff] at hω ⊢
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have heq : n + (m₂ - m₁) + m₁ = n + m₂ := by omega
    simpa [heq] using hω.1
  · have hlt : m₂ - m₁ + j < m₂ := by omega
    have heq : n + (m₂ - m₁) + j = n + (m₂ - m₁ + j) := by omega
    rw [heq]
    exact hω.2 (m₂ - m₁ + j) hlt

/-- `m`-order backward window difference `E n ∩ ⋂ j ∈ Finset.Icc 1 m, (E (n + j))ᶜ`: elements
belonging to `E n` that avoid the next `m` events `E (n + 1), …, E (n + m)`. -/
def backwardWindow {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) : Set Ω :=
  E n ∩ ⋂ j ∈ Finset.Icc 1 m, (E (n + j))ᶜ

/-- Definitional equality unfolding `Set.backwardWindow`. -/
theorem backwardWindow_def {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    backwardWindow E m n = E n ∩ ⋂ j ∈ Finset.Icc 1 m, (E (n + j))ᶜ := by rfl

/-- Membership characterization for `Set.backwardWindow`. -/
theorem mem_backwardWindow_iff {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) (ω : Ω) :
    ω ∈ backwardWindow E m n ↔ ω ∈ E n ∧ ∀ j, 1 ≤ j → j ≤ m → ω ∉ E (n + j) := by
  simp only [backwardWindow, mem_inter_iff, mem_iInter, Finset.mem_Icc, and_imp, mem_compl_iff]

/-- Zero-order backward window `Set.backwardWindow E 0 n` reduces to `E n`. -/
@[simp]
theorem backwardWindow_zero {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) :
    backwardWindow E 0 n = E n := by
  ext ω
  simp only [mem_backwardWindow_iff, and_iff_left_iff_imp]
  intro _ j hj1 hj0
  omega

/-- First-order backward window `Set.backwardWindow E 1 n` equals `E n \ E (n + 1)`. -/
theorem backwardWindow_one {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) :
    backwardWindow E 1 n = E n \ E (n + 1) := by
  ext ω
  simp only [mem_backwardWindow_iff, mem_sdiff, and_congr_right_iff]
  intro _
  constructor
  · intro h
    exact h 1 le_rfl le_rfl
  · intro h j hj1 hjle
    have hj : j = 1 := by omega
    simpa [hj] using h

/-- Recursive step `Set.backwardWindow E (m + 1) n = backwardWindow E m n \ E (n + m + 1)`. -/
theorem backwardWindow_succ {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    backwardWindow E (m + 1) n = backwardWindow E m n \ E (n + m + 1) := by
  ext ω
  simp only [mem_backwardWindow_iff, mem_sdiff]
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨⟨hmem, fun j hj1 hjle ↦ hnot j hj1 (hjle.trans (Nat.le_succ m))⟩, ?_⟩
    simpa [Nat.add_assoc] using hnot (m + 1) (Nat.le_add_left 1 m) le_rfl
  · rintro ⟨⟨hmem, hnot⟩, hlast⟩
    refine ⟨hmem, fun j hj1 hjle ↦ ?_⟩
    rcases eq_or_lt_of_le hjle with rfl | hlt
    · simpa [Nat.add_assoc] using hlast
    · exact hnot j hj1 (Nat.lt_succ_iff.mp hlt)

/-- Every `m`-order backward window event `Set.backwardWindow E m n` is contained in `E n`. -/
theorem backwardWindow_subset {Ω : Type*} (E : ℕ → Set Ω) (m n : ℕ) :
    backwardWindow E m n ⊆ E n :=
  inter_subset_left

/-- Window-order monotonicity for `Set.backwardWindow`: if `m₁ ≤ m₂`, then
`backwardWindow E m₂ n ⊆ backwardWindow E m₁ n`. -/
theorem backwardWindow_subset_of_le {Ω : Type*} (E : ℕ → Set Ω) {m₁ m₂ : ℕ} (n : ℕ)
    (hm : m₁ ≤ m₂) :
    backwardWindow E m₂ n ⊆ backwardWindow E m₁ n := by
  intro ω hω
  rw [mem_backwardWindow_iff] at hω ⊢
  exact ⟨hω.1, fun j hj1 hjle ↦ hω.2 j hj1 (hjle.trans hm)⟩

/-- Finite-horizon last-occurrence event `E i ∩ ⋂ j ∈ Finset.Ioc i N, (E j)ᶜ`: elements whose
last index in `[0, N]` belonging to `E` is `i`. -/
def lastOccur {Ω : Type*} (E : ℕ → Set Ω) (N i : ℕ) : Set Ω :=
  E i ∩ ⋂ j ∈ Finset.Ioc i N, (E j)ᶜ

/-- Definitional equality unfolding `Set.lastOccur`. -/
theorem lastOccur_def {Ω : Type*} (E : ℕ → Set Ω) (N i : ℕ) :
    lastOccur E N i = E i ∩ ⋂ j ∈ Finset.Ioc i N, (E j)ᶜ := by rfl

/-- Membership characterization for `Set.lastOccur`. -/
theorem mem_lastOccur_iff {Ω : Type*} (E : ℕ → Set Ω) (N i : ℕ) (ω : Ω) :
    ω ∈ lastOccur E N i ↔ ω ∈ E i ∧ ∀ j, i < j → j ≤ N → ω ∉ E j := by
  simp only [lastOccur, mem_inter_iff, mem_iInter, Finset.mem_Ioc, and_imp, mem_compl_iff]

/-- Every finite-horizon last-occurrence event `Set.lastOccur E N i` is contained in `E i`. -/
theorem lastOccur_subset {Ω : Type*} (E : ℕ → Set Ω) (N i : ℕ) :
    lastOccur E N i ⊆ E i :=
  inter_subset_left

/-- Whenever `i + m ≤ N`, the last-occurrence event `Set.lastOccur E N i` is contained in
`Set.backwardWindow E m i`. -/
theorem lastOccur_subset_backwardWindow {Ω : Type*} (E : ℕ → Set Ω) {N i m : ℕ}
    (h : i + m ≤ N) :
    lastOccur E N i ⊆ backwardWindow E m i := by
  intro ω hω
  rw [mem_lastOccur_iff] at hω
  rw [mem_backwardWindow_iff]
  exact ⟨hω.1, fun j hj1 hjm ↦ hω.2 (i + j) (by omega) (by omega)⟩

/-- The finite-horizon last-occurrence events `Set.lastOccur E N i` are pairwise disjoint for
`i ∈ Set.Iic N`. -/
theorem pairwiseDisjoint_lastOccur_Iic {Ω : Type*} (E : ℕ → Set Ω) (N : ℕ) :
    (Set.Iic N).PairwiseDisjoint (lastOccur E N) := by
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun ω hωi hωj ↦ ?_
  rw [mem_lastOccur_iff] at hωi hωj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hωi.2 j hlt hj hωj.1
  · exact hωj.2 i hlt hi hωi.1

/-- Infinite `m`-order forward first-entry tail-union decomposition:
`(⋃ k ≥ n, E k) = (⋃ j ∈ Finset.range m, E (n + j)) ∪ ⋃ k ≥ n, forwardWindow E m k`. -/
theorem biUnion_Ici_eq_biUnion_range_union_iUnion_forwardWindow {Ω : Type*} (E : ℕ → Set Ω)
    (m n : ℕ) :
    (⋃ k ≥ n, E k) = (⋃ j ∈ Finset.range m, E (n + j)) ∪ ⋃ k ≥ n, forwardWindow E m k := by
  classical
  ext ω
  simp only [mem_union, mem_iUnion, Finset.mem_range, mem_forwardWindow_iff]
  constructor
  · rintro ⟨k, hnk, hω⟩
    have hex : ∃ r, n ≤ r ∧ ω ∈ E r := ⟨k, hnk, hω⟩
    let k₀ := Nat.find hex
    have hk₀ : n ≤ k₀ ∧ ω ∈ E k₀ := Nat.find_spec hex
    rcases lt_or_ge k₀ (n + m) with hlt | hge
    · refine Or.inl ⟨k₀ - n, by omega, ?_⟩
      have heq : n + (k₀ - n) = k₀ := by omega
      simpa [heq] using hk₀.2
    · refine Or.inr ⟨k₀ - m, by omega, ?_, fun j hj ↦ ?_⟩
      · have heq : k₀ - m + m = k₀ := by omega
        simpa [heq] using hk₀.2
      · exact fun hmem ↦ Nat.find_min hex (by omega) ⟨by omega, hmem⟩
  · rintro (⟨j, _, hω⟩ | ⟨k, hnk, hω, _⟩)
    · exact ⟨n + j, Nat.le_add_right n j, hω⟩
    · exact ⟨k + m, Nat.le_trans hnk (Nat.le_add_right k m), hω⟩

/-- Finite-horizon last-occurrence union identity:
`(⋃ i ∈ Finset.Icc n N, E i) = ⋃ i ∈ Finset.Icc n N, lastOccur E N i`. -/
theorem biUnion_Icc_eq_biUnion_lastOccur {Ω : Type*} (E : ℕ → Set Ω) (n N : ℕ) :
    (⋃ i ∈ Finset.Icc n N, E i) = ⋃ i ∈ Finset.Icc n N, lastOccur E N i := by
  classical
  ext ω
  simp only [mem_iUnion, Finset.mem_Icc, mem_lastOccur_iff]
  constructor
  · rintro ⟨i, ⟨hni, hiN⟩, hω⟩
    have hex : ∃ d, d ≤ N - n ∧ ω ∈ E (N - d) :=
      ⟨N - i, by omega, by rwa [Nat.sub_sub_self hiN]⟩
    let d₀ := Nat.find hex
    have hd₀ : d₀ ≤ N - n ∧ ω ∈ E (N - d₀) := Nat.find_spec hex
    refine ⟨N - d₀, ⟨by omega, Nat.sub_le N d₀⟩, hd₀.2, fun j hj_gt hjN hmem ↦ ?_⟩
    exact Nat.find_min hex (m := N - j) (by omega) ⟨by omega, by rwa [Nat.sub_sub_self hjN]⟩
  · rintro ⟨i, hi, hω, _⟩
    exact ⟨i, hi, hω⟩

end Set

/-! ### Forward and backward m-order window-difference Borel–Cantelli theorems -/

namespace MeasureTheory

private lemma tsum_subtype_ge_eq_tsum_add (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' k : {k // n ≤ k}, f k.val) = ∑' k : ℕ, f (n + k) := by
  let e : ℕ ≃ {k // n ≤ k} :=
    { toFun := fun k ↦ ⟨n + k, Nat.le_add_right n k⟩
      invFun := fun k ↦ k.val - n
      left_inv := fun k ↦ Nat.add_sub_cancel_left n k
      right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Nat.add_sub_of_le hk) }
  exact (Equiv.tsum_eq e (fun k : {k // n ≤ k} ↦ f k.val)).symm

private lemma tendsto_tsum_subtype_ge_atTop_zero {f : ℕ → ℝ≥0∞} (hf : (∑' k, f k) ≠ ∞) :
    Tendsto (fun n : ℕ ↦ ∑' k : {k // n ≤ k}, f k.val) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_tsum_compl_atTop_zero hf).comp tendsto_finset_range
  refine h1.congr fun n ↦ ?_
  let e : {k // k ∉ Finset.range n} ≃ {k // n ≤ k} :=
    Equiv.subtypeEquivRight fun k ↦ by simp
  exact Equiv.tsum_eq e (fun k : {k // n ≤ k} ↦ f k.val)

private lemma measure_limsup_le_biUnion_Ici {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞]
    [OuterMeasureClass F Ω] (μ : F) (E : ℕ → Set Ω) (n : ℕ) :
    μ (limsup E atTop) ≤ μ (⋃ k ≥ n, E k) := by
  refine measure_mono ?_
  calc limsup E atTop
      = ⋂ j : ℕ, ⋃ i ≥ j, E i := by
        rw [limsup_eq_iInf_iSup_of_nat]
        simp only [iInf_eq_iInter, iSup_eq_iUnion]
    _ ⊆ ⋃ k ≥ n, E k := iInter_subset (fun j ↦ ⋃ i ≥ j, E i) n

private lemma ae_finite_of_measure_limsup_eq_zero {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞]
    [OuterMeasureClass F Ω] {μ : F} {E : ℕ → Set Ω} (h : μ (limsup E atTop) = 0) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite := by
  have hcof : μ (limsup E cofinite) = 0 := by rwa [Nat.cofinite_eq_atTop]
  rw [ae_iff, ← hcof]
  congr 1 with ω
  simp [mem_limsup_iff_frequently_mem, Filter.Frequently]

private lemma tendsto_sum_range_add_zero {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range m, f (n + j)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (Finset.range m) fun j _ ↦ hf.comp (tendsto_add_atTop_nat j)

/-! #### Measurability of window-difference and last-occurrence events -/

section Measurability

/-- Measurability of `Set.forwardWindow E m n` when all `E k` are measurable. -/
theorem measurableSet_forwardWindow {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (m n : ℕ) :
    MeasurableSet (forwardWindow E m n) :=
  (hE (n + m)).inter <| MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hE (n + j)).compl

/-- Measurability of `Set.backwardWindow E m n` when all `E k` are measurable. -/
theorem measurableSet_backwardWindow {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (m n : ℕ) :
    MeasurableSet (backwardWindow E m n) :=
  (hE n).inter <| MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hE (n + j)).compl

/-- Measurability of `Set.lastOccur E N i` when all `E k` are measurable. -/
theorem measurableSet_lastOccur {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (N i : ℕ) :
    MeasurableSet (lastOccur E N i) :=
  (hE i).inter <| MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hE j).compl

end Measurability

/-! #### Forward m-order outer-measure Borel–Cantelli inequalities -/

section OuterMeasureForward

variable {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞] [OuterMeasureClass F Ω] {μ : F}

/-- Forward `m`-order outer-measure tail-union bound: for any outer measure `μ`,
`μ (⋃ k ≥ n, E k) ≤ (∑ j ∈ Finset.range m, μ (E (n + j))) + ∑' k : {k // n ≤ k},`
`μ (forwardWindow E m k.1)`. -/
theorem measure_biUnion_Ici_le_sum_range_add_tsum_forwardWindow (μ : F) (E : ℕ → Set Ω)
    (m n : ℕ) :
    μ (⋃ k ≥ n, E k) ≤
      (∑ j ∈ Finset.range m, μ (E (n + j))) + ∑' k : {k // n ≤ k}, μ (forwardWindow E m k.val) := by
  have hunion :
      (⋃ k ≥ n, forwardWindow E m k) = ⋃ k : {k // n ≤ k}, forwardWindow E m k.val :=
    (iUnion_subtype (fun k ↦ n ≤ k) (fun k ↦ forwardWindow E m k.val)).symm
  rw [Set.biUnion_Ici_eq_biUnion_range_union_iUnion_forwardWindow E m n, hunion]
  exact (measure_union_le _ _).trans
    (add_le_add (measure_biUnion_finset_le _ _) (measure_iUnion_le _))

/-- Forward `m`-order outer-measure `limsup`–`liminf` inequality: whenever
`(∑' k, μ (forwardWindow E m k)) ≠ ∞`,
`μ (limsup E atTop) ≤ liminf (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) atTop`. -/
theorem measure_limsup_le_liminf_sum_range_of_tsum_forwardWindow_ne_top {E : ℕ → Set Ω} {m : ℕ}
    (hsum : (∑' k, μ (forwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) ≤ liminf (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) atTop := by
  have htail :
      Tendsto (fun n : ℕ ↦ ∑' k : {k // n ≤ k}, μ (forwardWindow E m k.val)) atTop (𝓝 0) :=
    tendsto_tsum_subtype_ge_atTop_zero hsum
  have hbound : ∀ n : ℕ, μ (limsup E atTop) ≤
      (∑ j ∈ Finset.range m, μ (E (n + j))) +
        ∑' k : {k // n ≤ k}, μ (forwardWindow E m k.val) := fun n ↦
    (measure_limsup_le_biUnion_Ici μ E n).trans
      (measure_biUnion_Ici_le_sum_range_add_tsum_forwardWindow μ E m n)
  have hlim : μ (limsup E atTop) ≤ liminf
      ((fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) +
        fun n ↦ ∑' k : {k // n ≤ k}, μ (forwardWindow E m k.val)) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hbound)
  rwa [ENNReal.liminf_add_of_right_tendsto_zero htail
    (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j)))] at hlim

/-- Forward `m`-order outer-measure Borel–Cantelli theorem under vanishing `m`-window `liminf`: if
`liminf (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) atTop = 0` and
`(∑' k, μ (forwardWindow E m k)) ≠ ∞`, then `μ (limsup E atTop) = 0`. -/
theorem measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_forwardWindow_ne_top
    {E : ℕ → Set Ω} {m : ℕ}
    (hlim : liminf (fun n ↦ ∑ j ∈ Finset.range m, μ (E (n + j))) atTop = 0)
    (hsum : (∑' k, μ (forwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  nonpos_iff_eq_zero.mp
    ((measure_limsup_le_liminf_sum_range_of_tsum_forwardWindow_ne_top hsum).trans_eq hlim)

/-- Forward `m`-order outer-measure Borel–Cantelli corollary under `μ (E n) → 0` and
`(∑' k, μ (forwardWindow E m k)) ≠ ∞`. -/
theorem measure_limsup_eq_zero_of_tendsto_zero_of_tsum_forwardWindow_ne_top {E : ℕ → Set Ω}
    {m : ℕ} (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (forwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_forwardWindow_ne_top
    (tendsto_sum_range_add_zero htend m).liminf_eq hsum

/-- Almost-everywhere finite membership form of the forward `m`-order outer-measure Borel–Cantelli
theorem under `μ (E n) → 0` and `(∑' k, μ (forwardWindow E m k)) ≠ ∞`. -/
theorem ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_forwardWindow_ne_top {E : ℕ → Set Ω}
    {m : ℕ} (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (forwardWindow E m k)) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_of_measure_limsup_eq_zero
    (measure_limsup_eq_zero_of_tendsto_zero_of_tsum_forwardWindow_ne_top htend hsum)

end OuterMeasureForward

/-! #### Backward m-order measure-space Borel–Cantelli inequalities -/

section MeasureBackward

/-- Exact finite-horizon last-occurrence partition identity for measurable events on `[n, N]`:
`μ (⋃ i ∈ Finset.Icc n N, E i) = ∑ i ∈ Finset.Icc n N, μ (lastOccur E N i)`. -/
theorem measure_biUnion_Icc_eq_sum_lastOccur {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} {n N : ℕ} (hE : ∀ i ∈ Finset.Icc n N, MeasurableSet (E i)) :
    μ (⋃ i ∈ Finset.Icc n N, E i) = ∑ i ∈ Finset.Icc n N, μ (lastOccur E N i) := by
  rw [Set.biUnion_Icc_eq_biUnion_lastOccur]
  refine measure_biUnion_finset ?_ fun i hi ↦ ?_
  · exact (Set.pairwiseDisjoint_lastOccur_Iic E N).subset fun i hi ↦
      Set.mem_Iic.mpr (Finset.mem_Icc.mp hi).2
  · refine (hE i hi).inter ?_
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    exact (hE j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1.trans (Finset.mem_Ioc.mp hj).1.le,
        (Finset.mem_Ioc.mp hj).2⟩)).compl

/-- Finite-window backward outer-measure upper bound requiring no measurability hypotheses:
`μ (⋃ i ∈ Finset.Icc n (n + m + d), E i) ≤ (∑ i ∈ Finset.Icc n (n + d),`
`μ (backwardWindow E m i)) + ∑ r ∈ Finset.range m, μ (E (n + d + 1 + r))`. -/
theorem measure_biUnion_Icc_le_sum_backwardWindow_add {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞]
    [OuterMeasureClass F Ω] (μ : F) (E : ℕ → Set Ω) (m n d : ℕ) :
    μ (⋃ i ∈ Finset.Icc n (n + m + d), E i) ≤
      (∑ i ∈ Finset.Icc n (n + d), μ (backwardWindow E m i)) +
        ∑ r ∈ Finset.range m, μ (E (n + d + 1 + r)) := by
  have hsub : (⋃ i ∈ Finset.Icc n (n + m + d), E i) ⊆
      (⋃ i ∈ Finset.Icc n (n + d), backwardWindow E m i) ∪
        ⋃ r ∈ Finset.range m, E (n + d + 1 + r) := by
    intro ω hω
    rw [Set.biUnion_Icc_eq_biUnion_lastOccur] at hω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, Set.mem_union] at hω ⊢
    rcases hω with ⟨i, ⟨hni, hiN⟩, hωi⟩
    rcases le_or_gt i (n + d) with hid | hid
    · refine Or.inl ⟨i, ⟨hni, hid⟩, ?_⟩
      exact Set.lastOccur_subset_backwardWindow E (N := n + m + d) (by omega) hωi
    · refine Or.inr ⟨i - (n + d + 1), by omega, ?_⟩
      have heq : n + d + 1 + (i - (n + d + 1)) = i := by omega
      rw [heq]
      exact Set.lastOccur_subset E (n + m + d) i hωi
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Backward `m`-order tail-union bound on any measure space `(Ω, μ)` (requiring no
measurability hypotheses on `E k`):
`μ (⋃ k ≥ n, E k) ≤ liminf (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) atTop +`
`∑' i : {i // n ≤ i}, μ (backwardWindow E m i.1)`. -/
theorem measure_biUnion_Ici_le_liminf_sum_range_add_tsum_backwardWindow (μ : Measure Ω)
    (E : ℕ → Set Ω) (m n : ℕ) :
    μ (⋃ k ≥ n, E k) ≤
      liminf (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) atTop +
        ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val) := by
  let W : ℕ → Set Ω := fun d ↦ ⋃ i ∈ Finset.Icc n (n + m + d), E i
  have hW_mono : Monotone W := fun a b hab ↦
    biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right (by omega))
  have hW_union : (⋃ d : ℕ, W d) = ⋃ k ≥ n, E k := by
    ext ω
    simp only [W, mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨d, k, ⟨hnk, _⟩, hω⟩ ↦ ⟨k, hnk, hω⟩,
      fun ⟨k, hnk, hω⟩ ↦ ⟨k - n, k, ⟨hnk, by omega⟩, hω⟩⟩
  have htend : Tendsto (fun d ↦ μ (W d)) atTop (𝓝 (μ (⋃ k ≥ n, E k))) := by
    rw [← hW_union]
    exact tendsto_measure_iUnion_atTop hW_mono
  have hbound : ∀ d : ℕ, μ (W d) ≤
      (∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))) +
        ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val) := fun d ↦ by
    refine (measure_biUnion_Icc_le_sum_backwardWindow_add μ E m n d).trans ?_
    have hsum_r : (∑ r ∈ Finset.range m, μ (E (n + d + 1 + r))) =
        ∑ r ∈ Finset.range m, μ (E (n + 1 + d + r)) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [show n + d + 1 + r = n + 1 + d + r by omega]
    rw [hsum_r, add_comm]
    refine add_le_add le_rfl ?_
    rw [tsum_subtype_ge_eq_tsum_add (fun i ↦ μ (backwardWindow E m i)) n]
    have hIcc : Finset.Icc n (n + d) = Finset.Ico n (n + (d + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsum_eq : ∑ i ∈ Finset.Icc n (n + d), μ (backwardWindow E m i) =
        ∑ j ∈ Finset.range (d + 1), μ (backwardWindow E m (n + j)) := by
      rw [hIcc]
      simpa [add_comm n] using
        Finset.sum_Ico_eq_sum_range (fun i ↦ μ (backwardWindow E m i)) n (n + (d + 1))
    rw [hsum_eq]
    exact sum_le_tsum (Finset.range (d + 1))
  have hliminf_W : μ (⋃ k ≥ n, E k) ≤
      liminf (fun d ↦ (∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))) +
        ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) atTop := by
    rw [← htend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  rcases eq_top_or_lt_top (∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) with htop | hS_lt
  · rw [htop]
    simp
  · have hadd_cont : Continuous (fun x : ℝ≥0∞ ↦
        x + ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) := by fun_prop
    have h_shift :
        liminf (fun d ↦ ∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))) atTop =
          liminf (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) atTop := by
      simpa only [add_comm (n + 1)] using
        Filter.liminf_nat_add (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) (n + 1)
    have h_comm :
        liminf (fun d ↦ (∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))) +
            ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) atTop =
          liminf (fun d ↦ ∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))) atTop +
            ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val) :=
      (Monotone.map_limsInf_of_continuousAt
        (F := atTop.map (fun d ↦ ∑ r ∈ Finset.range m, μ (E (n + 1 + d + r))))
        (f := fun x : ℝ≥0∞ ↦ x + ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val))
        (fun _ _ h ↦ add_le_add_left h _) hadd_cont.continuousAt).symm
    rw [h_comm, h_shift] at hliminf_W
    exact hliminf_W

/-- Backward `m`-order measure-space `limsup`–`liminf` inequality (requiring no measurability
hypotheses on `E k`): whenever `(∑' k, μ (backwardWindow E m k)) ≠ ∞`,
`μ (limsup E atTop) ≤ liminf (fun n ↦ ∑ r ∈ Finset.range m, μ (E (n + r))) atTop`. -/
theorem measure_limsup_le_liminf_sum_range_of_tsum_backwardWindow_ne_top {E : ℕ → Set Ω} {m : ℕ}
    (hsum : (∑' k, μ (backwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) ≤ liminf (fun n ↦ ∑ r ∈ Finset.range m, μ (E (n + r))) atTop := by
  have htail :
      Tendsto (fun n : ℕ ↦ ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) atTop (𝓝 0) :=
    tendsto_tsum_subtype_ge_atTop_zero hsum
  have hlim : Tendsto (fun n : ℕ ↦
      liminf (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) atTop +
        ∑' i : {i // n ≤ i}, μ (backwardWindow E m i.val)) atTop
      (𝓝 (liminf (fun k ↦ ∑ r ∈ Finset.range m, μ (E (k + r))) atTop)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  refine ge_of_tendsto' hlim fun n ↦
    (measure_limsup_le_biUnion_Ici μ E n).trans
      (measure_biUnion_Ici_le_liminf_sum_range_add_tsum_backwardWindow μ E m n)

/-- Backward `m`-order measure-space Borel–Cantelli theorem under vanishing `m`-window `liminf`: if
`liminf (fun n ↦ ∑ r ∈ Finset.range m, μ (E (n + r))) atTop = 0` and
`(∑' k, μ (backwardWindow E m k)) ≠ ∞`, then `μ (limsup E atTop) = 0`. -/
theorem measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_backwardWindow_ne_top
    {E : ℕ → Set Ω} {m : ℕ}
    (hlim : liminf (fun n ↦ ∑ r ∈ Finset.range m, μ (E (n + r))) atTop = 0)
    (hsum : (∑' k, μ (backwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  nonpos_iff_eq_zero.mp
    ((measure_limsup_le_liminf_sum_range_of_tsum_backwardWindow_ne_top hsum).trans_eq hlim)

/-- Backward `m`-order measure-space Borel–Cantelli corollary under `μ (E n) → 0` and
`(∑' k, μ (backwardWindow E m k)) ≠ ∞`. -/
theorem measure_limsup_eq_zero_of_tendsto_zero_of_tsum_backwardWindow_ne_top {E : ℕ → Set Ω}
    {m : ℕ} (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (backwardWindow E m k)) ≠ ∞) :
    μ (limsup E atTop) = 0 :=
  measure_limsup_eq_zero_of_liminf_sum_range_eq_zero_of_tsum_backwardWindow_ne_top
    (tendsto_sum_range_add_zero htend m).liminf_eq hsum

/-- Almost-everywhere finite membership form of the backward `m`-order measure-space Borel–Cantelli
theorem under `μ (E n) → 0` and `(∑' k, μ (backwardWindow E m k)) ≠ ∞`. -/
theorem ae_finite_setOfPred_mem_of_tendsto_zero_of_tsum_backwardWindow_ne_top {E : ℕ → Set Ω}
    {m : ℕ} (htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0))
    (hsum : (∑' k, μ (backwardWindow E m k)) ≠ ∞) :
    ∀ᵐ ω ∂μ, {n | ω ∈ E n}.Finite :=
  ae_finite_of_measure_limsup_eq_zero
    (measure_limsup_eq_zero_of_tendsto_zero_of_tsum_backwardWindow_ne_top htend hsum)

end MeasureBackward

/-! #### Monotonicity of window-difference series in the window order -/

section WindowMonotonicity

variable {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞] [OuterMeasureClass F Ω]

/-- Monotonicity of the backward window-difference series in `m`: if `m₁ ≤ m₂`, then
`∑' n, μ (backwardWindow E m₂ n) ≤ ∑' n, μ (backwardWindow E m₁ n)`. -/
theorem tsum_backwardWindow_le_of_le (μ : F) (E : ℕ → Set Ω) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (∑' n, μ (backwardWindow E m₂ n)) ≤ ∑' n, μ (backwardWindow E m₁ n) :=
  tsum_le_tsum fun n ↦ measure_mono (Set.backwardWindow_subset_of_le E n hm)

/-- Monotonicity of the forward window-difference series in `m`: if `m₁ ≤ m₂`, then
`∑' n, μ (forwardWindow E m₂ n) ≤ ∑' n, μ (forwardWindow E m₁ n)`. -/
theorem tsum_forwardWindow_le_of_le (μ : F) (E : ℕ → Set Ω) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (∑' n, μ (forwardWindow E m₂ n)) ≤ ∑' n, μ (forwardWindow E m₁ n) :=
  (tsum_le_tsum fun n ↦ measure_mono (Set.forwardWindow_shift_subset_of_le E n hm)).trans
    (tsum_comp_le_tsum_of_injective (add_left_injective (m₂ - m₁))
      fun k ↦ μ (forwardWindow E m₁ k))

end WindowMonotonicity

/-! ### Strict m-order separation witness on [0, 1] -/

section SeparationWitness

/-- Periodic harmonic witness of order `m`: `Set.Ioc 0 (1 / ((n / m : ℕ) + 1))` when `m ∣ n`,
and `∅` otherwise. -/
noncomputable def periodicHarmonicInterval (m n : ℕ) : Set ℝ :=
  if m ∣ n then Set.Ioc 0 (1 / (((n / m : ℕ) : ℝ) + 1)) else ∅

/-- Definitional equality unfolding `MeasureTheory.periodicHarmonicInterval`. -/
theorem periodicHarmonicInterval_def (m n : ℕ) :
    periodicHarmonicInterval m n =
      if m ∣ n then Set.Ioc 0 (1 / (((n / m : ℕ) : ℝ) + 1)) else ∅ := by rfl

/-- Measurability of `MeasureTheory.periodicHarmonicInterval m n` for all `m, n : ℕ`. -/
theorem measurableSet_periodicHarmonicInterval (m n : ℕ) :
    MeasurableSet (periodicHarmonicInterval m n) := by
  rw [periodicHarmonicInterval_def]
  split_ifs
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

private lemma unitIoc_subset_unitIcc (k : ℕ) :
    Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x ⟨hx0, hx1⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨hx0.le, hx1.trans (div_le_one_of_le₀ hk1 (by positivity))⟩

private lemma restrict_unitIcc_apply_unitIoc (k : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (unitIoc_subset_unitIcc k), Real.volume_Ioc, sub_zero]

private lemma tsum_restrict_unitIcc_Ioc_inv_succ_eq_top :
    (∑' k : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)))) = ∞ := by
  simp_rw [restrict_unitIcc_apply_unitIoc]
  by_contra hne
  have hsum : Summable (fun k : ℕ ↦ (ENNReal.ofReal (1 / ((k : ℝ) + 1))).toReal) :=
    ENNReal.summable_toReal hne
  have hsum' : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) :=
    hsum.congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
  have h_harm : Summable (fun k : ℕ ↦ (1 / (k : ℝ) : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hsum')
  exact Real.not_summable_one_div_natCast h_harm

private lemma tsum_restrict_unitIcc_Ioc_inv_succ_shift_eq_top :
    (∑' k : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1)))) = ∞ := by
  simp_rw [restrict_unitIcc_apply_unitIoc]
  by_contra hne
  have hsum : Summable (fun k : ℕ ↦ (ENNReal.ofReal (1 / (((k + 1 : ℕ) : ℝ) + 1))).toReal) :=
    ENNReal.summable_toReal hne
  have hsum' : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 2) : ℝ)) :=
    hsum.congr fun k ↦ by
      have hk : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hk, ENNReal.toReal_ofReal (by positivity)]
  have h_harm : Summable (fun k : ℕ ↦ (1 / (k : ℝ) : ℝ)) :=
    (summable_nat_add_iff 2).mp (by simpa [Nat.cast_add] using hsum')
  exact Real.not_summable_one_div_natCast h_harm

private lemma periodicHarmonicInterval_mul {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    periodicHarmonicInterval m (m * k) = Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) := by
  rw [periodicHarmonicInterval_def]
  split_ifs with h
  · rw [Nat.mul_div_right k hm]
  · exact (h (dvd_mul_right m k)).elim

private lemma periodicHarmonicInterval_mul_add_eq_empty {m : ℕ} (k r : ℕ) (hr0 : 0 < r)
    (hrm : r < m) :
    periodicHarmonicInterval m (m * k + r) = ∅ := by
  rw [periodicHarmonicInterval_def]
  split_ifs with hdvd
  · have hdr : m ∣ r := (Nat.dvd_add_right (dvd_mul_right m k)).mp hdvd
    exact (Nat.not_dvd_of_pos_of_lt hr0 hrm hdr).elim
  · rfl

/-- On `[0, 1]` with `μ = volume.restrict (Set.Icc 0 1)`, the individual measures
`μ (periodicHarmonicInterval m n)` converge to `0` as `n → ∞` whenever `1 ≤ m`. -/
theorem tendsto_restrict_unitIcc_periodicHarmonicInterval_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (periodicHarmonicInterval m n)) atTop (𝓝 0) := by
  have hdiv_top : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm).mpr hn⟩
  have hupper : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (1 / (((n / m : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp hdiv_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [periodicHarmonicInterval_def]
  split_ifs
  · rw [restrict_unitIcc_apply_unitIoc]
  · simp

/-- Strict lower-order divergence (backward direction): for `1 ≤ m` and `m' < m`, the `m'`-order
backward window-difference series of `periodicHarmonicInterval m` diverges to `∞`. -/
theorem tsum_backwardWindow_periodicHarmonicInterval_eq_top_of_lt {m m' : ℕ} (hm : 1 ≤ m)
    (hmm' : m' < m) :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (backwardWindow (periodicHarmonicInterval m) m' n)) = ∞ := by
  have hsub : ∀ k : ℕ,
      backwardWindow (periodicHarmonicInterval m) m' (m * k) =
        Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) := fun k ↦ by
    ext x
    simp only [Set.mem_backwardWindow_iff]
    constructor
    · rintro ⟨hx, _⟩
      rwa [periodicHarmonicInterval_mul hm k] at hx
    · intro hx
      refine ⟨by rw [periodicHarmonicInterval_mul hm k]; exact hx, fun j hj1 hjle ↦ ?_⟩
      rw [periodicHarmonicInterval_mul_add_eq_empty k j hj1 (lt_of_le_of_lt hjle hmm')]
      exact Set.notMem_empty x
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) :=
    fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hm hab
  have hle : (∑' k : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (backwardWindow (periodicHarmonicInterval m) m' (m * k))) ≤
      ∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
        (backwardWindow (periodicHarmonicInterval m) m' n) :=
    tsum_comp_le_tsum_of_injective hinj fun n ↦
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (backwardWindow (periodicHarmonicInterval m) m' n)
  simp_rw [hsub] at hle
  rw [tsum_restrict_unitIcc_Ioc_inv_succ_eq_top] at hle
  exact top_le_iff.mp hle

/-- Strict lower-order divergence (forward direction): for `1 ≤ m` and `m' < m`, the `m'`-order
forward window-difference series of `periodicHarmonicInterval m` diverges to `∞`. -/
theorem tsum_forwardWindow_periodicHarmonicInterval_eq_top_of_lt {m m' : ℕ} (hm : 1 ≤ m)
    (hmm' : m' < m) :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (forwardWindow (periodicHarmonicInterval m) m' n)) = ∞ := by
  have hsub : ∀ k : ℕ,
      forwardWindow (periodicHarmonicInterval m) m' (m * k + (m - m')) =
        Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1)) := fun k ↦ by
    ext x
    simp only [Set.mem_forwardWindow_iff]
    have htarget : m * k + (m - m') + m' = m * (k + 1) := by
      calc m * k + (m - m') + m'
          = m * k + ((m - m') + m') := add_assoc _ _ _
        _ = m * k + m := by rw [Nat.sub_add_cancel hmm'.le]
        _ = m * (k + 1) := by ring
    constructor
    · rintro ⟨hx, _⟩
      rwa [htarget, periodicHarmonicInterval_mul hm (k + 1)] at hx
    · intro hx
      refine ⟨by rw [htarget, periodicHarmonicInterval_mul hm (k + 1)]; exact hx, fun j hj ↦ ?_⟩
      have heq : m * k + (m - m') + j = m * k + (m - m' + j) := add_assoc _ _ _
      rw [heq, periodicHarmonicInterval_mul_add_eq_empty k (m - m' + j) (by omega) (by omega)]
      exact Set.notMem_empty x
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + (m - m')) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hab)
  have hle : (∑' k : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (forwardWindow (periodicHarmonicInterval m) m' (m * k + (m - m')))) ≤
      ∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
        (forwardWindow (periodicHarmonicInterval m) m' n) :=
    tsum_comp_le_tsum_of_injective hinj fun n ↦
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (forwardWindow (periodicHarmonicInterval m) m' n)
  simp_rw [hsub] at hle
  rw [tsum_restrict_unitIcc_Ioc_inv_succ_shift_eq_top] at hle
  exact top_le_iff.mp hle

/-- Exact `m`-order backward transition sum: for `1 ≤ m`,
`∑' n, (volume.restrict (Set.Icc 0 1)) (backwardWindow (periodicHarmonicInterval m) m n) = 1`. -/
theorem tsum_backwardWindow_periodicHarmonicInterval_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (backwardWindow (periodicHarmonicInterval m) m n)) = 1 := by
  have hmul : ∀ k : ℕ,
      backwardWindow (periodicHarmonicInterval m) m (m * k) =
        Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) \
          Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1)) := fun k ↦ by
    ext x
    simp only [Set.mem_backwardWindow_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨hx, hnot⟩
      refine ⟨by rwa [periodicHarmonicInterval_mul hm k] at hx, ?_⟩
      have hm1 : m * k + m = m * (k + 1) := by ring
      have hx' := hnot m hm le_rfl
      rwa [hm1, periodicHarmonicInterval_mul hm (k + 1)] at hx'
    · rintro ⟨hx, hnot⟩
      refine ⟨by rw [periodicHarmonicInterval_mul hm k]; exact hx, fun j hj1 hjm ↦ ?_⟩
      rcases eq_or_lt_of_le hjm with hj_eq | hjlt
      · have hm1 : m * k + m = m * (k + 1) := by ring
        rw [hj_eq, hm1, periodicHarmonicInterval_mul hm (k + 1)]
        exact hnot
      · rw [periodicHarmonicInterval_mul_add_eq_empty k j hj1 hjlt]
        exact Set.notMem_empty x
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ m * k) →
      (volume.restrict (Set.Icc (0 : ℝ) 1))
        (backwardWindow (periodicHarmonicInterval m) m n) = 0 := by
    intro n hn
    have hndvd : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    have hsub : backwardWindow (periodicHarmonicInterval m) m n = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hx' := ((Set.mem_backwardWindow_iff _ _ _ _).mp hx).1
      simp only [periodicHarmonicInterval_def, hndvd, ↓reduceIte] at hx'
      exact hx'
    rw [hsub, measure_empty]
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) :=
    fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hm hab
  have htsum_eq :
      (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
        (backwardWindow (periodicHarmonicInterval m) m n)) =
        ∑' k : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
          (backwardWindow (periodicHarmonicInterval m) m (m * k)) :=
    (hinj.tsum_eq fun n hn ↦ by_contra fun hnot ↦ hn (hzero n hnot)).symm
  rw [htsum_eq]
  simp_rw [hmul]
  have hterm : ∀ k : ℕ,
      (volume.restrict (Set.Icc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) \
          Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1))) =
        ENNReal.ofReal (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hsdiff : Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) \
        Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1)) =
        Set.Ioc (1 / (((k + 1 : ℕ) : ℝ) + 1)) (1 / ((k : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, hx2⟩, hnot⟩ ↦ ⟨not_le.mp fun hx1 ↦ hnot ⟨by linarith, hx1⟩, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith, hx2⟩, fun ⟨_, hx1'⟩ ↦ hx1.not_ge hx1'⟩⟩
    have hsub_unit : Set.Ioc (1 / (((k + 1 : ℕ) : ℝ) + 1)) (1 / ((k : ℝ) + 1)) ⊆
        Set.Icc (0 : ℝ) 1 :=
      (Set.Ioc_subset_Ioc_left hpos.le).trans (unitIoc_subset_unitIcc k)
    rw [hsdiff, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub_unit, Real.volume_Ioc]
  simp_rw [hterm]
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ENNReal.ofReal (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1))) =
        ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1)) := fun N ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) N
    · intro k _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have htend1 := ENNReal.tendsto_nat_tsum
    (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)))
  simp_rw [hpartial] at htend1
  have htend2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_nhds_unique htend1 htend2

/-- Vanishing `m`-order forward transition sum: for `1 ≤ m`,
`∑' n, (volume.restrict (Set.Icc 0 1)) (forwardWindow (periodicHarmonicInterval m) m n) = 0`. -/
theorem tsum_forwardWindow_periodicHarmonicInterval_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, (volume.restrict (Set.Icc (0 : ℝ) 1))
      (forwardWindow (periodicHarmonicInterval m) m n)) = 0 := by
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hempty : forwardWindow (periodicHarmonicInterval m) m n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rw [Set.mem_forwardWindow_iff] at hx
    rcases hx with ⟨hx_mem, hx_not⟩
    by_cases hdvd : m ∣ n + m
    · have hdvd_n : m ∣ n := (Nat.dvd_add_left (dvd_refl m)).mp hdvd
      obtain ⟨k, rfl⟩ := hdvd_n
      have hk1 : m * k + m = m * (k + 1) := by ring
      rw [hk1, periodicHarmonicInterval_mul hm (k + 1)] at hx_mem
      have hx0 := hx_not 0 hm
      rw [add_zero, periodicHarmonicInterval_mul hm k] at hx0
      have hsub : Set.Ioc (0 : ℝ) (1 / (((k + 1 : ℕ) : ℝ) + 1)) ⊆
          Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) :=
        Set.Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
      exact hx0 (hsub hx_mem)
    · simp only [periodicHarmonicInterval_def, hdvd, ↓reduceIte] at hx_mem
      exact hx_mem
  rw [hempty, measure_empty]

/-- Limit-superior nullity for the `m`-order separation witness on `[0, 1]`: for `1 ≤ m`,
`(volume.restrict (Set.Icc 0 1)) (limsup (periodicHarmonicInterval m) atTop) = 0`. -/
theorem measure_limsup_periodicHarmonicInterval_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (limsup (periodicHarmonicInterval m) atTop) = 0 :=
  measure_limsup_eq_zero_of_tendsto_zero_of_tsum_forwardWindow_ne_top
    (tendsto_restrict_unitIcc_periodicHarmonicInterval_zero hm)
    (by rw [tsum_forwardWindow_periodicHarmonicInterval_eq_zero hm]; exact ENNReal.zero_ne_top)

end SeparationWitness

end MeasureTheory
