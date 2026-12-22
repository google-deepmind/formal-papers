/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Alpern Stages and Kakutani Cylinder Slice Decompositions

This module provides intermediate tower-stage and cylinder-slicing infrastructure for Alpern's
countable multitower construction (`PaperLib.Dynamics.Ergodic.RokhlinAlpern.CountableAlpern`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `PaperLib.MeasureTheory.FiniteTowerPartition`: finite mod-`0` tower partitions into prescribed
   heights `h 0, ..., h (m - 1)`.
2. `PaperLib.MeasureTheory.AlpernStage`: extension of `FiniteTowerPartition` with proportional
   measure shares `a j / ∑ i < m, a i`.
3. `PaperLib.MeasureTheory.prefixHeight` and block-index lookup lemmas along finite height
   sequences.
4. `PaperLib.MeasureTheory.AlpernColumnDecomp` and
   `PaperLib.MeasureTheory.exists_alpernColumnDecomp`: Kakutani cylinder decomposition of a
   `FiniteTowerPartition` over an induced return base of minimum return time `Q`, sliced into
   `Bsp` equal-measure pieces per cylinder.

## Main definitions

- `PaperLib.MeasureTheory.FiniteTowerPartition`: weightless finite mod-`0` multitower partition.
- `PaperLib.MeasureTheory.AlpernStage`: finite-stage Alpern tower partition structure.
- `PaperLib.MeasureTheory.prefixHeight`: prefix sum of tower heights along a block itinerary.
- `PaperLib.MeasureTheory.AlpernColumnDecomp`: equal-mass Kakutani cylinder slice decomposition.

## Main results

- `PaperLib.MeasureTheory.prefixHeight_def`, `PaperLib.MeasureTheory.prefixHeight_zero`,
  `PaperLib.MeasureTheory.prefixHeight_succ_lt`, `PaperLib.MeasureTheory.prefixHeight_mono`,
  `PaperLib.MeasureTheory.prefixHeight_sub_ge`,
  `PaperLib.MeasureTheory.exists_unique_block_of_lt_prefixHeight`,
  `PaperLib.MeasureTheory.prefixHeight_eq_sum_filter`: basic arithmetic, monotonicity, unique block
  decomposition, and label-count identities for `prefixHeight`.
- `PaperLib.MeasureTheory.exists_alpernColumnDecomp`: existence of equal-mass Kakutani cylinder
  slice decompositions on countably separated finite aperiodic systems.

## References

- S. Alpern, *Generic properties of measure preserving homeomorphisms*, in *Ergodic Theory*,
  Lecture Notes in Mathematics, vol. 729, Springer, 1979, `doi:10.1007/bfb0063279`.
- S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory and
  Dynamical Systems **1** (1981), 135–143, `doi:10.1017/s0143385700009172`.
- S. Eigen and V. S. Prasad, *Multiple Rokhlin tower theorem: a simple proof*, New York J. Math.
  (1997).
- S. Alpern and V. S. Prasad, *Typical Dynamics of Volume Preserving Homeomorphisms*, Cambridge
  University Press, 2001, `doi:10.1017/cbo9780511543180`.
- D. J. Rudolph, *Fundamentals of Measurable Dynamics: Ergodic Theory on Lebesgue Spaces*,
  Clarendon Press, Oxford, 1990.
- C. Silva, *Invitation to Ergodic Theory*, American Mathematical Society, Providence, RI, 2008,
  `doi:10.1090/stml/042`.
* Valery V. Ryzhikov, *Slow convergences of ergodic averages*, arXiv:2211.06599 (2022) (source
  licensed under CC BY 4.0).

## Tags

ergodic theory, Alpern tower, Kakutani tower, cylinder decomposition, measure-preserving system
-/

public section

open _root_.MeasureTheory Filter Function Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

section AlpernStageInfra

private lemma measurableEmbedding_iterate {Y : Type*} [MeasurableSpace Y] {f : Y → Y}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableSet_image_iterate {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (n : ℕ)
    {B : Set Y} (hB : MeasurableSet B) : MeasurableSet ((T : Y → Y)^[n] '' B) :=
  (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB

private lemma measurableEquiv_iterate_symm_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T : Y → Y)^[n] ((T.symm : Y → Y)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm y), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T.symm : Y → Y)^[n] ((T : Y → Y)^[n] y) = y :=
  measurableEquiv_iterate_symm_apply T.symm n y

private lemma measurableEquiv_iterate_image_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (B : Set Y) :
    (T : Y → Y)^[n] '' B = (T.symm : Y → Y)^[n] ⁻¹' B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(T.symm : Y → Y)^[n] y, hy, measurableEquiv_iterate_symm_apply T n y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hz

private lemma measurePreserving_image_iterate {Y : Type*} [MeasurableSpace Y] {T : Y ≃ᵐ Y}
    {ν : Measure Y} (hT : MeasurePreserving T ν ν) {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    ν ((T : Y → Y)^[n] '' B) = ν B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

/-- Finite mod-`0` tower partition on `{0, ..., m - 1}` with tower heights `h`. -/
@[ext]
structure FiniteTowerPartition {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (μ : Measure X)
    (h : ℕ → ℕ) (m : ℕ) where
  /-- Tower base sets indexed by height label `j : ℕ`. -/
  B : ℕ → Set X
  /-- Every tower base `B j` is measurable. -/
  meas : ∀ j, MeasurableSet (B j)
  /-- Tower bases at indices `j ≥ m` are empty. -/
  empty_ge : ∀ j, m ≤ j → B j = ∅
  /-- All tower levels `T^[k] '' B j` for `j < m` and `k < h j` are pairwise disjoint. -/
  disj : ∀ j₁ < m, ∀ j₂ < m, ∀ k₁ < h j₁, ∀ k₂ < h j₂,
    (j₁ ≠ j₂ ∨ k₁ ≠ k₂) → Disjoint ((T : X → X)^[k₁] '' B j₁) ((T : X → X)^[k₂] '' B j₂)
  /-- The finite union of tower levels covers `X` modulo `μ`. -/
  cov : μ (Set.univ \ ⋃ j ∈ Finset.range m, ⋃ k ∈ Finset.range (h j),
    (T : X → X)^[k] '' B j) = 0

/-- Finite-stage tower partition on `{0, ..., m - 1}` with heights `h` and normalized shares
`a j / ∑ i < m, a i`. -/
@[ext]
structure AlpernStage {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (μ : Measure X)
    (h : ℕ → ℕ) (a : ℕ → ℝ) (m : ℕ) extends FiniteTowerPartition T μ h m where
  /-- Each tower `j < m` captures measure share `a j / ∑ i < m, a i` of `μ Set.univ`. -/
  meas_eq : ∀ j < m, (h j : ℝ≥0∞) * μ (B j) =
    ENNReal.ofReal (a j / ∑ i ∈ Finset.range m, a i) * μ Set.univ

/-- Underlying finite mod-`0` tower partition of an `AlpernStage`. -/
add_decl_doc AlpernStage.toFiniteTowerPartition

/-- Cumulative tower height over the first `t` steps of an itinerary `σ : Fin q → ℕ`. -/
@[expose] def prefixHeight (h : ℕ → ℕ) {q : ℕ} (σ : Fin q → ℕ) (t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if hr : r < q then h (σ ⟨r, hr⟩) else 0

/-- Definitional unfolding of `prefixHeight`. -/
theorem prefixHeight_def (h : ℕ → ℕ) {q : ℕ} (σ : Fin q → ℕ) (t : ℕ) :
    prefixHeight h σ t = ∑ r ∈ Finset.range t, if hr : r < q then h (σ ⟨r, hr⟩) else 0 :=
  rfl

/-- The prefix height at step `0` vanishes. -/
@[simp]
lemma prefixHeight_zero (h : ℕ → ℕ) {q : ℕ} (σ : Fin q → ℕ) :
    prefixHeight h σ 0 = 0 := by
  simp [prefixHeight]

/-- Recursive step of `prefixHeight` at block index `t < q`. -/
@[simp]
lemma prefixHeight_succ_lt (h : ℕ → ℕ) {q : ℕ} (σ : Fin q → ℕ) {t : ℕ} (ht : t < q) :
    prefixHeight h σ (t + 1) = prefixHeight h σ t + h (σ ⟨t, ht⟩) := by
  simp [prefixHeight, Finset.sum_range_succ, ht]

/-- Monotonicity of `prefixHeight` in the prefix length `t`. -/
lemma prefixHeight_mono (h : ℕ → ℕ) {q : ℕ} (σ : Fin q → ℕ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : prefixHeight h σ t₁ ≤ prefixHeight h σ t₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun _ _ _ ↦ Nat.zero_le _

/-- When every tower height satisfies `1 ≤ h j`, `prefixHeight` grows by at least `t₂ - t₁`
across `t₁ ≤ t₂ ≤ q`. -/
lemma prefixHeight_sub_ge (h : ℕ → ℕ) (hh : ∀ j, 1 ≤ h j) {q : ℕ} (σ : Fin q → ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ q) :
    t₂ - t₁ ≤ prefixHeight h σ t₂ - prefixHeight h σ t₁ := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := by omega
    simp
  | succ t₂ ih =>
    rcases eq_or_lt_of_le ht with rfl | ht'
    · simp
    · have ht2_lt : t₂ < q := lt_of_lt_of_le (Nat.lt_succ_self t₂) ht₂
      have ih' := ih (Nat.lt_succ_iff.mp ht') ht2_lt.le
      have hmono := prefixHeight_mono h σ (Nat.lt_succ_iff.mp ht')
      rw [prefixHeight_succ_lt h σ ht2_lt]
      have hh_pos := hh (σ ⟨t₂, ht2_lt⟩)
      omega

/-- Every height `r < prefixHeight h σ q` decomposes uniquely as `prefixHeight h σ p.1 + p.2`
with block index `p.1 < q` and offset `p.2 < h (σ ⟨p.1, hp⟩)`. -/
lemma exists_unique_block_of_lt_prefixHeight (h : ℕ → ℕ)
    {q : ℕ} (σ : Fin q → ℕ) {r : ℕ} (hr : r < prefixHeight h σ q) :
    ∃! p : ℕ × ℕ, ∃ hp : p.1 < q,
      p.2 < h (σ ⟨p.1, hp⟩) ∧ prefixHeight h σ p.1 + p.2 = r := by
  have hex : ∃ t : ℕ, t < q ∧ r < prefixHeight h σ (t + 1) := by
    by_contra hnot
    push Not at hnot
    have hle : ∀ t ≤ q, prefixHeight h σ t ≤ r := fun t ↦ by
      induction t with
      | zero => simp
      | succ t _ => exact fun ht ↦ hnot t ht
    exact hr.not_ge (hle q le_rfl)
  set t₀ := Nat.find hex
  have ht₀_spec : t₀ < q ∧ r < prefixHeight h σ (t₀ + 1) := Nat.find_spec hex
  have ht₀_lt : t₀ < q := ht₀_spec.1
  have hr_lt : r < prefixHeight h σ (t₀ + 1) := ht₀_spec.2
  have hr_ge : prefixHeight h σ t₀ ≤ r := by
    rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
    · rw [h0, prefixHeight_zero]
      exact Nat.zero_le r
    · set t := t₀ - 1
      have ht_eq : t + 1 = t₀ := Nat.sub_add_cancel hpos
      by_contra hlt
      have hmin : ¬ (t < q ∧ r < prefixHeight h σ (t + 1)) :=
        Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
      exact hmin ⟨by omega, lt_of_not_ge fun hge ↦ hlt (ht_eq ▸ hge)⟩
  rw [prefixHeight_succ_lt h σ ht₀_lt] at hr_lt
  refine ⟨⟨t₀, r - prefixHeight h σ t₀⟩, ⟨ht₀_lt, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  rintro ⟨t₁, s₁⟩ ⟨ht₁, hs₁, hsum₁⟩
  dsimp only at ht₁ hs₁ hsum₁
  rcases lt_trichotomy t₁ t₀ with hlt | rfl | hgt
  · have h1 : prefixHeight h σ (t₁ + 1) ≤ prefixHeight h σ t₀ :=
      prefixHeight_mono h σ (Nat.succ_le_of_lt hlt)
    rw [prefixHeight_succ_lt h σ ht₁] at h1
    have hlt_r : r < prefixHeight h σ t₀ :=
      lt_of_lt_of_le (hsum₁ ▸ Nat.add_lt_add_left hs₁ _) h1
    exact (lt_of_lt_of_le hlt_r hr_ge).false.elim
  · obtain rfl : s₁ = r - prefixHeight h σ t₀ := by omega
    rfl
  · have h1 : prefixHeight h σ (t₀ + 1) ≤ prefixHeight h σ t₁ :=
      prefixHeight_mono h σ (Nat.succ_le_of_lt hgt)
    rw [prefixHeight_succ_lt h σ ht₀_lt] at h1
    have hlt_r : r < prefixHeight h σ t₁ := lt_of_lt_of_le hr_lt h1
    exact (lt_of_lt_of_le hlt_r (hsum₁ ▸ Nat.le_add_right _ _)).false.elim

/-- Total column height `prefixHeight h (fun t ↦ (σ t).1) q` expressed by grouping occurrences
of each block label `j < m`. -/
lemma prefixHeight_eq_sum_filter {h : ℕ → ℕ} {m q : ℕ} (σ : Fin q → Fin m) :
    prefixHeight h (fun t ↦ (σ t).val) q =
      ∑ j ∈ Finset.range m, ((Finset.univ.filter fun t : Fin q ↦ (σ t).val = j).card * h j) := by
  let f : ℕ → ℕ := fun r ↦ if hr : r < q then h (σ ⟨r, hr⟩).val else 0
  have h1 : prefixHeight h (fun t ↦ (σ t).val) q = ∑ t : Fin q, h (σ t).val := by
    rw [prefixHeight_def, ← Fin.sum_univ_eq_sum_range f q]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [f, t.isLt]
  have hpart : (Finset.univ : Finset (Fin q)) =
      (Finset.range m).biUnion fun j ↦ Finset.univ.filter fun t : Fin q ↦ (σ t).val = j := by
    ext t
    simp
  conv_lhs => rw [h1, hpart]
  rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
    hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]]
  simp only [Finset.sum_const, smul_eq_mul]

/-- Equal-mass Kakutani cylinder slice decomposition of a `FiniteTowerPartition` with minimum
return length `Q` and `Bsp` equal slices per cylinder. -/
@[ext]
structure AlpernColumnDecomp {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (μ : Measure X)
    (h : ℕ → ℕ) (m Q Bsp : ℕ) (cur : FiniteTowerPartition T μ h m) where
  /-- Ambient cylinder base for each return-length and block-itinerary pair `u`. -/
  Aamb : (Σ q : ℕ, Fin q → Fin m) → Set X
  /-- Partition of each ambient cylinder base `Aamb u` into `Bsp` equal-measure slices. -/
  As : (Σ q : ℕ, Fin q → Fin m) → Fin Bsp → Set X
  /-- Every ambient cylinder base `Aamb u` is measurable. -/
  Aamb_m : ∀ u, MeasurableSet (Aamb u)
  /-- Every slice `As u b` is measurable. -/
  As_m : ∀ u b, MeasurableSet (As u b)
  /-- Slices `As u b` of a cylinder `u` are pairwise disjoint across `b : Fin Bsp`. -/
  As_disj : ∀ u, Pairwise (Disjoint on As u)
  /-- Slices `As u b` cover the ambient cylinder base `Aamb u`. -/
  As_union : ∀ u, (⋃ b, As u b) = Aamb u
  /-- Each slice `As u b` carries `1 / Bsp` of the measure of `Aamb u`. -/
  As_meas : ∀ u b, (Bsp : ℝ≥0∞) * μ (As u b) = μ (Aamb u)
  /-- Every nonempty ambient cylinder base has block-itinerary length at least `Q`. -/
  Aamb_ge_Q : ∀ {u}, (Aamb u).Nonempty → Q ≤ u.1
  /-- The start of the `t`-th block of column `u` lies inside `cur.B (u.2 t).1`. -/
  col_cell_sub : ∀ u (t : Fin u.1),
    (T : X → X)^[prefixHeight h (fun r ↦ (u.2 r).val) t.val] '' Aamb u ⊆ cur.B (u.2 t).val
  /-- All column cells `T^[r] '' Aamb u` (`0 ≤ r < Hcol u`) are pairwise disjoint. -/
  col_disj : ∀ u₁ u₂,
    ∀ r₁ < prefixHeight h (fun r ↦ (u₁.2 r).val) u₁.1,
    ∀ r₂ < prefixHeight h (fun r ↦ (u₂.2 r).val) u₂.1,
    (u₁ ≠ u₂ ∨ r₁ ≠ r₂) →
    Disjoint ((T : X → X)^[r₁] '' Aamb u₁) ((T : X → X)^[r₂] '' Aamb u₂)
  /-- Decomposing each base `cur.B j` (`j < m`) across block occurrences in columns `u`. -/
  curB_eq_tsum : ∀ j < m, μ (cur.B j) =
    ∑' u : Σ q : ℕ, Fin q → Fin m,
      ((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) * μ (Aamb u)
  /-- Total measure identity `∑' u, Hcol u * μ (Aamb u) = μ Set.univ`. -/
  tsum_Hcol :
    ∑' u : Σ q : ℕ, Fin q → Fin m,
      (prefixHeight h (fun r ↦ (u.2 r).val) u.1 : ℝ≥0∞) * μ (Aamb u) = μ Set.univ
  /-- Total measure of all ambient cylinder bases is at most `μ Set.univ / Q`. -/
  tsum_Aamb_le :
    ∑' u : Σ q : ℕ, Fin q → Fin m, μ (Aamb u) ≤ μ Set.univ / (Q : ℝ≥0∞)

/-- Construct an `AlpernColumnDecomp` of `cur` with minimum return length `Q ≥ 1` and `Bsp ≥ 1`
equal-measure slices per Kakutani cylinder. -/
theorem exists_alpernColumnDecomp {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    (h : ℕ → ℕ) (hh : ∀ j, 1 ≤ h j) (m : ℕ)
    (cur : FiniteTowerPartition T μ h m) (Q Bsp : ℕ) (hQ_pos : 1 ≤ Q) (hBsp_pos : 0 < Bsp) :
    Nonempty (AlpernColumnDecomp T μ h m Q Bsp cur) := by
  classical
  have : IsAtomless μ := IsAperiodic.isAtomless hT
  let Nextra : Set X := Set.univ \ ⋃ j ∈ Finset.range m, ⋃ k ∈ Finset.range (h j),
    (T : X → X)^[k] '' cur.B j
  have hNextra_m : MeasurableSet Nextra := MeasurableSet.univ.diff
    (Finset.measurableSet_biUnion (Finset.range m) fun j _ ↦
      Finset.measurableSet_biUnion (Finset.range (h j)) fun k _ ↦
        measurableSet_image_iterate T k (cur.meas j))
  let D : Set X := ⋃ j ∈ Finset.range m, cur.B j
  have hDm : MeasurableSet D := Finset.measurableSet_biUnion (Finset.range m) fun j _ ↦ cur.meas j
  have hDexh : IsExhaustiveSet T μ D := by
    rw [isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT]
    refine ⟨hDm, measure_mono_null (s := Set.univ \ orbitSaturation T D) (t := Nextra)
      (fun x hx ↦ ?_) cur.cov⟩
    refine ⟨Set.mem_univ x, fun hxU ↦ hx.2 ?_⟩
    rw [mem_iUnion₂] at hxU
    rcases hxU with ⟨j, hj, hyk⟩
    rw [mem_iUnion₂] at hyk
    rcases hyk with ⟨k, _, b, hb, rfl⟩
    exact mem_orbitSaturation_iff.mpr (Or.inr ⟨k, by
      simp only [measurableEquiv_symm_iterate_apply]
      exact mem_iUnion₂.mpr ⟨j, hj, hb⟩⟩)
  obtain ⟨D₀, hD₀m, S, hD₀_sub, hD₀_disj, hD_diff, _, hSmp, _, hSspec⟩ :=
    exists_inducedMeasurableEquiv_of_exhaustive hT hDm hDexh hNextra_m cur.cov
  have hidx_uniq : ∀ x ∈ D₀, ∃! j : ℕ, j < m ∧ x ∈ cur.B j := by
    intro x hx
    rcases mem_iUnion₂.mp (hD₀_sub hx) with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    refine ⟨j, ⟨hj, hxj⟩, fun j' ⟨hj', hxj'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (cur.disj j hj j' hj' 0 (hh j) 0 (hh j') (Or.inl (Ne.symm hne)))
      (by simpa using hxj) (by simpa using hxj')
  let idx : X → ℕ := fun x ↦ if hx : ∃ j : ℕ, j < m ∧ x ∈ cur.B j then Nat.find hx else 0
  have hidx_spec : ∀ x ∈ D₀, idx x < m ∧ x ∈ cur.B (idx x) := fun x hx ↦ by
    obtain ⟨j, hj, _⟩ := hidx_uniq x hx
    have hex : ∃ j : ℕ, j < m ∧ x ∈ cur.B j := ⟨j, hj⟩
    simpa [idx, hex] using Nat.find_spec hex
  have hidx_eq : ∀ {x : X} {j : ℕ}, x ∈ D₀ → j < m → x ∈ cur.B j → idx x = j := by
    intro x j hx hjm hxj
    obtain ⟨_, _, huniq⟩ := hidx_uniq x hx
    exact (huniq (idx x) (hidx_spec x hx)).trans (huniq j ⟨hjm, hxj⟩).symm
  have hS_step : ∀ x : D₀, (S x).val = (T : X → X)^[h (idx x.val)] x.val := by
    intro x
    obtain ⟨hjm, hxj⟩ := hidx_spec x.val x.property
    obtain ⟨hn1, _, hnD, hnmin⟩ := hSspec x
    set n := (firstReturnTime T D x.val).toNat
    have hn_eq : n = h (idx x.val) := by
      rcases lt_trichotomy n (h (idx x.val)) with hlt | heq | hgt
      · exfalso
        have hxS_D : (S x).val ∈ D := hD₀_sub (S x).property
        rw [hnD] at hxS_D
        rcases mem_iUnion₂.mp hxS_D with ⟨j', hj', hmem'⟩
        rw [Finset.mem_range] at hj'
        exact Set.disjoint_left.mp (cur.disj (idx x.val) hjm j' hj' n hlt 0 (hh j')
          (Or.inr (by omega))) ⟨x.val, hxj, rfl⟩ (by simpa using hmem')
      · exact heq
      · exfalso
        have hnot_in : (T : X → X)^[h (idx x.val)] x.val ∉ D :=
            hnmin (h (idx x.val)) (hh (idx x.val)) hgt
        have hnot_sat : (T : X → X)^[h (idx x.val)] x.val ∉ orbitSaturation T Nextra := by
          rw [mem_orbitSaturation_iff]
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          · rw [← iterate_add_apply] at hk
            exact Set.disjoint_left.mp hD₀_disj x.property
              (mem_orbitSaturation_iff.mpr (Or.inl ⟨k + h (idx x.val), hk⟩))
          · exact Set.disjoint_left.mp hD₀_disj x.property (mem_orbitSaturation_iff.mpr <| by
              rcases le_or_gt k (h (idx x.val)) with hle | hgt'
              · refine Or.inl ⟨h (idx x.val) - k, ?_⟩
                have hsub : h (idx x.val) = k + (h (idx x.val) - k) :=
                    (Nat.add_sub_cancel' hle).symm
                conv_rhs at hk => rw [hsub, iterate_add_apply, measurableEquiv_symm_iterate_apply]
                exact hk
              · refine Or.inr ⟨k - h (idx x.val), ?_⟩
                have hsub : k = (k - h (idx x.val)) + h (idx x.val) :=
                  (Nat.sub_add_cancel hgt'.le).symm
                rw [hsub, iterate_add_apply, measurableEquiv_symm_iterate_apply] at hk
                exact hk)
        have hin_cov : (T : X → X)^[h (idx x.val)] x.val ∈
            ⋃ j' ∈ Finset.range m, ⋃ k' ∈ Finset.range (h j'), (T : X → X)^[k'] '' cur.B j' := by
          by_contra hnot
          exact hnot_sat (subset_orbitSaturation T Nextra ⟨Set.mem_univ _, hnot⟩)
        rcases mem_iUnion₂.mp hin_cov with ⟨j', hj', rest⟩
        rcases mem_iUnion₂.mp rest with ⟨k', hk', y', hy', hy_eq⟩
        rw [Finset.mem_range] at hj' hk'
        rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
        · exact hnot_in (mem_iUnion₂.mpr ⟨j', Finset.mem_range.mpr hj', by simpa using hy_eq ▸ hy'⟩)
        · have hh1 := hh (idx x.val)
          have hprev : (T : X → X)^[h (idx x.val) - 1] x.val = (T : X → X)^[k' - 1] y' := by
            apply T.injective
            have h1 : (T : X → X)^[h (idx x.val)] x.val = T ((T : X →
                X)^[h (idx x.val) - 1] x.val) := by
              conv_lhs => rw [← Nat.sub_add_cancel hh1, iterate_succ_apply']
            have h2 : (T : X → X)^[k'] y' = T ((T : X → X)^[k' - 1] y') := by
              conv_lhs => rw [← Nat.sub_add_cancel hk'_pos, iterate_succ_apply']
            exact h1.symm.trans (hy_eq.symm.trans h2)
          have hcond : idx x.val ≠ j' ∨ h (idx x.val) - 1 ≠ k' - 1 := by
            by_cases hj_eq : idx x.val = j'
            · refine Or.inr ?_
              have hk_lt : k' < h (idx x.val) := hj_eq ▸ hk'
              omega
            · exact Or.inl hj_eq
          have hdisj := cur.disj (idx x.val) hjm j' hj' (h (idx x.val) - 1)
            (Nat.sub_lt hh1 Nat.zero_lt_one) (k' - 1) (by omega) hcond
          exact Set.disjoint_left.mp hdisj ⟨x.val, hxj, rfl⟩ ⟨y', hy', hprev.symm⟩
    rw [← hn_eq]
    exact (hSspec x).2.2.1
  let μ₀ : Measure D₀ := μ.comap (Subtype.val : D₀ → X)
  have hemb : MeasurableEmbedding (Subtype.val : D₀ → X) := MeasurableEmbedding.subtypeVal hD₀m
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_val]
    exact measure_lt_top μ D₀⟩
  have hcsD₀ : MeasurableSpace.CountablySeparated D₀ := MeasurableSpace.Subtype.countablySeparated
  obtain ⟨E₀, hE₀_exh, hE₀_ret⟩ := hSmp.exists_isExhaustiveSet_le_firstReturnTime Q
  let ι := Σ q : ℕ, Fin q → Fin m
  let Abase : ι → Set D₀ := fun ⟨q, σ⟩ ↦
    {x : D₀ | x ∈ E₀ ∧ firstReturnTime S E₀ x = (q : ℕ∞) ∧
      ∀ t : Fin q, idx ((S : D₀ → D₀)^[t.val] x).val = (σ t).val}
  have hidx_meas : Measurable (fun x : D₀ ↦ idx x.val) := by
    intro s _
    have heq : (fun x : D₀ ↦ idx x.val) ⁻¹' s =
        ⋃ j : ℕ, ⋃ (_ : j ∈ s ∧ j < m), (Subtype.val : D₀ → X) ⁻¹' cur.B j := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop]
      refine ⟨fun hxs ↦ ⟨idx x.val, ⟨hxs, (hidx_spec x.val x.property).1⟩,
          (hidx_spec x.val x.property).2⟩, ?_⟩
      rintro ⟨j, ⟨hjs, hjm⟩, hxj⟩
      rwa [hidx_eq x.property hjm hxj]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurable_subtypeVal (cur.meas j)
  have hAbase_m : ∀ u : ι, MeasurableSet (Abase u) := by
    rintro ⟨q, σ⟩
    have h1 : MeasurableSet (E₀ ∩ firstReturnTime S E₀ ⁻¹' {(q : ℕ∞)}) :=
      MeasurableSet.inter hE₀_exh.1 (measurable_firstReturnTime S.measurable hE₀_exh.1
        (measurableSet_singleton (q : ℕ∞)))
    have h2 : MeasurableSet {x : D₀ | ∀ t : Fin q, idx ((S : D₀ →
        D₀)^[t.val] x).val = (σ t).val} := by
      have heq : {x : D₀ | ∀ t : Fin q, idx ((S : D₀ → D₀)^[t.val] x).val = (σ t).val} =
          ⋂ t : Fin q, (fun x : D₀ ↦ idx ((S : D₀ → D₀)^[t.val] x).val) ⁻¹' {(σ t).val} := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun t ↦ (hidx_meas.comp (S.measurable.iterate t.val))
        (measurableSet_singleton _)
    have heq_ab : Abase ⟨q, σ⟩ =
        (E₀ ∩ firstReturnTime S E₀ ⁻¹' {(q : ℕ∞)}) ∩
          {x : D₀ | ∀ t : Fin q, idx ((S : D₀ → D₀)^[t.val] x).val = (σ t).val} := by
      dsimp only [Abase]
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      tauto
    rw [heq_ab]
    exact MeasurableSet.inter h1 h2
  have hAbase_ge_Q : ∀ {u : ι}, (Abase u).Nonempty → Q ≤ u.1 := by
    rintro ⟨q, σ⟩ ⟨x, hxE, hxret, _⟩
    have h1 : (Q : ℕ∞) ≤ firstReturnTime S E₀ x := hE₀_ret x hxE
    rw [hxret] at h1
    exact Nat.cast_le.mp h1
  let Aamb : ι → Set X := fun u ↦ (Subtype.val : D₀ → X) '' Abase u
  have hAamb_m : ∀ u : ι, MeasurableSet (Aamb u) := fun u ↦
    hemb.measurableSet_image.mpr (hAbase_m u)
  have hAamb_ge_Q : ∀ {u : ι}, (Aamb u).Nonempty → Q ≤ u.1 := by
    rintro u ⟨_, x, hx, rfl⟩
    exact hAbase_ge_Q ⟨x, hx⟩
  have hμ_Aamb : ∀ u : ι, μ (Aamb u) = μ₀ (Abase u) := fun u ↦ by
    dsimp only [μ₀, Aamb]
    exact (hemb.comap_apply μ (Abase u)).symm
  let σNat : ∀ u : ι, Fin u.1 → ℕ := fun u t ↦ (u.2 t).val
  let Hcol : ι → ℕ := fun u ↦ prefixHeight h (σNat u) u.1
  have hS_prefix : ∀ (u : ι) (x : D₀), x ∈ Abase u →
      ∀ (t : ℕ) (ht : t ≤ u.1),
        ((S : D₀ → D₀)^[t] x).val = (T : X → X)^[prefixHeight h (σNat u) t] x.val := by
    rintro ⟨q, σ⟩ x ⟨_, _, hσ⟩ t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < q := lt_of_lt_of_le (Nat.lt_succ_self t) ht
      rw [iterate_succ_apply', hS_step ((S : D₀ → D₀)^[t] x), hσ ⟨t, ht_lt⟩,
        ih ht_lt.le, ← iterate_add_apply, add_comm, prefixHeight_succ_lt h (σNat ⟨q, σ⟩) ht_lt]
  have hcol_cell_eq : ∀ (u : ι) (t : ℕ) (ht : t < u.1),
      (T : X → X)^[prefixHeight h (σNat u) t] '' Aamb u =
        (Subtype.val : D₀ → X) '' ((S : D₀ → D₀)^[t] '' Abase u) := by
    intro u t ht
    ext y
    simp only [Aamb, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(S : D₀ → D₀)^[t] x, ⟨x, hx, rfl⟩, hS_prefix u x hx t ht.le⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, (hS_prefix u x hx t ht.le).symm⟩
  have hcol_cell_sub : ∀ (u : ι) (t : Fin u.1),
      (T : X → X)^[prefixHeight h (σNat u) t.val] '' Aamb u ⊆ cur.B (u.2 t).val := by
    intro u t y hy
    rw [hcol_cell_eq u t.val t.isLt] at hy
    rcases hy with ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    rw [← hx.2.2 t]
    exact (hidx_spec _ ((S : D₀ → D₀)^[t.val] x).property).2
  have hcol_disj : ∀ u₁ u₂ : ι, ∀ r₁ < Hcol u₁, ∀ r₂ < Hcol u₂,
      (u₁ ≠ u₂ ∨ r₁ ≠ r₂) →
      Disjoint ((T : X → X)^[r₁] '' Aamb u₁) ((T : X → X)^[r₂] '' Aamb u₂) := by
    intro u₁ u₂ r₁ hr₁ r₂ hr₂ hne
    obtain ⟨⟨t₁, s₁⟩, ⟨ht₁, hs₁, hsum₁⟩, _⟩ :=
      exists_unique_block_of_lt_prefixHeight h (σNat u₁) hr₁
    obtain ⟨⟨t₂, s₂⟩, ⟨ht₂, hs₂, hsum₂⟩, _⟩ :=
      exists_unique_block_of_lt_prefixHeight h (σNat u₂) hr₂
    dsimp only at ht₁ hs₁ hsum₁ ht₂ hs₂ hsum₂
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hy₁' : y ∈ (T : X → X)^[s₁] ''
        ((T : X → X)^[prefixHeight h (σNat u₁) t₁] '' Aamb u₁) := by
      rw [← image_comp, ← iterate_add, add_comm s₁, hsum₁]
      exact hy₁
    have hy₂' : y ∈ (T : X → X)^[s₂] ''
        ((T : X → X)^[prefixHeight h (σNat u₂) t₂] '' Aamb u₂) := by
      rw [← image_comp, ← iterate_add, add_comm s₂, hsum₂]
      exact hy₂
    rw [hcol_cell_eq u₁ t₁ ht₁] at hy₁'
    rw [hcol_cell_eq u₂ t₂ ht₂] at hy₂'
    rcases hy₁' with ⟨z₁, ⟨w₁, hw₁, rfl⟩, hy₁_eq⟩
    rcases hy₂' with ⟨z₂, ⟨w₂, hw₂, rfl⟩, hy₂_eq⟩
    have hj₁ : (u₁.2 ⟨t₁, ht₁⟩).val < m := (u₁.2 ⟨t₁, ht₁⟩).isLt
    have hj₂ : (u₂.2 ⟨t₂, ht₂⟩).val < m := (u₂.2 ⟨t₂, ht₂⟩).isLt
    have hw₁_B : w₁.val ∈ cur.B (u₁.2 ⟨t₁, ht₁⟩).val := by
      rcases hw₁ with ⟨x₁, hx₁, rfl⟩
      have hidx1 : idx ((S : D₀ → D₀)^[t₁] x₁).val = (u₁.2 ⟨t₁, ht₁⟩).val := hx₁.2.2 ⟨t₁, ht₁⟩
      rw [← hidx1]
      exact (hidx_spec _ ((S : D₀ → D₀)^[t₁] x₁).property).2
    have hw₂_B : w₂.val ∈ cur.B (u₂.2 ⟨t₂, ht₂⟩).val := by
      rcases hw₂ with ⟨x₂, hx₂, rfl⟩
      have hidx2 : idx ((S : D₀ → D₀)^[t₂] x₂).val = (u₂.2 ⟨t₂, ht₂⟩).val := hx₂.2.2 ⟨t₂, ht₂⟩
      rw [← hidx2]
      exact (hidx_spec _ ((S : D₀ → D₀)^[t₂] x₂).property).2
    have hs12 : s₁ = s₂ := by
      by_contra hsne
      exact Set.disjoint_left.mp (cur.disj _ hj₁ _ hj₂ s₁ hs₁ s₂ hs₂ (Or.inr hsne))
        ⟨w₁.val, hw₁_B, hy₁_eq⟩ ⟨w₂.val, hw₂_B, hy₂_eq⟩
    subst hs12
    have hw12 : w₁ = w₂ := Subtype.ext ((T.injective.iterate s₁) (hy₁_eq.trans hy₂_eq.symm))
    subst hw12
    rcases hw₁ with ⟨x₁, hx₁, hx₁_eq⟩
    rcases hw₂ with ⟨x₂, hx₂, hx₂_eq⟩
    have hx₁_ret : x₁ ∈ returnTimeSlice S E₀ u₁.1 := ⟨hx₁.1, hx₁.2.1⟩
    have hx₂_ret : x₂ ∈ returnTimeSlice S E₀ u₂.1 := ⟨hx₂.1, hx₂.2.1⟩
    have hq12 : u₁.1 = u₂.1 := by
      by_contra hqne
      have hp_ne : (⟨u₁.1, ⟨t₁, ht₁⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₂.1, ⟨t₂, ht₂⟩⟩ := fun hEq ↦
        hqne (congrArg (Sigma.fst : (Σ l : ℕ, Fin l) → ℕ) hEq)
      exact Set.disjoint_left.mp (pairwise_disjoint_kakutaniTower S.injective E₀ hp_ne)
        ⟨x₁, hx₁_ret, hx₁_eq⟩ ⟨x₂, hx₂_ret, hx₂_eq⟩
    rcases u₁ with ⟨q₁, σ₁⟩
    rcases u₂ with ⟨q₂, σ₂⟩
    dsimp only at hq12
    subst hq12
    have ht12 : t₁ = t₂ := by
      by_contra htne
      have hp_ne : (⟨q₁, ⟨t₁, ht₁⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨q₁, ⟨t₂, ht₂⟩⟩ := fun hEq ↦ htne <| by
        have hval := congrArg (fun p : Σ l : ℕ, Fin l ↦ p.2.val) hEq
        simpa using hval
      exact Set.disjoint_left.mp (pairwise_disjoint_kakutaniTower S.injective E₀ hp_ne)
        ⟨x₁, hx₁_ret, hx₁_eq⟩ ⟨x₂, hx₂_ret, hx₂_eq⟩
    subst ht12
    have hx12 : x₁ = x₂ := (S.injective.iterate t₁) (hx₁_eq.trans hx₂_eq.symm)
    subst hx12
    have hσ12 : σ₁ = σ₂ := funext fun t ↦ Fin.ext ((hx₁.2.2 t).symm.trans (hx₂.2.2 t))
    subst hσ12
    rcases hne with hne | hne
    · exact hne rfl
    · exact hne (hsum₁.symm.trans hsum₂)
  have hcurB_eq_tsum : ∀ j < m, μ (cur.B j) =
      ∑' u : ι, ((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) *
        μ (Aamb u) := by
    intro j hj
    let Bj₀ : Set D₀ := (Subtype.val : D₀ → X) ⁻¹' cur.B j
    have hBj₀_m : MeasurableSet Bj₀ := measurable_subtypeVal (cur.meas j)
    have hBj₀_eq : μ₀ Bj₀ = μ (cur.B j) := by
      rw [hemb.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_val]
      have hdiff0 : μ (cur.B j \ (cur.B j ∩ D₀)) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_)
          (measure_mono_null (Set.sdiff_subset_sdiff_left
            (subset_biUnion_of_mem (Finset.mem_range.mpr hj))) hD_diff)
        rcases hx with ⟨hxB, hnot⟩
        exact ⟨hxB, fun hxD₀ ↦ hnot ⟨hxB, hxD₀⟩⟩
      have hsub : cur.B j ∩ D₀ ⊆ cur.B j := Set.inter_subset_left
      have hsp := measure_sdiff hsub (cur.meas j |>.inter hD₀m).nullMeasurableSet
        (measure_ne_top μ _)
      rw [hdiff0] at hsp
      exact le_antisymm (measure_mono hsub) (tsub_eq_zero_iff_le.mp hsp.symm)
    have hBj₀_cov : μ₀ (Bj₀ \ ⋃ u : ι, ⋃ t ∈ Finset.range u.1,
        (Bj₀ ∩ (S : D₀ → D₀)^[t] '' Abase u)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (hSmp.measure_compl_iUnion_kakutaniTower_eq_zero hE₀_exh)
      rcases hx with ⟨hxB, hnot⟩
      refine ⟨mem_univ x, fun hK ↦ hnot ?_⟩
      rcases mem_iUnion.mp hK with ⟨⟨q, ⟨t, ht⟩⟩, y, hyE, rfl⟩
      let σ : Fin q → Fin m := fun i ↦
        ⟨idx ((S : D₀ → D₀)^[i.val] y).val, (hidx_spec _ ((S : D₀ → D₀)^[i.val] y).property).1⟩
      refine mem_iUnion.mpr ⟨⟨q, σ⟩, mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht,
        hxB, y, ⟨hyE.1, hyE.2, fun i ↦ rfl⟩, rfl⟩⟩
    have hAbase_sub_ret : ∀ u : ι, Abase u ⊆ returnTimeSlice S E₀ u.1 := fun u x hx ↦
      ⟨hx.1, hx.2.1⟩
    have hBj₀_disj : Pairwise (Disjoint on fun p : Σ u : ι, Fin u.1 ↦
        Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) := by
      rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ hne
      refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
      by_cases hq : u₁.1 = u₂.1
      · by_cases ht : t₁.val = t₂.val
        · rcases u₁ with ⟨q₁, σ₁⟩; rcases u₂ with ⟨q₂, σ₂⟩
          dsimp only at hq ht
          subst hq
          obtain rfl : t₁ = t₂ := Fin.ext ht
          have hσne : σ₁ ≠ σ₂ := fun hEq ↦ hne (by subst hEq; rfl)
          refine Set.disjoint_image_of_injective (S.injective.iterate t₁.val) ?_
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          exact hσne (funext fun i ↦ Fin.ext ((hx₁.2.2 i).symm.trans (hx₂.2.2 i)))
        · have hp_ne : (⟨u₁.1, t₁⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₂.1, t₂⟩ := fun hEq ↦ ht <| by
            have hval := congrArg (fun p : Σ l : ℕ, Fin l ↦ p.2.val) hEq
            simpa using hval
          exact (pairwise_disjoint_kakutaniTower S.injective E₀ hp_ne).mono
            (Set.image_mono (hAbase_sub_ret u₁)) (Set.image_mono (hAbase_sub_ret u₂))
      · have hp_ne : (⟨u₁.1, t₁⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₂.1, t₂⟩ := fun hEq ↦
          hq (congrArg (Sigma.fst : (Σ l : ℕ, Fin l) → ℕ) hEq)
        exact (pairwise_disjoint_kakutaniTower S.injective E₀ hp_ne).mono
          (Set.image_mono (hAbase_sub_ret u₁)) (Set.image_mono (hAbase_sub_ret u₂))
    have hBj₀_meas_cell : ∀ p : Σ u : ι, Fin u.1,
        MeasurableSet (Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) := fun p ↦
      hBj₀_m.inter (measurableSet_image_iterate S p.2.val (hAbase_m p.1))
    have hUnion_eq : (⋃ p : Σ u : ι, Fin u.1, Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) =
        ⋃ u : ι, ⋃ t ∈ Finset.range u.1, (Bj₀ ∩ (S : D₀ → D₀)^[t] '' Abase u) := by
      ext x
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨⟨u, ⟨t, ht⟩⟩, hx⟩ ↦ ⟨u, t, ht, hx⟩, fun ⟨u, t, ht, hx⟩ ↦ ⟨⟨u, ⟨t, ht⟩⟩, hx⟩⟩
    have hμ₀_Bj₀ : μ₀ Bj₀ = ∑' p : Σ u : ι, Fin u.1,
        μ₀ (Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) := by
      have hsub : (⋃ p : Σ u : ι, Fin u.1, Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) ⊆ Bj₀ :=
        iUnion_subset fun _ ↦ Set.inter_subset_left
      have hum : MeasurableSet (⋃ p : Σ u : ι, Fin u.1,
          Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) := MeasurableSet.iUnion hBj₀_meas_cell
      have hsp := measure_sdiff hsub hum.nullMeasurableSet (measure_ne_top μ₀ _)
      simp_rw [hUnion_eq, hBj₀_cov] at hsp
      rw [← hUnion_eq] at hsp
      have heq : μ₀ Bj₀ = μ₀ (⋃ p : Σ u : ι, Fin u.1,
          Bj₀ ∩ (S : D₀ → D₀)^[p.2.val] '' Abase p.1) :=
        le_antisymm (tsub_eq_zero_iff_le.mp hsp.symm) (measure_mono hsub)
      exact heq.trans (measure_iUnion hBj₀_disj hBj₀_meas_cell)
    rw [← hBj₀_eq, hμ₀_Bj₀, tsum_sigma']
    refine tsum_congr fun u ↦ ?_
    rw [tsum_fintype]
    have hterm : ∀ t : Fin u.1, μ₀ (Bj₀ ∩ (S : D₀ → D₀)^[t.val] '' Abase u) =
        if (u.2 t).val = j then μ (Aamb u) else 0 := fun t ↦ by
      by_cases htj : (u.2 t).val = j
      · simp only [htj, ↓reduceIte]
        have hsub : (S : D₀ → D₀)^[t.val] '' Abase u ⊆ Bj₀ := by
          rintro _ ⟨x, hx, rfl⟩
          change ((S : D₀ → D₀)^[t.val] x).val ∈ cur.B j
          rw [← htj, ← hx.2.2 t]
          exact (hidx_spec _ ((S : D₀ → D₀)^[t.val] x).property).2
        rw [Set.inter_eq_right.mpr hsub, measurePreserving_image_iterate hSmp (hAbase_m u) t.val,
          hμ_Aamb]
      · simp only [htj, ↓reduceIte]
        have hdisj : Disjoint Bj₀ ((S : D₀ → D₀)^[t.val] '' Abase u) := by
          rw [Set.disjoint_left]
          rintro _ hxB ⟨x, hx, rfl⟩
          have h1 : idx ((S : D₀ → D₀)^[t.val] x).val = (u.2 t).val := hx.2.2 t
          have h2 : idx ((S : D₀ → D₀)^[t.val] x).val = j :=
            hidx_eq ((S : D₀ → D₀)^[t.val] x).property hj hxB
          exact htj (h1.symm.trans h2)
        rw [hdisj.inter_eq, measure_empty]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have htsum_Hcol : ∑' u : ι, (Hcol u : ℝ≥0∞) * μ (Aamb u) = μ Set.univ := by
    have hH_eq : ∀ u : ι, (Hcol u : ℝ≥0∞) * μ (Aamb u) = ∑ j ∈ Finset.range m,
        ((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) *
          ((h j : ℝ≥0∞) * μ (Aamb u)) := fun u ↦ by
      dsimp [Hcol]
      rw [prefixHeight_eq_sum_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hH_eq]
    have htsum_range : ∀ (k : ℕ) (f : ι → ℕ → ℝ≥0∞),
        (∑' u : ι, ∑ j ∈ Finset.range k, f u j) = ∑ j ∈ Finset.range k, ∑' u : ι, f u j := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih => simp_rw [Finset.sum_range_succ, tsum_add, ih]
    rw [htsum_range]
    have hsum_j : ∑ j ∈ Finset.range m, ∑' u : ι,
        ((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) *
          ((h j : ℝ≥0∞) * μ (Aamb u)) =
        ∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (cur.B j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcomm : ∀ u : ι,
          ((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) *
            ((h j : ℝ≥0∞) * μ (Aamb u)) =
          (h j : ℝ≥0∞) * (((Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card : ℝ≥0∞) *
            μ (Aamb u)) := fun u ↦ by ring
      simp_rw [hcomm, ENNReal.tsum_mul_left, ← hcurB_eq_tsum j (Finset.mem_range.mp hj)]
    rw [hsum_j]
    have hU_meas : MeasurableSet
        (⋃ j ∈ Finset.range m, ⋃ k ∈ Finset.range (h j), (T : X → X)^[k] '' cur.B j) :=
      Finset.measurableSet_biUnion (Finset.range m) fun j _ ↦
        Finset.measurableSet_biUnion (Finset.range (h j)) fun k _ ↦
          measurableSet_image_iterate T k (cur.meas j)
    have huniv_eq : μ Set.univ =
        μ (⋃ j ∈ Finset.range m, ⋃ k ∈ Finset.range (h j), (T : X → X)^[k] '' cur.B j) := by
      have hsp := measure_sdiff (subset_univ _) hU_meas.nullMeasurableSet (measure_ne_top μ _)
      rw [cur.cov] at hsp
      exact le_antisymm (tsub_eq_zero_iff_le.mp hsp.symm) (measure_mono (subset_univ _))
    rw [huniv_eq, measure_biUnion_finset
      (fun j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_iUnion₂_left.mpr fun k₁ hk₁ ↦
        Set.disjoint_iUnion₂_right.mpr fun k₂ hk₂ ↦
        cur.disj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂)
          k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) (Or.inl hne))
      (fun j _ ↦ Finset.measurableSet_biUnion (Finset.range (h j)) fun k _ ↦
        measurableSet_image_iterate T k (cur.meas j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [measure_biUnion_finset
      (fun k₁ hk₁ k₂ hk₂ hne ↦
        cur.disj j (Finset.mem_range.mp hj) j (Finset.mem_range.mp hj)
          k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) (Or.inr hne))
      (fun k _ ↦ measurableSet_image_iterate T k (cur.meas j))]
    simp [measurePreserving_image_iterate hT (cur.meas j)]
  have htsum_Aamb_le : ∑' u : ι, μ (Aamb u) ≤ μ Set.univ / (Q : ℝ≥0∞) := by
    have hQ_le : (Q : ℝ≥0∞) * ∑' u : ι, μ (Aamb u) ≤ μ Set.univ := by
      rw [← ENNReal.tsum_mul_left, ← htsum_Hcol]
      refine tsum_le_tsum fun u ↦ ?_
      by_cases hu : (Aamb u).Nonempty
      · have hQu : Q ≤ u.1 := hAamb_ge_Q hu
        have huH : u.1 ≤ Hcol u := by
          simpa using prefixHeight_sub_ge h hh (σNat u) (Nat.zero_le u.1) le_rfl
        exact mul_le_mul_left (Nat.cast_le.mpr (hQu.trans huH)) (μ (Aamb u))
      · rw [Set.not_nonempty_iff_eq_empty] at hu
        simp [hu]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top Q))).mpr (by rwa [mul_comm])
  have hslice_ex : ∀ u : ι, ∃ As : Fin Bsp → Set X,
      (∀ b, MeasurableSet (As b)) ∧ Pairwise (Disjoint on As) ∧
      (⋃ b, As b) = Aamb u ∧ ∀ b, (Bsp : ℝ≥0∞) * μ (As b) = μ (Aamb u) := by
    intro u
    have hne : (Finset.univ : Finset (Fin Bsp)).Nonempty :=
      ⟨⟨0, hBsp_pos⟩, Finset.mem_univ _⟩
    let t : Fin Bsp → ℝ≥0∞ := fun _ ↦ μ (Aamb u) / (Bsp : ℝ≥0∞)
    have hsum_t : ∑ b ∈ (Finset.univ : Finset (Fin Bsp)), t b = μ (Aamb u) := by
      simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hBsp_pos.ne')
        (ENNReal.natCast_ne_top Bsp)
    obtain ⟨As, hAsm, hAsdisj, hAsunion, hAsmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (hAamb_m u) (measure_lt_top μ _) hne hsum_t
    refine ⟨As, fun b ↦ hAsm b (Finset.mem_univ b),
      fun b₁ b₂ hne' ↦ hAsdisj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne',
      by simpa using hAsunion, fun b ↦ ?_⟩
    rw [hAsmeas b (Finset.mem_univ b)]
    exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hBsp_pos.ne') (ENNReal.natCast_ne_top Bsp)
  choose As hAsm hAsdisj hAsunion hAsmeas using hslice_ex
  exact ⟨⟨Aamb, As, hAamb_m, hAsm, hAsdisj, hAsunion, hAsmeas, hAamb_ge_Q, hcol_cell_sub,
    hcol_disj, hcurB_eq_tsum, htsum_Hcol, htsum_Aamb_le⟩⟩

-- Non-vacuity checks on `prefixHeight`, `FiniteTowerPartition`, and `AlpernStage`.
example : prefixHeight (fun j ↦ j + 2) (fun t : Fin 2 ↦ t.val) 2 = 5 := by
  rw [prefixHeight_succ_lt _ _ (by omega), prefixHeight_succ_lt _ _ (by omega), prefixHeight_zero]
  decide

example :
    ∃ (T : Bool ≃ᵐ Bool) (_ : FiniteTowerPartition T Measure.count (fun _ ↦ 2) 1),
      Nonempty (AlpernStage T Measure.count (fun _ ↦ 2) (fun _ ↦ 1) 1) := by
  let T : Bool ≃ᵐ Bool :=
    { toFun := (!·)
      invFun := (!·)
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      measurable_toFun := .of_discrete
      measurable_invFun := .of_discrete }
  let P : FiniteTowerPartition T Measure.count (fun _ ↦ 2) 1 :=
    { B := fun j ↦ if j = 0 then {false} else ∅
      meas := fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
      empty_ge := fun j hj ↦ by simp [show j ≠ 0 by omega]
      disj := fun j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ hne ↦ by
        obtain rfl : j₁ = 0 := by omega
        obtain rfl : j₂ = 0 := by omega
        have hk_ne : k₁ ≠ k₂ := hne.resolve_left (fun h ↦ h rfl)
        rcases (by omega : k₁ = 0 ∨ k₁ = 1) with rfl | rfl <;>
          rcases (by omega : k₂ = 0 ∨ k₂ = 1) with rfl | rfl
        · exact (hk_ne rfl).elim
        · simp [T]
        · simp [T]
        · exact (hk_ne rfl).elim
      cov := by
        have huniv : (⋃ j ∈ Finset.range 1, ⋃ k ∈ Finset.range 2,
            (T : Bool → Bool)^[k] '' (if j = 0 then {false} else ∅)) = Set.univ := by
          ext b
          simp only [mem_univ, iff_true, mem_iUnion, Finset.mem_range, exists_prop]
          cases b
          · exact ⟨0, one_pos, 0, by omega, ⟨false, by simp, rfl⟩⟩
          · exact ⟨0, one_pos, 1, by omega, ⟨false, by simp, rfl⟩⟩
        rw [huniv, Set.sdiff_self, measure_empty] }
  let S : AlpernStage T Measure.count (fun _ ↦ 2) (fun _ ↦ 1) 1 :=
    { toFiniteTowerPartition := P
      meas_eq := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        have hB : P.B 0 = {false} := rfl
        have huniv_eq : (Set.univ : Set Bool) = {false} ∪ {true} := by
          ext b; cases b <;> simp
        rw [hB, Measure.count_singleton, huniv_eq,
          measure_union (by simp) (measurableSet_singleton _),
          Measure.count_singleton, Measure.count_singleton]
        simp only [Finset.sum_range_one, ne_eq, one_ne_zero, not_false_eq_true, div_self,
          ENNReal.ofReal_one, one_mul, mul_one, Nat.cast_ofNat]
        norm_num }
  exact ⟨T, P, ⟨S⟩⟩

end AlpernStageInfra

end PaperLib.MeasureTheory
