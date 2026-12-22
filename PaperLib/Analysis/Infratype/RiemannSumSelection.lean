module

public import PaperLib.Analysis.Infratype.RiemannSumLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inductive Measurable Partition Selection for Bounded Vector-Valued Functions

This module constructs Kadets' outer-measure-preserving measurable partition refinement sequence
for a bounded function `f : ℝ → E` on `[0, 1]` valued in a separable real Banach space `E`.

At level `n`, `PaperLib.RiemannSum.measurablePartitionSeq f hM n` yields a countable measurable
partition `D α` (`α : Fin n → ℕ`) of `[0, 1]`, subsets `S α ⊆ D α` with
`volume (S α) = volume (D α)`, and values `val α : E` approximating `f` on `S α` within
`(1 / 2) ^ n * (M + 1)`. The associated countably piecewise-constant measurable maps
`PaperLib.RiemannSum.piecewiseApprox f hM n` converge uniformly on `ℝ` to a bounded measurable
selection `PaperLib.RiemannSum.measurableSelectionLimit f hM`.

## Main declarations

- `PaperLib.RiemannSum.exists_mem_inter_of_vol_eq`
- `PaperLib.RiemannSum.MeasurablePartition`
- `PaperLib.RiemannSum.measurablePartitionSeq`,
  `PaperLib.RiemannSum.measurablePartitionSeq_sub`,
  `PaperLib.RiemannSum.norm_measurablePartitionSeq_val_le`
- `PaperLib.RiemannSum.piecewiseApprox`, `PaperLib.RiemannSum.piecewiseApprox_of_mem`,
  `PaperLib.RiemannSum.measurable_piecewiseApprox`,
  `PaperLib.RiemannSum.hasSum_integral_piecewiseApprox`,
  `PaperLib.RiemannSum.hasSum_volume_measurablePartitionSeq`
- `PaperLib.RiemannSum.measurableSelectionLimit`,
  `PaperLib.RiemannSum.measurable_measurableSelectionLimit`,
  `PaperLib.RiemannSum.norm_measurableSelectionLimit_le`,
  `PaperLib.RiemannSum.integrableOn_measurableSelectionLimit`,
  `PaperLib.RiemannSum.norm_integral_piecewiseApprox_sub_limit_le`

## References

* Denys Slobodianiuk, *The set of limits of Riemann integral sums of a multifunction and Banach
  space geometry*, arXiv:2308.03178 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal

namespace PaperLib.RiemannSum

section MeasurableSelection

/-- If `S ⊆ D ⊆ [0, 1]` has the same Lebesgue measure as the measurable set `D`, then `S` meets
every measurable subset `B ⊆ D` of strictly positive Lebesgue measure. -/
theorem exists_mem_inter_of_vol_eq {S D B : Set ℝ} (hSD : S ⊆ D)
    (_hD_meas : MeasurableSet D) (hD_Icc : D ⊆ Set.Icc (0 : ℝ) 1)
    (hvol : volume S = volume D) (hB_meas : MeasurableSet B) (hBD : B ⊆ D)
    (hB_pos : 0 < volume B) :
    (S ∩ B).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hS_sub : S ⊆ D \ B := fun x hx ↦ ⟨hSD hx, fun hxB ↦ by
    have hmem : x ∈ S ∩ B := ⟨hx, hxB⟩
    rw [hemp] at hmem
    exact hmem⟩
  have hD_fin : volume D ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hD_Icc)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hsplit : volume (D \ B) + volume B = volume D := by
    have h := measure_sdiff_add_inter (μ := volume) D hB_meas
    rwa [Set.inter_eq_right.2 hBD] at h
  have hle : volume D ≤ volume (D \ B) := by
    rw [← hvol]
    exact measure_mono hS_sub
  have hB0 : volume B = 0 := by
    have hadd : volume D + volume B ≤ volume (D \ B) + volume B :=
      add_le_add hle le_rfl
    rw [hsplit] at hadd
    conv_rhs at hadd => rw [← add_zero (volume D)]
    exact le_antisymm ((ENNReal.add_le_add_iff_left hD_fin).1 hadd) bot_le
  exact hB_pos.ne' hB0

/-- A countable measurable partition `D` of `[0, 1]` indexed by `Fin n → ℕ`, together with
full-outer-measure subsets `S α ⊆ D α` on which `f` is approximated within
`(1 / 2) ^ n * (M + 1)` by `val α`. -/
@[ext]
structure MeasurablePartition (E : Type*) [NormedAddCommGroup E]
    (f : ℝ → E) (M : ℝ) (n : ℕ) where
  /-- Measurable partition pieces covering `[0, 1]`. -/
  D : (Fin n → ℕ) → Set ℝ
  /-- Subsets of `D α` on which `f` lies close to `val α`. -/
  S : (Fin n → ℕ) → Set ℝ
  /-- Constant approximation value assigned on piece `α`. -/
  val : (Fin n → ℕ) → E
  /-- Each piece `D α` is measurable. -/
  meas : ∀ α, MeasurableSet (D α)
  /-- Each piece `D α` is contained in `[0, 1]`. -/
  sub_Icc : ∀ α, D α ⊆ Set.Icc (0 : ℝ) 1
  /-- Distinct pieces are pairwise disjoint. -/
  disj : Pairwise fun α₁ α₂ ↦ Disjoint (D α₁) (D α₂)
  /-- The pieces cover `[0, 1]`. -/
  union_eq : (⋃ α, D α) = Set.Icc (0 : ℝ) 1
  /-- Each `S α` is contained in `D α`. -/
  S_sub : ∀ α, S α ⊆ D α
  /-- Each `S α` has full outer measure inside `D α`. -/
  vol_S : ∀ α, volume (S α) = volume (D α)
  /-- Approximation bound for `f` on `S α`. -/
  close : ∀ α, ∀ t ∈ S α, ‖f t - val α‖ ≤ (1 / 2 : ℝ) ^ n * (M + 1)

private lemma exists_mem_denseSeq_ball {E : Type*} [PseudoMetricSpace E]
    (y : ℕ → E) (hy : DenseRange y) (z : E) {r : ℝ} (hr : 0 < r) :
    ∃ j : ℕ, z ∈ Metric.ball (y j) r := by
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hy z r hr
  exact ⟨j, by simpa [Metric.mem_ball, dist_comm] using hj⟩

private def measPartZero {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    MeasurablePartition E f M 0 where
  D _ := Set.Icc (0 : ℝ) 1
  S _ := Set.Icc (0 : ℝ) 1
  val _ := 0
  meas _ := measurableSet_Icc
  sub_Icc _ := Set.Subset.rfl
  disj α₁ α₂ hne := absurd (Subsingleton.elim α₁ α₂) hne
  union_eq := Set.iUnion_const (Set.Icc (0 : ℝ) 1)
  S_sub _ := Set.Subset.rfl
  vol_S _ := rfl
  close _ t ht := by
    rw [sub_zero, pow_zero, one_mul]
    exact (hM t ht).trans (by linarith)

private lemma measPart_step {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {M : ℝ}
    (hM0 : 0 ≤ M) (y : ℕ → E) (hy : DenseRange y) {n : ℕ}
    (P : MeasurablePartition E f M n) :
    ∃ Q : MeasurablePartition E f M (n + 1),
      (∀ β, Q.D β ⊆ P.D (Fin.init β)) ∧
      (∀ β, ‖Q.val β - P.val (Fin.init β)‖ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M + 1)) := by
  classical
  let r' : ℝ := (1 / 2 : ℝ) ^ (n + 1) * (M + 1)
  have hr'_pos : 0 < r' := by positivity
  let V : (Fin n → ℕ) → ℕ → Set ℝ := fun α j ↦ P.S α ∩ f ⁻¹' Metric.ball (y j) r'
  let B : (Fin n → ℕ) → ℕ → Set ℝ := fun α j ↦ toMeasurable volume (V α j) ∩ P.D α
  let Nrem : (Fin n → ℕ) → Set ℝ := fun α ↦ P.D α \ ⋃ i : ℕ, B α i
  let D' : (Fin n → ℕ) → ℕ → Set ℝ := fun α j ↦
    match j with
    | 0 => B α 0 ∪ Nrem α
    | k + 1 => B α (k + 1) \ ⋃ i ≤ k, B α i
  let S' : (Fin n → ℕ) → ℕ → Set ℝ := fun α j ↦
    match j with
    | 0 => V α 0
    | k + 1 => V α (k + 1) ∩ D' α (k + 1)
  let val' : (Fin n → ℕ) → ℕ → E := fun α j ↦
    if (S' α j).Nonempty then y j else P.val α
  have hV_sub_S : ∀ α j, V α j ⊆ P.S α := fun _ _ _ h ↦ h.1
  have hV_sub_B : ∀ α j, V α j ⊆ B α j := fun α j _ hx ↦
    ⟨subset_toMeasurable volume _ hx, P.S_sub α hx.1⟩
  have hB_meas : ∀ α j, MeasurableSet (B α j) := fun α j ↦
    (measurableSet_toMeasurable volume _).inter (P.meas α)
  have hB_sub_D : ∀ α j, B α j ⊆ P.D α := fun _ _ _ h ↦ h.2
  have hN_meas : ∀ α, MeasurableSet (Nrem α) := fun α ↦
    (P.meas α).diff (MeasurableSet.iUnion fun i ↦ hB_meas α i)
  have hV_union : ∀ α, (⋃ j : ℕ, V α j) = P.S α := by
    intro α
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ hV_sub_S α j) fun t ht ↦ ?_
    obtain ⟨j, hj⟩ := exists_mem_denseSeq_ball y hy (f t) hr'_pos
    exact Set.mem_iUnion.2 ⟨j, ht, hj⟩
  have hN_vol : ∀ α, volume (Nrem α) = 0 := by
    intro α
    have hD_fin : volume (P.D α) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (P.sub_Icc α))
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hS_sub : P.S α ⊆ P.D α \ Nrem α := by
      intro t ht
      have ht_D : t ∈ P.D α := P.S_sub α ht
      have ht_V : t ∈ ⋃ j : ℕ, V α j := by rw [hV_union]; exact ht
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ht_V
      have ht_B : t ∈ ⋃ i : ℕ, B α i := Set.mem_iUnion.2 ⟨j, hV_sub_B α j hj⟩
      exact ⟨ht_D, fun hN ↦ hN.2 ht_B⟩
    have hsplit : volume (P.D α \ Nrem α) + volume (Nrem α) = volume (P.D α) := by
      have h := measure_sdiff_add_inter (μ := volume) (P.D α) (hN_meas α)
      rwa [Set.inter_eq_right.2 Set.sdiff_subset] at h
    have hle : volume (P.D α) ≤ volume (P.D α \ Nrem α) := by
      rw [← P.vol_S α]
      exact measure_mono hS_sub
    have hadd : volume (P.D α) + volume (Nrem α) ≤ volume (P.D α \ Nrem α) + volume (Nrem α) :=
      add_le_add hle le_rfl
    rw [hsplit] at hadd
    conv_rhs at hadd => rw [← add_zero (volume (P.D α))]
    exact le_antisymm ((ENNReal.add_le_add_iff_left hD_fin).1 hadd) bot_le
  have hvol_VC : ∀ α j (C : Set ℝ), MeasurableSet C → C ⊆ B α j →
      volume (V α j ∩ C) = volume C := by
    intro α j C hC_meas hCB
    have hV_fin : volume (V α j) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono ((hV_sub_S α j).trans
        ((P.S_sub α).trans (P.sub_Icc α))))
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hinter : toMeasurable volume (V α j) ∩ C = C :=
      Set.inter_eq_right.2 (hCB.trans fun _ h ↦ h.1)
    exact (Measure.measure_toMeasurable_inter hC_meas hV_fin).symm.trans (congrArg volume hinter)
  have hD'_meas : ∀ α j, MeasurableSet (D' α j) := by
    intro α j
    cases j with
    | zero => exact (hB_meas α 0).union (hN_meas α)
    | succ k =>
      exact (hB_meas α (k + 1)).diff
        (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hB_meas α i)
  have hD'_sub : ∀ α j, D' α j ⊆ P.D α := by
    intro α j
    cases j with
    | zero =>
      rintro t (ht | ht)
      · exact hB_sub_D α 0 ht
      · exact ht.1
    | succ k => exact fun _ ht ↦ hB_sub_D α (k + 1) ht.1
  have hD'_disj : ∀ α, Pairwise fun j₁ j₂ ↦ Disjoint (D' α j₁) (D' α j₂) := by
    intro α j₁ j₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero => exact hne rfl
      | succ k₂ =>
        rcases ht₁ with ht₁ | ht₁
        · exact ht₂.2 (Set.mem_iUnion₂.2 ⟨0, Nat.zero_le k₂, ht₁⟩)
        · exact ht₁.2 (Set.mem_iUnion.2 ⟨k₂ + 1, ht₂.1⟩)
    | succ k₁ =>
      cases j₂ with
      | zero =>
        rcases ht₂ with ht₂ | ht₂
        · exact ht₁.2 (Set.mem_iUnion₂.2 ⟨0, Nat.zero_le k₁, ht₂⟩)
        · exact ht₂.2 (Set.mem_iUnion.2 ⟨k₁ + 1, ht₁.1⟩)
      | succ k₂ =>
        rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Nat.succ h)) with hlt | hlt
        · exact ht₂.2 (Set.mem_iUnion₂.2 ⟨k₁ + 1, hlt, ht₁.1⟩)
        · exact ht₁.2 (Set.mem_iUnion₂.2 ⟨k₂ + 1, hlt, ht₂.1⟩)
  have hD'_union : ∀ α, (⋃ j : ℕ, D' α j) = P.D α := by
    intro α
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ hD'_sub α j) fun t ht ↦ ?_
    by_cases hex : ∃ i : ℕ, t ∈ B α i
    · let j := Nat.find hex
      have hj : t ∈ B α j := Nat.find_spec hex
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      cases hj_eq : j with
      | zero => exact Or.inl (hj_eq ▸ hj)
      | succ k =>
        refine ⟨hj_eq ▸ hj, fun hmem ↦ ?_⟩
        obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.1 hmem
        have hlt : i < j := by omega
        exact Nat.find_min hex hlt hti
    · push Not at hex
      refine Set.mem_iUnion.2 ⟨0, Or.inr ⟨ht, fun hmem ↦ ?_⟩⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
      exact hex i hi
  have hS'_sub : ∀ α j, S' α j ⊆ D' α j := by
    intro α j
    cases j with
    | zero => exact fun _ ht ↦ Or.inl (hV_sub_B α 0 ht)
    | succ k => exact fun _ ht ↦ ht.2
  have hS'_vol : ∀ α j, volume (S' α j) = volume (D' α j) := by
    intro α j
    cases j with
    | zero =>
      have hV0_vol : volume (V α 0) = volume (B α 0) := by
        have hinter : V α 0 ∩ B α 0 = V α 0 := Set.inter_eq_left.2 (hV_sub_B α 0)
        rw [← hinter]
        exact hvol_VC α 0 (B α 0) (hB_meas α 0) Set.Subset.rfl
      refine le_antisymm (measure_mono (hS'_sub α 0)) ?_
      calc volume (D' α 0)
          = volume (B α 0 ∪ Nrem α) := rfl
        _ ≤ volume (B α 0) + volume (Nrem α) := measure_union_le _ _
        _ = volume (V α 0) := by rw [hN_vol α, add_zero, hV0_vol]
    | succ k =>
      have hDsub : D' α (k + 1) ⊆ B α (k + 1) := fun _ h ↦ h.1
      exact hvol_VC α (k + 1) (D' α (k + 1)) (hD'_meas α (k + 1)) hDsub
  have hclose' : ∀ α j, ∀ t ∈ S' α j, ‖f t - val' α j‖ ≤ r' := by
    intro α j t ht
    have hne : (S' α j).Nonempty := ⟨t, ht⟩
    dsimp [val']
    rw [ite_eq_left hne]
    have htV : t ∈ V α j := by
      cases j with
      | zero => exact ht
      | succ k => exact ht.1
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 htV.2).le
  have hval'_diff : ∀ α j, ‖val' α j - P.val α‖ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M + 1) := by
    intro α j
    by_cases hne : (S' α j).Nonempty
    · obtain ⟨s, hs⟩ := id hne
      have hsV : s ∈ V α j := by
        cases j with
        | zero => exact hs
        | succ k => exact hs.1
      have hs_S : s ∈ P.S α := hsV.1
      have h1 : ‖y j - f s‖ ≤ r' := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hsV.2).le
      have h2 : ‖f s - P.val α‖ ≤ (1 / 2 : ℝ) ^ n * (M + 1) := P.close α s hs_S
      dsimp [val']
      rw [ite_eq_left hne]
      calc ‖y j - P.val α‖ = ‖(y j - f s) + (f s - P.val α)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y j - f s‖ + ‖f s - P.val α‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (M + 1) + (1 / 2 : ℝ) ^ n * (M + 1) := add_le_add h1 h2
        _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M + 1) := by rw [pow_succ]; ring
    · dsimp [val']
      rw [ite_eq_right hne, sub_self, norm_zero]
      positivity
  let Q : MeasurablePartition E f M (n + 1) :=
    { D := fun β ↦ D' (Fin.init β) (β (Fin.last n))
      S := fun β ↦ S' (Fin.init β) (β (Fin.last n))
      val := fun β ↦ val' (Fin.init β) (β (Fin.last n))
      meas := fun β ↦ hD'_meas _ _
      sub_Icc := fun β ↦ (hD'_sub _ _).trans (P.sub_Icc _)
      disj := by
        intro β₁ β₂ hne
        by_cases hinit : Fin.init β₁ = Fin.init β₂
        · have hlast : β₁ (Fin.last n) ≠ β₂ (Fin.last n) := by
            intro heq
            apply hne
            rw [← Fin.snoc_init_self β₁, ← Fin.snoc_init_self β₂, hinit, heq]
          rw [← hinit]
          exact hD'_disj (Fin.init β₁) hlast
        · exact Disjoint.mono (hD'_sub _ _) (hD'_sub _ _) (P.disj hinit)
      union_eq := by
        refine Set.Subset.antisymm
          (Set.iUnion_subset fun β ↦ (hD'_sub _ _).trans (P.sub_Icc _)) ?_
        intro t ht
        rw [← P.union_eq] at ht
        obtain ⟨α, hα⟩ := Set.mem_iUnion.1 ht
        rw [← hD'_union α] at hα
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hα
        refine Set.mem_iUnion.2 ⟨Fin.snoc α j, ?_⟩
        simpa [Fin.init_snoc, Fin.snoc_last] using hj
      S_sub := fun β ↦ hS'_sub _ _
      vol_S := fun β ↦ hS'_vol _ _
      close := fun β t ht ↦ hclose' _ _ t ht }
  exact ⟨Q, fun β ↦ hD'_sub _ _, fun β ↦ hval'_diff _ _⟩

/-- Coherent inductive refinement sequence of countable measurable partitions of `[0, 1]` along
`TopologicalSpace.denseSeq E` for a bounded function `f : ℝ → E`. -/
def measurablePartitionSeq {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    (n : ℕ) → MeasurablePartition E f M n
  | 0 => measPartZero f hM
  | n + 1 =>
    let y := denseSeq E
    let hy := denseRange_denseSeq E
    have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    (measPart_step hM0 y hy (measurablePartitionSeq f hM n)).choose

private lemma measurablePartitionSeq_zero {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    measurablePartitionSeq f hM 0 = measPartZero f hM :=
  rfl

/-- At level `0`, the unique piece `D α` is `[0, 1]`. -/
@[simp]
theorem measurablePartitionSeq_zero_D {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (α : Fin 0 → ℕ) :
    (measurablePartitionSeq f hM 0).D α = Set.Icc (0 : ℝ) 1 := by
  simp [measurablePartitionSeq, measPartZero]

/-- At level `0`, the unique selection subset `S α` is `[0, 1]`. -/
@[simp]
theorem measurablePartitionSeq_zero_S {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (α : Fin 0 → ℕ) :
    (measurablePartitionSeq f hM 0).S α = Set.Icc (0 : ℝ) 1 := by
  simp [measurablePartitionSeq, measPartZero]

/-- At level `0`, the unique assigned approximation value `val α` is `0`. -/
@[simp]
theorem measurablePartitionSeq_zero_val {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (α : Fin 0 → ℕ) :
    (measurablePartitionSeq f hM 0).val α = 0 := by
  simp [measurablePartitionSeq, measPartZero]

/-- At level `n + 1`, each piece `D β` is contained in the parent piece `D (Fin.init β)`. -/
theorem measurablePartitionSeq_sub {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    ∀ β, (measurablePartitionSeq f hM (n + 1)).D β ⊆
      (measurablePartitionSeq f hM n).D (Fin.init β) := by
  let y := denseSeq E
  let hy := denseRange_denseSeq E
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  exact (measPart_step hM0 y hy (measurablePartitionSeq f hM n)).choose_spec.1

private lemma measurablePartitionSeq_val_diff {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    ∀ β, ‖(measurablePartitionSeq f hM (n + 1)).val β -
        (measurablePartitionSeq f hM n).val (Fin.init β)‖ ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M + 1) := by
  let y := denseSeq E
  let hy := denseRange_denseSeq E
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  exact (measPart_step hM0 y hy (measurablePartitionSeq f hM n)).choose_spec.2

/-- Uniform norm bound on the piece values of `measurablePartitionSeq f hM n`. -/
theorem norm_measurablePartitionSeq_val_le {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ∀ (n : ℕ) (α : Fin n → ℕ),
      ‖(measurablePartitionSeq f hM n).val α‖ ≤ 3 * (M + 1) * (1 - (1 / 2 : ℝ) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro α
    rw [measurablePartitionSeq_zero]
    simp [measPartZero]
  | succ n ih =>
    intro β
    have h1 := measurablePartitionSeq_val_diff f hM n β
    have h2 := ih (Fin.init β)
    calc ‖(measurablePartitionSeq f hM (n + 1)).val β‖
        = ‖((measurablePartitionSeq f hM (n + 1)).val β -
              (measurablePartitionSeq f hM n).val (Fin.init β)) +
            (measurablePartitionSeq f hM n).val (Fin.init β)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(measurablePartitionSeq f hM (n + 1)).val β -
              (measurablePartitionSeq f hM n).val (Fin.init β)‖ +
            ‖(measurablePartitionSeq f hM n).val (Fin.init β)‖ := norm_add_le _ _
      _ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M + 1) +
            3 * (M + 1) * (1 - (1 / 2 : ℝ) ^ n) := add_le_add h1 h2
      _ = 3 * (M + 1) * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring

/-- The countably piecewise-constant measurable approximation at level `n` associated with
`measurablePartitionSeq f hM n`, vanishing outside `[0, 1]`. -/
def piecewiseApprox {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) (t : ℝ) : E := by
  classical
  exact if h : ∃ α : Fin n → ℕ, t ∈ (measurablePartitionSeq f hM n).D α then
    (measurablePartitionSeq f hM n).val h.choose
  else 0

/-- Evaluation of `piecewiseApprox f hM n` on a partition piece `D α`. -/
theorem piecewiseApprox_of_mem {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ)
    {t : ℝ} {α : Fin n → ℕ} (ht : t ∈ (measurablePartitionSeq f hM n).D α) :
    piecewiseApprox f hM n t = (measurablePartitionSeq f hM n).val α := by
  classical
  have hex : ∃ α', t ∈ (measurablePartitionSeq f hM n).D α' := ⟨α, ht⟩
  dsimp [piecewiseApprox]
  rw [dite_eq_left hex]
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 ((measurablePartitionSeq f hM n).disj hne) hex.choose_spec ht
  rw [heq]

/-- At level `0`, `piecewiseApprox f hM 0` vanishes identically. -/
@[simp]
theorem piecewiseApprox_zero {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (t : ℝ) :
    piecewiseApprox f hM 0 t = 0 := by
  classical
  dsimp [piecewiseApprox]
  split_ifs with h <;> rfl

/-- Outside `[0, 1]`, `piecewiseApprox f hM n` vanishes. -/
@[simp]
theorem piecewiseApprox_of_notMem {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ)
    {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    piecewiseApprox f hM n t = 0 := by
  classical
  have hno : ¬ ∃ α : Fin n → ℕ, t ∈ (measurablePartitionSeq f hM n).D α := by
    rintro ⟨α, hα⟩
    exact ht ((measurablePartitionSeq f hM n).sub_Icc α hα)
  dsimp [piecewiseApprox]
  rw [dite_eq_right hno]

/-- Uniform norm bound on `piecewiseApprox f hM n`. -/
theorem norm_piecewiseApprox_le {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖piecewiseApprox f hM n t‖ ≤ 3 * (M + 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · rw [← (measurablePartitionSeq f hM n).union_eq] at ht
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 ht
    rw [piecewiseApprox_of_mem f hM n hα]
    refine (norm_measurablePartitionSeq_val_le f hM n α).trans ?_
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  · rw [piecewiseApprox_of_notMem f hM n ht, norm_zero]
    positivity

/-- Each approximation `piecewiseApprox f hM n` is measurable. -/
theorem measurable_piecewiseApprox {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [MeasurableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    Measurable (piecewiseApprox f hM n) := by
  classical
  intro s _hs
  have hpre : piecewiseApprox f hM n ⁻¹' s =
      (if (0 : E) ∈ s then (Set.Icc (0 : ℝ) 1)ᶜ else ∅) ∪
        ⋃ α : Fin n → ℕ, if (measurablePartitionSeq f hM n).val α ∈ s then
          (measurablePartitionSeq f hM n).D α else ∅ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have ht' : t ∈ ⋃ α, (measurablePartitionSeq f hM n).D α := by
        rw [(measurablePartitionSeq f hM n).union_eq]; exact ht
      obtain ⟨α, hα⟩ := Set.mem_iUnion.1 ht'
      rw [piecewiseApprox_of_mem f hM n hα]
      constructor
      · intro hmem
        refine Or.inr ⟨α, ?_⟩
        rw [ite_eq_left hmem]
        exact hα
      · rintro (hleft | ⟨β, hβ⟩)
        · split_ifs at hleft
          · exact absurd ht hleft
          · exact False.elim hleft
        · by_cases hmem : (measurablePartitionSeq f hM n).val β ∈ s
          · rw [ite_eq_left hmem] at hβ
            have hEq : α = β := by
              by_contra hne
              exact Set.disjoint_left.1 ((measurablePartitionSeq f hM n).disj hne) hα hβ
            exact hEq ▸ hmem
          · rw [ite_eq_right hmem] at hβ
            exact False.elim hβ
    · rw [piecewiseApprox_of_notMem f hM n ht]
      constructor
      · intro hmem
        exact Or.inl (by rw [ite_eq_left hmem]; exact ht)
      · rintro (hleft | ⟨β, hβ⟩)
        · by_cases hmem : (0 : E) ∈ s
          · exact hmem
          · rw [ite_eq_right hmem] at hleft
            exact False.elim hleft
        · split_ifs at hβ
          · exact absurd ((measurablePartitionSeq f hM n).sub_Icc β hβ) ht
          · exact False.elim hβ
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty
  · refine MeasurableSet.iUnion fun α ↦ ?_
    split_ifs
    · exact (measurablePartitionSeq f hM n).meas α
    · exact MeasurableSet.empty

private lemma norm_piecewiseApprox_succ_sub_le {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M)
    (n : ℕ) (t : ℝ) :
    ‖piecewiseApprox f hM (n + 1) t - piecewiseApprox f hM n t‖ ≤
      (3 / 2 : ℝ) * (M + 1) * (1 / 2 : ℝ) ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have ht' : t ∈ ⋃ β, (measurablePartitionSeq f hM (n + 1)).D β := by
      rw [(measurablePartitionSeq f hM (n + 1)).union_eq]; exact ht
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 ht'
    have hα : t ∈ (measurablePartitionSeq f hM n).D (Fin.init β) :=
      measurablePartitionSeq_sub f hM n β hβ
    rw [piecewiseApprox_of_mem f hM (n + 1) hβ, piecewiseApprox_of_mem f hM n hα]
    exact (measurablePartitionSeq_val_diff f hM n β).trans_eq (by ring)
  · rw [piecewiseApprox_of_notMem f hM (n + 1) ht, piecewiseApprox_of_notMem f hM n ht,
      sub_self, norm_zero]
    positivity

/-- The uniform pointwise limit of `piecewiseApprox f hM n`, yielding a bounded Borel-measurable
function on `[0, 1]`. -/
def measurableSelectionLimit {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (t : ℝ) : E :=
  limUnder atTop fun n ↦ piecewiseApprox f hM n t

/-- Pointwise convergence of `piecewiseApprox f hM n` to `measurableSelectionLimit f hM`. -/
theorem tendsto_piecewiseApprox {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [CompleteSpace E] (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (t : ℝ) :
    Tendsto (fun n ↦ piecewiseApprox f hM n t) atTop (𝓝 (measurableSelectionLimit f hM t)) := by
  have hcauchy : CauchySeq fun n ↦ piecewiseApprox f hM n t :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) ((3 / 2 : ℝ) * (M + 1)) (by norm_num) fun n ↦ by
      rw [dist_comm, dist_eq_norm]
      exact (norm_piecewiseApprox_succ_sub_le f hM n t).trans_eq (by ring)
  exact hcauchy.tendsto_limUnder

/-- Outside `[0, 1]`, `measurableSelectionLimit f hM` vanishes. -/
@[simp]
theorem measurableSelectionLimit_of_notMem {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M)
    {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    measurableSelectionLimit f hM t = 0 := by
  simp only [measurableSelectionLimit, piecewiseApprox_of_notMem f hM _ ht]
  exact tendsto_const_nhds.limUnder_eq

/-- The limit function `measurableSelectionLimit f hM` is Borel measurable. -/
theorem measurable_measurableSelectionLimit {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    Measurable (measurableSelectionLimit f hM) :=
  measurable_of_tendsto_metrizable (measurable_piecewiseApprox f hM)
    (tendsto_pi_nhds.2 (tendsto_piecewiseApprox f hM))

/-- Uniform approximation rate between `piecewiseApprox f hM n` and
`measurableSelectionLimit f hM`. -/
theorem norm_piecewiseApprox_sub_limit_le {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] [CompleteSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖piecewiseApprox f hM n t - measurableSelectionLimit f hM t‖ ≤
      3 * (M + 1) * (1 / 2 : ℝ) ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hdiff : ∀ k : ℕ, ‖piecewiseApprox f hM n t - piecewiseApprox f hM (n + k) t‖ ≤
      3 * (M + 1) * (1 / 2 : ℝ) ^ n := by
    intro k
    have htele : piecewiseApprox f hM n t - piecewiseApprox f hM (n + k) t =
        ∑ j ∈ Finset.range k,
          (piecewiseApprox f hM (n + j) t - piecewiseApprox f hM (n + (j + 1)) t) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        abel
    rw [htele]
    calc ‖∑ j ∈ Finset.range k,
            (piecewiseApprox f hM (n + j) t - piecewiseApprox f hM (n + (j + 1)) t)‖
        ≤ ∑ j ∈ Finset.range k,
            ‖piecewiseApprox f hM (n + j) t - piecewiseApprox f hM (n + (j + 1)) t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, (3 / 2 : ℝ) * (M + 1) * (1 / 2 : ℝ) ^ (n + j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_sub_rev]
          exact norm_piecewiseApprox_succ_sub_le f hM (n + j) t
      _ = ((3 / 2 : ℝ) * (M + 1) * (1 / 2 : ℝ) ^ n) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ ≤ ((3 / 2 : ℝ) * (M + 1) * (1 / 2 : ℝ) ^ n) * 2 := by
          gcongr
          have hgeom : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j =
              1 - (1 / 2 : ℝ) ^ k := by
            simpa [mul_comm] using geom_sum_mul_neg (1 / 2 : ℝ) k
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
      _ = 3 * (M + 1) * (1 / 2 : ℝ) ^ n := by ring
  have htend : Tendsto (fun k ↦ ‖piecewiseApprox f hM n t - piecewiseApprox f hM (n + k) t‖) atTop
      (𝓝 ‖piecewiseApprox f hM n t - measurableSelectionLimit f hM t‖) := by
    have ht := (tendsto_piecewiseApprox f hM t).comp (tendsto_add_atTop_nat n)
    simpa [Function.comp_def, Nat.add_comm] using
      ((tendsto_const_nhds (x := piecewiseApprox f hM n t)).sub ht).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall hdiff)

/-- Uniform norm bound on `measurableSelectionLimit f hM`. -/
theorem norm_measurableSelectionLimit_le {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] [CompleteSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (t : ℝ) :
    ‖measurableSelectionLimit f hM t‖ ≤ 3 * (M + 1) := by
  have h := norm_piecewiseApprox_sub_limit_le f hM 0 t
  rwa [piecewiseApprox_zero, zero_sub, norm_neg, pow_zero, mul_one] at h

/-- `piecewiseApprox f hM n` is Bochner integrable on `[0, 1]`. -/
theorem integrableOn_piecewiseApprox {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [CompleteSpace E] (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    IntegrableOn (piecewiseApprox f hM n) (Set.Icc (0 : ℝ) 1) volume := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (piecewiseApprox f hM n) := measurable_piecewiseApprox f hM n
  refine Measure.integrableOn_of_bounded ?_ hm.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ norm_piecewiseApprox_le f hM n t)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- `measurableSelectionLimit f hM` is Bochner integrable on `[0, 1]`. -/
theorem integrableOn_measurableSelectionLimit {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [CompleteSpace E] (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    IntegrableOn (measurableSelectionLimit f hM) (Set.Icc (0 : ℝ) 1) volume := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (measurableSelectionLimit f hM) := measurable_measurableSelectionLimit f hM
  refine Measure.integrableOn_of_bounded ?_ hm.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ norm_measurableSelectionLimit_le f hM t)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- Error bound between the Bochner integrals of `piecewiseApprox f hM n` and
`measurableSelectionLimit f hM` on `[0, 1]`. -/
theorem norm_integral_piecewiseApprox_sub_limit_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeparableSpace E] [CompleteSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    ‖(∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t) -
        ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t‖ ≤
      3 * (M + 1) * (1 / 2 : ℝ) ^ n := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [← integral_sub (integrableOn_piecewiseApprox f hM n)
    (integrableOn_measurableSelectionLimit f hM)]
  have hle := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun t ↦ piecewiseApprox f hM n t - measurableSelectionLimit f hM t)
    (Filter.Eventually.of_forall fun t ↦ norm_piecewiseApprox_sub_limit_le f hM n t)
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
  rwa [hvol, mul_one] at hle

/-- Series representation of the Bochner integral of `piecewiseApprox f hM n` over `[0, 1]`. -/
theorem hasSum_integral_piecewiseApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [CompleteSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    HasSum
      (fun α : Fin n → ℕ ↦
        (volume ((measurablePartitionSeq f hM n).D α)).toReal •
          (measurablePartitionSeq f hM n).val α)
      (∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t) := by
  let P := measurablePartitionSeq f hM n
  have hfi : IntegrableOn (piecewiseApprox f hM n) (⋃ α, P.D α) volume := by
    rw [P.union_eq]
    exact integrableOn_piecewiseApprox f hM n
  have hs := hasSum_integral_iUnion P.meas P.disj hfi
  rw [P.union_eq] at hs
  refine hs.congr_fun fun α ↦ ?_
  rw [setIntegral_congr_fun (P.meas α) fun t ht ↦ piecewiseApprox_of_mem f hM n ht,
    setIntegral_const, Measure.real_def]

/-- The Lebesgue measures of the pieces of `measurablePartitionSeq f hM n` sum to `1`. -/
theorem hasSum_volume_measurablePartitionSeq {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (n : ℕ) :
    HasSum (fun α : Fin n → ℕ ↦ (volume ((measurablePartitionSeq f hM n).D α)).toReal) 1 := by
  let P := measurablePartitionSeq f hM n
  have hfi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (⋃ α, P.D α) volume := by
    rw [P.union_eq]
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hs := hasSum_integral_iUnion P.meas P.disj hfi
  rw [P.union_eq, setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one] at hs
  refine hs.congr_fun fun α ↦ ?_
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]

end MeasurableSelection

end PaperLib.RiemannSum

end
