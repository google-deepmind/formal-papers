module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cesàro Empirical Entropy Bounds and Zero-Dimensional Borel Extensions

This module develops the Cesàro empirical measure calculus for Shannon partition entropy,
asymptotic ceiling-difference inequalities, and compact zero-dimensional metric Borel extensions
with deterministic Borel right inverses (Cao–Feng–Huang 2008, Feng–Huang 2012, Kenyon–Peres 1996,
Glasner 2003).

## Main declarations

- `MeasureTheory.cesaroMeasure`, `MeasureTheory.isProbabilityMeasure_cesaroMeasure`,
  `MeasureTheory.add_nsmul_cesaroMeasure_zero`, `MeasureTheory.cesaroMeasure_zero_add_real`
- `MeasureTheory.partitionEntropy_convex_comb_ge`,
  `MeasureTheory.partitionEntropy_convex_comb_le_add_binEntropy`,
  `MeasureTheory.partitionEntropy_convex_comb_le_add_log_two`,
  `MeasureTheory.partitionEntropy_uniform_avg_ge`,
  `MeasureTheory.partitionEntropy_cesaroMeasure_ge`
- `MeasureTheory.partitionEntropy_dynamicalRefinement_div_le_cesaro`,
  `MeasureTheory.abs_partitionEntropy_cesaro_succ_sub_le`,
  `MeasureTheory.abs_partitionEntropy_cesaro_add_sub_le`
- `MeasureTheory.limsup_sum_natCeil_sub_nonneg`
- `MeasureTheory.exists_compact_zeroDim_extension`,
  `MeasureTheory.exists_compact_zeroDim_homeomorph_extension`,
  `MeasureTheory.exists_nontrivial_zeroDim_homeomorph_extension`

## References

* Fangzhou Cai, *Local weighted topological pressure*, arXiv:2307.08021 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### Part 1: Cesàro Empirical Measures -/

section CesaroMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The shifted Cesàro empirical measure $\frac{1}{m} \sum_{i=n}^{n+m-1} T^i_* \nu$. -/
noncomputable def cesaroMeasure (T : X → X) (ν : Measure X) (n m : ℕ) : Measure X :=
  (1 / (m : ℝ≥0∞)) • ∑ i ∈ Finset.Ico n (n + m), ν.map (T^[i])

/-- Definitional unfolding of `MeasureTheory.cesaroMeasure`. -/
lemma cesaroMeasure_def (T : X → X) (ν : Measure X) (n m : ℕ) :
    cesaroMeasure T ν n m = (1 / (m : ℝ≥0∞)) • ∑ i ∈ Finset.Ico n (n + m), ν.map (T^[i]) := by
  rfl

/-- At window length $m = 0$, the Cesàro empirical measure vanishes. -/
@[simp] theorem cesaroMeasure_zero_right (T : X → X) (ν : Measure X) (n : ℕ) :
    cesaroMeasure T ν n 0 = 0 := by simp [cesaroMeasure_def]

/-- At window length $m = 1$, `cesaroMeasure T ν n 1` equals `ν.map (T^[n])`. -/
theorem cesaroMeasure_one_right (T : X → X) (ν : Measure X) (n : ℕ) :
    cesaroMeasure T ν n 1 = ν.map (T^[n]) := by simp [cesaroMeasure_def]

/-- Set evaluation of `MeasureTheory.cesaroMeasure` as an `ℝ≥0∞`-weighted pushforward sum. -/
theorem cesaroMeasure_apply (T : X → X) (ν : Measure X) (n m : ℕ) (S : Set X) :
    cesaroMeasure T ν n m S =
      (1 / (m : ℝ≥0∞)) * ∑ i ∈ Finset.Ico n (n + m), (ν.map (T^[i])) S := by
  simp [cesaroMeasure_def, smul_eq_mul]

/-- Set evaluation of `MeasureTheory.cesaroMeasure` on measurable sets under measurable `T`. -/
theorem cesaroMeasure_apply_of_measurableSet {T : X → X} (hT : Measurable T) (ν : Measure X)
    (n m : ℕ) {S : Set X} (hS : MeasurableSet S) :
    cesaroMeasure T ν n m S =
      (1 / (m : ℝ≥0∞)) * ∑ i ∈ Finset.Ico n (n + m), ν ((T^[i]) ⁻¹' S) := by
  rw [cesaroMeasure_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Measure.map_apply (hT.iterate i) hS)

/-- For a probability measure `ν`, measurable `T`, and $m \ge 1$, `cesaroMeasure T ν n m` is a
probability measure. -/
theorem isProbabilityMeasure_cesaroMeasure {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (cesaroMeasure T ν n m) := ⟨by
  rw [cesaroMeasure_apply_of_measurableSet hT ν n m MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Nat.card_Ico,
    Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)⟩

/-- Natural-number scalar multiple recovering the unnormalized pushforward sum. -/
theorem nsmul_cesaroMeasure (T : X → X) (ν : Measure X) (n m : ℕ) :
    m • cesaroMeasure T ν n m = ∑ i ∈ Finset.Ico n (n + m), ν.map (T^[i]) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, cesaroMeasure_def, smul_smul, one_div,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m), one_smul]

/-- Unnormalized splitting of `cesaroMeasure` across $[k, k + n)$ and $[k + n, k + n + m)$. -/
theorem add_nsmul_cesaroMeasure (T : X → X) (ν : Measure X) (k n m : ℕ) :
    (n + m) • cesaroMeasure T ν k (n + m) =
      n • cesaroMeasure T ν k n + m • cesaroMeasure T ν (k + n) m := by
  rw [nsmul_cesaroMeasure, nsmul_cesaroMeasure, nsmul_cesaroMeasure,
    show k + (n + m) = k + n + m by omega,
    ← Finset.sum_Ico_consecutive _ (Nat.le_add_right k n) (Nat.le_add_right (k + n) m)]

/-- Unnormalized convex-mixture splitting of `cesaroMeasure` starting at $0$. -/
theorem add_nsmul_cesaroMeasure_zero (T : X → X) (ν : Measure X) (n m : ℕ) :
    (n + m) • cesaroMeasure T ν 0 (n + m) =
      n • cesaroMeasure T ν 0 n + m • cesaroMeasure T ν n m := by
  simpa using add_nsmul_cesaroMeasure T ν 0 n m

/-- Real-valued set evaluation of `cesaroMeasure` for a finite measure `ν` and measurable `T`. -/
theorem cesaroMeasure_real_apply {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsFiniteMeasure ν] (n m : ℕ) (S : Set X) :
    (cesaroMeasure T ν n m).real S =
      (1 / (m : ℝ)) * ∑ i ∈ Finset.Ico n (n + m), (ν.map (T^[i])).real S := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hfin (i : ℕ) : (ν.map (T^[i])) S ≠ ⊤ := ne_of_lt <|
      (measure_mono (Set.subset_univ S)).trans_lt <| by
        rw [Measure.map_apply (hT.iterate i) MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top ν Set.univ
    rw [Measure.real, cesaroMeasure_apply, ENNReal.toReal_mul, one_div, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun i _ ↦ hfin i]; rfl

/-- Real-valued evaluation of `cesaroMeasure` on a measurable set $S$. -/
theorem cesaroMeasure_real_apply_of_measurableSet {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsFiniteMeasure ν] (n m : ℕ) {S : Set X} (hS : MeasurableSet S) :
    (cesaroMeasure T ν n m).real S =
      (1 / (m : ℝ)) * ∑ i ∈ Finset.Ico n (n + m), ν.real ((T^[i]) ⁻¹' S) := by
  rw [cesaroMeasure_real_apply hT ν n m S]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.real, Measure.real, Measure.map_apply (hT.iterate i) hS])

/-- Real-valued convex-mixture splitting of `cesaroMeasure` across adjacent windows. -/
theorem cesaroMeasure_add_real {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsFiniteMeasure ν] (k : ℕ) {n m : ℕ} (hnm : 1 ≤ n + m) (S : Set X) :
    (cesaroMeasure T ν k (n + m)).real S =
      ((n : ℝ) / ((n + m : ℕ) : ℝ)) * (cesaroMeasure T ν k n).real S +
        ((m : ℝ) / ((n + m : ℕ) : ℝ)) * (cesaroMeasure T ν (k + n) m).real S := by
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr hnm
  rw [cesaroMeasure_real_apply hT ν k (n + m) S, show k + (n + m) = k + n + m by omega,
    ← Finset.sum_Ico_consecutive _ (Nat.le_add_right k n) (Nat.le_add_right (k + n) m), mul_add]
  congr 1
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [cesaroMeasure_real_apply hT ν k n S]
      field_simp [hnm_pos.ne', (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [cesaroMeasure_real_apply hT ν (k + n) m S]
      field_simp [hnm_pos.ne', (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)]

/-- Real-valued convex-mixture splitting of `cesaroMeasure` starting at $0$. -/
theorem cesaroMeasure_zero_add_real {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsFiniteMeasure ν] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (S : Set X) :
    (cesaroMeasure T ν 0 (n + m)).real S =
      ((n : ℝ) / ((n + m : ℕ) : ℝ)) * (cesaroMeasure T ν 0 n).real S +
        ((m : ℝ) / ((n + m : ℕ) : ℝ)) * (cesaroMeasure T ν n m).real S := by
  simpa using cesaroMeasure_add_real hT ν 0 (by omega : 1 ≤ n + m) S

end CesaroMeasure

/-! ### Part 2: Concavity and Binary Mixture Bounds for `partitionEntropy` -/

section MixtureConcavity

variable {X : Type*} [MeasurableSpace X]

private lemma negMulLog_add_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · simp only [Real.negMulLog]
      nlinarith [Real.log_le_log ha_pos (by linarith : a ≤ a + b),
        Real.log_le_log hb_pos (by linarith : b ≤ a + b)]

private lemma negMulLog_add_one_sub_le_log_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.negMulLog t + Real.negMulLog (1 - t) ≤ Real.log 2 := by
  obtain ⟨_, hconc_fn⟩ := Real.concaveOn_negMulLog
  have hconc := @hconc_fn t (Set.mem_Ici.mpr ht.1) (1 - t) (Set.mem_Ici.mpr (sub_nonneg.mpr ht.2))
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (1 - t) = 1 / 2 := by simp only [smul_eq_mul]; ring
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hmid, hhalf] at hconc; simp only [smul_eq_mul] at hconc; linarith

private lemma sum_parts_measureReal_eq_one (μ : Measure X) [IsProbabilityMeasure μ]
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A) :
    ∑ A ∈ α.parts, μ.real A = 1 := by
  have huniv : (⋃ A ∈ α.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using α.sup_parts
  have hsum : μ (⋃ A ∈ α.parts, A) = ∑ A ∈ α.parts, μ A :=
    measure_biUnion_finset α.supIndep.pairwiseDisjoint hα
  rw [huniv, measure_univ] at hsum
  have htoReal := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_one, ENNReal.toReal_sum fun A _ ↦ measure_ne_top μ A, eq_comm] at htoReal

/-- **Concavity of Shannon partition entropy** along binary mixtures. -/
theorem partitionEntropy_convex_comb_ge {ρ₁ ρ₂ ρ : Measure X}
    {α : Finpartition (Set.univ : Set X)} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ A ∈ α.parts, ρ.real A = t * ρ₁.real A + (1 - t) * ρ₂.real A) :
    t * partitionEntropy ρ₁ α + (1 - t) * partitionEntropy ρ₂ α ≤ partitionEntropy ρ α := by
  obtain ⟨_, hconc_fn⟩ := Real.concaveOn_negMulLog
  rw [partitionEntropy_def, partitionEntropy_def, partitionEntropy_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  rw [hρ A hA]
  simpa only [smul_eq_mul] using hconc_fn (Set.mem_Ici.mpr measureReal_nonneg)
    (Set.mem_Ici.mpr measureReal_nonneg) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- **Binary mixture upper bound for Shannon partition entropy** in terms of binary entropy. -/
theorem partitionEntropy_convex_comb_le_add_binEntropy {ρ₁ ρ₂ ρ : Measure X}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ A ∈ α.parts, ρ.real A = t * ρ₁.real A + (1 - t) * ρ₂.real A) :
    partitionEntropy ρ α ≤ t * partitionEntropy ρ₁ α + (1 - t) * partitionEntropy ρ₂ α +
      Real.negMulLog t + Real.negMulLog (1 - t) := by
  have h1 : partitionEntropy ρ α ≤ ∑ A ∈ α.parts,
      (ρ₁.real A * Real.negMulLog t + t * Real.negMulLog (ρ₁.real A) +
        (ρ₂.real A * Real.negMulLog (1 - t) + (1 - t) * Real.negMulLog (ρ₂.real A))) := by
    rw [partitionEntropy_def]; refine Finset.sum_le_sum fun A hA ↦ ?_
    rw [hρ A hA, ← Real.negMulLog_mul t (ρ₁.real A), ← Real.negMulLog_mul (1 - t) (ρ₂.real A)]
    exact negMulLog_add_le_of_nonneg (mul_nonneg ht.1 measureReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr ht.2) measureReal_nonneg)
  refine h1.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_parts_measureReal_eq_one ρ₁ hα, sum_parts_measureReal_eq_one ρ₂ hα, one_mul,
    ← partitionEntropy_def]; ring

/-- Binary mixture upper bound with uniform binary-entropy cap $\log 2$. -/
theorem partitionEntropy_convex_comb_le_add_log_two {ρ₁ ρ₂ ρ : Measure X}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ∀ A ∈ α.parts, ρ.real A = t * ρ₁.real A + (1 - t) * ρ₂.real A) :
    partitionEntropy ρ α ≤
      t * partitionEntropy ρ₁ α + (1 - t) * partitionEntropy ρ₂ α + Real.log 2 := by
  linarith [partitionEntropy_convex_comb_le_add_binEntropy hα ht hρ,
    negMulLog_add_one_sub_le_log_two ht]

/-- Finite convex-combination concavity of `partitionEntropy` over a finite index set. -/
theorem partitionEntropy_sum_ge {ι : Type*} {s : Finset ι} {w : ι → ℝ} {ρ : ι → Measure X}
    {ρ_avg : Measure X} {α : Finpartition (Set.univ : Set X)}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hρ : ∀ A ∈ α.parts, ρ_avg.real A = ∑ i ∈ s, w i * (ρ i).real A) :
    ∑ i ∈ s, w i * partitionEntropy (ρ i) α ≤ partitionEntropy ρ_avg α := by
  simp only [partitionEntropy_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun A hA ↦ ?_; rw [hρ A hA]
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum hw0 hw1
    fun _ _ ↦ (Set.mem_Ici.mpr measureReal_nonneg)

/-- Uniform finite-average concavity of `partitionEntropy` over `Finset.range k` ($k \ge 1$). -/
theorem partitionEntropy_uniform_avg_ge {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → Measure X}
    {ρ_avg : Measure X} {α : Finpartition (Set.univ : Set X)}
    (hρ : ∀ A ∈ α.parts, ρ_avg.real A = (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (ρ i).real A) :
    (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, partitionEntropy (ρ i) α ≤
      partitionEntropy ρ_avg α := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Finset.mul_sum]
  refine partitionEntropy_sum_ge (fun _ _ ↦ by positivity) (by simp [hk_pos.ne']) fun A hA ↦ ?_
  rw [hρ A hA, Finset.mul_sum]

/-- Concavity of `partitionEntropy` along `cesaroMeasure T ν n m` for $m \ge 1$. -/
theorem partitionEntropy_cesaroMeasure_ge {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsFiniteMeasure ν] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (α : Finpartition (Set.univ : Set X)) :
    (1 / (m : ℝ)) * ∑ i ∈ Finset.Ico n (n + m), partitionEntropy (ν.map (T^[i])) α ≤
      partitionEntropy (cesaroMeasure T ν n m) α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Finset.mul_sum]
  refine partitionEntropy_sum_ge (fun _ _ ↦ by positivity) (by simp [hm_pos.ne']) fun A _ ↦ ?_
  rw [cesaroMeasure_real_apply hT ν n m A, Finset.mul_sum]

end MixtureConcavity

/-! ### Part 3: Cao–Feng–Huang Subadditivity and Feng–Huang Empirical Entropy Bounds -/

section CesaroBounds

variable {X : Type*} [MeasurableSpace X]

private lemma isProbabilityMeasure_map_iterate {T : X → X} (hT : Measurable T) (ν : Measure X)
    [IsProbabilityMeasure ν] (k : ℕ) : IsProbabilityMeasure (ν.map (T^[k])) :=
  ⟨by rw [Measure.map_apply (hT.iterate k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma one_le_bound_of_card_parts_le (ν : Measure X) [IsProbabilityMeasure ν]
    {α : Finpartition (Set.univ : Set X)} {M : ℕ} (hcard : α.parts.card ≤ M) : 1 ≤ M := by
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  exact Nat.succ_le_of_lt ((α.parts_nonempty huniv).card_pos.trans_le hcard)

private lemma partitionEntropy_le_log_of_card_le (ν : Measure X) [IsProbabilityMeasure ν]
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    {M : ℕ} (hcard : α.parts.card ≤ M) : partitionEntropy ν α ≤ Real.log (M : ℝ) := by
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  exact (partitionEntropy_le_log_card hα).trans
    (Real.log_le_log (Nat.cast_pos.mpr (α.parts_nonempty huniv).card_pos) (by exact_mod_cast hcard))

private lemma partitionEntropy_dynamicalRefinement_le_mul_log {T : X → X} (hT : Measurable T)
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    {M : ℕ} (hcard : α.parts.card ≤ M) : ∀ (k : ℕ) (σ : Measure X) [IsProbabilityMeasure σ],
      partitionEntropy σ (α.dynamicalRefinement T k) ≤ (k : ℝ) * Real.log (M : ℝ)
  | 0, _, _ => by simp [Finpartition.dynamicalRefinement_zero, partitionEntropy_top]
  | k + 1, σ, _ => by
      have hprobk := isProbabilityMeasure_map_iterate hT σ k
      have hmp : MeasurePreserving (T^[k]) σ (σ.map (T^[k])) := ⟨hT.iterate k, rfl⟩
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      have hsub := partitionEntropy_inf_le_add (μ := σ)
        (fun _ ↦ α.measurableSet_of_mem_dynamicalRefinement hα hT k)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hα (hT.iterate k))
      rw [hmp.partitionEntropy_preimage hα] at hsub
      have h1 := partitionEntropy_dynamicalRefinement_le_mul_log hT hα hcard k σ
      have h2 := @partitionEntropy_le_log_of_card_le X _ (σ.map (T^[k])) hprobk α hα M hcard
      push_cast; linarith

/-- **Cesàro empirical subadditivity bound** (Cao–Feng–Huang 2008, Lemma 2.4). -/
theorem partitionEntropy_dynamicalRefinement_div_le_cesaro {T : X → X} (hT : Measurable T)
    (ν : Measure X) [IsProbabilityMeasure ν] {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) {M n l : ℕ} (hcard : α.parts.card ≤ M)
    (hl : 1 ≤ l) (hnl : 2 * l ≤ n) :
    partitionEntropy ν (α.dynamicalRefinement T n) / (n : ℝ) ≤
      partitionEntropy (cesaroMeasure T ν 0 n) (α.dynamicalRefinement T l) / (l : ℝ) +
        (2 * (l : ℝ) / (n : ℝ)) * Real.log (M : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
  have hmeas_d (m : ℕ) : ∀ D ∈ (α.dynamicalRefinement T m).parts, MeasurableSet D :=
    fun _ ↦ α.measurableSet_of_mem_dynamicalRefinement hα hT m
  have hsplit : ∀ {σ : Measure X} [IsProbabilityMeasure σ] (a b : ℕ),
      partitionEntropy σ (α.dynamicalRefinement T (a + b)) ≤
        partitionEntropy σ (α.dynamicalRefinement T a) +
          partitionEntropy (σ.map (T^[a])) (α.dynamicalRefinement T b) := fun {σ} _ a b ↦ by
    have hmp : MeasurePreserving (T^[a]) σ (σ.map (T^[a])) := ⟨hT.iterate a, rfl⟩
    rw [Finpartition.dynamicalRefinement_add, ← hmp.partitionEntropy_preimage (hmeas_d b)]
    exact partitionEntropy_inf_le_add (hmeas_d a)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_d b) (hT.iterate a))
  have hblocks : ∀ (q : ℕ) (σ : Measure X) [IsProbabilityMeasure σ],
      partitionEntropy σ (α.dynamicalRefinement T (q * l)) ≤
        ∑ j ∈ Finset.range q, partitionEntropy (σ.map (T^[j * l])) (α.dynamicalRefinement T l) := by
    intro q; induction q with
    | zero => intro _ _; simp
    | succ q ih =>
      intro σ _; have hprobl := isProbabilityMeasure_map_iterate hT σ l
      rw [show (q + 1) * l = l + q * l by ring]
      refine (hsplit l (q * l)).trans ((add_le_add le_rfl (@ih _ hprobl)).trans_eq ?_)
      rw [Finset.sum_range_succ']
      simp only [zero_mul, Function.iterate_zero, Measure.map_id, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.map_map (hT.iterate (j * l)) (hT.iterate l), ← Function.iterate_add,
        show j * l + l = (j + 1) * l by ring]
  have hr_bound : ∀ r ∈ Finset.range l, partitionEntropy ν (α.dynamicalRefinement T n) ≤
      (∑ j ∈ Finset.range ((n - r) / l),
        partitionEntropy (ν.map (T^[r + j * l])) (α.dynamicalRefinement T l)) +
        2 * (l : ℝ) * Real.log (M : ℝ) := by
    intro r hr_mem; have hr : r < l := Finset.mem_range.mp hr_mem
    let q : ℕ := (n - r) / l; let s : ℕ := n - (r + q * l)
    have hrql_le : r + q * l ≤ n := by
      have : q * l ≤ n - r := by rw [mul_comm]; exact Nat.mul_div_le (n - r) l
      omega
    have hs_lt : s < l := by
      have h1 : n - r < (q + 1) * l := by rw [mul_comm]; exact Nat.lt_mul_div_succ (n - r) hl
      have h2 : (q + 1) * l = q * l + l := by ring
      omega
    have hprobr := isProbabilityMeasure_map_iterate hT ν r
    have hprobs := @isProbabilityMeasure_map_iterate X _ T hT _ hprobr (q * l)
    have h1 : partitionEntropy ν (α.dynamicalRefinement T n) ≤
        partitionEntropy ν (α.dynamicalRefinement T r) +
          partitionEntropy (ν.map (T^[r])) (α.dynamicalRefinement T (q * l + s)) := by
      rw [show n = r + (q * l + s) by omega]; exact hsplit r (q * l + s)
    have h2 := @hsplit (ν.map (T^[r])) hprobr (q * l) s
    have h3 : partitionEntropy (ν.map (T^[r])) (α.dynamicalRefinement T (q * l)) ≤
        ∑ j ∈ Finset.range q,
          partitionEntropy (ν.map (T^[r + j * l])) (α.dynamicalRefinement T l) :=
      (@hblocks q (ν.map (T^[r])) hprobr).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
        rw [Measure.map_map (hT.iterate (j * l)) (hT.iterate r), ← Function.iterate_add,
          add_comm (j * l) r]
    have hr_le := (partitionEntropy_dynamicalRefinement_le_mul_log hT hα hcard r ν).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.le) hlogM_nn)
    have hs_le :=
      (@partitionEntropy_dynamicalRefinement_le_mul_log X _ T hT α hα M hcard s _ hprobs).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_lt.le) hlogM_nn)
    linarith
  have hsum_r := Finset.sum_le_sum hr_bound
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_r
  let S := (Finset.range l).sigma fun r ↦ Finset.range ((n - r) / l)
  let φ : (_ : ℕ) × ℕ → ℕ := fun p ↦ p.1 + p.2 * l
  let g : ℕ → ℝ := fun i ↦ partitionEntropy (ν.map (T^[i])) (α.dynamicalRefinement T l)
  have hinj : Set.InjOn φ (S : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨r₁, j₁⟩ h₁ ⟨r₂, j₂⟩ h₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    dsimp only [φ] at heq
    have hr_eq : r₁ = r₂ := by
      have hm := congrArg (· % l) heq
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at hm
    subst hr_eq
    exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_right hl (Nat.add_left_cancel heq)))
  have hsub_range : S.image φ ⊆ Finset.range n := by
    rintro _ hi; obtain ⟨⟨r, j⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    have hjl : (j + 1) * l ≤ n - r := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left l (Nat.succ_le_of_lt hp.2)).trans (Nat.mul_div_le (n - r) l)
    have heq_mul : (j + 1) * l = j * l + l := by ring
    exact Finset.mem_range.mpr (by dsimp only [φ]; omega)
  have hdouble_le : (∑ r ∈ Finset.range l, ∑ j ∈ Finset.range ((n - r) / l), g (r + j * l)) ≤
      ∑ i ∈ Finset.range n, g i := by
    rw [← Finset.sum_sigma (Finset.range l) (fun r ↦ Finset.range ((n - r) / l))
      (fun p ↦ g (φ p)), ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun i _ _ ↦ ?_
    have := isProbabilityMeasure_map_iterate hT ν i; exact partitionEntropy_nonneg _
  have hces := partitionEntropy_cesaroMeasure_ge hT ν 0 hn1 (α.dynamicalRefinement T l)
  rw [show Finset.Ico 0 (0 + n) = Finset.range n by simp, one_div, inv_mul_le_iff₀ hn_pos] at hces
  have htot := hsum_r.trans (add_le_add (hdouble_le.trans hces) le_rfl)
  rw [div_le_iff₀ hn_pos]
  calc partitionEntropy ν (α.dynamicalRefinement T n)
      ≤ (partitionEntropy (cesaroMeasure T ν 0 n) (α.dynamicalRefinement T l) * (n : ℝ) +
          2 * (l : ℝ) * (l : ℝ) * Real.log (M : ℝ)) / (l : ℝ) := by
        rw [le_div_iff₀ hl_pos]; linarith [htot]
    _ = (partitionEntropy (cesaroMeasure T ν 0 n) (α.dynamicalRefinement T l) / (l : ℝ) +
          2 * (l : ℝ) / (n : ℝ) * Real.log (M : ℝ)) * (n : ℝ) := by
        field_simp [hl_pos.ne', hn_pos.ne']

/-- **One-step Cesàro empirical entropy increment bound** (Feng–Huang 2012, Lemma 5.1(1)). -/
theorem abs_partitionEntropy_cesaro_succ_sub_le {T : X → X} (hT : Measurable T)
    (μ : Measure X) [IsProbabilityMeasure μ] {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) {M n : ℕ} (hcard : α.parts.card ≤ M) (hn : 1 ≤ n) :
    |partitionEntropy (cesaroMeasure T μ 0 (n + 1)) α -
        partitionEntropy (cesaroMeasure T μ 0 n) α| ≤
      (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (3 * (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
  let ρ₁ := cesaroMeasure T μ 0 n; let ρ₂ := μ.map (T^[n]); let ρ := cesaroMeasure T μ 0 (n + 1)
  have hprob₁ : IsProbabilityMeasure ρ₁ := isProbabilityMeasure_cesaroMeasure hT μ 0 hn
  have hprob₂ : IsProbabilityMeasure ρ₂ := isProbabilityMeasure_map_iterate hT μ n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  have hM1 : 1 ≤ M := one_le_bound_of_card_parts_le μ hcard
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let t : ℝ := (n : ℝ) / ((n + 1 : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ n) hn1_pos.le
  have h1_sub_t : 1 - t = 1 / ((n + 1 : ℕ) : ℝ) := by
    dsimp only [t]; push_cast; field_simp [hn1_pos.ne']; ring
  have hmix : ∀ A ∈ α.parts, ρ.real A = t * ρ₁.real A + (1 - t) * ρ₂.real A := fun A _ ↦ by
    dsimp only [ρ, ρ₁, ρ₂, t]
    rw [h1_sub_t, cesaroMeasure_zero_add_real hT μ hn le_rfl A, cesaroMeasure_one_right,
      Nat.cast_one]
  have hlow := partitionEntropy_convex_comb_ge ⟨ht0, ht1⟩ hmix
  have hupp := @partitionEntropy_convex_comb_le_add_binEntropy X _ ρ₁ ρ₂ ρ hprob₁ hprob₂ α hα t
    ⟨ht0, ht1⟩ hmix
  have hH₁_nn : 0 ≤ partitionEntropy ρ₁ α := @partitionEntropy_nonneg X _ ρ₁ hprob₁ α
  have hH₂_nn : 0 ≤ partitionEntropy ρ₂ α := @partitionEntropy_nonneg X _ ρ₂ hprob₂ α
  have hH₁_le : partitionEntropy ρ₁ α ≤ Real.log (M : ℝ) :=
    @partitionEntropy_le_log_of_card_le X _ ρ₁ hprob₁ α hα M hcard
  have hH₂_le : partitionEntropy ρ₂ α ≤ Real.log (M : ℝ) :=
    @partitionEntropy_le_log_of_card_le X _ ρ₂ hprob₂ α hα M hcard
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (3 * (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
    refine Real.log_le_log hM_pos ?_
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    nlinarith
  have ht_sub : t - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by linarith [h1_sub_t]
  change |partitionEntropy ρ α - partitionEntropy ρ₁ α| ≤ _; rw [abs_le]; constructor
  · have h1 : (t - 1) * partitionEntropy ρ₁ α + (1 - t) * partitionEntropy ρ₂ α ≤
        partitionEntropy ρ α - partitionEntropy ρ₁ α := by linarith [hlow]
    rw [ht_sub, h1_sub_t] at h1
    have h2 := mul_le_mul_of_nonneg_left (hH₁_le.trans hlogM_le) hinv_nn
    have h3 : 0 ≤ (1 / ((n + 1 : ℕ) : ℝ)) * partitionEntropy ρ₂ α := by positivity
    linarith
  · have hnml_1 : Real.negMulLog (1 - t) =
        (1 / ((n + 1 : ℕ) : ℝ)) * Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [h1_sub_t, Real.negMulLog, one_div, Real.log_inv]; ring
    have hnml_t : Real.negMulLog t ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [Real.negMulLog]
      have hlog_inv : -Real.log t = Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        dsimp only [t]; rw [← Real.log_inv, inv_div]
      have hle_one_div : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)).trans_eq
          (by push_cast; field_simp [hn_pos.ne']; ring)
      calc -t * Real.log t = t * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by rw [← hlog_inv]; ring
        _ ≤ t * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hle_one_div ht0
        _ = 1 / ((n + 1 : ℕ) : ℝ) := by dsimp only [t]; field_simp [hn_pos.ne', hn1_pos.ne']
    have hone_le_log3 : (1 : ℝ) ≤ Real.log 3 :=
      Real.log_exp 1 ▸ (Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three).le
    have hM_le_sq : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) ^ 2) :=
      Real.log_le_log hM_pos (by have := Nat.one_le_cast (α := ℝ).mpr hM1; nlinarith)
    have hlog_prod : Real.log 3 + Real.log ((M : ℝ) ^ 2) + Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (3 * (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by norm_num) (pow_ne_zero 2 hM_pos.ne'),
        ← Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM_pos.ne')) hn1_pos.ne']
    have hsub1 : partitionEntropy ρ α - partitionEntropy ρ₁ α ≤
        (t - 1) * partitionEntropy ρ₁ α + (1 - t) * partitionEntropy ρ₂ α +
          Real.negMulLog t + Real.negMulLog (1 - t) := by linarith [hupp]
    rw [ht_sub, hnml_1, h1_sub_t] at hsub1
    have hneg1 : -(1 / ((n + 1 : ℕ) : ℝ)) * partitionEntropy ρ₁ α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hinv_nn) hH₁_nn
    have hpos2 := mul_le_mul_of_nonneg_left hH₂_le hinv_nn
    have hstep1 : partitionEntropy ρ α - partitionEntropy ρ₁ α ≤
        (1 / ((n + 1 : ℕ) : ℝ)) * (Real.log (M : ℝ) + 1 + Real.log ((n + 1 : ℕ) : ℝ)) := by linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) hinv_nn)

/-- **Cesàro empirical mixture bound** (Feng–Huang 2012, Lemma 5.1(2)). -/
theorem abs_partitionEntropy_cesaro_add_sub_le {T : X → X} (hT : Measurable T)
    (μ : Measure X) [IsProbabilityMeasure μ] {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ A ∈ α.parts, MeasurableSet A) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    |partitionEntropy (cesaroMeasure T μ 0 (n + m)) α -
        ((n : ℝ) / ((n + m : ℕ) : ℝ)) * partitionEntropy (cesaroMeasure T μ 0 n) α -
        ((m : ℝ) / ((n + m : ℕ) : ℝ)) * partitionEntropy (cesaroMeasure T μ n m) α| ≤
      Real.log 2 := by
  let ρ₁ := cesaroMeasure T μ 0 n; let ρ₂ := cesaroMeasure T μ n m
  let ρ := cesaroMeasure T μ 0 (n + m)
  have hprob₁ : IsProbabilityMeasure ρ₁ := isProbabilityMeasure_cesaroMeasure hT μ 0 hn
  have hprob₂ : IsProbabilityMeasure ρ₂ := isProbabilityMeasure_cesaroMeasure hT μ n hm
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (n : ℝ) / ((n + m : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right n m) hnm_pos.le
  have h1_sub_t : 1 - t = (m : ℝ) / ((n + m : ℕ) : ℝ) := by
    dsimp only [t]; push_cast; field_simp [hnm_pos.ne']; ring
  have hmix : ∀ A ∈ α.parts, ρ.real A = t * ρ₁.real A + (1 - t) * ρ₂.real A := fun A _ ↦ by
    dsimp only [ρ, ρ₁, ρ₂, t]; rw [h1_sub_t, cesaroMeasure_zero_add_real hT μ hn hm A]
  have hlow := partitionEntropy_convex_comb_ge ⟨ht0, ht1⟩ hmix
  have hupp := @partitionEntropy_convex_comb_le_add_log_two X _ ρ₁ ρ₂ ρ hprob₁ hprob₂ α hα t
    ⟨ht0, ht1⟩ hmix
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← h1_sub_t]
  change |partitionEntropy ρ α - t * partitionEntropy ρ₁ α - (1 - t) * partitionEntropy ρ₂ α| ≤ _
  rw [abs_le]; constructor <;> linarith

end CesaroBounds

/-! ### Part 4: Feng–Huang Ceiling Limsup Inequality -/

section CeilingLimsup

private lemma measurable_natCeil : Measurable (Nat.ceil : ℝ → ℕ) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 by ext t; simp]
    exact isClosed_Iic.measurableSet
  · have hset : (Nat.ceil : ℝ → ℕ) ⁻¹' {k + 1} = Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
      refine ⟨fun h ↦ ⟨?_, by rw [← h]; exact Nat.le_ceil t⟩, fun ⟨hgt, hle⟩ ↦ ?_⟩
      · by_contra! hle; have := Nat.ceil_le.mpr hle; omega
      · have h1 := Nat.ceil_le.mpr hle
        have h2 : ¬ ⌈t⌉₊ ≤ k := fun hc ↦ hgt.not_ge ((Nat.le_ceil t).trans (by exact_mod_cast hc))
        omega
    rw [hset]; exact measurableSet_Ioc

private lemma intervalIntegrable_natCeil_div (u : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, |u n| ≤ B) (a : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntervalIntegrable (fun t : ℝ ↦ u ⌈a * t⌉₊ / t) volume α β := by
  have hmeas : Measurable (fun t : ℝ ↦ u ⌈a * t⌉₊ / t) :=
    (((measurable_of_countable u).comp measurable_natCeil).comp
      (measurable_const.mul measurable_id)).div measurable_id
  have hmin_pos : 0 < min α β := lt_min hα hβ
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := B / min α β))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmin_pos.trans ht.1)]
  exact div_le_div₀ hB (hu _) hmin_pos ht.1.le

private lemma integral_natCeil_mul_div_eq (u : ℕ → ℝ) {a α β : ℝ} (ha : 0 < a) :
    (∫ t in α..β, u ⌈a * t⌉₊ / t) = ∫ s in (a * α)..(a * β), u ⌈s⌉₊ / s := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ u ⌈s⌉₊ / s) (a := α) (b := β) ha.ne'
  simp only [smul_eq_mul] at hcomp
  have hlhs : (∫ t in α..β, u ⌈a * t⌉₊ / (a * t)) = a⁻¹ * ∫ t in α..β, u ⌈a * t⌉₊ / t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; field_simp [ha.ne']
  exact mul_left_cancel₀ (inv_ne_zero ha.ne') (hlhs ▸ hcomp)

private lemma abs_integral_natCeil_sub_div_le (u : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, |u n| ≤ B) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {K N : ℕ} (hK : 1 ≤ K) (hN : K ≤ N) :
    |∫ t in (K : ℝ)..(N : ℝ), (u ⌈c * t⌉₊ - u ⌈r * t⌉₊) / t| ≤
      2 * (B / min r c) * |c - r| := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hK.trans hN)
  have hint_c := intervalIntegrable_natCeil_div u hB hu c hK_pos hN_pos
  have hint_r := intervalIntegrable_natCeil_div u hB hu r hK_pos hN_pos
  rw [show (fun t : ℝ ↦ (u ⌈c * t⌉₊ - u ⌈r * t⌉₊) / t) =
      fun t : ℝ ↦ u ⌈c * t⌉₊ / t - u ⌈r * t⌉₊ / t by ext t; ring,
    intervalIntegral.integral_sub hint_c hint_r,
    integral_natCeil_mul_div_eq u hc, integral_natCeil_mul_div_eq u hr]
  have hint1 : ∀ x y : ℝ, 0 < x → 0 < y →
      IntervalIntegrable (fun s : ℝ ↦ u ⌈s⌉₊ / s) volume x y := fun x y hx hy ↦ by
    simpa only [one_mul] using intervalIntegrable_natCeil_div u hB hu 1 hx hy
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hint1 (c * K) (r * K) (by positivity) (by positivity))
    (hint1 (r * K) (r * N) (by positivity) (by positivity))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hint1 (c * K) (r * N) (by positivity) (by positivity))
    (hint1 (r * N) (c * N) (by positivity) (by positivity))
  rw [show (∫ s in (c * (K : ℝ))..(c * (N : ℝ)), u ⌈s⌉₊ / s) -
      (∫ s in (r * (K : ℝ))..(r * (N : ℝ)), u ⌈s⌉₊ / s) =
      (∫ s in (c * (K : ℝ))..(r * (K : ℝ)), u ⌈s⌉₊ / s) +
        (∫ s in (r * (N : ℝ))..(c * (N : ℝ)), u ⌈s⌉₊ / s) by linarith]
  have hbd_M : ∀ (M : ℕ), 1 ≤ M → ∀ x y : ℝ,
      min r c * (M : ℝ) ≤ min x y → |y - x| = |c - r| * (M : ℝ) →
      |∫ s in x..y, u ⌈s⌉₊ / s| ≤ (B / min r c) * |c - r| := by
    intro M hM x y hmin hlen
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hm_pos : 0 < min r c := lt_min hr hc
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B / (min r c * (M : ℝ))) (f := fun s : ℝ ↦ u ⌈s⌉₊ / s) (a := x) (b := y)
      fun s hs ↦ by
        have hs_gt : min r c * (M : ℝ) < s := hmin.trans_lt hs.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ((mul_pos hm_pos hM_pos).trans hs_gt)]
        exact div_le_div₀ hB (hu _) (mul_pos hm_pos hM_pos) hs_gt.le
    rw [Real.norm_eq_abs, hlen] at hnorm
    exact hnorm.trans_eq (by field_simp [hm_pos.ne', hM_pos.ne'])
  have h1 := hbd_M K hK (c * K) (r * K)
    (by rw [min_comm (c * (K : ℝ)) (r * (K : ℝ)), ← min_mul_of_nonneg _ _ (Nat.cast_nonneg K)])
    (by rw [← sub_mul, abs_mul, abs_of_nonneg (a := (K : ℝ)) (Nat.cast_nonneg K), abs_sub_comm])
  have h2 := hbd_M N (hK.trans hN) (r * N) (c * N)
    (by rw [← min_mul_of_nonneg _ _ (Nat.cast_nonneg N)])
    (by rw [← sub_mul, abs_mul, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)])
  linarith [abs_add_le (∫ s in (c * (K : ℝ))..(r * (K : ℝ)), u ⌈s⌉₊ / s)
    (∫ s in (r * (N : ℝ))..(c * (N : ℝ)), u ⌈s⌉₊ / s)]

private lemma abs_sub_le_sum_range (u : ℕ → ℝ) (m L : ℕ) {k : ℕ} (hmk : m ≤ k) (hkL : k ≤ m + L) :
    |u k - u m| ≤ ∑ i ∈ Finset.range L, |u (m + i + 1) - u (m + i)| := by
  have hd : k - m ≤ L := by omega
  rw [show k = m + (k - m) by omega]
  have htel : ∀ d : ℕ, |u (m + d) - u m| ≤
      ∑ i ∈ Finset.range d, |u (m + i + 1) - u (m + i)| := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, show m + (d + 1) = m + d + 1 by omega,
        show u (m + d + 1) - u m = (u (m + d) - u m) + (u (m + d + 1) - u (m + d)) by ring]
      linarith [abs_add_le (u (m + d) - u m) (u (m + d + 1) - u (m + d))]
  exact (htel (k - m)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hd) fun _ _ _ ↦ abs_nonneg _)

private lemma exists_threshold_unit_integral_diff (u : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, |u n| ≤ B) (hdiff : Tendsto (fun n ↦ |u (n + 1) - u n|) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ ⦃K N : ℕ⦄, N₁ ≤ K → K ≤ N →
      |(∫ t in (K : ℝ)..(N : ℝ), u ⌈a * t⌉₊ / t) -
          ∑ n ∈ Finset.Ico K N, u ⌈a * (n : ℝ)⌉₊ / (n : ℝ)| ≤
        ε * (∑ n ∈ Finset.Ico K N, (1 / (n : ℝ))) + B := by
  let L : ℕ := ⌈a⌉₊
  have hδ : 0 < ε / ((L : ℝ) + 1) := by positivity
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hdiff (ε / ((L : ℝ) + 1)) hδ
  obtain ⟨N₁, hN₁_gt⟩ := exists_nat_gt ((M₀ : ℝ) / a)
  refine ⟨max 1 N₁, le_max_left 1 N₁, fun K N hK hKN ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 N₁).trans hK
  have hint_sum : ∀ d : ℕ, (∫ t in (K : ℝ)..((K + d : ℕ) : ℝ), u ⌈a * t⌉₊ / t) =
      ∑ n ∈ Finset.Ico K (K + d), ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u ⌈a * t⌉₊ / t := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
      have hKd_pos : (0 : ℝ) < ((K + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hKd1_pos : (0 : ℝ) < ((K + d + 1 : ℕ) : ℝ) := by positivity
      rw [show K + (d + 1) = K + d + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← ih,
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_natCeil_div u hB hu a hK_pos hKd_pos)
          (intervalIntegrable_natCeil_div u hB hu a hKd_pos hKd1_pos)]
  have htel_eq : ∀ m : ℕ,
      ∑ n ∈ Finset.Ico K (K + m), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
        1 / (K : ℝ) - 1 / ((K + m : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [show K + (m + 1) = (K + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihm]; ring
  have hunit : ∀ n ∈ Finset.Ico K N,
      |(∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u ⌈a * t⌉₊ / t) -
          u ⌈a * (n : ℝ)⌉₊ / (n : ℝ)| ≤
        ε * (1 / (n : ℝ)) + B * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro n hn_mem
    have hnK : K ≤ n := (Finset.mem_Ico.mp hn_mem).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hK1.trans hnK)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hM₀_le : M₀ ≤ ⌈a * (n : ℝ)⌉₊ := by
      have hN₁_le : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N₁).trans (hK.trans hnK)
      have hgt : (M₀ : ℝ) < a * (n : ℝ) := by have := (div_lt_iff₀ ha).mp hN₁_gt; nlinarith
      exact Nat.cast_le.mp (hgt.le.trans (Nat.le_ceil _))
    have hconst_int : (∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u ⌈a * (n : ℝ)⌉₊ / (n : ℝ)) =
        u ⌈a * (n : ℝ)⌉₊ / (n : ℝ) := by
      simp [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one]
    rw [← hconst_int, ← intervalIntegral.integral_sub
      (intervalIntegrable_natCeil_div u hB hu a hn_pos hn1_pos) intervalIntegrable_const]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε * (1 / (n : ℝ)) + B * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
      (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (f := fun t : ℝ ↦ u ⌈a * t⌉₊ / t - u ⌈a * (n : ℝ)⌉₊ / (n : ℝ)) fun t ht ↦ by
        rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
        have ht_pos : 0 < t := hn_pos.trans ht.1
        have hceil_lo : ⌈a * (n : ℝ)⌉₊ ≤ ⌈a * t⌉₊ :=
          Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left ht.1.le ha.le)
        have hceil_hi : ⌈a * t⌉₊ ≤ ⌈a * (n : ℝ)⌉₊ + L := Nat.ceil_le.mpr (by
          have h1 := mul_le_mul_of_nonneg_left ht.2 ha.le
          have h2 := Nat.le_ceil (a * (n : ℝ))
          have h3 : a ≤ (L : ℝ) := Nat.le_ceil a
          push_cast at h1 ⊢; linarith)
        have hstep_u : |u ⌈a * t⌉₊ - u ⌈a * (n : ℝ)⌉₊| ≤ ε := by
          refine (abs_sub_le_sum_range u _ L hceil_lo hceil_hi).trans ?_
          calc (∑ i ∈ Finset.range L, |u (⌈a * (n : ℝ)⌉₊ + i + 1) - u (⌈a * (n : ℝ)⌉₊ + i)|)
              ≤ ∑ _i ∈ Finset.range L, (ε / ((L : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ by
                simpa [Real.dist_eq] using (hM₀ (⌈a * (n : ℝ)⌉₊ + i) (by omega)).le
            _ = (L : ℝ) * (ε / ((L : ℝ) + 1)) := by simp
            _ ≤ ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hδ.le
            _ = ε := mul_div_cancel₀ ε (by positivity)
        rw [Real.norm_eq_abs, show u ⌈a * t⌉₊ / t - u ⌈a * (n : ℝ)⌉₊ / (n : ℝ) =
          (u ⌈a * t⌉₊ - u ⌈a * (n : ℝ)⌉₊) / t + u ⌈a * (n : ℝ)⌉₊ * (1 / t - 1 / (n : ℝ)) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos ht_pos]
          exact ((div_le_div_of_nonneg_right hstep_u ht_pos.le).trans
            (div_le_div_of_nonneg_left hε.le hn_pos ht.1.le)).trans_eq (by ring)
        · rw [abs_mul]
          have h1 := one_div_le_one_div_of_le hn_pos ht.1.le
          have h2 := one_div_le_one_div_of_le ht_pos ht.2
          exact mul_le_mul (hu _) (by rw [abs_of_nonpos (by linarith)]; linarith)
            (abs_nonneg _) hB
    simpa [Real.norm_eq_abs, show |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 by push_cast; norm_num]
      using hnorm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKN
  have htel_inv : ∑ n ∈ Finset.Ico K (K + d), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [htel_eq d]
    have hK_ge1 : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK1) (by positivity)
    linarith [show (0 : ℝ) ≤ 1 / ((K + d : ℕ) : ℝ) by positivity]
  rw [hint_sum d, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hunit)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left htel_inv hB]

private lemma harmonic_dyadic_ge {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    (m : ℝ) * (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ico K (2 ^ m * K), (1 / (n : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let A : ℕ := 2 ^ m * K
    have hA_ge1 : 1 ≤ A := Nat.mul_pos (Nat.two_pow_pos m) hK
    have hKA : K ≤ A := le_mul_of_one_le_left (Nat.zero_le K) (Nat.two_pow_pos m)
    have hpow : 2 ^ (m + 1) * K = 2 * A := by dsimp only [A]; ring
    rw [hpow, ← Finset.sum_Ico_consecutive _ hKA (by omega : A ≤ 2 * A)]
    have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA_ge1
    have hblock : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ico A (2 * A), (1 / (n : ℝ)) := by
      calc (1 / 2 : ℝ) = (A : ℝ) * (1 / ((2 * A : ℕ) : ℝ)) := by
              push_cast; field_simp [hA_pos.ne']
        _ = ∑ _n ∈ Finset.Ico A (2 * A), (1 / ((2 * A : ℕ) : ℝ)) := by
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              congr 1; exact_mod_cast (show A = 2 * A - A by omega)
        _ ≤ ∑ n ∈ Finset.Ico A (2 * A), (1 / (n : ℝ)) := Finset.sum_le_sum fun n hn ↦
              one_div_le_one_div_of_le (Nat.cast_pos.mpr (hA_ge1.trans (Finset.mem_Ico.mp hn).1))
                (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le)
    change ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
      (∑ n ∈ Finset.Ico K A, (1 / (n : ℝ))) + ∑ n ∈ Finset.Ico A (2 * A), (1 / (n : ℝ))
    push_cast; linarith

/-- **Ceiling-difference limsup nonnegativity** (Feng–Huang): if $u_0, \dots, u_{p-1} : \mathbb{N}
\to \mathbb{R}$ are bounded sequences with $|u_j(n + 1) - u_j(n)| \to 0$ as $n \to \infty$, and
$c_j > 0$, $r_j > 0$ for all $j$, then
$$0 \le \limsup_{n \to \infty} \sum_{j=0}^{p-1}
  \bigl(u_j(\lceil c_j n \rceil_+) - u_j(\lceil r_j n \rceil_+)\bigr).$$ -/
theorem limsup_sum_natCeil_sub_nonneg {p : ℕ} (u : Fin p → ℕ → ℝ)
    (hbdd : ∀ j, ∃ B, ∀ n, |u j n| ≤ B)
    (hdiff : ∀ j, Tendsto (fun n ↦ |u j (n + 1) - u j n|) atTop (𝓝 0))
    (c r : Fin p → ℝ) (hc : ∀ j, 0 < c j) (hr : ∀ j, 0 < r j) :
    0 ≤ limsup (fun n : ℕ ↦ ∑ j : Fin p, (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊))
      atTop := by
  classical
  let f : ℕ → ℝ := fun n ↦ ∑ j : Fin p, (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊)
  choose B₀ hB₀ using hbdd
  let B : Fin p → ℝ := fun j ↦ max (B₀ j) 0
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ le_max_right _ _
  have hB : ∀ j n, |u j n| ≤ B j := fun j n ↦ (hB₀ j n).trans (le_max_left _ _)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of ⟨∑ j : Fin p, 2 * B j, fun n ↦ Finset.sum_le_sum fun j _ ↦ by
      linarith [le_abs_self (u j ⌈c j * (n : ℝ)⌉₊), neg_le_abs (u j ⌈r j * (n : ℝ)⌉₊),
        hB j ⌈c j * (n : ℝ)⌉₊, hB j ⌈r j * (n : ℝ)⌉₊]⟩
  by_contra! hlt
  let δ : ℝ := -(limsup f atTop) / 2
  have hδ_def : δ = -(limsup f atTop) / 2 := rfl
  have hδ_pos : 0 < δ := by linarith
  have hev_lt : ∀ᶠ n : ℕ in atTop, f n < -δ :=
    eventually_lt_of_limsup_lt (by linarith) hbdd_above
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_lt
  let ε : ℝ := δ / (4 * (p : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  choose N₁ _ hN₁_bd using fun j : Fin p ↦
    exists_threshold_unit_integral_diff (u j) (hB_nn j) (hB j) (hdiff j) (hc j) hε_pos
  choose N₂ _ hN₂_bd using fun j : Fin p ↦
    exists_threshold_unit_integral_diff (u j) (hB_nn j) (hB j) (hdiff j) (hr j) hε_pos
  let K : ℕ := max (max 1 N₀) (Finset.univ.sup fun j : Fin p ↦ max (N₁ j) (N₂ j))
  have hK1 : 1 ≤ K := le_trans (le_max_left 1 N₀) (le_max_left _ _)
  have hKN₀ : N₀ ≤ K := le_trans (le_max_right 1 N₀) (le_max_left _ _)
  let C_tot : ℝ := ∑ j : Fin p, (2 * (B j / min (r j) (c j)) * |c j - r j| + 2 * B j)
  have hH_bound : ∀ N : ℕ, K ≤ N →
      (δ / 2) * (∑ n ∈ Finset.Ico K N, (1 / (n : ℝ))) ≤ C_tot := by
    intro N hKN
    let H := ∑ n ∈ Finset.Ico K N, (1 / (n : ℝ))
    have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hupper : ∑ n ∈ Finset.Ico K N, f n / (n : ℝ) ≤ -δ * H := by
      refine (Finset.sum_le_sum fun n hn ↦ ?_).trans_eq (by rw [← Finset.mul_sum])
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hK1.trans (Finset.mem_Ico.mp hn).1)
      have hfn : f n ≤ -δ := (hN₀ n (hKN₀.trans (Finset.mem_Ico.mp hn).1)).le
      exact (div_le_div_of_nonneg_right hfn hn_pos.le).trans_eq (by ring)
    have hj_lower : ∀ j : Fin p,
        -(2 * (B j / min (r j) (c j)) * |c j - r j| + 2 * B j + 2 * ε * H) ≤
          ∑ n ∈ Finset.Ico K N,
            (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊) / (n : ℝ) := by
      intro j
      have hsup_j : max (N₁ j) (N₂ j) ≤ K :=
        le_trans (Finset.le_sup (f := fun i ↦ max (N₁ i) (N₂ i)) (Finset.mem_univ j))
          (le_max_right _ _)
      have hIc := hN₁_bd j ((le_max_left _ _).trans hsup_j) hKN
      have hIr := hN₂_bd j ((le_max_right _ _).trans hsup_j) hKN
      have hIm := abs_integral_natCeil_sub_div_le (u j) (hB_nn j) (hB j) (hc j) (hr j) hK1 hKN
      have hint_c := intervalIntegrable_natCeil_div (u j) (hB_nn j) (hB j) (c j)
        (Nat.cast_pos.mpr hK1) (Nat.cast_pos.mpr (hK1.trans hKN))
      have hint_r := intervalIntegrable_natCeil_div (u j) (hB_nn j) (hB j) (r j)
        (Nat.cast_pos.mpr hK1) (Nat.cast_pos.mpr (hK1.trans hKN))
      rw [show (fun t : ℝ ↦ (u j ⌈c j * t⌉₊ - u j ⌈r j * t⌉₊) / t) =
          fun t : ℝ ↦ u j ⌈c j * t⌉₊ / t - u j ⌈r j * t⌉₊ / t by ext t; ring,
        intervalIntegral.integral_sub hint_c hint_r] at hIm
      rw [show (∑ n ∈ Finset.Ico K N,
          (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊) / (n : ℝ)) =
          (∑ n ∈ Finset.Ico K N, u j ⌈c j * (n : ℝ)⌉₊ / (n : ℝ)) -
            (∑ n ∈ Finset.Ico K N, u j ⌈r j * (n : ℝ)⌉₊ / (n : ℝ)) by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring]
      rw [abs_le] at hIc hIr hIm
      dsimp only [H]; linarith
    have hsum_swap : ∑ n ∈ Finset.Ico K N, f n / (n : ℝ) =
        ∑ j : Fin p, ∑ n ∈ Finset.Ico K N,
          (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊) / (n : ℝ) := by
      dsimp only [f]; simp_rw [Finset.sum_div]; exact Finset.sum_comm
    have hlower := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_lower j
    simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← hsum_swap] at hlower
    have h2pε : (p : ℝ) * (2 * ε) ≤ δ / 2 := by
      dsimp only [ε]
      rw [show (p : ℝ) * (2 * (δ / (4 * (p : ℝ) + 1))) =
        (2 * (p : ℝ) * δ) / (4 * (p : ℝ) + 1) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2pεH : (p : ℝ) * (2 * ε * H) ≤ (δ / 2) * H := by
      calc (p : ℝ) * (2 * ε * H) = ((p : ℝ) * (2 * ε)) * H := by ring
        _ ≤ (δ / 2) * H := mul_le_mul_of_nonneg_right h2pε hH_nn
    dsimp only [C_tot]
    simp only [Finset.sum_add_distrib]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C_tot / (δ / 2) * 2)
  have h1 := hH_bound (2 ^ m * K) (le_mul_of_one_le_left (Nat.zero_le K) (Nat.two_pow_pos m))
  have h3 := mul_le_mul_of_nonneg_left (harmonic_dyadic_ge hK1 m) (by positivity : 0 ≤ δ / 2)
  have h4 := (div_lt_iff₀ (half_pos hδ_pos)).mp (by linarith : C_tot / (δ / 2) < (m : ℝ) / 2)
  linarith

end CeilingLimsup

/-! ### Part 5: Compact Zero-Dimensional Metric Borel Extension with Borel Section -/

section ZeroDimExtension

universe u

open scoped PiCountable

private structure FineBallCover (X : Type u) [MetricSpace X] where
  centers : ℕ → Finset X
  cover : ∀ (m : ℕ) (x : X), ∃ c ∈ centers m, x ∈ Metric.closedBall c (1 / ((m + 1 : ℕ) : ℝ))

private noncomputable def mkFineBallCover (X : Type u) [MetricSpace X] [CompactSpace X] :
    FineBallCover X := by
  classical
  have hex : ∀ m : ℕ, ∃ F : Finset X,
      (Set.univ : Set X) ⊆ ⋃ c ∈ F, Metric.ball c (1 / ((m + 1 : ℕ) : ℝ)) := fun m ↦
    isCompact_univ.elim_finite_subcover (fun c : X ↦ Metric.ball c (1 / ((m + 1 : ℕ) : ℝ)))
      (fun _ ↦ Metric.isOpen_ball) fun x _ ↦
        Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
  refine ⟨fun m ↦ (hex m).choose, fun m x ↦ ?_⟩
  obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp ((hex m).choose_spec (Set.mem_univ x))
  exact ⟨c, hcF, Metric.ball_subset_closedBall hxc⟩

private noncomputable def centerEnum {X : Type u} [MetricSpace X] (C : FineBallCover X)
    (m : ℕ) : Fin (Fintype.card ↥(C.centers m)) ≃ ↥(C.centers m) :=
  (Fintype.equivFin ↥(C.centers m)).symm

private lemma exists_centerIdx {X : Type u} [MetricSpace X] (C : FineBallCover X)
    (m : ℕ) (x : X) : ∃ r : ℕ, ∃ hr : r < Fintype.card ↥(C.centers m),
      x ∈ Metric.closedBall (centerEnum C m ⟨r, hr⟩).val (1 / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨c, hc, hxc⟩ := C.cover m x
  let r := (centerEnum C m).symm ⟨c, hc⟩
  exact ⟨r.val, r.isLt, by simpa [r] using hxc⟩

private noncomputable def borelBallSelector {X : Type u} [MetricSpace X]
    (C : FineBallCover X) (m : ℕ) (x : X) : ↥(C.centers m) := by
  classical
  exact centerEnum C m
    ⟨Nat.find (exists_centerIdx C m x), (Nat.find_spec (exists_centerIdx C m x)).1⟩

private lemma mem_closedBall_borelBallSelector {X : Type u} [MetricSpace X]
    (C : FineBallCover X) (m : ℕ) (x : X) :
    x ∈ Metric.closedBall (borelBallSelector C m x).val (1 / ((m + 1 : ℕ) : ℝ)) := by
  classical
  exact (Nat.find_spec (exists_centerIdx C m x)).2

private lemma measurable_borelBallSelector {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : FineBallCover X) (m : ℕ) :
    Measurable[‹MeasurableSpace X›, borel ↥(C.centers m)] (borelBallSelector C m) := by
  classical
  let _ : MeasurableSpace ↥(C.centers m) := borel ↥(C.centers m)
  have _ : BorelSpace ↥(C.centers m) := ⟨rfl⟩
  refine measurable_to_countable' fun c₀ ↦ ?_
  let r₀ := (centerEnum C m).symm c₀
  have hpre : borelBallSelector C m ⁻¹' {c₀} =
      Metric.closedBall (centerEnum C m r₀).val (1 / ((m + 1 : ℕ) : ℝ)) \
        ⋃ j ∈ Finset.univ.filter (· < r₀),
          Metric.closedBall (centerEnum C m j).val (1 / ((m + 1 : ℕ) : ℝ)) := by
    ext x
    simp only [borelBallSelector, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    have heq_iff : centerEnum C m
        ⟨Nat.find (exists_centerIdx C m x), (Nat.find_spec (exists_centerIdx C m x)).1⟩ = c₀ ↔
        Nat.find (exists_centerIdx C m x) = r₀.val := by
      constructor
      · intro h; subst h; simp [r₀]
      · intro h; rw [← (centerEnum C m).apply_symm_apply c₀]; congr 1; ext; exact h
    rw [heq_iff, Nat.find_eq_iff]
    exact ⟨fun ⟨⟨_, hx⟩, hmin⟩ ↦ ⟨hx, fun j hj hxj ↦ hmin j.val hj ⟨j.isLt, hxj⟩⟩,
      fun ⟨hx, hmin⟩ ↦ ⟨⟨r₀.isLt, hx⟩, fun j hj ⟨hjk, hxj⟩ ↦ hmin ⟨j, hjk⟩ hj hxj⟩⟩
  rw [hpre]
  exact Metric.isClosed_closedBall.measurableSet.diff
    (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)

private lemma eq_of_forall_mem_closedBall {X : Type u} [MetricSpace X] {x y : X}
    {c : ℕ → X} (hx : ∀ m : ℕ, x ∈ Metric.closedBall (c m) (1 / ((m + 1 : ℕ) : ℝ)))
    (hy : ∀ m : ℕ, y ∈ Metric.closedBall (c m) (1 / ((m + 1 : ℕ) : ℝ))) : x = y := by
  refine dist_le_zero.mp (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm1 : (2 : ℝ) / ε < ((m + 1 : ℕ) : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hlt : 2 / ((m + 1 : ℕ) : ℝ) < ε :=
    (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hm1 |>.trans_eq (mul_comm _ _))
  calc dist x y ≤ dist x (c m) + dist (c m) y := dist_triangle x (c m) y
    _ = dist x (c m) + dist y (c m) := by rw [dist_comm (c m) y]
    _ ≤ 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) :=
        add_le_add (Metric.mem_closedBall.mp (hx m)) (Metric.mem_closedBall.mp (hy m))
    _ = 2 / ((m + 1 : ℕ) : ℝ) := by ring
    _ < ε := hlt

private lemma borel_subtype_le_comap {α : Type*} [TopologicalSpace α] (s : Set α) :
    borel ↥s ≤ (borel α).comap (Subtype.val : ↥s → α) := by
  let _ : MeasurableSpace α := borel α
  have _ : BorelSpace α := ⟨rfl⟩
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun V hV ↦ ?_
  obtain ⟨U, hU, rfl⟩ := isClosed_induced_iff.mp hV
  exact ⟨U, hU.measurableSet, rfl⟩

private lemma exists_zeroDim_orbit_coding {ι : Type} [Encodable ι] (i₀ : ι)
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (orb : ι → X → X)
    (h0 : ∀ x, orb i₀ x = x) (hcont : ∀ i, Continuous (orb i)) :
    ∃ (XHat : Type u) (_ : MetricSpace XHat) (_ : CompactSpace XHat) (_ : Nonempty XHat)
      (_ : TotallyDisconnectedSpace XHat) (_ : MeasurableSpace XHat) (_ : BorelSpace XHat)
      (π : XHat → X) (σ : X → XHat)
      (lift : ∀ (sh : ι → ι) (g : X → X), (∀ i x, orb i (g x) = orb (sh i) x) → XHat → XHat),
      Continuous π ∧ Function.Surjective π ∧ Measurable σ ∧ (∀ x, π (σ x) = x) ∧
      (∀ sh g h, Continuous (lift sh g h) ∧ Function.Semiconj π (lift sh g h) g) ∧
      (∀ sh₁ g₁ h₁ sh₂ g₂ h₂, (∀ i, sh₁ (sh₂ i) = i) →
        ∀ ω, lift sh₂ g₂ h₂ (lift sh₁ g₁ h₁ ω) = ω) := by
  classical
  let C := mkFineBallCover X
  have _ : ∀ m : ℕ, Fintype ↥(C.centers m) := fun m ↦ Fintype.ofFinite ↥(C.centers m)
  have _ : ∀ m : ℕ, DiscreteTopology ↥(C.centers m) := fun _ ↦ Finite.instDiscreteTopology
  let Ω : Type u := ∀ p : ι × ℕ, ↥(C.centers p.2)
  let msΩ : MetricSpace Ω := PiCountable.metricSpace
  let _ : MetricSpace Ω := msΩ
  let G : Set (Ω × X) := ⋂ (i : ι) (m : ℕ), ⋃ c : ↥(C.centers m),
    {q : Ω × X | q.1 (i, m) = c} ∩
      {q : Ω × X | orb i q.2 ∈ Metric.closedBall c.val (1 / ((m + 1 : ℕ) : ℝ))}
  have hG_closed : IsClosed G :=
    isClosed_iInter fun i ↦ isClosed_iInter fun m ↦ isClosed_iUnion_of_finite fun c ↦
      (isClosed_eq ((continuous_apply (i, m)).comp continuous_fst) continuous_const).inter
        (Metric.isClosed_closedBall.preimage ((hcont i).comp continuous_snd))
  let S : Set Ω := {ω : Ω | ∃ x : X, ∀ (i : ι) (m : ℕ),
    orb i x ∈ Metric.closedBall (ω (i, m)).val (1 / ((m + 1 : ℕ) : ℝ))}
  have hS_eq_img : S = Prod.fst '' G := by
    ext ω
    simp only [S, G, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    exact exists_congr fun x ↦ forall_congr' fun i ↦ forall_congr' fun m ↦
      ⟨fun h ↦ ⟨ω (i, m), rfl, h⟩, fun ⟨_, hc, h⟩ ↦ hc.symm ▸ h⟩
  have hS_closed : IsClosed S := hS_eq_img ▸ (hG_closed.isCompact.image continuous_fst).isClosed
  let XHat : Type u := ↥S
  let msXHat : MetricSpace XHat := Subtype.metricSpace
  let _ : MetricSpace XHat := msXHat
  have hcpt : CompactSpace XHat := isCompact_iff_compactSpace.mp hS_closed.isCompact
  have htd : TotallyDisconnectedSpace XHat := Subtype.totallyDisconnectedSpace
  let measXHat : MeasurableSpace XHat := borel XHat
  let _ : MeasurableSpace XHat := measXHat
  have hborel : BorelSpace XHat := ⟨rfl⟩
  let π : XHat → X := fun ω ↦ ω.property.choose
  have hπ_spec : ∀ ω : XHat, ∀ (i : ι) (m : ℕ),
      orb i (π ω) ∈ Metric.closedBall (ω.val (i, m)).val (1 / ((m + 1 : ℕ) : ℝ)) :=
    fun ω ↦ ω.property.choose_spec
  have hπ_unique : ∀ (ω : XHat) (x : X),
      (∀ (i : ι) (m : ℕ), orb i x ∈ Metric.closedBall (ω.val (i, m)).val (1 / ((m + 1 : ℕ) : ℝ))) →
      π ω = x := fun ω x hx ↦
    eq_of_forall_mem_closedBall (fun m ↦ h0 (π ω) ▸ hπ_spec ω i₀ m)
      (fun m ↦ h0 x ▸ hx i₀ m)
  have hπ_cont : Continuous π := by
    rw [Metric.continuous_iff]
    intro ω ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have hm1 : (2 : ℝ) / ε < ((m + 1 : ℕ) : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
    have hlt : 2 / ((m + 1 : ℕ) : ℝ) < ε :=
      (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hm1 |>.trans_eq (mul_comm _ _))
    have hopen : IsOpen ((fun ω' : XHat ↦ ω'.val (i₀, m)) ⁻¹' {ω.val (i₀, m)}) :=
      (isOpen_discrete {ω.val (i₀, m)}).preimage
        ((continuous_apply (i₀, m)).comp continuous_subtypeVal)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen ω rfl
    refine ⟨δ, hδ, fun ω' hω' ↦ ?_⟩
    have heq : ω'.val (i₀, m) = ω.val (i₀, m) := hball hω'
    have h1 : π ω' ∈ Metric.closedBall (ω.val (i₀, m)).val (1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← h0 (π ω'), ← heq]; exact hπ_spec ω' i₀ m
    have h2 : π ω ∈ Metric.closedBall (ω.val (i₀, m)).val (1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← h0 (π ω)]; exact hπ_spec ω i₀ m
    calc dist (π ω') (π ω) ≤ dist (π ω') (ω.val (i₀, m)).val + dist (ω.val (i₀, m)).val (π ω) :=
          dist_triangle _ _ _
      _ = dist (π ω') (ω.val (i₀, m)).val + dist (π ω) (ω.val (i₀, m)).val := by
          rw [dist_comm _ (π ω)]
      _ ≤ 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) :=
          add_le_add (Metric.mem_closedBall.mp h1) (Metric.mem_closedBall.mp h2)
      _ = 2 / ((m + 1 : ℕ) : ℝ) := by ring
      _ < ε := hlt
  let lift : ∀ (sh : ι → ι) (g : X → X),
      (∀ i x, orb i (g x) = orb (sh i) x) → XHat → XHat :=
    fun sh g h ω ↦ ⟨fun p ↦ ω.val (sh p.1, p.2), ⟨g (π ω), fun i m ↦ by
      rw [h i (π ω)]; exact hπ_spec ω (sh i) m⟩⟩
  have hlift : ∀ sh g h, Continuous (lift sh g h) ∧ Function.Semiconj π (lift sh g h) g :=
    fun sh g h ↦ ⟨Continuous.subtype_mk
      ((continuous_pi fun (p : ι × ℕ) ↦ continuous_apply (sh p.1, p.2)).comp
        continuous_subtypeVal) _,
      fun ω ↦ hπ_unique (lift sh g h ω) (g (π ω)) fun i m ↦ by
        rw [h i (π ω)]; exact hπ_spec ω (sh i) m⟩
  have hlift_comp : ∀ sh₁ g₁ h₁ sh₂ g₂ h₂, (∀ i, sh₁ (sh₂ i) = i) →
      ∀ ω, lift sh₂ g₂ h₂ (lift sh₁ g₁ h₁ ω) = ω := fun sh₁ g₁ h₁ sh₂ g₂ h₂ hinv ω ↦ by
    ext ⟨i, m⟩
    dsimp only [lift]
    have hi := hinv i
    generalize sh₁ (sh₂ i) = j at hi ⊢
    subst hi; rfl
  let code : X → Ω := fun x p ↦ borelBallSelector C p.2 (orb p.1 x)
  let σ : X → XHat := fun x ↦
    ⟨code x, ⟨x, fun i m ↦ mem_closedBall_borelBallSelector C m (orb i x)⟩⟩
  have hσ_sec : ∀ x : X, π (σ x) = x := fun x ↦
    hπ_unique (σ x) x fun i m ↦ mem_closedBall_borelBallSelector C m (orb i x)
  have hπ_surj : Function.Surjective π := fun x ↦ ⟨σ x, hσ_sec x⟩
  have hne : Nonempty XHat := ‹Nonempty X›.map σ
  have hσ_meas : Measurable σ := by
    let _ : ∀ m : ℕ, MeasurableSpace ↥(C.centers m) := fun m ↦ borel ↥(C.centers m)
    have _ : ∀ m : ℕ, BorelSpace ↥(C.centers m) := fun _ ↦ ⟨rfl⟩
    have hcode_pi : Measurable[‹MeasurableSpace X›, MeasurableSpace.pi] code :=
      measurable_pi_iff.mpr fun p ↦
        (measurable_borelBallSelector C p.2).comp (hcont p.1).measurable
    have hborelΩ : @borel Ω Pi.topologicalSpace = MeasurableSpace.pi :=
      (@Pi.borelSpace (ι × ℕ) (fun p ↦ ↥(C.centers p.2)) _ _ _ _ _).measurable_eq.symm
    have hcode_borel : Measurable[‹MeasurableSpace X›, borel Ω] code := hborelΩ ▸ hcode_pi
    exact fun A hA ↦ by
      obtain ⟨B, hB, rfl⟩ := borel_subtype_le_comap S A hA
      exact hcode_borel hB
  exact ⟨XHat, msXHat, hcpt, hne, htd, measXHat, hborel, π, σ, lift,
    hπ_cont, hπ_surj, hσ_meas, hσ_sec, hlift, hlift_comp⟩

/-- **Compact zero-dimensional Borel extension for continuous maps** (Kenyon–Peres; Glasner):
for any continuous self-map $T : X \to X$ on a compact nonempty Borel metric space $X$, there
exist a compact nonempty totally disconnected Borel metric space $\widehat{X}$, a continuous
self-map $\widehat{T} : \widehat{X} \to \widehat{X}$, a continuous surjection
$\pi : \widehat{X} \to X$ semiconjugating $\widehat{T}$ to $T$, and a Borel measurable right
inverse $\sigma : X \to \widehat{X}$ with $\pi(\sigma(x)) = x$ for all $x \in X$. -/
theorem exists_compact_zeroDim_extension {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    ∃ (XHat : Type u) (_ : MetricSpace XHat) (_ : CompactSpace XHat) (_ : Nonempty XHat)
      (_ : TotallyDisconnectedSpace XHat) (_ : MeasurableSpace XHat) (_ : BorelSpace XHat)
      (THat : XHat → XHat) (π : XHat → X) (σ : X → XHat),
      Continuous THat ∧ Continuous π ∧ Function.Surjective π ∧
        Function.Semiconj π THat T ∧ Measurable σ ∧ ∀ x, π (σ x) = x := by
  obtain ⟨XHat, ms, hcpt, hne, htd, meas, hbor, π, σ, lift,
      hπc, hπs, hσm, hσs, hlift, _⟩ :=
    exists_zeroDim_orbit_coding (0 : ℕ) (fun n : ℕ ↦ T^[n]) (fun _ ↦ rfl) (fun n ↦ hT.iterate n)
  let hstep : ∀ (n : ℕ) (x : X), T^[n] (T x) = T^[n + 1] x :=
    fun n x ↦ (Function.iterate_succ_apply T n x).symm
  obtain ⟨hTc, hsemi⟩ := hlift (· + 1) T hstep
  exact ⟨XHat, ms, hcpt, hne, htd, meas, hbor, lift (· + 1) T hstep, π, σ,
    hTc, hπc, hπs, hsemi, hσm, hσs⟩

/-- **Compact zero-dimensional homeomorphism Borel extension** (Kenyon–Peres; Glasner):
for any homeomorphism $e : X \simeq_t X$ on a compact nonempty Borel metric space $X$, there
exist a compact nonempty totally disconnected Borel metric space $\widehat{X}$, a homeomorphism
$\widehat{e} : \widehat{X} \simeq_t \widehat{X}$, a continuous surjection
$\pi : \widehat{X} \to X$ semiconjugating $\widehat{e}$ to $e$, and a Borel measurable right
inverse $\sigma : X \to \widehat{X}$ with $\pi(\sigma(x)) = x$ for all $x \in X$. -/
theorem exists_compact_zeroDim_homeomorph_extension {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) :
    ∃ (XHat : Type u) (_ : MetricSpace XHat) (_ : CompactSpace XHat) (_ : Nonempty XHat)
      (_ : TotallyDisconnectedSpace XHat) (_ : MeasurableSpace XHat) (_ : BorelSpace XHat)
      (eHat : XHat ≃ₜ XHat) (π : XHat → X) (σ : X → XHat),
      Continuous π ∧ Function.Surjective π ∧
        Function.Semiconj π eHat e ∧ Measurable σ ∧ ∀ x, π (σ x) = x := by
  obtain ⟨XHat, ms, hcpt, hne, htd, meas, hbor, π, σ, lift,
      hπc, hπs, hσm, hσs, hlift, hcomp⟩ :=
    exists_zeroDim_orbit_coding (0 : ℤ) (fun z : ℤ ↦ ⇑(e ^ z))
      (fun _ ↦ rfl) (fun z ↦ (e ^ z).continuous)
  let _ : MetricSpace XHat := ms
  have hfwd : ∀ (z : ℤ) (x : X), (e ^ z) (e x) = (e ^ (z + 1)) x := fun z x ↦ by
    rw [zpow_add_one]; rfl
  have hbwd : ∀ (z : ℤ) (x : X), (e ^ z) (e.symm x) = (e ^ (z - 1)) x := fun z x ↦ by
    rw [zpow_sub_one]; rfl
  let eHat : XHat ≃ₜ XHat :=
    { toFun := lift (· + 1) e hfwd
      invFun := lift (· - 1) e.symm hbwd
      left_inv := hcomp (· + 1) e hfwd (· - 1) e.symm hbwd fun z ↦ sub_add_cancel z 1
      right_inv := hcomp (· - 1) e.symm hbwd (· + 1) e hfwd fun z ↦ add_sub_cancel_right z 1
      continuous_toFun := (hlift (· + 1) e hfwd).1
      continuous_invFun := (hlift (· - 1) e.symm hbwd).1 }
  exact ⟨XHat, ms, hcpt, hne, htd, meas, hbor, eHat, π, σ,
    hπc, hπs, (hlift (· + 1) e hfwd).2, hσm, hσs⟩

/-- **Concrete nontrivial witness on a connected compact metric space**: the unit interval
$[0, 1] \subset \mathbb{R}$ is not totally disconnected, yet its order-reversing involution
$x \mapsto 1 - x$ admits a nontrivial compact totally disconnected Borel metric homeomorphism
extension $(\widehat{X}, \widehat{e})$ with Borel right inverse and $\widehat{e} \ne \mathrm{id}$.
-/
theorem exists_nontrivial_zeroDim_homeomorph_extension :
    ¬ TotallyDisconnectedSpace (Set.Icc (0 : ℝ) 1) ∧
      ∃ (XHat : Type) (_ : MetricSpace XHat) (_ : CompactSpace XHat) (_ : Nontrivial XHat)
        (_ : TotallyDisconnectedSpace XHat) (_ : MeasurableSpace XHat) (_ : BorelSpace XHat)
        (eHat : XHat ≃ₜ XHat) (π : XHat → Set.Icc (0 : ℝ) 1) (σ : Set.Icc (0 : ℝ) 1 → XHat),
        eHat ≠ Homeomorph.refl XHat ∧ Continuous π ∧ Function.Surjective π ∧
          Measurable σ ∧ ∀ x, π (σ x) = x := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hne01 : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have _ : Nontrivial (Set.Icc (0 : ℝ) 1) := ⟨⟨x₀, x₁, hne01⟩⟩
  have hnot_td : ¬ TotallyDisconnectedSpace (Set.Icc (0 : ℝ) 1) := fun htd ↦
    hne01 (htd.isTotallyDisconnected_univ _ subset_rfl isConnected_univ.isPreconnected
      trivial trivial)
  refine ⟨hnot_td, ?_⟩
  let flip : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨1 - x.val, ⟨sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩⟩
      invFun := fun x ↦ ⟨1 - x.val, ⟨sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩⟩
      left_inv := fun x ↦ by ext; ring
      right_inv := fun x ↦ by ext; ring
      continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _ }
  obtain ⟨XHat, ms, hcpt, _, htd, meas, hbor, eHat, π, σ, hπc, hπs, hsemi, hσm, hσs⟩ :=
    exists_compact_zeroDim_homeomorph_extension flip
  let _ := ms
  let _ := meas
  have hfx₀ : flip x₀ = x₁ := by ext; dsimp [flip, x₀, x₁]; norm_num
  have hne_refl : eHat ≠ Homeomorph.refl XHat := fun hrefl ↦ by
    have h := hsemi (σ x₀)
    rw [hrefl] at h
    simp only [Homeomorph.refl_apply, id_eq, hσs x₀, hfx₀] at h
    exact hne01 h
  exact ⟨XHat, ms, hcpt, hπs.nontrivial, htd, meas, hbor, eHat, π, σ, hne_refl,
    hπc, hπs, hσm, hσs⟩

end ZeroDimExtension

end MeasureTheory
