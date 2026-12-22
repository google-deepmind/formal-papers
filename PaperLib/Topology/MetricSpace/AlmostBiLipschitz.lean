/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Almost Bi-Lipschitz Embeddings, Compression/Expansion Moduli, and Gauge Majorization

This module develops the theory of almost bi-Lipschitz embeddings between pseudometric spaces
(`Metric.AlmostBiLipschitzEmbeds` and `Metric.AlmostBiLipschitzEmbedsAdd`), the compression and
expansion moduli (`Metric.compressionModulus` and `Metric.expansionModulus`), the gauge class
`Metric.IsAlmostBiLipschitzGauge` of continuous functions `φ : [0, ∞) → [0, 1)` vanishing only at
`0`, and the Baudier--Lancien gauge majorization lemma constructing a continuous strictly
increasing bijection `μ : (0, ∞) → (-∞, 0)` with `φ t ≤ 2 ^ (μ t)`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Metric.IsAlmostBiLipschitzGauge`: continuous gauge functions `φ : ℝ → ℝ` on `[0, ∞)` with
  `φ 0 = 0` and `0 < φ t < 1` for `t > 0`.
* `Metric.compressionModulus`, `Metric.expansionModulus`: the compression modulus `ρ_f(t)` and
  expansion modulus `ω_f(t)` of a map `f : M → N` valued in `ℝ≥0∞`.
* `Metric.AlmostBiLipschitzEmbeds`: multiplicative almost bi-Lipschitz embeddability of a
  pseudometric space `M` into `N`.
* `Metric.AlmostBiLipschitzEmbedsAdd`: coarse additive-slack almost bi-Lipschitz embeddability of
  `M` into `N`.

## Main results

* `Metric.IsAlmostBiLipschitzGauge.exists_strictMono_majorant`,
  `Metric.exists_logTwo_majorant_of_isAlmostBiLipschitzGauge`: strict monotone gauge majorization
  and the Baudier--Lancien dyadic logarithmic majorization lemma.
* `Metric.almostBiLipschitzEmbeds_iff_moduli`: equivalence between
  `Metric.AlmostBiLipschitzEmbeds` and compression/expansion modulus bounds.
* `Metric.IsBiLipschitzDistortion.almostBiLipschitzEmbeds`, `Isometry.almostBiLipschitzEmbeds`,
  `Metric.AlmostBiLipschitzEmbeds.comp_isBiLipschitzDistortion`,
  `Metric.IsBiLipschitzDistortion.comp_almostBiLipschitzEmbeds`,
  `Metric.AlmostBiLipschitzEmbeds.of_isometry`, `Metric.AlmostBiLipschitzEmbeds.subtype`:
  bi-Lipschitz bridges, functorial calculus, and subtype inheritance.
* `Metric.AlmostBiLipschitzEmbeds.almostBiLipschitzEmbedsAdd`,
  `Metric.AlmostBiLipschitzEmbedsAdd.comp_isBiLipschitzDistortion`,
  `Metric.IsBiLipschitzDistortion.comp_almostBiLipschitzEmbedsAdd`,
  `Metric.AlmostBiLipschitzEmbedsAdd.of_isometry`, `Metric.AlmostBiLipschitzEmbedsAdd.subtype`:
  implication and functorial calculus for additive-slack almost bi-Lipschitz embeddings.
* `Metric.almostBiLipschitzEmbeds_self`, `Metric.isAlmostBiLipschitzGauge_div_one_add`,
  `Metric.not_almostBiLipschitzEmbeds_punit`, `Metric.not_almostBiLipschitzEmbedsAdd_punit`:
  positive, gauge, and negative benchmark witnesses.

## References

* Florent Baudier and Gilles Lancien, *Embeddings of locally finite metric spaces into Banach
  spaces*, Proceedings of the American Mathematical Society 136 (2008), 1029--1033,
  doi:10.1090/s0002-9939-07-09109-5.
* Eric Olson and James C. Robinson, *Almost bi-Lipschitz embeddings and almost homogeneous sets*,
  Transactions of the American Mathematical Society 362 (2010), 145--168,
  doi:10.1090/s0002-9947-09-04604-2.
* James C. Robinson, *Dimensions, Embeddings, and Attractors*, Cambridge Tracts in Mathematics,
  Cambridge University Press, 2010, doi:10.1017/cbo9780511933912.
* François Netillard, *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An
  extension of a theorem by M.I. Ostrovskii*, arXiv:2209.11828 (2022) (source licensed under CC
  BY 4.0).

## Tags

almost bi-Lipschitz embedding, compression modulus, expansion modulus, metric space, gauge
majorization
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Metric

/-! ### Almost Bi-Lipschitz Gauge Functions -/

section Gauge

/-- A real function `φ : ℝ → ℝ` is an *almost bi-Lipschitz gauge* if it is continuous on
`[0, ∞)`, satisfies `φ 0 = 0`, and satisfies `0 < φ t < 1` for all `t > 0`. -/
@[expose] def IsAlmostBiLipschitzGauge (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t ∧ φ t < 1

/-- Definitional unfolding of `Metric.IsAlmostBiLipschitzGauge`. -/
theorem isAlmostBiLipschitzGauge_def (φ : ℝ → ℝ) :
    IsAlmostBiLipschitzGauge φ =
      (ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t ∧ φ t < 1) :=
  rfl

/-- Characterization of `Metric.IsAlmostBiLipschitzGauge`. -/
@[simp, grind =]
theorem isAlmostBiLipschitzGauge_iff {φ : ℝ → ℝ} :
    IsAlmostBiLipschitzGauge φ ↔
      ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < φ t ∧ φ t < 1 :=
  Iff.rfl

/-- An almost bi-Lipschitz gauge is continuous on `[0, ∞)`. -/
theorem IsAlmostBiLipschitzGauge.continuousOn {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) :
    ContinuousOn φ (Set.Ici 0) :=
  hφ.1

/-- An almost bi-Lipschitz gauge vanishes at `0`. -/
theorem IsAlmostBiLipschitzGauge.map_zero {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) :
    φ 0 = 0 :=
  hφ.2.1

/-- An almost bi-Lipschitz gauge is strictly positive on `(0, ∞)`. -/
theorem IsAlmostBiLipschitzGauge.pos {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 < t) : 0 < φ t :=
  (hφ.2.2 t ht).1

/-- An almost bi-Lipschitz gauge takes values strictly less than `1` on `(0, ∞)`. -/
theorem IsAlmostBiLipschitzGauge.lt_one {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 < t) : φ t < 1 :=
  (hφ.2.2 t ht).2

/-- An almost bi-Lipschitz gauge is nonnegative on `[0, ∞)`. -/
theorem IsAlmostBiLipschitzGauge.nonneg {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hφ.map_zero.ge
  · exact (hφ.pos ht_pos).le

/-- An almost bi-Lipschitz gauge takes values strictly less than `1` everywhere on `[0, ∞)`. -/
theorem IsAlmostBiLipschitzGauge.lt_one_of_nonneg {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ)
    {t : ℝ} (ht : 0 ≤ t) : φ t < 1 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hφ.map_zero]
    exact zero_lt_one
  · exact hφ.lt_one ht_pos

/-- Positive linear rescaling of the argument preserves `Metric.IsAlmostBiLipschitzGauge`. -/
theorem IsAlmostBiLipschitzGauge.comp_mul_pos {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ)
    {a : ℝ} (ha : 0 < a) : IsAlmostBiLipschitzGauge (fun t : ℝ ↦ φ (a * t)) := by
  refine isAlmostBiLipschitzGauge_iff.mpr ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine hφ.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun t ht ↦ ?_
    exact mul_nonneg ha.le (mem_Ici.mp ht)
  · simp [hφ.map_zero]
  · exact ⟨hφ.pos (mul_pos ha ht), hφ.lt_one (mul_pos ha ht)⟩

end Gauge

/-! ### Compression and Expansion Moduli -/

section Moduli

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- The compression modulus `ρ_f(t)` of a map `f : M → N` at threshold `t : ℝ`, defined in
`ℝ≥0∞` as `⨅ (x : M) (y : M) (_ : t ≤ dist x y), edist (f x) (f y)`. -/
@[expose] noncomputable def compressionModulus (f : M → N) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (x : M) (y : M) (_ : t ≤ dist x y), edist (f x) (f y)

/-- Definitional unfolding of `Metric.compressionModulus`. -/
theorem compressionModulus_def (f : M → N) (t : ℝ) :
    compressionModulus f t = ⨅ (x : M) (y : M) (_ : t ≤ dist x y), edist (f x) (f y) :=
  rfl

/-- Lower-bound characterization of `Metric.compressionModulus`. -/
theorem le_compressionModulus_iff {f : M → N} {t : ℝ} {a : ℝ≥0∞} :
    a ≤ compressionModulus f t ↔ ∀ x y : M, t ≤ dist x y → a ≤ edist (f x) (f y) := by
  simp only [compressionModulus_def, le_iInf_iff]

/-- Any pair `(x, y)` with `t ≤ dist x y` upper-bounds `Metric.compressionModulus f t`. -/
theorem compressionModulus_le_edist {f : M → N} {x y : M} {t : ℝ} (h : t ≤ dist x y) :
    compressionModulus f t ≤ edist (f x) (f y) :=
  le_compressionModulus_iff.mp le_rfl x y h

/-- Monotonicity of `Metric.compressionModulus` in the threshold `t`. -/
@[gcongr]
theorem compressionModulus_mono {f : M → N} {s t : ℝ} (h : s ≤ t) :
    compressionModulus f s ≤ compressionModulus f t :=
  le_compressionModulus_iff.mpr fun _ _ hxy ↦ compressionModulus_le_edist (h.trans hxy)

/-- Real lower-bound characterization of `Metric.compressionModulus`. -/
theorem ofReal_le_compressionModulus_iff {f : M → N} {t A : ℝ} :
    ENNReal.ofReal A ≤ compressionModulus f t ↔ ∀ x y : M, t ≤ dist x y → A ≤ dist (f x) (f y) := by
  rw [le_compressionModulus_iff]
  refine forall₂_congr fun x y ↦ forall_congr' fun _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- On a nonempty pseudometric space, `Metric.compressionModulus f t = 0` for `t ≤ 0`. -/
theorem compressionModulus_eq_zero_of_nonpos [Nonempty M] (f : M → N) {t : ℝ} (ht : t ≤ 0) :
    compressionModulus f t = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine le_antisymm ?_ zero_le
  simpa using compressionModulus_le_edist (f := f) (x := x) (y := x) (by simpa using ht)

/-- The expansion modulus `ω_f(t)` of a map `f : M → N` at threshold `t : ℝ`, defined in
`ℝ≥0∞` as `⨆ (x : M) (y : M) (_ : dist x y ≤ t), edist (f x) (f y)`. -/
@[expose] noncomputable def expansionModulus (f : M → N) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (x : M) (y : M) (_ : dist x y ≤ t), edist (f x) (f y)

/-- Definitional unfolding of `Metric.expansionModulus`. -/
theorem expansionModulus_def (f : M → N) (t : ℝ) :
    expansionModulus f t = ⨆ (x : M) (y : M) (_ : dist x y ≤ t), edist (f x) (f y) :=
  rfl

/-- Upper-bound characterization of `Metric.expansionModulus`. -/
theorem expansionModulus_le_iff {f : M → N} {t : ℝ} {a : ℝ≥0∞} :
    expansionModulus f t ≤ a ↔ ∀ x y : M, dist x y ≤ t → edist (f x) (f y) ≤ a := by
  simp only [expansionModulus_def, iSup_le_iff]

/-- Any pair `(x, y)` with `dist x y ≤ t` lower-bounds `Metric.expansionModulus f t`. -/
theorem edist_le_expansionModulus {f : M → N} {x y : M} {t : ℝ} (h : dist x y ≤ t) :
    edist (f x) (f y) ≤ expansionModulus f t :=
  expansionModulus_le_iff.mp le_rfl x y h

/-- Monotonicity of `Metric.expansionModulus` in the threshold `t`. -/
@[gcongr]
theorem expansionModulus_mono {f : M → N} {s t : ℝ} (h : s ≤ t) :
    expansionModulus f s ≤ expansionModulus f t :=
  expansionModulus_le_iff.mpr fun _ _ hxy ↦ edist_le_expansionModulus (hxy.trans h)

/-- Real upper-bound characterization of `Metric.expansionModulus` for `0 ≤ B`. -/
theorem expansionModulus_le_ofReal_iff {f : M → N} {t B : ℝ} (hB : 0 ≤ B) :
    expansionModulus f t ≤ ENNReal.ofReal B ↔ ∀ x y : M, dist x y ≤ t → dist (f x) (f y) ≤ B := by
  rw [expansionModulus_le_iff]
  refine forall₂_congr fun x y ↦ forall_congr' fun _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hB]

/-- For negative threshold `t < 0`, `Metric.expansionModulus f t = 0`. -/
theorem expansionModulus_eq_zero_of_neg (f : M → N) {t : ℝ} (ht : t < 0) :
    expansionModulus f t = 0 := by
  refine le_antisymm (expansionModulus_le_iff.mpr fun x y hxy ↦ ?_) zero_le
  exact absurd (dist_nonneg.trans hxy) (not_le_of_gt ht)

end Moduli

/-! ### Gauge Majorization and Baudier--Lancien Lemma -/

section GaugeMajorization

/-- Running supremum `t ↦ sSup (φ '' Set.Icc 0 t)` used to monotonize an almost bi-Lipschitz
gauge on `[0, ∞)`. -/
private noncomputable def gaugeRunningSup (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (φ '' Icc 0 t)

private lemma gaugeRunningSup_attain {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 ≤ t) : ∃ s ∈ Icc 0 t, IsMaxOn φ (Icc 0 t) s ∧ gaugeRunningSup φ t = φ s := by
  have hne : (Icc (0 : ℝ) t).Nonempty := ⟨0, left_mem_Icc.mpr ht⟩
  have hcont : ContinuousOn φ (Icc 0 t) := hφ.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨s, hs_mem, hs_max, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image φ) fun y ⟨u, hu, hy⟩ ↦ hy ▸ hs_max hu
  · refine le_csSup ⟨φ s, fun y ⟨u, hu, hy⟩ ↦ hy ▸ hs_max hu⟩ (mem_image_of_mem φ hs_mem)

private lemma le_gaugeRunningSup {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 ≤ t) : φ t ≤ gaugeRunningSup φ t := by
  obtain ⟨s, -, hs_max, hs_eq⟩ := gaugeRunningSup_attain hφ ht
  rw [hs_eq]
  exact hs_max (right_mem_Icc.mpr ht)

private lemma gaugeRunningSup_zero {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) :
    gaugeRunningSup φ 0 = 0 := by
  simp [gaugeRunningSup, Icc_self, hφ.map_zero]

private lemma gaugeRunningSup_lt_one {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) {t : ℝ}
    (ht : 0 ≤ t) : gaugeRunningSup φ t < 1 := by
  obtain ⟨s, hs_mem, -, hs_eq⟩ := gaugeRunningSup_attain hφ ht
  rw [hs_eq]
  exact hφ.lt_one_of_nonneg hs_mem.1

private lemma gaugeRunningSup_monoOn {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) :
    MonotoneOn (gaugeRunningSup φ) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  obtain ⟨s, hs_mem, -, hs_eq⟩ := gaugeRunningSup_attain hφ ht₁
  obtain ⟨u, -, hu_max, hu_eq⟩ := gaugeRunningSup_attain hφ ht₂
  rw [hs_eq, hu_eq]
  exact hu_max (Icc_subset_Icc_right ht₁₂ hs_mem)

private lemma gaugeRunningSup_continuousOn {φ : ℝ → ℝ} (hφ : IsAlmostBiLipschitzGauge φ) :
    ContinuousOn (gaugeRunningSup φ) (Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ.continuousOn t₀ ht₀) (ε / 2) (half_pos hε)
  have hosc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → dist a t₀ < δ → dist b t₀ < δ →
      gaugeRunningSup φ b - gaugeRunningSup φ a < ε := by
    intro a b ha hab ha_dist hb_dist
    obtain ⟨s, hs_mem, -, hs_eq⟩ := gaugeRunningSup_attain hφ (ha.trans hab)
    rw [hs_eq]
    rcases le_total s a with hsa | has
    · obtain ⟨u, -, hu_max, hu_eq⟩ := gaugeRunningSup_attain hφ ha
      have hle_a : φ s ≤ gaugeRunningSup φ a := hu_eq ▸ hu_max ⟨hs_mem.1, hsa⟩
      linarith
    · have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_lt] at ha_dist hb_dist ⊢
        constructor <;> linarith [hs_mem.2]
      have hφs := hδ hs_mem.1 hs_dist
      have hφa := hδ ha ha_dist
      rw [Real.dist_eq, abs_lt] at hφs hφa
      linarith [le_gaugeRunningSup hφ ha]
  refine ⟨δ, hδ_pos, fun t ht ht_dist ↦ ?_⟩
  have ht₀_dist : dist t₀ t₀ < δ := by simpa using hδ_pos
  rw [Real.dist_eq]
  rcases le_total t₀ t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (gaugeRunningSup_monoOn hφ ht₀ ht hle))]
    exact hosc ht₀ hle ht₀_dist ht_dist
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaugeRunningSup_monoOn hφ ht ht₀ hle))]
    exact hosc ht hle ht_dist ht₀_dist

/-- Every almost bi-Lipschitz gauge `φ` admits a strictly increasing majorant `g` on `[0, ∞)`
that is itself an almost bi-Lipschitz gauge and maps `(0, ∞)` bijectively onto `(0, 1)`. -/
theorem IsAlmostBiLipschitzGauge.exists_strictMono_majorant {φ : ℝ → ℝ}
    (hφ : IsAlmostBiLipschitzGauge φ) :
    ∃ g : ℝ → ℝ,
      IsAlmostBiLipschitzGauge g ∧
      StrictMonoOn g (Set.Ici 0) ∧
      Set.BijOn g (Set.Ioi 0) (Set.Ioo 0 1) ∧
      ∀ t : ℝ, 0 ≤ t → φ t ≤ g t := by
  -- Step 1: Monotonize `φ` via its running supremum `ψ` and form the strict majorant `g`.
  let ψ : ℝ → ℝ := gaugeRunningSup φ
  let g : ℝ → ℝ := fun t ↦ 1 - (1 - ψ t) / (1 + t)
  have hψ_cont : ContinuousOn ψ (Ici 0) := gaugeRunningSup_continuousOn hφ
  have hψ_mono : MonotoneOn ψ (Ici 0) := gaugeRunningSup_monoOn hφ
  have hψ_zero : ψ 0 = 0 := gaugeRunningSup_zero hφ
  have hψ_lt_one : ∀ {t : ℝ}, 0 ≤ t → ψ t < 1 := fun ht ↦ gaugeRunningSup_lt_one hφ ht
  have hφ_le_ψ : ∀ {t : ℝ}, 0 ≤ t → φ t ≤ ψ t := fun ht ↦ le_gaugeRunningSup hφ ht
  -- Step 2: Verify that `g` is a strictly increasing gauge majorizing `φ`.
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_const.sub <|
      (continuousOn_const.sub hψ_cont).div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by linarith [mem_Ici.mp ht]
  have hg_zero : g 0 = 0 := by simp [g, hψ_zero]
  have hg_ge_ψ : ∀ {t : ℝ}, 0 ≤ t → ψ t ≤ g t := fun {t} ht ↦ by
    have hdiv : (1 - ψ t) / (1 + t) ≤ 1 - ψ t :=
      div_le_self (sub_nonneg.mpr (hψ_lt_one ht).le) (by linarith)
    dsimp only [g]
    linarith
  have hg_ge_φ : ∀ t : ℝ, 0 ≤ t → φ t ≤ g t := fun t ht ↦ (hφ_le_ψ ht).trans (hg_ge_ψ ht)
  have hg_pos_lt_one : ∀ {t : ℝ}, 0 < t → 0 < g t ∧ g t < 1 := fun {t} ht ↦ by
    refine ⟨(hφ.pos ht).trans_le (hg_ge_φ t ht.le), ?_⟩
    have hdiv_pos : 0 < (1 - ψ t) / (1 + t) :=
      div_pos (sub_pos.mpr (hψ_lt_one ht.le)) (by linarith)
    dsimp only [g]
    linarith
  have hg_strictMono : StrictMonoOn g (Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hnum_le : 1 - ψ t₂ ≤ 1 - ψ t₁ := sub_le_sub_left (hψ_mono ht₁ ht₂ ht₁₂.le) 1
    have hnum_pos : 0 < 1 - ψ t₁ := sub_pos.mpr (hψ_lt_one ht₁)
    have hden_pos : 0 < 1 + t₁ := by linarith [mem_Ici.mp ht₁]
    have hden_pos₂ : 0 < 1 + t₂ := by linarith [mem_Ici.mp ht₂]
    have hfrac : (1 - ψ t₂) / (1 + t₂) < (1 - ψ t₁) / (1 + t₁) :=
      (div_le_div_of_nonneg_right hnum_le hden_pos₂.le).trans_lt
        (div_lt_div_of_pos_left hnum_pos hden_pos (by linarith))
    dsimp only [g]
    linarith
  have hg_gauge : IsAlmostBiLipschitzGauge g :=
    isAlmostBiLipschitzGauge_iff.mpr ⟨hg_cont, hg_zero, fun t ht ↦ hg_pos_lt_one ht⟩
  -- Step 3: Show `g t → 1` as `t → ∞` by squeezing `(1 - ψ t) / (1 + t)` to `0`.
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    have hrem : Tendsto (fun t : ℝ ↦ (1 - ψ t) / (1 + t)) atTop (𝓝 0) := by
      have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have htop : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero htop ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact div_nonneg (sub_nonneg.mpr (hψ_lt_one ht).le) (by linarith)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hψ_nn : 0 ≤ ψ t := (hφ.nonneg ht).trans (hφ_le_ψ ht)
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    simpa [g] using tendsto_const_nhds.sub hrem
  -- Step 4: Deduce bijectivity `g : (0, ∞) → (0, 1)` from strict monotonicity and IVT.
  have hg_bij : BijOn g (Ioi 0) (Ioo 0 1) := by
    refine ⟨fun t ht ↦ hg_pos_lt_one ht, (hg_strictMono.mono Ioi_subset_Ici_self).injOn, ?_⟩
    intro y hy
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hg_tendsto.eventually (Ioi_mem_nhds hy.2))
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    have hmem : y ∈ Icc (g 0) (g T) := ⟨hg_zero.symm ▸ hy.1.le, (hT₀ T (le_max_left T₀ 1)).le⟩
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc hT_pos.le (hg_cont.mono Icc_subset_Ici_self) hmem
    refine ⟨t, ?_, ht_eq⟩
    rcases ht_mem.1.eq_or_lt with rfl | ht_pos
    · exfalso
      linarith [hy.1, hg_zero, ht_eq]
    · exact ht_pos
  exact ⟨g, hg_gauge, hg_strictMono, hg_bij, hg_ge_φ⟩

/-- **Baudier--Lancien gauge majorization lemma**: for every almost bi-Lipschitz gauge `φ`, there
exists a continuous, strictly increasing bijection `μ : (0, ∞) → (-∞, 0)` such that
`φ t ≤ (2 : ℝ) ^ (μ t)` for all `t > 0`. -/
theorem exists_logTwo_majorant_of_isAlmostBiLipschitzGauge {φ : ℝ → ℝ}
    (hφ : IsAlmostBiLipschitzGauge φ) :
    ∃ μ : ℝ → ℝ,
      ContinuousOn μ (Set.Ioi 0) ∧
      StrictMonoOn μ (Set.Ioi 0) ∧
      Set.BijOn μ (Set.Ioi 0) (Set.Iio 0) ∧
      ∀ t : ℝ, 0 < t → φ t ≤ (2 : ℝ) ^ (μ t) := by
  obtain ⟨g, hg_gauge, hg_mono, hg_bij, hφ_le_g⟩ := hφ.exists_strictMono_majorant
  let μ : ℝ → ℝ := fun t ↦ Real.logb 2 (g t)
  have hlogb_bij : BijOn (Real.logb 2) (Ioo 0 1) (Iio 0) := by
    refine ⟨fun y hy ↦ ?_, (Real.strictMonoOn_logb one_lt_two).injOn.mono Ioo_subset_Ioi_self, ?_⟩
    · rw [mem_Iio, ← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb one_lt_two hy.1 hy.2
    · intro z hz
      refine ⟨(2 : ℝ) ^ z, ⟨Real.rpow_pos_of_pos zero_lt_two z, ?_⟩,
        Real.logb_rpow zero_lt_two (by norm_num)⟩
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mem_Iio.mp hz)
  refine ⟨μ, ?_, ?_, hlogb_bij.comp hg_bij, fun t ht ↦ ?_⟩
  · exact Real.continuousOn_logb.comp (hg_gauge.continuousOn.mono Ioi_subset_Ici_self)
      fun t ht ↦ (hg_gauge.pos ht).ne'
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    exact Real.logb_lt_logb one_lt_two (hg_gauge.pos ht₁)
      (hg_mono (Ioi_subset_Ici_self ht₁) (Ioi_subset_Ici_self ht₂) ht₁₂)
  · rw [Real.rpow_logb zero_lt_two (by norm_num) (hg_gauge.pos ht)]
    exact hφ_le_g t ht.le

end GaugeMajorization

/-! ### Almost Bi-Lipschitz Embeddability and Calculus -/

section AlmostBiLipschitzEmbeds

/-- A pseudometric space `M` *almost bi-Lipschitz embeds* into a pseudometric space `N` if there
exist a scale factor `r > 0` and a distortion bound `D ≥ 1` such that for every almost
bi-Lipschitz gauge `φ`, there exists a map `f : M → N` satisfying
`φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ≤ D * r * dist x y` for all `x, y : M`. -/
@[expose] def AlmostBiLipschitzEmbeds (M N : Type*) [PseudoMetricSpace M]
    [PseudoMetricSpace N] : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
    ∃ f : M → N, ∀ x y : M,
      φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y

/-- Definitional unfolding of `Metric.AlmostBiLipschitzEmbeds`. -/
theorem almostBiLipschitzEmbeds_def (M N : Type*) [PseudoMetricSpace M] [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbeds M N =
      (∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
        ∃ f : M → N, ∀ x y : M,
          φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ D * r * dist x y) :=
  rfl

/-- Distance-inequality characterization of `Metric.AlmostBiLipschitzEmbeds`. -/
@[simp, grind =]
theorem almostBiLipschitzEmbeds_iff {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbeds M N ↔
      ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
        ∃ f : M → N, ∀ x y : M,
          φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ D * r * dist x y :=
  Iff.rfl

/-- Equivalence between `Metric.AlmostBiLipschitzEmbeds` and the compression/expansion modulus
characterization over all thresholds `t > 0`. -/
theorem almostBiLipschitzEmbeds_iff_moduli {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbeds M N ↔
      ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
        ∃ f : M → N, ∀ t : ℝ, 0 < t →
          expansionModulus f t ≤ ENNReal.ofReal (D * r * t) ∧
            ENNReal.ofReal (r * t * φ t) ≤ compressionModulus f t := by
  constructor
  · -- Step 1: From pointwise bounds, majorize `φ` by a strictly increasing gauge `ψ`.
    rintro ⟨r, hr, D, hD, h⟩
    refine ⟨r, hr, D, hD, fun φ hφ ↦ ?_⟩
    obtain ⟨ψ, hψ_gauge, hψ_mono, -, hφ_le_ψ⟩ := hφ.exists_strictMono_majorant
    obtain ⟨f, hf⟩ := h ψ hψ_gauge
    refine ⟨f, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [expansionModulus_le_ofReal_iff (by positivity)]
      intro x y hxy
      exact (hf x y).2.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    · rw [ofReal_le_compressionModulus_iff]
      intro x y hxy
      have hψ_le : ψ t ≤ ψ (dist x y) :=
        hψ_mono.monotoneOn (mem_Ici.mpr ht.le) (mem_Ici.mpr (ht.le.trans hxy)) hxy
      have hrt : 0 ≤ r * t := mul_nonneg hr.le ht.le
      calc r * t * φ t
          ≤ r * t * ψ t := mul_le_mul_of_nonneg_left (hφ_le_ψ t ht.le) hrt
        _ ≤ r * dist x y * ψ t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hr.le)
              (hψ_gauge.nonneg ht.le)
        _ ≤ r * dist x y * ψ (dist x y) :=
            mul_le_mul_of_nonneg_left hψ_le (mul_nonneg hr.le dist_nonneg)
        _ = ψ (dist x y) * r * dist x y := by ring
        _ ≤ dist (f x) (f y) := (hf x y).1
  · -- Step 2: From modulus bounds, recover pointwise bounds at `dist x y = 0` and `dist x y > 0`.
    rintro ⟨r, hr, D, hD, h⟩
    refine ⟨r, hr, D, hD, fun φ hφ ↦ ?_⟩
    obtain ⟨f, hf⟩ := h φ hφ
    refine ⟨f, fun x y ↦ ?_⟩
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hzero : dist (f x) (f y) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        by_contra hpos
        push Not at hpos
        let t : ℝ := dist (f x) (f y) / (2 * D * r)
        have ht : 0 < t := div_pos hpos (by positivity)
        have hexp := (expansionModulus_le_ofReal_iff (by positivity)).mp (hf t ht).1 x y
          (by linarith)
        have hval : D * r * t = dist (f x) (f y) / 2 := by
          dsimp only [t]
          have hDr : D * r ≠ 0 := by positivity
          field_simp [hDr]
        linarith
      simp [← hd0, hzero]
    · obtain ⟨hexp, hcomp⟩ := hf (dist x y) hdpos
      have hlo : r * dist x y * φ (dist x y) ≤ dist (f x) (f y) :=
        ofReal_le_compressionModulus_iff.mp hcomp x y le_rfl
      have hhi : dist (f x) (f y) ≤ D * r * dist x y :=
        (expansionModulus_le_ofReal_iff (by positivity)).mp hexp x y le_rfl
      exact ⟨by linarith, hhi⟩

/-- An empty pseudometric space almost bi-Lipschitz embeds into any pseudometric space. -/
theorem AlmostBiLipschitzEmbeds.of_isEmpty {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [IsEmpty M] : AlmostBiLipschitzEmbeds M N :=
  ⟨1, zero_lt_one, 1, le_rfl, fun _ _ ↦ ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩⟩

/-- Every subsingleton pseudometric space almost bi-Lipschitz embeds into any nonempty
pseudometric space. -/
theorem AlmostBiLipschitzEmbeds.of_subsingleton {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [Subsingleton M] [Nonempty N] : AlmostBiLipschitzEmbeds M N := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  exact ⟨1, zero_lt_one, 1, le_rfl, fun _ _ ↦
    ⟨fun _ ↦ y₀, fun x y ↦ by simp [Subsingleton.elim x y]⟩⟩

/-- Any map between pseudometric spaces with finite bi-Lipschitz distortion witnesses
`Metric.AlmostBiLipschitzEmbeds`. -/
theorem IsBiLipschitzDistortion.almostBiLipschitzEmbeds {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] {D : ℝ} {f : M → N}
    (hf : IsBiLipschitzDistortion D f) : AlmostBiLipschitzEmbeds M N := by
  obtain ⟨c, hc, h⟩ := isBiLipschitzDistortion_iff.mp hf
  refine ⟨c, hc, max D 1, le_max_right D 1, fun φ hφ ↦ ⟨f, fun x y ↦ ⟨?_, ?_⟩⟩⟩
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · simp [← hd0]
    · have hlt : φ (dist x y) * (c * dist x y) ≤ 1 * (c * dist x y) :=
        mul_le_mul_of_nonneg_right (hφ.lt_one hdpos).le (mul_nonneg hc.le hdpos.le)
      calc φ (dist x y) * c * dist x y
          = φ (dist x y) * (c * dist x y) := mul_assoc _ _ _
        _ ≤ c * dist x y := by simpa using hlt
        _ ≤ dist (f x) (f y) := (h x y).1
  · calc dist (f x) (f y)
        ≤ D * c * dist x y := (h x y).2
      _ ≤ max D 1 * c * dist x y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left D 1) hc.le) dist_nonneg

/-- Every isometry between pseudometric spaces witnesses `Metric.AlmostBiLipschitzEmbeds`. -/
theorem _root_.Isometry.almostBiLipschitzEmbeds {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) :
    AlmostBiLipschitzEmbeds M N :=
  hf.isBiLipschitzDistortion.almostBiLipschitzEmbeds

/-- Shared lower-bound calculation for pre-composing an almost bi-Lipschitz embedding (with or
without additive slack) with a map of finite bi-Lipschitz distortion. -/
private lemma gauge_mul_lower_bound_comp {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    {φ ψ : ℝ → ℝ} {c r : ℝ} {e : M → N} {f : N → P} {x y : M}
    (hc : 0 < c) (hr : 0 < r) (hψ_gauge : IsAlmostBiLipschitzGauge ψ)
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ_le_ψ : ∀ t : ℝ, 0 ≤ t → φ t ≤ ψ t)
    (he_lo : c * dist x y ≤ dist (e x) (e y))
    (hf_lo : ψ (c⁻¹ * dist (e x) (e y)) * r * dist (e x) (e y) ≤ dist (f (e x)) (f (e y))) :
    φ (dist x y) * (c * r) * dist x y ≤ dist (f (e x)) (f (e y)) := by
  have hdiv : dist x y ≤ c⁻¹ * dist (e x) (e y) := (le_inv_mul_iff₀ hc).mpr he_lo
  have hψ_le : ψ (dist x y) ≤ ψ (c⁻¹ * dist (e x) (e y)) :=
    hψ_mono.monotoneOn (mem_Ici.mpr dist_nonneg)
      (mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg)) hdiv
  have hφ_le : φ (dist x y) ≤ ψ (c⁻¹ * dist (e x) (e y)) :=
    (hφ_le_ψ (dist x y) dist_nonneg).trans hψ_le
  have hψ_nn : 0 ≤ ψ (c⁻¹ * dist (e x) (e y)) :=
    hψ_gauge.nonneg (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg)
  calc φ (dist x y) * (c * r) * dist x y
      ≤ ψ (c⁻¹ * dist (e x) (e y)) * (c * r) * dist x y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hφ_le (mul_nonneg hc.le hr.le)) dist_nonneg
    _ = ψ (c⁻¹ * dist (e x) (e y)) * r * (c * dist x y) := by ring
    _ ≤ ψ (c⁻¹ * dist (e x) (e y)) * r * dist (e x) (e y) :=
        mul_le_mul_of_nonneg_left he_lo (mul_nonneg hψ_nn hr.le)
    _ ≤ dist (f (e x)) (f (e y)) := hf_lo

/-- Pre-composition with a map of finite bi-Lipschitz distortion preserves
`Metric.AlmostBiLipschitzEmbeds`. -/
theorem AlmostBiLipschitzEmbeds.comp_isBiLipschitzDistortion {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    (hNP : AlmostBiLipschitzEmbeds N P) {K : ℝ} {e : M → N}
    (he : IsBiLipschitzDistortion K e) : AlmostBiLipschitzEmbeds M P := by
  obtain ⟨r, hr, D, hD, h⟩ := almostBiLipschitzEmbeds_iff.mp hNP
  obtain ⟨c, hc, he_bounds⟩ := isBiLipschitzDistortion_iff.mp he
  refine ⟨c * r, mul_pos hc hr, max K 1 * D, one_le_mul_of_one_le_of_one_le (le_max_right K 1) hD,
    fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ_gauge, hψ_mono, -, hφ_le_ψ⟩ := hφ.exists_strictMono_majorant
  obtain ⟨f, hf⟩ := h (fun u ↦ ψ (c⁻¹ * u)) (hψ_gauge.comp_mul_pos (inv_pos.mpr hc))
  refine ⟨f ∘ e, fun x y ↦ ⟨?_, ?_⟩⟩
  · exact gauge_mul_lower_bound_comp hc hr hψ_gauge hψ_mono hφ_le_ψ (he_bounds x y).1
      (hf (e x) (e y)).1
  · have hK_le : K ≤ max K 1 := le_max_left K 1
    calc dist (f (e x)) (f (e y))
        ≤ D * r * dist (e x) (e y) := (hf (e x) (e y)).2
      _ ≤ D * r * (K * c * dist x y) := by gcongr; exact (he_bounds x y).2
      _ ≤ D * r * (max K 1 * c * dist x y) := by gcongr
      _ = max K 1 * D * (c * r) * dist x y := by ring

/-- Post-composition with a map of finite bi-Lipschitz distortion preserves
`Metric.AlmostBiLipschitzEmbeds`. -/
theorem IsBiLipschitzDistortion.comp_almostBiLipschitzEmbeds {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    {K : ℝ} {g : N → P} (hg : IsBiLipschitzDistortion K g)
    (hMN : AlmostBiLipschitzEmbeds M N) : AlmostBiLipschitzEmbeds M P := by
  obtain ⟨r, hr, D, hD, h⟩ := almostBiLipschitzEmbeds_iff.mp hMN
  obtain ⟨c, hc, hg_bounds⟩ := isBiLipschitzDistortion_iff.mp hg
  refine ⟨c * r, mul_pos hc hr, max K 1 * D, one_le_mul_of_one_le_of_one_le (le_max_right K 1) hD,
    fun φ hφ ↦ ?_⟩
  obtain ⟨f, hf⟩ := h φ hφ
  refine ⟨g ∘ f, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc φ (dist x y) * (c * r) * dist x y
        = c * (φ (dist x y) * r * dist x y) := by ring
      _ ≤ c * dist (f x) (f y) := mul_le_mul_of_nonneg_left (hf x y).1 hc.le
      _ ≤ dist (g (f x)) (g (f y)) := (hg_bounds (f x) (f y)).1
  · have hK'_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    calc dist (g (f x)) (g (f y))
        ≤ K * c * dist (f x) (f y) := (hg_bounds (f x) (f y)).2
      _ = K * (c * dist (f x) (f y)) := by ring
      _ ≤ max K 1 * (c * dist (f x) (f y)) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (mul_nonneg hc.le dist_nonneg)
      _ = max K 1 * c * dist (f x) (f y) := by ring
      _ ≤ max K 1 * c * (D * r * dist x y) :=
          mul_le_mul_of_nonneg_left (hf x y).2 (by positivity)
      _ = max K 1 * D * (c * r) * dist x y := by ring

/-- Pre-composition with an isometry preserves `Metric.AlmostBiLipschitzEmbeds`. -/
theorem AlmostBiLipschitzEmbeds.of_isometry {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    (hNP : AlmostBiLipschitzEmbeds N P) {e : M → N} (he : Isometry e) :
    AlmostBiLipschitzEmbeds M P :=
  hNP.comp_isBiLipschitzDistortion he.isBiLipschitzDistortion

/-- Subsets of a pseudometric space inherit almost bi-Lipschitz embeddability. -/
theorem AlmostBiLipschitzEmbeds.subtype {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N]
    (hMN : AlmostBiLipschitzEmbeds M N) (s : Set M) : AlmostBiLipschitzEmbeds s N :=
  hMN.of_isometry isometry_subtypeVal

end AlmostBiLipschitzEmbeds

/-! ### Coarse Additive-Slack Almost Bi-Lipschitz Embeddability -/

section AlmostBiLipschitzEmbedsAdd

/-- A pseudometric space `M` *almost bi-Lipschitz embeds with additive slack* into a pseudometric
space `N` if for every `A > 0`, there exist a scale factor `r > 0` and a constant `D ≥ 1` such that
for every almost bi-Lipschitz gauge `φ`, there exists a map `f : M → N` satisfying
`φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ≤ D * r * dist x y + A` for all `x, y : M`. -/
@[expose] def AlmostBiLipschitzEmbedsAdd (M N : Type*) [PseudoMetricSpace M]
    [PseudoMetricSpace N] : Prop :=
  ∀ A : ℝ, 0 < A → ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
    ∃ f : M → N, ∀ x y : M,
      φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y + A

/-- Definitional unfolding of `Metric.AlmostBiLipschitzEmbedsAdd`. -/
theorem almostBiLipschitzEmbedsAdd_def (M N : Type*) [PseudoMetricSpace M] [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbedsAdd M N =
      (∀ A : ℝ, 0 < A → ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧
        ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
          ∃ f : M → N, ∀ x y : M,
            φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ D * r * dist x y + A) :=
  rfl

/-- Distance-inequality characterization of `Metric.AlmostBiLipschitzEmbedsAdd`. -/
@[simp, grind =]
theorem almostBiLipschitzEmbedsAdd_iff {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] :
    AlmostBiLipschitzEmbedsAdd M N ↔
      ∀ A : ℝ, 0 < A → ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, 1 ≤ D ∧
        ∀ φ : ℝ → ℝ, IsAlmostBiLipschitzGauge φ →
          ∃ f : M → N, ∀ x y : M,
            φ (dist x y) * r * dist x y ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ D * r * dist x y + A :=
  Iff.rfl

/-- Exact almost bi-Lipschitz embeddability implies additive-slack almost bi-Lipschitz
embeddability. -/
theorem AlmostBiLipschitzEmbeds.almostBiLipschitzEmbedsAdd {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N]
    (h : AlmostBiLipschitzEmbeds M N) : AlmostBiLipschitzEmbedsAdd M N := by
  intro A hA
  obtain ⟨r, hr, D, hD, hmap⟩ := almostBiLipschitzEmbeds_iff.mp h
  refine ⟨r, hr, D, hD, fun φ hφ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hmap φ hφ
  exact ⟨f, fun x y ↦ ⟨(hf x y).1, by linarith [(hf x y).2]⟩⟩

/-- An empty pseudometric space almost bi-Lipschitz embeds with additive slack into any
pseudometric space. -/
theorem AlmostBiLipschitzEmbedsAdd.of_isEmpty {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [IsEmpty M] : AlmostBiLipschitzEmbedsAdd M N :=
  (AlmostBiLipschitzEmbeds.of_isEmpty (M := M) (N := N)).almostBiLipschitzEmbedsAdd

/-- Every subsingleton pseudometric space almost bi-Lipschitz embeds with additive slack into any
nonempty pseudometric space. -/
theorem AlmostBiLipschitzEmbedsAdd.of_subsingleton {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [Subsingleton M] [Nonempty N] : AlmostBiLipschitzEmbedsAdd M N :=
  (AlmostBiLipschitzEmbeds.of_subsingleton (M := M) (N := N)).almostBiLipschitzEmbedsAdd

/-- Pre-composition with a map of finite bi-Lipschitz distortion preserves
`Metric.AlmostBiLipschitzEmbedsAdd`. -/
theorem AlmostBiLipschitzEmbedsAdd.comp_isBiLipschitzDistortion {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    (hNP : AlmostBiLipschitzEmbedsAdd N P) {K : ℝ} {e : M → N}
    (he : IsBiLipschitzDistortion K e) : AlmostBiLipschitzEmbedsAdd M P := by
  intro A hA
  obtain ⟨r, hr, D, hD, h⟩ := almostBiLipschitzEmbedsAdd_iff.mp hNP A hA
  obtain ⟨c, hc, he_bounds⟩ := isBiLipschitzDistortion_iff.mp he
  refine ⟨c * r, mul_pos hc hr, max K 1 * D, one_le_mul_of_one_le_of_one_le (le_max_right K 1) hD,
    fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ_gauge, hψ_mono, -, hφ_le_ψ⟩ := hφ.exists_strictMono_majorant
  obtain ⟨f, hf⟩ := h (fun u ↦ ψ (c⁻¹ * u)) (hψ_gauge.comp_mul_pos (inv_pos.mpr hc))
  refine ⟨f ∘ e, fun x y ↦ ⟨?_, ?_⟩⟩
  · exact gauge_mul_lower_bound_comp hc hr hψ_gauge hψ_mono hφ_le_ψ (he_bounds x y).1
      (hf (e x) (e y)).1
  · have hK_le : K ≤ max K 1 := le_max_left K 1
    calc dist (f (e x)) (f (e y))
        ≤ D * r * dist (e x) (e y) + A := (hf (e x) (e y)).2
      _ ≤ D * r * (K * c * dist x y) + A := by
          gcongr; exact (he_bounds x y).2
      _ ≤ D * r * (max K 1 * c * dist x y) + A := by
          gcongr
      _ = max K 1 * D * (c * r) * dist x y + A := by ring

/-- Post-composition with a map of finite bi-Lipschitz distortion preserves
`Metric.AlmostBiLipschitzEmbedsAdd`. -/
theorem IsBiLipschitzDistortion.comp_almostBiLipschitzEmbedsAdd {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    {K : ℝ} {g : N → P} (hg : IsBiLipschitzDistortion K g)
    (hMN : AlmostBiLipschitzEmbedsAdd M N) : AlmostBiLipschitzEmbedsAdd M P := by
  intro A hA
  let K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  obtain ⟨c, hc, hg_bounds⟩ := isBiLipschitzDistortion_iff.mp hg
  obtain ⟨r, hr, D, hD, h⟩ := almostBiLipschitzEmbedsAdd_iff.mp hMN (A / (K' * c)) (by positivity)
  refine ⟨c * r, mul_pos hc hr, K' * D, one_le_mul_of_one_le_of_one_le (le_max_right K 1) hD,
    fun φ hφ ↦ ?_⟩
  obtain ⟨f, hf⟩ := h φ hφ
  refine ⟨g ∘ f, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc φ (dist x y) * (c * r) * dist x y
        = c * (φ (dist x y) * r * dist x y) := by ring
      _ ≤ c * dist (f x) (f y) := mul_le_mul_of_nonneg_left (hf x y).1 hc.le
      _ ≤ dist (g (f x)) (g (f y)) := (hg_bounds (f x) (f y)).1
  · have hKc_ne : K' * c ≠ 0 := by positivity
    calc dist (g (f x)) (g (f y))
        ≤ K * c * dist (f x) (f y) := (hg_bounds (f x) (f y)).2
      _ = K * (c * dist (f x) (f y)) := by ring
      _ ≤ K' * (c * dist (f x) (f y)) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (mul_nonneg hc.le dist_nonneg)
      _ = K' * c * dist (f x) (f y) := by ring
      _ ≤ K' * c * (D * r * dist x y + A / (K' * c)) :=
          mul_le_mul_of_nonneg_left (hf x y).2 (by positivity)
      _ = K' * D * (c * r) * dist x y + A := by
          rw [mul_add, mul_div_cancel₀ _ hKc_ne]
          ring

/-- Pre-composition with an isometry preserves `Metric.AlmostBiLipschitzEmbedsAdd`. -/
theorem AlmostBiLipschitzEmbedsAdd.of_isometry {M N P : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
    (hNP : AlmostBiLipschitzEmbedsAdd N P) {e : M → N} (he : Isometry e) :
    AlmostBiLipschitzEmbedsAdd M P :=
  hNP.comp_isBiLipschitzDistortion he.isBiLipschitzDistortion

/-- Subsets of a pseudometric space inherit additive-slack almost bi-Lipschitz embeddability. -/
theorem AlmostBiLipschitzEmbedsAdd.subtype {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N]
    (hMN : AlmostBiLipschitzEmbedsAdd M N) (s : Set M) : AlmostBiLipschitzEmbedsAdd s N :=
  hMN.of_isometry isometry_subtypeVal

end AlmostBiLipschitzEmbedsAdd

/-! ### Nontrivial Positive, Gauge, and Negative Witnesses -/

section Witnesses

/-- Every pseudometric space almost bi-Lipschitz embeds into itself. -/
theorem almostBiLipschitzEmbeds_self (M : Type*) [PseudoMetricSpace M] :
    AlmostBiLipschitzEmbeds M M :=
  isBiLipschitzDistortion_id.almostBiLipschitzEmbeds

/-- The rational gauge `t ↦ t / (1 + t)` is an almost bi-Lipschitz gauge. -/
theorem isAlmostBiLipschitzGauge_div_one_add :
    IsAlmostBiLipschitzGauge (fun t : ℝ ↦ t / (1 + t)) := by
  refine isAlmostBiLipschitzGauge_iff.mpr ⟨?_, by norm_num, fun t ht ↦ ?_⟩
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun t ht ↦ by linarith [mem_Ici.mp ht]
  · refine ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Negative witness: `ℝ` does not almost bi-Lipschitz embed with additive slack into `PUnit`. -/
theorem not_almostBiLipschitzEmbedsAdd_punit : ¬ AlmostBiLipschitzEmbedsAdd ℝ PUnit := by
  intro h
  obtain ⟨r, hr, _, -, hmap⟩ := almostBiLipschitzEmbedsAdd_iff.mp h 1 zero_lt_one
  obtain ⟨f, hf⟩ := hmap _ isAlmostBiLipschitzGauge_div_one_add
  have h01 := (hf 0 1).1
  simp only [dist_zero_left, norm_one, Subsingleton.elim (f 0) (f 1), dist_self] at h01
  norm_num at h01
  linarith

/-- Negative witness: `ℝ` does not almost bi-Lipschitz embed into `PUnit`. -/
theorem not_almostBiLipschitzEmbeds_punit : ¬ AlmostBiLipschitzEmbeds ℝ PUnit :=
  fun h ↦ not_almostBiLipschitzEmbedsAdd_punit h.almostBiLipschitzEmbedsAdd

end Witnesses

end Metric

end
