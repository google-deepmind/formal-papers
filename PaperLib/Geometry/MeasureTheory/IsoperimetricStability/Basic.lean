/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fraenkel Asymmetry, Optimal Balls, Rigidity, and Propagation

This module establishes the core metric-measure API for the **Fraenkel asymmetry** of a subset `s`
of a real normed space `E` with respect to a measure `μ`:
$$
\mathcal{A}_\mu(s) := \inf_{x \in E} \frac{\mu(s \triangle B(x, r_s))}{\mu(s)},
$$
where `r_s = TauCeti.symmetrizedRadius μ s` is the radius of a ball having the same `μ`-measure
as `s` (with the convention `0` when `μ s = 0` or `μ s = ∞`).

We prove its invariances (`fraenkelAsymmetry_congr_ae`, `fraenkelAsymmetry_translate`,
`fraenkelAsymmetry_smul`), the strict upper bound `fraenkelAsymmetry_lt_two`, existence of an
attaining optimal ball `exists_ball_eq_fraenkelAsymmetry`, zero-asymmetry rigidity
`fraenkelAsymmetry_eq_zero_iff`, equimeasurable transfer inequalities, sharp inward and outward
propagation estimates, and the dimensional Figalli–Maggi–Pratelli constant with explicit lower
bounds and `[Nontrivial]` witnesses.

## Main declarations

* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_def`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_of_measure_zero`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_of_measure_top`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_empty`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_univ`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_nonneg`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_le_div`,
  `PaperLib.Geometry.MeasureTheory.le_fraenkelAsymmetry_iff`.
* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_congr_ae`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_translate`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_smul`.
* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_le_two`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_lt_two`,
  `PaperLib.Geometry.MeasureTheory.exists_ball_eq_fraenkelAsymmetry`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_eq_zero_iff`.
* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_ball`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_closedBall`,
  `PaperLib.Geometry.MeasureTheory.exists_fraenkelAsymmetry_pos_two`.
* `PaperLib.Geometry.MeasureTheory.mul_fraenkelAsymmetry_le_of_measure_eq`,
  `PaperLib.Geometry.MeasureTheory.mul_fraenkelAsymmetry_le_add_two_mul_sdiff_of_measure_eq`.
* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_le_of_subset`,
  `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_le_of_superset`.
* `PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst`,
  `PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst_def`,
  `PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst_pos`,
  `PaperLib.Geometry.MeasureTheory.four_lt_fmpIsoperimetricConst`,
  `PaperLib.Geometry.MeasureTheory.pow_ten_lt_fmpIsoperimetricConst_two`.

## References

* Rong Zhou, Tailong Zhou, *Stability of Alexandrov-Fenchel Type Inequalities for Nearly
  Spherical Sets in Space Forms*, arXiv:2306.02581 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Geometry.MeasureTheory

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal Pointwise

/-! ### 1. Fraenkel Asymmetry and Basic Invariances -/

section Basic

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Fraenkel asymmetry** of a set `s ⊆ E` with respect to a measure `μ`: the infimum over
centers `x : E` of `μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s`,
defined to be `0` when `μ s = 0` or `μ s = ∞`. -/
def fraenkelAsymmetry (μ : Measure E) (s : Set E) : ℝ :=
  if μ s = 0 ∨ μ s = ∞ then 0
  else sInf (Set.range fun x : E ↦
    μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s)

/-- Definitional formula for `fraenkelAsymmetry`. -/
theorem fraenkelAsymmetry_def (μ : Measure E) (s : Set E) :
    fraenkelAsymmetry μ s =
      if μ s = 0 ∨ μ s = ∞ then 0
      else sInf (Set.range fun x : E ↦
        μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s) := by rfl

/-- A set of measure zero has Fraenkel asymmetry `0`. -/
@[simp]
theorem fraenkelAsymmetry_of_measure_zero {μ : Measure E} {s : Set E} (hs : μ s = 0) :
    fraenkelAsymmetry μ s = 0 := by
  rw [fraenkelAsymmetry_def, ite_eq_left (Or.inl hs)]

/-- A set of infinite measure has Fraenkel asymmetry `0` by convention. -/
@[simp]
theorem fraenkelAsymmetry_of_measure_top {μ : Measure E} {s : Set E} (hs : μ s = ∞) :
    fraenkelAsymmetry μ s = 0 := by
  rw [fraenkelAsymmetry_def, ite_eq_left (Or.inr hs)]

/-- The empty set has Fraenkel asymmetry `0`. -/
@[grind =]
theorem fraenkelAsymmetry_empty (μ : Measure E) : fraenkelAsymmetry μ ∅ = 0 :=
  fraenkelAsymmetry_of_measure_zero measure_empty

/-- For a non-finite measure, the ambient space has Fraenkel asymmetry `0`. -/
@[simp]
theorem fraenkelAsymmetry_univ (μ : Measure E) (hμ : ¬ IsFiniteMeasure μ) :
    fraenkelAsymmetry μ Set.univ = 0 :=
  fraenkelAsymmetry_of_measure_top (not_isFiniteMeasure_iff.1 hμ)

/-- Fraenkel asymmetry is always nonnegative. -/
theorem fraenkelAsymmetry_nonneg (μ : Measure E) (s : Set E) : 0 ≤ fraenkelAsymmetry μ s := by
  rw [fraenkelAsymmetry_def]
  split_ifs
  · exact le_rfl
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨x, rfl⟩
    exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- For any finite positive-measure set `s` and any center `x : E`, the Fraenkel asymmetry is at
most the normalized symmetric difference with the equimeasurable ball centered at `x`. -/
theorem fraenkelAsymmetry_le_div {μ : Measure E} {s : Set E} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞)
    (x : E) :
    fraenkelAsymmetry μ s ≤
      μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s := by
  rw [fraenkelAsymmetry_def, ite_eq_right (not_or.2 ⟨hs0, hs⟩)]
  refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self x)
  rintro _ ⟨y, rfl⟩
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Lower-bound characterization of Fraenkel asymmetry for sets of finite positive measure. -/
theorem le_fraenkelAsymmetry_iff {μ : Measure E} {s : Set E} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞)
    {c : ℝ} :
    c ≤ fraenkelAsymmetry μ s ↔
      ∀ x : E, c ≤ μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s := by
  refine ⟨fun hc x ↦ hc.trans (fraenkelAsymmetry_le_div hs0 hs x), fun h ↦ ?_⟩
  rw [fraenkelAsymmetry_def, ite_eq_right (not_or.2 ⟨hs0, hs⟩)]
  exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 h)

private lemma symmetrizedRadius_congr_measure {μ : Measure E} {s t : Set E} (h : μ s = μ t) :
    symmetrizedRadius μ s = symmetrizedRadius μ t := by
  simp only [symmetrizedRadius_def, measureReal_def, h]

private lemma symmetrizedRadius_mono (μ : Measure E) {s t : Set E} (h : μ s ≤ μ t)
    (ht : μ t ≠ ∞) : symmetrizedRadius μ s ≤ symmetrizedRadius μ t := by
  rw [symmetrizedRadius_def, symmetrizedRadius_def]
  split_ifs
  · exact le_rfl
  · refine Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg) ?_ (by positivity)
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono ht h) measureReal_nonneg

/-- Fraenkel asymmetry is invariant under almost-everywhere equality of sets. -/
theorem fraenkelAsymmetry_congr_ae {μ : Measure E} {s t : Set E} (h : s =ᵐ[μ] t) :
    fraenkelAsymmetry μ s = fraenkelAsymmetry μ t := by
  have hμ : μ s = μ t := measure_congr h
  have hR : symmetrizedRadius μ s = symmetrizedRadius μ t := symmetrizedRadius_congr_measure hμ
  rw [fraenkelAsymmetry_def, fraenkelAsymmetry_def, hμ, hR]
  split_ifs with h0
  · rfl
  · congr 1
    ext y
    simp only [Set.mem_range]
    refine exists_congr fun x ↦ ?_
    have hsd : μ (symmDiff s (ball x (symmetrizedRadius μ t))) =
        μ (symmDiff t (ball x (symmetrizedRadius μ t))) := by
      refine measure_congr ?_
      rw [_root_.MeasureTheory.ae_eq_set] at h ⊢
      have hsub : symmDiff (symmDiff s (ball x (symmetrizedRadius μ t)))
          (symmDiff t (ball x (symmetrizedRadius μ t))) = symmDiff s t := by
        ext z
        by_cases hz1 : z ∈ s <;> by_cases hz2 : z ∈ t <;>
          by_cases hz3 : z ∈ ball x (symmetrizedRadius μ t) <;>
          simp [Set.mem_symmDiff, hz1, hz2, hz3]
      have h1 : symmDiff s (ball x (symmetrizedRadius μ t)) \
          symmDiff t (ball x (symmetrizedRadius μ t)) ⊆ symmDiff s t :=
        hsub ▸ subset_union_left
      have h2 : symmDiff t (ball x (symmetrizedRadius μ t)) \
          symmDiff s (ball x (symmetrizedRadius μ t)) ⊆ symmDiff s t :=
        hsub ▸ subset_union_right
      have hst : μ (symmDiff s t) = 0 := by
        rw [symmDiff_def]
        exact measure_union_null h.1 h.2
      exact ⟨measure_mono_null h1 hst, measure_mono_null h2 hst⟩
    simp only [measureReal_def, hμ, hsd]

/-- Fraenkel asymmetry is translation-invariant for any left-invariant Borel measure. -/
@[simp]
theorem fraenkelAsymmetry_translate [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant]
    (v : E) (s : Set E) :
    fraenkelAsymmetry μ (v +ᵥ s) = fraenkelAsymmetry μ s := by
  have hμ : μ (v +ᵥ s) = μ s := measure_vadd μ v s
  have hR : symmetrizedRadius μ (v +ᵥ s) = symmetrizedRadius μ s :=
    symmetrizedRadius_congr_measure hμ
  rw [fraenkelAsymmetry_def, fraenkelAsymmetry_def, hμ, hR]
  split_ifs with h0
  · rfl
  · congr 1
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨-v + x, ?_⟩
      have hset : symmDiff (v +ᵥ s) (ball x (symmetrizedRadius μ s)) =
          v +ᵥ symmDiff s (ball (-v + x) (symmetrizedRadius μ s)) := by
        rw [vadd_set_symmDiff, Metric.vadd_ball, vadd_eq_add, add_neg_cancel_left]
      simp only [hset, measureReal_def, measure_vadd, hμ]
    · rintro ⟨x, rfl⟩
      refine ⟨v + x, ?_⟩
      have hset : symmDiff (v +ᵥ s) (ball (v + x) (symmetrizedRadius μ s)) =
          v +ᵥ symmDiff s (ball x (symmetrizedRadius μ s)) := by
        rw [vadd_set_symmDiff, Metric.vadd_ball, vadd_eq_add]
      simp only [hset, measureReal_def, measure_vadd, hμ]

private lemma measureReal_smul [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (r : ℝ) (t : Set E) :
    μ.real (r • t) = |r| ^ finrank ℝ E * μ.real t := by
  rw [measureReal_def, μ.addHaar_smul r t, abs_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]

private lemma symmetrizedRadius_smul [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (r : ℝ) (s : Set E) :
    symmetrizedRadius μ (r • s) = |r| * symmetrizedRadius μ s := by
  rw [symmetrizedRadius_def, symmetrizedRadius_def]
  split_ifs with hd
  · simp
  · have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    rw [measureReal_smul μ r s, mul_div_assoc,
      Real.mul_rpow (pow_nonneg (abs_nonneg r) _)
        (div_nonneg measureReal_nonneg measureReal_nonneg),
      ← Real.rpow_natCast |r|, ← Real.rpow_mul (abs_nonneg r),
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]

/-- Fraenkel asymmetry is dilation-invariant (`r ≠ 0`) for any additive Haar measure on a
finite-dimensional real normed space. -/
@[simp]
theorem fraenkelAsymmetry_smul [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    fraenkelAsymmetry μ (r • s) = fraenkelAsymmetry μ s := by
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal |r ^ finrank ℝ E| :=
    ENNReal.ofReal_pos.2 (abs_pos.2 (pow_ne_zero _ hr))
  have hc_top : ENNReal.ofReal |r ^ finrank ℝ E| ≠ ∞ := ENNReal.ofReal_ne_top
  have h0_iff : μ (r • s) = 0 ↔ μ s = 0 := by
    rw [μ.addHaar_smul, _root_.mul_eq_zero, or_iff_right hc_pos.ne']
  have htop_iff : μ (r • s) = ∞ ↔ μ s = ∞ := by
    rw [μ.addHaar_smul, ENNReal.mul_eq_top]
    simp [hr]
  rw [fraenkelAsymmetry_def, fraenkelAsymmetry_def]
  simp only [h0_iff, htop_iff]
  split_ifs with hdeg
  · rfl
  · have hc_real_pos : (0 : ℝ) < |r| ^ finrank ℝ E := pow_pos (abs_pos.2 hr) _
    have hratio : ∀ x : E,
        μ.real (symmDiff (r • s) (ball (r • x) (symmetrizedRadius μ (r • s)))) /
          μ.real (r • s) =
        μ.real (symmDiff s (ball x (symmetrizedRadius μ s))) / μ.real s := by
      intro x
      have hball : ball (r • x) (symmetrizedRadius μ (r • s)) =
          r • ball x (symmetrizedRadius μ s) := by
        rw [symmetrizedRadius_smul, ← Real.norm_eq_abs, _root_.smul_ball hr]
      rw [hball, ← smul_set_symmDiff₀ hr, measureReal_smul μ r _, measureReal_smul μ r s,
        mul_div_mul_left _ _ hc_real_pos.ne']
    congr 1
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨r⁻¹ • x, ?_⟩
      simpa only [smul_inv_smul₀ hr] using (hratio (r⁻¹ • x)).symm
    · rintro ⟨x, rfl⟩
      exact ⟨r • x, hratio x⟩

end Basic

/-! ### 2. Haar Measure Bounds, Optimal Balls, Rigidity, and Equimeasurable Transfer -/

section HaarAndRigidity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma addHaar_ball_symmetrizedRadius_center [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : μ s ≠ ∞) (x : E) :
    μ (ball x (symmetrizedRadius μ s)) = μ s := by
  have hball : ball x (symmetrizedRadius μ s) = x +ᵥ ball (0 : E) (symmetrizedRadius μ s) := by
    rw [Metric.vadd_ball, vadd_eq_add, add_zero]
  rw [hball, measure_vadd, addHaar_ball_symmetrizedRadius μ hs]

private lemma symmetrizedRadius_ball_of_nonneg [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    symmetrizedRadius μ (ball c r) = r := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have h1_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  rw [symmetrizedRadius_def, ite_eq_right finrank_pos.ne']
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [ball_zero, measureReal_empty, zero_div, Real.zero_rpow (inv_ne_zero hd_pos.ne')]
  · rw [μ.addHaar_real_ball_of_pos c hr_pos, mul_div_cancel_right₀ _ h1_pos.ne',
      ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]

private lemma measureReal_symmDiff_ball_eq [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : NullMeasurableSet s μ) (hsfin : μ s ≠ ∞) (x : E) :
    μ.real (symmDiff s (ball x (symmetrizedRadius μ s))) =
      2 * μ.real s - 2 * μ.real (s ∩ ball x (symmetrizedRadius μ s)) := by
  set B := ball x (symmetrizedRadius μ s)
  have hB_meas : NullMeasurableSet B μ := measurableSet_ball.nullMeasurableSet
  have hB_eq : μ B = μ s := addHaar_ball_symmetrizedRadius_center μ hsfin x
  have hB_fin : μ B ≠ ∞ := hB_eq ▸ hsfin
  have hinter_fin : μ (s ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hsfin
  have hsB_fin : μ (s \ B) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hsfin
  have hBs_fin : μ (B \ s) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hB_fin
  have h1 : μ.real (s ∩ B) + μ.real (s \ B) = μ.real s := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hinter_fin hsB_fin, measure_inter_add_sdiff₀ s hB_meas]
  have h2 : μ.real (s ∩ B) + μ.real (B \ s) = μ.real B := by
    rw [inter_comm, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (inter_comm s B ▸ hinter_fin) hBs_fin, measure_inter_add_sdiff₀ B hs]
  have h3 : μ.real (symmDiff s B) = μ.real (s \ B) + μ.real (B \ s) := by
    rw [symmDiff_def, measureReal_def,
      measure_union₀ (hB_meas.diff hs) disjoint_sdiff_sdiff.aedisjoint,
      ENNReal.toReal_add hsB_fin hBs_fin, ← measureReal_def, ← measureReal_def]
  have hBreal : μ.real B = μ.real s := by simp only [measureReal_def, hB_eq]
  linarith

/-- Fraenkel asymmetry is always at most `2` for any additive Haar measure. -/
theorem fraenkelAsymmetry_le_two (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    fraenkelAsymmetry μ s ≤ 2 := by
  by_cases h0 : μ s = 0 ∨ μ s = ∞
  · rcases h0 with hs | hs
    · rw [fraenkelAsymmetry_of_measure_zero hs]; norm_num
    · rw [fraenkelAsymmetry_of_measure_top hs]; norm_num
  · push Not at h0
    rcases h0 with ⟨hs0, hsfin⟩
    have hpos : 0 < μ.real s := ENNReal.toReal_pos hs0 hsfin
    refine (fraenkelAsymmetry_le_div hs0 hsfin 0).trans ?_
    rw [div_le_iff₀ hpos]
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hR : symmetrizedRadius μ s = 0 := by
        rw [symmetrizedRadius_def, ite_eq_left Module.finrank_zero_of_subsingleton]
      rw [hR, ball_zero, show symmDiff s ∅ = s by simp [symmDiff_def]]
      linarith
    · have hB : μ (ball (0 : E) (symmetrizedRadius μ s)) = μ s :=
        addHaar_ball_symmetrizedRadius μ hsfin
      have hBreal : μ.real (ball (0 : E) (symmetrizedRadius μ s)) = μ.real s := by
        simp only [measureReal_def, hB]
      have hle : μ.real (symmDiff s (ball (0 : E) (symmetrizedRadius μ s))) ≤
          μ.real s + μ.real (ball (0 : E) (symmetrizedRadius μ s)) := by
        calc μ.real (symmDiff s (ball (0 : E) (symmetrizedRadius μ s)))
            ≤ μ.real (s ∪ ball (0 : E) (symmetrizedRadius μ s)) :=
              measureReal_mono symmDiff_subset_union
                (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsfin, hB ▸ hsfin⟩)
                  (measure_union_le _ _))
          _ ≤ μ.real s + μ.real (ball (0 : E) (symmetrizedRadius μ s)) :=
              measureReal_union_le _ _
      linarith

private lemma exists_measure_inter_ball_pos [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : NullMeasurableSet s μ) (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) :
    ∃ x : E, 0 < μ (s ∩ ball x (symmetrizedRadius μ s)) := by
  set R := symmetrizedRadius μ s
  set s' := toMeasurable μ s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable μ s
  have hs'_eq : μ s' = μ s := measure_toMeasurable s
  have hs_ae : s' =ᵐ[μ] s := hs.toMeasurable_ae_eq
  let f : E → E → ℝ≥0∞ := fun x y ↦ s'.indicator 1 y * (ball (0 : E) R).indicator 1 (y - x)
  have hf_meas : Measurable (Function.uncurry f) := by
    refine ((measurable_one.indicator hs'_meas).comp measurable_snd).mul ?_
    exact (measurable_one.indicator measurableSet_ball).comp (measurable_snd.sub measurable_fst)
  have hton := lintegral_lintegral_swap hf_meas.aemeasurable (μ := μ) (ν := μ)
  have hrhs : ∫⁻ y, ∫⁻ x, f x y ∂μ ∂μ = μ s * μ s := by
    have hinner : ∀ y : E, ∫⁻ x, f x y ∂μ = s'.indicator 1 y * μ (ball (0 : E) R) := by
      intro y
      have hconst : ∫⁻ x, f x y ∂μ =
          s'.indicator (1 : E → ℝ≥0∞) y *
            ∫⁻ x, (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) (y - x) ∂μ :=
        lintegral_const_mul (s'.indicator 1 y)
          ((measurable_one.indicator measurableSet_ball).comp (measurable_const.sub measurable_id))
      have hball_eq : ∫⁻ x, (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) (y - x) ∂μ =
          μ (ball (0 : E) R) := by
        have hperm : (fun x : E ↦ (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) (y - x)) =
            fun x : E ↦ (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) (x - y) := by
          classical
          ext x
          have hmem : y - x ∈ ball (0 : E) R ↔ x - y ∈ ball (0 : E) R := by
            rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right, norm_sub_rev]
          simp only [Set.indicator_apply, Pi.one_apply, hmem]
        rw [hperm, lintegral_sub_right_eq_self
          (fun x : E ↦ (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) x) y,
          lintegral_indicator_one measurableSet_ball]
      rw [hconst, hball_eq]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (measurable_one.indicator hs'_meas),
      lintegral_indicator_one hs'_meas, hs'_eq, addHaar_ball_symmetrizedRadius μ hsfin]
  have hlhs : ∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ = ∫⁻ x, μ (s ∩ ball x R) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hind : (fun y : E ↦ f x y) = (s' ∩ ball x R).indicator 1 := by
      ext y
      by_cases hy1 : y ∈ s' <;> by_cases hy2 : y ∈ ball x R
      · have hy2' : y - x ∈ ball (0 : E) R := by
          simpa [mem_ball, dist_eq_norm] using hy2
        simp [f, hy1, hy2, hy2']
      · have hy2' : y - x ∉ ball (0 : E) R := by
          simpa [mem_ball, dist_eq_norm] using hy2
        simp [f, hy1, hy2, hy2']
      · simp [f, hy1, hy2]
      · simp [f, hy1, hy2]
    rw [hind, lintegral_indicator_one (hs'_meas.inter measurableSet_ball)]
    exact measure_congr (hs_ae.inter .rfl)
  by_contra! hzero
  have hzero' : ∀ x : E, μ (s ∩ ball x R) = 0 := fun x ↦ le_antisymm (hzero x) zero_le
  have h0_prod : μ s * μ s = 0 := by
    rw [← hrhs, ← hton, hlhs]
    simp [hzero']
  exact (ENNReal.mul_pos hs0.ne' hs0.ne').ne' h0_prod

/-- In a nontrivial finite-dimensional normed space, any null-measurable set of finite positive
measure has Fraenkel asymmetry strictly less than `2`. -/
theorem fraenkelAsymmetry_lt_two [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : NullMeasurableSet s μ) (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) :
    fraenkelAsymmetry μ s < 2 := by
  obtain ⟨x, hx⟩ := exists_measure_inter_ball_pos μ hs hs0 hsfin
  have hinter_fin : μ (s ∩ ball x (symmetrizedRadius μ s)) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hsfin
  have hinter_pos : 0 < μ.real (s ∩ ball x (symmetrizedRadius μ s)) :=
    ENNReal.toReal_pos hx.ne' hinter_fin
  have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hsfin
  have hle := fraenkelAsymmetry_le_div hs0.ne' hsfin x
  rw [measureReal_symmDiff_ball_eq μ hs hsfin x] at hle
  have hlt :
      (2 * μ.real s - 2 * μ.real (s ∩ ball x (symmetrizedRadius μ s))) / μ.real s < 2 := by
    rw [div_lt_iff₀ hs_pos]
    linarith
  exact hle.trans_lt hlt

/-- **Attainment of optimal balls**: in a nontrivial finite-dimensional space with additive Haar
measure, every null-measurable set `s` of finite positive measure admits at least one center
`x₀ : E` whose equimeasurable ball achieves `fraenkelAsymmetry μ s`. -/
theorem exists_ball_eq_fraenkelAsymmetry [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : NullMeasurableSet s μ) (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) :
    ∃ x₀ : E, fraenkelAsymmetry μ s =
      μ.real (symmDiff s (Metric.ball x₀ (symmetrizedRadius μ s))) / μ.real s := by
  set R := symmetrizedRadius μ s
  have hR_pos : 0 < R := symmetrizedRadius_pos μ hs0 hsfin
  let g : E → ℝ := fun x ↦ μ.real (s ∩ ball x R)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    set ω := μ.real (ball (0 : E) 1)
    have hω_pos : 0 < ω :=
      ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
    have htend : Tendsto
        (fun y : E ↦ 2 * (((R + dist y x) ^ finrank ℝ E - R ^ finrank ℝ E) * ω))
        (𝓝 x) (𝓝 0) := by
      have h0 : 2 * (((R + dist x x) ^ finrank ℝ E - R ^ finrank ℝ E) * ω) = 0 := by simp
      rw [← h0]
      exact (Continuous.tendsto (by fun_prop) x)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.1 htend ε hε
    refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
    have hsd_sub : symmDiff (s ∩ ball y R) (s ∩ ball x R) ⊆
        (ball y R \ ball x R) ∪ (ball x R \ ball y R) := by
      intro z hz
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at hz ⊢
      tauto
    have hsd_fin : μ ((ball y R \ ball x R) ∪ (ball x R \ ball y R)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne,
         measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne⟩)
        (measure_union_le _ _)
    have hsd_inter_fin : μ (symmDiff (s ∩ ball y R) (s ∩ ball x R)) ≠ ∞ :=
      ne_top_of_le_ne_top hsd_fin (measure_mono hsd_sub)
    have habs : |g y - g x| ≤ μ.real ((ball y R \ ball x R) ∪ (ball x R \ ball y R)) := by
      have h1 : g y ≤ g x + μ.real (symmDiff (s ∩ ball y R) (s ∩ ball x R)) :=
        (measureReal_mono (by intro z hz; simp only [Set.mem_union, Set.mem_symmDiff]; tauto)
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
            ⟨measure_ne_top_of_subset inter_subset_left hsfin, hsd_inter_fin⟩)
            (measure_union_le _ _))).trans (measureReal_union_le _ _)
      have h2 : g x ≤ g y + μ.real (symmDiff (s ∩ ball y R) (s ∩ ball x R)) :=
        (measureReal_mono (by intro z hz; simp only [Set.mem_union, Set.mem_symmDiff]; tauto)
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
            ⟨measure_ne_top_of_subset inter_subset_left hsfin, hsd_inter_fin⟩)
            (measure_union_le _ _))).trans (measureReal_union_le _ _)
      exact (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans (measureReal_mono hsd_sub hsd_fin)
    have hshell : μ.real ((ball y R \ ball x R) ∪ (ball x R \ ball y R)) ≤
        2 * (((R + dist y x) ^ finrank ℝ E - R ^ finrank ℝ E) * ω) := by
      have hxy := μ.addHaar_real_ball_sdiff_ball_le x y hR_pos
      have hyx := μ.addHaar_real_ball_sdiff_ball_le y x hR_pos
      rw [dist_comm x y] at hxy
      calc μ.real ((ball y R \ ball x R) ∪ (ball x R \ ball y R))
          ≤ μ.real (ball y R \ ball x R) + μ.real (ball x R \ ball y R) :=
            measureReal_union_le _ _
        _ ≤ 2 * (((R + dist y x) ^ finrank ℝ E - R ^ finrank ℝ E) * ω) := by linarith
    have hδ' := hδ hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hr : R ≤ R + dist y x := le_add_of_nonneg_right dist_nonneg
      exact mul_nonneg (by norm_num)
        (mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hR_pos.le hr _)) hω_pos.le))] at hδ'
    exact (habs.trans hshell).trans_lt hδ'
  obtain ⟨x₁, hx₁⟩ := exists_measure_inter_ball_pos μ hs hs0 hsfin
  have gx₁_pos : 0 < g x₁ :=
    ENNReal.toReal_pos hx₁.ne' (measure_ne_top_of_subset inter_subset_left hsfin)
  let D : ℕ → Set E := fun k ↦ s \ closedBall (0 : E) k
  have hD_meas : ∀ k : ℕ, NullMeasurableSet (D k) μ :=
    fun k ↦ hs.diff measurableSet_closedBall.nullMeasurableSet
  have hD_anti : Antitone D :=
    fun i j hij ↦ sdiff_subset_sdiff_right (closedBall_subset_closedBall (Nat.cast_le.2 hij))
  have hD_fin : μ (D 0) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hsfin
  have hD_inter : (⋂ k : ℕ, D k) = ∅ := by
    ext z
    rw [mem_iInter]
    refine ⟨fun hz ↦ ?_, False.elim⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    have hzk : z ∉ closedBall (0 : E) k := (hz k).2
    rw [mem_closedBall_zero_iff, not_le] at hzk
    exact (hk.trans hzk).false
  have htend_D : Tendsto (fun k : ℕ ↦ μ.real (D k)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦ μ (D k)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop hD_meas hD_anti ⟨0, hD_fin⟩
      rwa [hD_inter, measure_empty] at h
    exact (ENNReal.tendsto_toReal (by simp)).comp ht0
  obtain ⟨K, hK⟩ := (htend_D.eventually (gt_mem_nhds gx₁_pos)).exists
  set M_rad : ℝ := max ((K : ℝ) + R) ‖x₁‖
  have hcomp : IsCompact (closedBall (0 : E) M_rad) := isCompact_closedBall 0 M_rad
  have hne : (closedBall (0 : E) M_rad).Nonempty :=
    ⟨x₁, mem_closedBall_zero_iff.2 (le_max_right _ _)⟩
  obtain ⟨x₀, _, hx₀_max⟩ := hcomp.exists_isMaxOn hne hg_cont.continuousOn
  have hg_max : ∀ x : E, g x ≤ g x₀ := by
    intro x
    by_cases hx : x ∈ closedBall (0 : E) M_rad
    · exact hx₀_max hx
    · rw [mem_closedBall_zero_iff, not_le] at hx
      have hsub_D : s ∩ ball x R ⊆ D K := by
        intro z ⟨hzs, hzb⟩
        refine ⟨hzs, ?_⟩
        rw [mem_closedBall_zero_iff, not_le]
        rw [mem_ball, dist_eq_norm] at hzb
        have htri : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
        rw [norm_sub_rev] at htri
        have hKR : (K : ℝ) + R < ‖x‖ := (le_max_left _ _).trans_lt hx
        linarith
      have hgx_lt : g x < g x₁ :=
        (measureReal_mono hsub_D (measure_ne_top_of_subset sdiff_subset hsfin)).trans_lt hK
      exact hgx_lt.le.trans (hx₀_max (mem_closedBall_zero_iff.2 (le_max_right _ _)))
  refine ⟨x₀, le_antisymm (fraenkelAsymmetry_le_div hs0.ne' hsfin x₀) ?_⟩
  rw [le_fraenkelAsymmetry_iff hs0.ne' hsfin]
  intro x
  rw [measureReal_symmDiff_ball_eq μ hs hsfin x₀, measureReal_symmDiff_ball_eq μ hs hsfin x]
  have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hsfin
  exact div_le_div_of_nonneg_right (by linarith [hg_max x]) hs_pos.le

/-- Every open ball has Fraenkel asymmetry `0` in a nontrivial finite-dimensional space. -/
@[simp]
theorem fraenkelAsymmetry_ball [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : E) (r : ℝ) : fraenkelAsymmetry μ (Metric.ball c r) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr, fraenkelAsymmetry_empty]
  · refine le_antisymm ?_ (fraenkelAsymmetry_nonneg μ _)
    have hpos : μ (ball c r) ≠ 0 := (Metric.measure_ball_pos μ c hr).ne'
    have hfin : μ (ball c r) ≠ ∞ := measure_ball_lt_top.ne
    calc fraenkelAsymmetry μ (ball c r)
        ≤ μ.real (symmDiff (ball c r) (ball c (symmetrizedRadius μ (ball c r)))) /
            μ.real (ball c r) := fraenkelAsymmetry_le_div hpos hfin c
      _ = 0 := by
          simp only [symmetrizedRadius_ball_of_nonneg μ c hr.le, symmDiff_self,
            Set.bot_eq_empty, measureReal_empty, zero_div]

/-- Every closed ball has Fraenkel asymmetry `0` in a nontrivial finite-dimensional space. -/
@[simp]
theorem fraenkelAsymmetry_closedBall [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : E) (r : ℝ) : fraenkelAsymmetry μ (Metric.closedBall c r) = 0 := by
  rw [fraenkelAsymmetry_congr_ae (μ.addHaar_closedBall_ae_eq_ball c r), fraenkelAsymmetry_ball]

/-- **Zero-asymmetry rigidity**: in a nontrivial finite-dimensional space with additive Haar
measure, a null-measurable set `s` of finite positive measure has `fraenkelAsymmetry μ s = 0` if
and only if `s` is almost everywhere equal to a ball of radius `symmetrizedRadius μ s`. -/
theorem fraenkelAsymmetry_eq_zero_iff [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : NullMeasurableSet s μ) (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) :
    fraenkelAsymmetry μ s = 0 ↔
      ∃ x₀ : E, s =ᵐ[μ] Metric.ball x₀ (symmetrizedRadius μ s) := by
  constructor
  · intro hα
    obtain ⟨x₀, hx₀⟩ := exists_ball_eq_fraenkelAsymmetry μ hs hs0 hsfin
    rw [hα] at hx₀
    have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hsfin
    have hreal_zero : μ.real (symmDiff s (ball x₀ (symmetrizedRadius μ s))) = 0 := by
      by_contra hne
      have hpos : 0 < μ.real (symmDiff s (ball x₀ (symmetrizedRadius μ s))) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      exact (div_pos hpos hs_pos).ne' hx₀.symm
    have hsd_fin : μ (symmDiff s (ball x₀ (symmetrizedRadius μ s))) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsfin, measure_ball_lt_top.ne⟩)
        ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hsd_fin,
      measure_symmDiff_eq_zero_iff] at hreal_zero
    exact ⟨x₀, hreal_zero⟩
  · rintro ⟨x₀, hx₀⟩
    rw [fraenkelAsymmetry_congr_ae hx₀, fraenkelAsymmetry_ball]

/-- **Symmetric-difference transfer for equimeasurable sets**: if `0 < μ s < ∞` and `μ t = μ s`,
then `μ.real s * fraenkelAsymmetry μ s ≤ μ.real t * fraenkelAsymmetry μ t + μ.real (symmDiff s t)`.
-/
theorem mul_fraenkelAsymmetry_le_of_measure_eq (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {s t : Set E} (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) (hμ : μ t = μ s) :
    μ.real s * fraenkelAsymmetry μ s ≤
      μ.real t * fraenkelAsymmetry μ t + μ.real (symmDiff s t) := by
  have ht0 : μ t ≠ 0 := hμ ▸ hs0.ne'
  have htfin : μ t ≠ ∞ := hμ ▸ hsfin
  have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hsfin
  have ht_pos : 0 < μ.real t := ENNReal.toReal_pos ht0 htfin
  have hR : symmetrizedRadius μ s = symmetrizedRadius μ t :=
    symmetrizedRadius_congr_measure hμ.symm
  suffices h : (μ.real s * fraenkelAsymmetry μ s - μ.real (symmDiff s t)) / μ.real t ≤
      fraenkelAsymmetry μ t by
    rw [div_le_iff₀ ht_pos] at h
    linarith
  rw [le_fraenkelAsymmetry_iff ht0 htfin]
  intro x
  rw [div_le_div_iff_of_pos_right ht_pos, sub_le_iff_le_add]
  have hsd_fin : μ (symmDiff s t) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsfin, htfin⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le s t))
  have hB_fin : μ (ball x (symmetrizedRadius μ t)) ≠ ∞ := measure_ball_lt_top.ne
  have htB_fin : μ (symmDiff t (ball x (symmetrizedRadius μ t))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨htfin, hB_fin⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le t _))
  have hs_le : μ.real s * fraenkelAsymmetry μ s ≤
      μ.real (symmDiff s (ball x (symmetrizedRadius μ t))) := by
    have h1 := fraenkelAsymmetry_le_div hs0.ne' hsfin x
    rw [hR, le_div_iff₀ hs_pos, mul_comm] at h1
    exact h1
  have htri : symmDiff s (ball x (symmetrizedRadius μ t)) ⊆
      symmDiff t (ball x (symmetrizedRadius μ t)) ∪ symmDiff s t := by
    intro z hz
    simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢
    tauto
  calc μ.real s * fraenkelAsymmetry μ s
      ≤ μ.real (symmDiff s (ball x (symmetrizedRadius μ t))) := hs_le
    _ ≤ μ.real (symmDiff t (ball x (symmetrizedRadius μ t)) ∪ symmDiff s t) :=
        measureReal_mono htri
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨htB_fin, hsd_fin⟩) (measure_union_le _ _))
    _ ≤ μ.real (symmDiff t (ball x (symmetrizedRadius μ t))) + μ.real (symmDiff s t) :=
        measureReal_union_le _ _

/-- **Set-difference transfer for equimeasurable null-measurable sets**: if `0 < μ s < ∞`,
`μ t = μ s`, and both `s` and `t` are null-measurable, then
`μ.real s * fraenkelAsymmetry μ s ≤ μ.real t * fraenkelAsymmetry μ t + 2 * μ.real (s \ t)`. -/
theorem mul_fraenkelAsymmetry_le_add_two_mul_sdiff_of_measure_eq (μ : Measure E)
    [IsLocallyFiniteMeasure μ] {s t : Set E} (hs : NullMeasurableSet s μ)
    (ht : NullMeasurableSet t μ) (hs0 : 0 < μ s) (hsfin : μ s ≠ ∞) (hμ : μ t = μ s) :
    μ.real s * fraenkelAsymmetry μ s ≤
      μ.real t * fraenkelAsymmetry μ t + 2 * μ.real (s \ t) := by
  have hinter_fin : μ (s ∩ t) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hsfin
  have hst : μ (s ∩ t) + μ (s \ t) = μ s := measure_inter_add_sdiff₀ s ht
  have hts : μ (s ∩ t) + μ (t \ s) = μ t := by
    rw [inter_comm]; exact measure_inter_add_sdiff₀ t hs
  have hdiff_eq : μ (t \ s) = μ (s \ t) := by
    have heq : μ (s ∩ t) + μ (t \ s) = μ (s ∩ t) + μ (s \ t) := by rw [hts, hμ, hst]
    exact (ENNReal.add_right_inj hinter_fin).1 heq
  have hsd : μ.real (symmDiff s t) = 2 * μ.real (s \ t) := by
    have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
    have hunion : μ (symmDiff s t) = μ (s \ t) + μ (t \ s) := by
      rw [symmDiff_def]
      exact measure_union₀ (ht.diff hs) hdisj.aedisjoint
    rw [measureReal_def, hunion, hdiff_eq,
      ENNReal.toReal_add (measure_ne_top_of_subset sdiff_subset hsfin)
        (measure_ne_top_of_subset sdiff_subset hsfin),
      ← measureReal_def, two_mul]
  simpa only [hsd] using mul_fraenkelAsymmetry_le_of_measure_eq μ hs0 hsfin hμ

end HaarAndRigidity

/-! ### 3. Sharp Inward and Outward Propagation Lemmas -/

section Propagation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]

private lemma measureReal_symmDiff_ball_symmetrizedRadius_of_subset (μ : Measure E)
    [μ.IsAddHaarMeasure] {A B : Set E} (hAB : A ⊆ B) (hAm : NullMeasurableSet A μ)
    (hBfin : μ B ≠ ∞) (x : E) :
    μ.real (symmDiff (ball x (symmetrizedRadius μ B)) (ball x (symmetrizedRadius μ A))) =
      μ.real (B \ A) := by
  have hAfin : μ A ≠ ∞ := measure_ne_top_of_subset hAB hBfin
  have hR : symmetrizedRadius μ A ≤ symmetrizedRadius μ B :=
    symmetrizedRadius_mono μ (measure_mono hAB) hBfin
  have hball_sub : ball x (symmetrizedRadius μ A) ⊆ ball x (symmetrizedRadius μ B) :=
    ball_subset_ball hR
  rw [symmDiff_of_ge hball_sub, measureReal_def,
    measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    addHaar_ball_symmetrizedRadius_center μ hBfin x,
    addHaar_ball_symmetrizedRadius_center μ hAfin x,
    ← measure_sdiff hAB hAm hAfin, ← measureReal_def]

omit [BorelSpace E] [Nontrivial E] in
private lemma measureReal_symmDiff_le_add_two_mul_diff (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω U : Set E} (hΩfin : μ Ω ≠ ∞) (hUfin : μ U ≠ ∞) (x : E)
    (hball : μ.real (symmDiff (ball x (symmetrizedRadius μ Ω))
      (ball x (symmetrizedRadius μ U))) = μ.real (symmDiff Ω U)) :
    μ.real (symmDiff Ω (ball x (symmetrizedRadius μ Ω))) ≤
      μ.real (symmDiff U (ball x (symmetrizedRadius μ U))) + 2 * μ.real (symmDiff Ω U) := by
  set BΩ := ball x (symmetrizedRadius μ Ω)
  set BU := ball x (symmetrizedRadius μ U)
  have hsd_ΩU_fin : μ (symmDiff Ω U) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hΩfin, hUfin⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le Ω U))
  have hsd_UB_fin : μ (symmDiff U BU) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hUfin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le U BU))
  have hsd_BB_fin : μ (symmDiff BΩ BU) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le BΩ BU))
  have htri : symmDiff Ω BΩ ⊆ symmDiff Ω U ∪ (symmDiff U BU ∪ symmDiff BΩ BU) := by
    intro z hz
    simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢
    tauto
  have hunion_fin : μ (symmDiff U BU ∪ symmDiff BΩ BU) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsd_UB_fin, hsd_BB_fin⟩) (measure_union_le _ _)
  calc μ.real (symmDiff Ω BΩ)
      ≤ μ.real (symmDiff Ω U ∪ (symmDiff U BU ∪ symmDiff BΩ BU)) :=
        measureReal_mono htri
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsd_ΩU_fin, hunion_fin⟩)
            (measure_union_le _ _))
    _ ≤ μ.real (symmDiff Ω U) + μ.real (symmDiff U BU ∪ symmDiff BΩ BU) :=
        measureReal_union_le _ _
    _ ≤ μ.real (symmDiff Ω U) + (μ.real (symmDiff U BU) + μ.real (symmDiff BΩ BU)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ = μ.real (symmDiff U BU) + 2 * μ.real (symmDiff Ω U) := by
        rw [hball]; ring

/-- **Inward propagation of Fraenkel asymmetry**: if `U ⊆ Ω` with `0 < μ U`, `μ Ω ≠ ∞`,
`NullMeasurableSet U μ`, and `μ.real (Ω \ U) / μ.real Ω ≤ fraenkelAsymmetry μ Ω / 4`, then
`fraenkelAsymmetry μ Ω / 2 ≤ fraenkelAsymmetry μ U`. -/
theorem fraenkelAsymmetry_le_of_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {U Ω : Set E} (hsub : U ⊆ Ω) (hUm : NullMeasurableSet U μ)
    (hU0 : 0 < μ U) (hΩfin : μ Ω ≠ ∞)
    (hdiff : μ.real (Ω \ U) / μ.real Ω ≤ fraenkelAsymmetry μ Ω / 4) :
    fraenkelAsymmetry μ Ω / 2 ≤ fraenkelAsymmetry μ U := by
  have hUfin : μ U ≠ ∞ := measure_ne_top_of_subset hsub hΩfin
  have hΩ0 : 0 < μ Ω := hU0.trans_le (measure_mono hsub)
  have hUpos : 0 < μ.real U := ENNReal.toReal_pos hU0.ne' hUfin
  have hΩpos : 0 < μ.real Ω := ENNReal.toReal_pos hΩ0.ne' hΩfin
  have hUleΩ : μ.real U ≤ μ.real Ω := ENNReal.toReal_mono hΩfin (measure_mono hsub)
  rw [le_fraenkelAsymmetry_iff hU0.ne' hUfin]
  intro x
  rw [le_div_iff₀ hUpos]
  have hball : μ.real (symmDiff (ball x (symmetrizedRadius μ Ω))
      (ball x (symmetrizedRadius μ U))) = μ.real (symmDiff Ω U) := by
    rw [symmDiff_of_ge hsub]
    exact measureReal_symmDiff_ball_symmetrizedRadius_of_subset μ hsub hUm hΩfin x
  have hstep := measureReal_symmDiff_le_add_two_mul_diff μ hΩfin hUfin x hball
  rw [symmDiff_of_ge hsub] at hstep
  have hΩ_asym : μ.real Ω * fraenkelAsymmetry μ Ω ≤
      μ.real (symmDiff Ω (ball x (symmetrizedRadius μ Ω))) := by
    have h1 := fraenkelAsymmetry_le_div hΩ0.ne' hΩfin x
    rw [le_div_iff₀ hΩpos, mul_comm] at h1
    exact h1
  have hdiff' : μ.real (Ω \ U) ≤ fraenkelAsymmetry μ Ω / 4 * μ.real Ω :=
    (div_le_iff₀ hΩpos).1 hdiff
  have hnn : 0 ≤ fraenkelAsymmetry μ Ω / 2 :=
    div_nonneg (fraenkelAsymmetry_nonneg μ Ω) (by norm_num)
  nlinarith

/-- **Outward propagation of Fraenkel asymmetry**: if `Ω ⊆ U` with `0 < μ Ω`, `μ U ≠ ∞`,
`NullMeasurableSet Ω μ`, and `μ.real (U \ Ω) / μ.real Ω ≤ fraenkelAsymmetry μ Ω / 4`, then
`fraenkelAsymmetry μ Ω / 3 ≤ fraenkelAsymmetry μ U`. -/
theorem fraenkelAsymmetry_le_of_superset (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω U : Set E} (hsub : Ω ⊆ U) (hΩm : NullMeasurableSet Ω μ)
    (hΩ0 : 0 < μ Ω) (hUfin : μ U ≠ ∞)
    (hdiff : μ.real (U \ Ω) / μ.real Ω ≤ fraenkelAsymmetry μ Ω / 4) :
    fraenkelAsymmetry μ Ω / 3 ≤ fraenkelAsymmetry μ U := by
  have hΩfin : μ Ω ≠ ∞ := measure_ne_top_of_subset hsub hUfin
  have hU0 : 0 < μ U := hΩ0.trans_le (measure_mono hsub)
  have hΩpos : 0 < μ.real Ω := ENNReal.toReal_pos hΩ0.ne' hΩfin
  have hUpos : 0 < μ.real U := ENNReal.toReal_pos hU0.ne' hUfin
  rw [le_fraenkelAsymmetry_iff hU0.ne' hUfin]
  intro x
  rw [le_div_iff₀ hUpos]
  have hball : μ.real (symmDiff (ball x (symmetrizedRadius μ Ω))
      (ball x (symmetrizedRadius μ U))) = μ.real (symmDiff Ω U) := by
    rw [symmDiff_comm, symmDiff_of_le hsub]
    exact measureReal_symmDiff_ball_symmetrizedRadius_of_subset μ hsub hΩm hUfin x
  have hstep := measureReal_symmDiff_le_add_two_mul_diff μ hΩfin hUfin x hball
  rw [symmDiff_of_le hsub] at hstep
  have hΩ_asym : μ.real Ω * fraenkelAsymmetry μ Ω ≤
      μ.real (symmDiff Ω (ball x (symmetrizedRadius μ Ω))) := by
    have h1 := fraenkelAsymmetry_le_div hΩ0.ne' hΩfin x
    rw [le_div_iff₀ hΩpos, mul_comm] at h1
    exact h1
  have hdiff' : μ.real (U \ Ω) ≤ fraenkelAsymmetry μ Ω / 4 * μ.real Ω :=
    (div_le_iff₀ hΩpos).1 hdiff
  have hU_eq : μ.real U = μ.real Ω + μ.real (U \ Ω) := by
    have hdisj : Disjoint Ω (U \ Ω) := disjoint_sdiff_self_right
    have hmeas : μ (Ω ∪ (U \ Ω)) = μ Ω + μ (U \ Ω) := measure_union₀' hΩm hdisj.aedisjoint
    rw [union_sdiff_cancel hsub] at hmeas
    rw [measureReal_def, hmeas,
      ENNReal.toReal_add hΩfin (measure_ne_top_of_subset sdiff_subset hUfin),
      ← measureReal_def, ← measureReal_def]
  have hle2 : fraenkelAsymmetry μ Ω ≤ 2 := fraenkelAsymmetry_le_two μ Ω
  have hnn : 0 ≤ fraenkelAsymmetry μ Ω := fraenkelAsymmetry_nonneg μ Ω
  have hU_le : μ.real U ≤ 3 / 2 * μ.real Ω := by nlinarith
  nlinarith

end Propagation

/-! ### 4. Figalli–Maggi–Pratelli Constant, Numerical Bounds, and Positivity Witness -/

section FMPConstant

/-- The explicit dimension-dependent constant in the Figalli–Maggi–Pratelli quantitative
isoperimetric inequality:
`181 * n ^ 7 / (2 - 2 ^ ((n - 1) / n)) ^ (3 / 2)`. -/
def fmpIsoperimetricConst (n : ℕ) : ℝ :=
  181 * (n : ℝ) ^ 7 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2)

/-- Definitional formula for `fmpIsoperimetricConst`. -/
theorem fmpIsoperimetricConst_def (n : ℕ) :
    fmpIsoperimetricConst n =
      181 * (n : ℝ) ^ 7 / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) := by rfl

/-- For every dimension `n ≥ 2`, `fmpIsoperimetricConst n` exceeds its numerator `181 * n ^ 7`. -/
private lemma num_lt_fmpIsoperimetricConst {n : ℕ} (hn : 2 ≤ n) :
    181 * (n : ℝ) ^ 7 < fmpIsoperimetricConst n := by
  rw [fmpIsoperimetricConst_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn
    exact div_pos (by linarith) hn_pos
  have hexp_lt : ((n : ℝ) - 1) / (n : ℝ) < 1 := (div_lt_one hn_pos).2 (by linarith)
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_pos
  have hpow_lt : (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) < 2 := by
    calc (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
        < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
      _ = 2 := Real.rpow_one 2
  have hbase_pos : 0 < 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by linarith
  have hbase_lt1 : 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) < 1 := by linarith
  have hden_pos : 0 < (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hden_lt1 : (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt1 (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  nlinarith [show (0 : ℝ) < 181 * (n : ℝ) ^ 7 by positivity]

/-- For every dimension `n ≥ 2`, `fmpIsoperimetricConst n` is strictly positive. -/
theorem fmpIsoperimetricConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < fmpIsoperimetricConst n :=
  lt_trans (by positivity) (num_lt_fmpIsoperimetricConst hn)

/-- For every dimension `n ≥ 2`, `4 < fmpIsoperimetricConst n`. -/
theorem four_lt_fmpIsoperimetricConst {n : ℕ} (hn : 2 ≤ n) : 4 < fmpIsoperimetricConst n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn
  have hpow : (2 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hn2 7
  have hnum : (4 : ℝ) < 181 * (n : ℝ) ^ 7 := by linarith
  exact hnum.trans (num_lt_fmpIsoperimetricConst hn)

/-- Explicit lower bound `2 ^ 10 < 3 ^ 2 * 2 ^ 4 * fmpIsoperimetricConst 2`. -/
theorem pow_ten_lt_fmpIsoperimetricConst_two :
    (2 : ℝ) ^ 10 < 3 ^ 2 * 2 ^ 4 * fmpIsoperimetricConst 2 := by
  have h := num_lt_fmpIsoperimetricConst (n := 2) le_rfl
  norm_num at h
  linarith

/-- Concrete witness in `ℝ^2` of an open finite-volume set (the union of two disjoint unit balls
at distance `4`) with strictly positive Fraenkel asymmetry. -/
theorem exists_fraenkelAsymmetry_pos_two :
    ∃ s : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen s ∧ volume s ≠ ∞ ∧ 0 < fraenkelAsymmetry volume s := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let c₁ : EuclideanSpace ℝ (Fin 2) := 0
  let c₂ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • e₀
  let s : Set (EuclideanSpace ℝ (Fin 2)) := ball c₁ 1 ∪ ball c₂ 1
  have hdist : dist c₁ c₂ = 4 := by
    simp only [c₁, c₂, e₀, dist_zero_left, norm_smul, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hdisj : Disjoint (ball c₁ 1) (ball c₂ 1) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [mem_ball] at hy1 hy2
    have htri := dist_triangle c₁ y c₂
    rw [dist_comm c₁ y] at htri
    linarith
  have hvol_ball : volume (ball c₂ 1) = volume (ball c₁ 1) := by
    have hball : ball c₂ 1 = c₂ +ᵥ ball c₁ 1 := by
      simp only [c₁, Metric.vadd_ball, vadd_eq_add, add_zero]
    rw [hball, measure_vadd]
  have hvol_s : volume s = 2 * volume (ball c₁ 1) := by
    rw [measure_union hdisj measurableSet_ball, hvol_ball, two_mul]
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hs0 : volume s ≠ 0 := by
    rw [hvol_s]
    exact mul_ne_zero (by norm_num) (Metric.measure_ball_pos volume c₁ one_pos).ne'
  have hsfin : volume s ≠ ∞ := by
    rw [hvol_s]
    exact ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne
  have hreal_s : volume.real s = 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [measureReal_def, hvol_s, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  have hR : symmetrizedRadius volume s = (2 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    rw [symmetrizedRadius_def, finrank_euclideanSpace_fin]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, hreal_s,
      mul_div_cancel_right₀ _ hω_pos.ne']
  have hR_lt : symmetrizedRadius volume s < 3 / 2 := by
    rw [hR]
    have hsq : ((2 : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ((2 : ℝ)⁻¹)]
  refine ⟨s, isOpen_ball.union isOpen_ball, hsfin,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) ?_⟩
  rw [le_fraenkelAsymmetry_iff hs0 hsfin]
  intro x
  have hcore : ∀ c : EuclideanSpace ℝ (Fin 2), ball c 1 ⊆ s → 2 ≤ dist x c →
      1 / 8 ≤ volume.real (symmDiff s (ball x (symmetrizedRadius volume s))) / volume.real s := by
    intro c hcsub hxc
    have hdisj_small : Disjoint (ball c (1 / 2)) (ball x (symmetrizedRadius volume s)) := by
      rw [Set.disjoint_left]
      intro y hyc hyx
      rw [mem_ball] at hyc hyx
      have htri := dist_triangle x y c
      rw [dist_comm x y] at htri
      linarith
    have hsub_sd : ball c (1 / 2) ⊆ symmDiff s (ball x (symmetrizedRadius volume s)) :=
      fun y hy ↦ Or.inl ⟨hcsub (ball_subset_ball (by norm_num) hy),
        Set.disjoint_left.1 hdisj_small hy⟩
    have hsd_fin : volume (symmDiff s (ball x (symmetrizedRadius volume s))) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsfin, measure_ball_lt_top.ne⟩)
        ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    have hmono := measureReal_mono hsub_sd hsd_fin
    have hsmall : volume.real (ball c (1 / 2)) =
        (1 / 4 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [volume.addHaar_real_ball_of_pos c (by norm_num), finrank_euclideanSpace_fin]
      norm_num
    rw [le_div_iff₀ (by rw [hreal_s]; positivity), hreal_s]
    linarith
  by_cases h1 : 2 ≤ dist x c₁
  · exact hcore c₁ subset_union_left h1
  · push Not at h1
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    exact hcore c₂ subset_union_right (by linarith)

end FMPConstant

end PaperLib.Geometry.MeasureTheory
