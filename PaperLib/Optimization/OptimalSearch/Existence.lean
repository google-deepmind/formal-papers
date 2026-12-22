module

public import PaperLib.Optimization.OptimalSearch.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Arkin--Stone Existence of Uniformly Optimal Euclidean Search Plans

Existence of uniformly optimal dynamic search plans on `EuclideanSpace ℝ (Fin n)` (`0 < n`)
under Lebesgue `volume` without differentiability of the detection function, when `d x` is
monotone and right-continuous on `[0, ∞)` for every `x ∈ s`, `x ↦ d x y` is a.e. strongly
measurable on `volume.restrict s` for every `y ≥ 0`, and `E` is nonnegative and monotone on
`[0, ∞)`. The proof constructs upper and lower Lagrangian maximizer envelopes `y⁺` and `y⁻`,
verifies measurability via countable rational suprema, establishes Topkis single-crossing
monotonicity in the multiplier, handles saturation envelopes `y∞`, and splits jump regions across
nested open balls centered at the origin.

## Main declarations

- `Optimization.OptimalSearch.exists_uniformlyOptimalPlan_euclidean`
- `Optimization.OptimalSearch.exists_uniformlyOptimalPlan_euclidean_of_isEffortSchedule`

## References

* Liang Hong, *The true detection probability versus the subjective detection probability of a
  uniformly optimal search plan*, arXiv:2601.00350 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Optimization.OptimalSearch

section ContinuousExistence

private def lagrangeVal {X : Type*} (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam y : ℝ) : ℝ :=
  π x * d x y - lam * y

private def lagrangeMaxSet {X : Type*} (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam : ℝ) : Set ℝ :=
  {y ∈ Ici (0 : ℝ) | ∀ z ≥ 0, lagrangeVal π d x lam z ≤ lagrangeVal π d x lam y}

private noncomputable def yMinus {X : Type*} (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam : ℝ) : ℝ :=
  sInf (lagrangeMaxSet π d x lam)

private noncomputable def yPlus {X : Type*} (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam : ℝ) : ℝ :=
  sSup (lagrangeMaxSet π d x lam)

private lemma lagrangeVal_lt_zero_of_gt {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    {x : X} (hx : x ∈ s) {lam y : ℝ} (hlam : 0 < lam) (hy : π x / lam < y) :
    lagrangeVal π d x lam y < lagrangeVal π d x lam 0 := by
  have hy0 : 0 ≤ y := (div_nonneg (hπ.1 x hx) hlam.le).trans hy.le
  have hmul : π x < y * lam := (div_lt_iff₀ hlam).mp hy
  have hπd : π x * d x y ≤ π x := mul_le_of_le_one_right (hπ.1 x hx) (hd.1 x hx y hy0).2
  simp only [lagrangeVal, hd.2 x hx, mul_zero, sub_zero]; linarith

private lemma lagrangeVal_le_at_c_of_gt {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    {x : X} (hx : x ∈ s) {lam c y : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hy : c + π x / lam < y) :
    lagrangeVal π d x lam y ≤ lagrangeVal π d x lam c := by
  have h0y : 0 ≤ y := (add_nonneg hc (div_nonneg (hπ.1 x hx) hlam.le)).trans hy.le
  have hπd : π x * d x y ≤ π x := mul_le_of_le_one_right (hπ.1 x hx) (hd.1 x hx y h0y).2
  have hπc : 0 ≤ π x * d x c := mul_nonneg (hπ.1 x hx) (hd.1 x hx c hc).1
  have hlam_lt : lam * (c + π x / lam) < lam * y := mul_lt_mul_of_pos_left hy hlam
  have hlam_eq : lam * (c + π x / lam) = lam * c + π x := by
    rw [mul_add, mul_div_cancel₀ _ hlam.ne']
  simp only [lagrangeVal]; linarith

private lemma upperSemicontinuousOn_lagrangeVal {X : Type*} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : ∀ x ∈ s, 0 ≤ π x) (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) (lam : ℝ) :
    UpperSemicontinuousOn (lagrangeVal π d x lam) (Ici 0) := by
  intro y₀ hy₀ b hb
  set ε : ℝ := (b - lagrangeVal π d x lam y₀) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have h1 := (continuousWithinAt_const.mul (hd_rcont x hx y₀ hy₀)).eventually
    (Iio_mem_nhds (lt_add_of_pos_right (π x * d x y₀) hε))
  have h2 := (by fun_prop : ContinuousWithinAt (fun y ↦ -lam * y) (Ici 0) y₀).eventually
    (Iio_mem_nhds (lt_add_of_pos_right (-lam * y₀) hε))
  rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
  filter_upwards [h1, h2] with y hy1 hy2 hy0
  have hlin_y : -lam * y < -lam * y₀ + ε := hy2 hy0
  have hmul_y : π x * d x y < π x * d x y₀ + ε := by
    rcases le_or_gt y₀ y with hle | hlt
    · exact hy1 hle
    · linarith [mul_le_mul_of_nonneg_left (hd_mono x hx hy0 hy₀ hlt.le) (hπ x hx)]
  rw [hε_def] at hlin_y hmul_y
  simp only [lagrangeVal] at hlin_y hmul_y ⊢; linarith

private lemma exists_max_lagrangeVal_Ici {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    ∃ y_c ∈ Icc c (c + π x / lam), ∀ y ∈ Ici c,
      lagrangeVal π d x lam y ≤ lagrangeVal π d x lam y_c := by
  let M : ℝ := c + π x / lam
  have hcM : c ≤ M := le_add_of_nonneg_right (div_nonneg (hπ.1 x hx) hlam.le)
  have husc := (upperSemicontinuousOn_lagrangeVal hπ.1 hd_mono hd_rcont hx lam).mono
    (fun _ hy ↦ hc.trans hy.1 : Icc c M ⊆ Ici 0)
  obtain ⟨y_c, hy_c_mem, hy_c_max⟩ := husc.exists_isMaxOn (nonempty_Icc.mpr hcM) isCompact_Icc
  refine ⟨y_c, hy_c_mem, fun y hy ↦ ?_⟩
  by_cases hyM : y ≤ M
  · exact hy_c_max ⟨hy, hyM⟩
  · exact (lagrangeVal_le_at_c_of_gt hπ hd hx hlam hc (not_le.mp hyM)).trans
      (hy_c_max ⟨le_rfl, hcM⟩)

private lemma isCompact_and_nonempty_lagrangeMaxSet {X : Type*} [MeasureSpace X] {s : Set X}
    {π : X → ℝ} {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π)
    (hd : IsDetectionFunctionOn s d) (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam : ℝ} (hlam : 0 < lam) :
    IsCompact (lagrangeMaxSet π d x lam) ∧ (lagrangeMaxSet π d x lam).Nonempty ∧
      lagrangeMaxSet π d x lam ⊆ Icc 0 (π x / lam) := by
  have hsub : lagrangeMaxSet π d x lam ⊆ Icc 0 (π x / lam) := fun y hy ↦ by
    refine ⟨hy.1, ?_⟩
    by_contra hgt
    linarith [lagrangeVal_lt_zero_of_gt hπ hd hx hlam (not_le.mp hgt), hy.2 0 le_rfl]
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    exists_max_lagrangeVal_Ici hπ hd hd_mono hd_rcont hx hlam le_rfl
  have hy₀_global : y₀ ∈ lagrangeMaxSet π d x lam := ⟨hy₀_mem.1, hy₀_max⟩
  let B : ℝ := π x / lam
  have husc := (upperSemicontinuousOn_lagrangeVal hπ.1 hd_mono hd_rcont hx lam).mono
    (fun _ hy ↦ hy.1 : Icc 0 B ⊆ Ici 0)
  have heq : lagrangeMaxSet π d x lam =
      Icc 0 B ∩ lagrangeVal π d x lam ⁻¹' Ici (lagrangeVal π d x lam y₀) := by
    ext y; exact ⟨fun hy ↦ ⟨hsub hy, hy.2 y₀ hy₀_mem.1⟩,
      fun ⟨hyB, hval⟩ ↦ ⟨hyB.1, fun z hz ↦ (hy₀_max z hz).trans hval⟩⟩
  obtain ⟨v, hv_closed, hv_eq⟩ :=
    upperSemicontinuousOn_iff_preimage_Ici.mp husc (lagrangeVal π d x lam y₀)
  refine ⟨?_, ⟨y₀, hy₀_global⟩, hsub⟩
  rw [heq.trans hv_eq]
  exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hv_closed) inter_subset_left

private lemma yMinus_mem_and_yPlus_mem {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam : ℝ} (hlam : 0 < lam) :
    yMinus π d x lam ∈ lagrangeMaxSet π d x lam ∧
      yPlus π d x lam ∈ lagrangeMaxSet π d x lam ∧
      0 ≤ yMinus π d x lam ∧ yMinus π d x lam ≤ yPlus π d x lam ∧
      yPlus π d x lam ≤ π x / lam := by
  obtain ⟨hcomp, hne, hsub⟩ :=
    isCompact_and_nonempty_lagrangeMaxSet hπ hd hd_mono hd_rcont hx hlam
  have hmin := hcomp.sInf_mem hne
  have hmax := hcomp.sSup_mem hne
  exact ⟨hmin, hmax, (hsub hmin).1, csInf_le hcomp.bddBelow hmax, (hsub hmax).2⟩

private lemma yPlus_le_yMinus_of_lt {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (hlt : lam₂ < lam₁) :
    yPlus π d x lam₁ ≤ yMinus π d x lam₂ := by
  have hy₁ := (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hlam₂.trans hlt)).2.1
  have hy₂ := (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam₂).1
  have h1 := hy₁.2 (yMinus π d x lam₂) hy₂.1
  have h2 := hy₂.2 (yPlus π d x lam₁) hy₁.1
  simp only [lagrangeVal] at h1 h2
  have hdiff : (lam₁ - lam₂) * (yPlus π d x lam₁ - yMinus π d x lam₂) ≤ 0 := by linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hdiff (sub_pos.mpr hlt))

private lemma sup_lagrangeVal_rat_ge_eq {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    (⨆ q : {q : ℚ // c ≤ (q : ℝ)}, lagrangeVal π d x lam (q : ℝ)) =
      sSup (lagrangeVal π d x lam '' Ici c) := by
  have : Nonempty {q : ℚ // c ≤ (q : ℝ)} :=
    let ⟨q, hq⟩ := exists_rat_gt c; ⟨⟨q, hq.le⟩⟩
  obtain ⟨y_c, hy_c_mem, hy_c_global⟩ :=
    exists_max_lagrangeVal_Ici hπ hd hd_mono hd_rcont hx hlam hc
  have hb_sup : BddAbove (lagrangeVal π d x lam '' Ici c) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨y, hy, rfl⟩; exact hy_c_global y hy⟩
  have hb_rat : BddAbove (range fun q : {q : ℚ // c ≤ (q : ℝ)} ↦
      lagrangeVal π d x lam (q : ℝ)) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨q, rfl⟩; exact hy_c_global (q : ℝ) q.property⟩
  have hsup_eq : sSup (lagrangeVal π d x lam '' Ici c) = lagrangeVal π d x lam y_c :=
    le_antisymm (csSup_le (nonempty_Ici.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy_c_global y hy))
      (le_csSup hb_sup ⟨y_c, hy_c_mem.1, rfl⟩)
  rw [hsup_eq]
  refine le_antisymm (ciSup_le fun q ↦ hy_c_global (q : ℝ) q.property) ?_
  obtain ⟨u, _, hu_gt, hu_lim⟩ := Real.exists_seq_rat_strictAnti_tendsto y_c
  have hcont_at : ContinuousWithinAt (lagrangeVal π d x lam) (Ici y_c) y_c :=
    (continuousWithinAt_const.mul (hd_rcont x hx y_c (hc.trans hy_c_mem.1))).sub (by fun_prop)
  have hu_within : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[Ici y_c] y_c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Eventually.of_forall fun n ↦ (hu_gt n).le)
  exact le_of_tendsto_of_tendsto' (hcont_at.tendsto.comp hu_within) tendsto_const_nhds
    fun n ↦ le_ciSup hb_rat ⟨u n, hy_c_mem.1.trans (hu_gt n).le⟩

private lemma sup_lagrangeVal_rat_Icc_eq {X : Type*} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : ∀ x ∈ s, 0 ≤ π x) (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) (lam : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max (lagrangeVal π d x lam c)
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 c}, lagrangeVal π d x lam (q : ℝ)) =
      sSup (lagrangeVal π d x lam '' Icc 0 c) := by
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Icc 0 c} := ⟨⟨0, by simp [hc]⟩⟩
  have husc := (upperSemicontinuousOn_lagrangeVal hπ hd_mono hd_rcont hx lam).mono
    (fun _ hy ↦ hy.1 : Icc 0 c ⊆ Ici 0)
  obtain ⟨y_c, hy_c_mem, hy_c_max⟩ := husc.exists_isMaxOn (nonempty_Icc.mpr hc) isCompact_Icc
  have hb_sup : BddAbove (lagrangeVal π d x lam '' Icc 0 c) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨y, hy, rfl⟩; exact hy_c_max hy⟩
  have hb_rat : BddAbove (range fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 c} ↦
      lagrangeVal π d x lam (q : ℝ)) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨q, rfl⟩; exact hy_c_max q.property⟩
  have hsup_eq : sSup (lagrangeVal π d x lam '' Icc 0 c) = lagrangeVal π d x lam y_c :=
    le_antisymm (csSup_le ((nonempty_Icc.mpr hc).image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy_c_max hy)) (le_csSup hb_sup ⟨y_c, hy_c_mem, rfl⟩)
  rw [hsup_eq]
  refine le_antisymm (max_le (hy_c_max ⟨hc, le_rfl⟩) (ciSup_le fun q ↦ hy_c_max q.property)) ?_
  rcases eq_or_lt_of_le hy_c_mem.2 with rfl | hlt_c
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨u, _, hu_gt, hu_lim⟩ := Real.exists_seq_rat_strictAnti_tendsto y_c
    have hcont_at : ContinuousWithinAt (lagrangeVal π d x lam) (Ici y_c) y_c :=
      (continuousWithinAt_const.mul (hd_rcont x hx y_c hy_c_mem.1)).sub (by fun_prop)
    have hu_within : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[Ici y_c] y_c) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun n ↦ (hu_gt n).le)
    refine le_of_tendsto (hcont_at.tendsto.comp hu_within) ?_
    filter_upwards [hu_lim.eventually (Iio_mem_nhds hlt_c)] with n hn
    exact le_ciSup hb_rat ⟨u n, ⟨hy_c_mem.1.trans (hu_gt n).le, hn.le⟩⟩

private lemma c_le_yPlus_iff {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    c ≤ yPlus π d x lam ↔
      sSup (lagrangeVal π d x lam '' Ici 0) ≤ sSup (lagrangeVal π d x lam '' Ici c) := by
  obtain ⟨hcomp, _, _⟩ := isCompact_and_nonempty_lagrangeMaxSet hπ hd hd_mono hd_rcont hx hlam
  obtain ⟨_, hyP_mem, _, _, _⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
  have hb0 : BddAbove (lagrangeVal π d x lam '' Ici 0) :=
    ⟨lagrangeVal π d x lam (yPlus π d x lam), by rintro _ ⟨z, hz, rfl⟩; exact hyP_mem.2 z hz⟩
  have hsup0 : sSup (lagrangeVal π d x lam '' Ici 0) = lagrangeVal π d x lam (yPlus π d x lam) :=
    le_antisymm (csSup_le (nonempty_Ici.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hyP_mem.2 z hz))
      (le_csSup hb0 ⟨yPlus π d x lam, hyP_mem.1, rfl⟩)
  obtain ⟨y_c, hy_c_mem, hy_c_global⟩ :=
    exists_max_lagrangeVal_Ici hπ hd hd_mono hd_rcont hx hlam hc
  have hbc : BddAbove (lagrangeVal π d x lam '' Ici c) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨y, hy, rfl⟩; exact hy_c_global y hy⟩
  have hsup_c : sSup (lagrangeVal π d x lam '' Ici c) = lagrangeVal π d x lam y_c :=
    le_antisymm (csSup_le (nonempty_Ici.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy_c_global y hy))
      (le_csSup hbc ⟨y_c, hy_c_mem.1, rfl⟩)
  rw [hsup0, hsup_c]
  refine ⟨fun hle ↦ hy_c_global (yPlus π d x lam) hle, fun hle ↦ ?_⟩
  exact hy_c_mem.1.trans
    (le_csSup hcomp.bddAbove ⟨hc.trans hy_c_mem.1, fun z hz ↦ (hyP_mem.2 z hz).trans hle⟩)

private lemma yMinus_le_c_iff {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    yMinus π d x lam ≤ c ↔
      sSup (lagrangeVal π d x lam '' Ici 0) ≤ sSup (lagrangeVal π d x lam '' Icc 0 c) := by
  obtain ⟨hcomp, _, _⟩ := isCompact_and_nonempty_lagrangeMaxSet hπ hd hd_mono hd_rcont hx hlam
  obtain ⟨hyM_mem, _, _, _, _⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
  have hb0 : BddAbove (lagrangeVal π d x lam '' Ici 0) :=
    ⟨lagrangeVal π d x lam (yMinus π d x lam), by rintro _ ⟨z, hz, rfl⟩; exact hyM_mem.2 z hz⟩
  have hsup0 :
      sSup (lagrangeVal π d x lam '' Ici 0) = lagrangeVal π d x lam (yMinus π d x lam) :=
    le_antisymm (csSup_le (nonempty_Ici.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hyM_mem.2 z hz))
      (le_csSup hb0 ⟨yMinus π d x lam, hyM_mem.1, rfl⟩)
  have husc := (upperSemicontinuousOn_lagrangeVal hπ.1 hd_mono hd_rcont hx lam).mono
    (fun _ hy ↦ hy.1 : Icc 0 c ⊆ Ici 0)
  obtain ⟨y_c, hy_c_mem, hy_c_max⟩ := husc.exists_isMaxOn (nonempty_Icc.mpr hc) isCompact_Icc
  have hbc : BddAbove (lagrangeVal π d x lam '' Icc 0 c) :=
    ⟨lagrangeVal π d x lam y_c, by rintro _ ⟨y, hy, rfl⟩; exact hy_c_max hy⟩
  have hsup_c : sSup (lagrangeVal π d x lam '' Icc 0 c) = lagrangeVal π d x lam y_c :=
    le_antisymm (csSup_le ((nonempty_Icc.mpr hc).image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy_c_max hy)) (le_csSup hbc ⟨y_c, hy_c_mem, rfl⟩)
  rw [hsup0, hsup_c]
  refine ⟨fun hle ↦ hy_c_max ⟨hyM_mem.1, hle⟩, fun hle ↦ ?_⟩
  exact (csInf_le hcomp.bddBelow ⟨hy_c_mem.1, fun z hz ↦ (hyM_mem.2 z hz).trans hle⟩).trans
    hy_c_mem.2

private lemma aestronglyMeasurable_yMinus_and_yPlus {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam : ℝ} (hlam : 0 < lam) :
    AEStronglyMeasurable (fun x ↦ yMinus π d x lam) (volume.restrict s) ∧
      AEStronglyMeasurable (fun x ↦ yPlus π d x lam) (volume.restrict s) := by
  have : Nonempty {q : ℚ // 0 ≤ (q : ℝ)} := ⟨⟨0, by simp⟩⟩
  have hL_meas : ∀ y ≥ 0, AEMeasurable (fun x ↦ lagrangeVal π d x lam y) (volume.restrict s) :=
    fun y hy ↦
      (hπ.integrable_restrict.aemeasurable.mul (hd_meas y hy).aemeasurable).sub_const (lam * y)
  let supGe : ℝ → X → ℝ := fun c x ↦ ⨆ q : {q : ℚ // c ≤ (q : ℝ)}, lagrangeVal π d x lam (q : ℝ)
  have hsupGe_meas : ∀ c ≥ 0, AEMeasurable (supGe c) (volume.restrict s) :=
    fun c hc ↦ AEMeasurable.iSup (fun q : {q : ℚ // c ≤
      (q : ℝ)} ↦ hL_meas (q : ℝ) (hc.trans q.property))
  let supLe : ℝ → X → ℝ := fun c x ↦
    max (lagrangeVal π d x lam c)
      (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 c}, lagrangeVal π d x lam (q : ℝ))
  have hsupLe_meas : ∀ c ≥ 0, AEMeasurable (supLe c) (volume.restrict s) :=
    fun c hc ↦ (hL_meas c hc).max
      (AEMeasurable.iSup (fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 c} ↦ hL_meas (q : ℝ) q.property.1))
  have hsup0_meas := hsupGe_meas 0 le_rfl
  let s0 := hsup0_meas.mk (supGe 0)
  have hs0_m : Measurable s0 := hsup0_meas.measurable_mk
  let gGe : ℚ → X → ℝ := fun q ↦
    if hq : 0 ≤ (q : ℝ) then (hsupGe_meas (q : ℝ) hq).mk (supGe (q : ℝ)) else fun _ ↦ 0
  have hgGe_m : ∀ q : ℚ, Measurable (gGe q) := fun q ↦ by
    by_cases hq : 0 ≤ (q : ℝ) <;> simp only [gGe, hq, ↓reduceDIte]
    exacts [(hsupGe_meas (q : ℝ) hq).measurable_mk, measurable_const]
  have hgGe_ae : ∀ᵐ x ∂volume.restrict s, ∀ q : ℚ, 0 ≤ (q : ℝ) → gGe q x = supGe (q : ℝ) x := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [(hsupGe_meas (q : ℝ) hq).ae_eq_mk] with x hx _
      simp only [gGe, hq, ↓reduceDIte, hx]
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  let gLe : ℚ → X → ℝ := fun q ↦
    if hq : 0 ≤ (q : ℝ) then (hsupLe_meas (q : ℝ) hq).mk (supLe (q : ℝ)) else fun _ ↦ 0
  have hgLe_m : ∀ q : ℚ, Measurable (gLe q) := fun q ↦ by
    by_cases hq : 0 ≤ (q : ℝ) <;> simp only [gLe, hq, ↓reduceDIte]
    exacts [(hsupLe_meas (q : ℝ) hq).measurable_mk, measurable_const]
  have hgLe_ae : ∀ᵐ x ∂volume.restrict s, ∀ q : ℚ, 0 ≤ (q : ℝ) → gLe q x = supLe (q : ℝ) x := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [(hsupLe_meas (q : ℝ) hq).ae_eq_mk] with x hx _
      simp only [gLe, hq, ↓reduceDIte, hx]
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  let π_m : X → ℝ := hπ.integrable_restrict.aemeasurable.mk π
  have hπ_m : Measurable π_m := hπ.integrable_restrict.aemeasurable.measurable_mk
  let termP : {q : ℚ // 0 ≤ (q : ℝ)} → X → ℝ := fun q x ↦
    if s0 x ≤ gGe q.val x ∧ (q.val : ℝ) ≤ max 0 (π_m x / lam) then (q.val : ℝ) else 0
  let termM : {q : ℚ // 0 ≤ (q : ℝ)} → X → ℝ := fun q x ↦
    if s0 x ≤ gLe q.val x then (q.val : ℝ) else max 0 (π_m x / lam) + 1
  let yP_rep : X → ℝ := fun x ↦ ⨆ q, termP q x
  let yM_rep : X → ℝ := fun x ↦ ⨅ q, termM q x
  have hyP_rep_m : Measurable yP_rep := Measurable.iSup fun q ↦ Measurable.ite
    ((measurableSet_le hs0_m (hgGe_m q.val)).inter
      (measurableSet_le measurable_const (measurable_const.max (hπ_m.div_const lam))))
    measurable_const measurable_const
  have hyM_rep_m : Measurable yM_rep := Measurable.iInf fun q ↦ Measurable.ite
    (measurableSet_le hs0_m (hgLe_m q.val)) measurable_const
    ((measurable_const.max (hπ_m.div_const lam)).add_const 1)
  refine ⟨hyM_rep_m.aestronglyMeasurable.congr ?_, hyP_rep_m.aestronglyMeasurable.congr ?_⟩
  · filter_upwards [ae_restrict_mem hs, hsup0_meas.ae_eq_mk, hgLe_ae,
      hπ.integrable_restrict.aemeasurable.ae_eq_mk] with x hx hs0x hgLex hπx
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
    have hyMB : yMinus π d x lam ≤ π x / lam := hyMP.trans hyPB
    have hmax_eq : max 0 (π_m x / lam) = π x / lam := by
      have hπ_eq : π_m x = π x := hπx.symm
      rw [hπ_eq, max_eq_right (div_nonneg (hπ.1 x hx) hlam.le)]
    have hs0_val : s0 x = sSup (lagrangeVal π d x lam '' Ici 0) :=
      hs0x.symm.trans (sup_lagrangeVal_rat_ge_eq hπ hd hd_mono hd_rcont hx hlam le_rfl)
    have hb_inf : BddBelow (range fun q ↦ termM q x) := ⟨0, by
      rintro _ ⟨q, rfl⟩; dsimp only [termM]; split_ifs
      · exact q.property
      · rw [hmax_eq]; linarith [div_nonneg (hπ.1 x hx) hlam.le]⟩
    refine (le_antisymm ?_ ?_).symm
    · refine le_ciInf fun q ↦ ?_
      dsimp only [termM]; split_ifs with hcond
      · rw [hs0_val, hgLex q.val q.property] at hcond
        change sSup (lagrangeVal π d x lam '' Ici 0) ≤
          max (lagrangeVal π d x lam (q.val : ℝ))
            (⨆ r : {r : ℚ // (r : ℝ) ∈ Icc 0 (q.val : ℝ)}, lagrangeVal π d x lam (r : ℝ)) at hcond
        rw [sup_lagrangeVal_rat_Icc_eq hπ.1 hd_mono hd_rcont hx lam q.property] at hcond
        exact (yMinus_le_c_iff hπ hd hd_mono hd_rcont hx hlam q.property).mpr hcond
      · rw [hmax_eq]; linarith
    · by_contra hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (not_le.mp hlt)
      have hq0 : 0 ≤ (q : ℝ) := hyM0.trans hq1.le
      have hcond : s0 x ≤ gLe q x := by
        rw [hs0_val, hgLex q hq0]
        change sSup (lagrangeVal π d x lam '' Ici 0) ≤
          max (lagrangeVal π d x lam (q : ℝ))
            (⨆ r : {r : ℚ // (r : ℝ) ∈ Icc 0 (q : ℝ)}, lagrangeVal π d x lam (r : ℝ))
        rw [sup_lagrangeVal_rat_Icc_eq hπ.1 hd_mono hd_rcont hx lam hq0]
        exact (yMinus_le_c_iff hπ hd hd_mono hd_rcont hx hlam hq0).mp hq1.le
      have hle_inf := ciInf_le hb_inf ⟨q, hq0⟩
      have hterm_eq : termM ⟨q, hq0⟩ x = (q : ℝ) := by simp [termM, hcond]
      linarith
  · filter_upwards [ae_restrict_mem hs, hsup0_meas.ae_eq_mk, hgGe_ae,
      hπ.integrable_restrict.aemeasurable.ae_eq_mk] with x hx hs0x hgGex hπx
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
    have hyP0 : 0 ≤ yPlus π d x lam := hyM0.trans hyMP
    have hB0 : 0 ≤ π x / lam := div_nonneg (hπ.1 x hx) hlam.le
    have hmax_eq : max 0 (π_m x / lam) = π x / lam := by
      have hπ_eq : π_m x = π x := hπx.symm
      rw [hπ_eq, max_eq_right hB0]
    have hs0_val : s0 x = sSup (lagrangeVal π d x lam '' Ici 0) :=
      hs0x.symm.trans (sup_lagrangeVal_rat_ge_eq hπ hd hd_mono hd_rcont hx hlam le_rfl)
    have hb_sup : BddAbove (range fun q ↦ termP q x) := ⟨π x / lam, by
      rintro _ ⟨q, rfl⟩; dsimp only [termP]; split_ifs with hcond
      · exact hmax_eq ▸ hcond.2
      · exact hB0⟩
    refine (le_antisymm ?_ ?_).symm
    · rcases eq_or_lt_of_le hyP0 with hzero | hpos
      · rw [← hzero]
        let q0 : {q : ℚ // 0 ≤ (q : ℝ)} := ⟨0, by simp⟩
        have hterm0 : (0 : ℝ) ≤ termP q0 x := by dsimp only [termP, q0]; split_ifs <;> simp
        exact hterm0.trans (le_ciSup hb_sup q0)
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hpos (not_le.mp hlt))
        have hr0 : 0 ≤ (r : ℝ) := (le_max_left 0 (yP_rep x)).trans hr1.le
        have hcond1 : s0 x ≤ gGe r x := by
          rw [hs0_val, hgGex r hr0]
          change sSup (lagrangeVal π d x lam '' Ici 0) ≤
            ⨆ q : {q : ℚ // (r : ℝ) ≤ (q : ℝ)}, lagrangeVal π d x lam (q : ℝ)
          rw [sup_lagrangeVal_rat_ge_eq hπ hd hd_mono hd_rcont hx hlam hr0]
          exact (c_le_yPlus_iff hπ hd hd_mono hd_rcont hx hlam hr0).mp hr2.le
        have hcond2 : (r : ℝ) ≤ max 0 (π_m x / lam) := by rw [hmax_eq]; exact hr2.le.trans hyPB
        have hle_sup := le_ciSup hb_sup ⟨r, hr0⟩
        have hterm_eq : termP ⟨r, hr0⟩ x = (r : ℝ) := by
          dsimp only [termP]; split_ifs with h
          · rfl
          · exact (h ⟨hcond1, hcond2⟩).elim
        have hyP_lt_r : yP_rep x < (r : ℝ) := (le_max_right 0 (yP_rep x)).trans_lt hr1
        linarith
    · refine ciSup_le fun q ↦ ?_
      dsimp only [termP]; split_ifs with hcond
      · have hc_cond := hcond.1
        rw [hs0_val, hgGex q.val q.property] at hc_cond
        change sSup (lagrangeVal π d x lam '' Ici 0) ≤
          ⨆ r : {r : ℚ // (q.val : ℝ) ≤ (r : ℝ)}, lagrangeVal π d x lam (r : ℝ) at hc_cond
        rw [sup_lagrangeVal_rat_ge_eq hπ hd hd_mono hd_rcont hx hlam q.property] at hc_cond
        exact (c_le_yPlus_iff hπ hd hd_mono hd_rcont hx hlam q.property).mpr hc_cond
      · exact hyP0

private noncomputable def qMinus {X : Type*} [MeasureSpace X] (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ x in s, yMinus π d x lam

private noncomputable def qPlus {X : Type*} [MeasureSpace X] (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ x in s, yPlus π d x lam

private lemma integrableOn_yMinus_and_yPlus {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ yMinus π d x lam) s volume ∧
      IntegrableOn (fun x ↦ yPlus π d x lam) s volume := by
  obtain ⟨hmM, hmP⟩ := aestronglyMeasurable_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas hlam
  have hbound := hπ.integrable_restrict.div_const lam
  refine ⟨hbound.mono' hmM ?_, hbound.mono' hmP ?_⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
    rw [Real.norm_of_nonneg hyM0]; exact hyMP.trans hyPB
  · filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
    rw [Real.norm_of_nonneg (hyM0.trans hyMP)]; exact hyPB

private lemma qMinus_qPlus_bounds {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ qMinus s π d lam ∧ qMinus s π d lam ≤ qPlus s π d lam ∧
      qPlus s π d lam ≤ 1 / lam := by
  obtain ⟨hintM, hintP⟩ := integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas hlam
  refine ⟨setIntegral_nonneg hs fun x hx ↦
      (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam).2.2.1,
    integral_mono_ae hintM hintP ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam).2.2.2.1
  · calc qPlus s π d lam ≤ ∫ x in s, (π x / lam) := by
          refine integral_mono_ae hintP (hπ.integrable_restrict.div_const lam) ?_
          filter_upwards [ae_restrict_mem hs] with x hx
          exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam).2.2.2.2
      _ = (∫ x in s, π x) / lam := integral_div lam π
      _ = 1 / lam := by rw [hπ.2.2.2]

private lemma qPlus_le_qMinus_of_lt {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (hlt : lam₂ < lam₁) :
    qPlus s π d lam₁ ≤ qMinus s π d lam₂ := by
  obtain ⟨_, hintP₁⟩ :=
    integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas (hlam₂.trans hlt)
  obtain ⟨hintM₂, _⟩ := integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas hlam₂
  refine integral_mono_ae hintP₁ hintM₂ ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx hlam₂ hlt

private lemma tendsto_yPlus_nhdsGT {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Tendsto (yPlus π d x) (𝓝[>] lam₀) (𝓝 (yMinus π d x lam₀)) := by
  have hanti : AntitoneOn (yPlus π d x) (Ioi lam₀) := fun a ha _ _ hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx (hlam₀.trans ha) hlt).trans
        (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hlam₀.trans ha)).2.2.2.1
  have hbdd : BddAbove (yPlus π d x '' Ioi lam₀) := ⟨yMinus π d x lam₀, by
    rintro _ ⟨lam, hlam, rfl⟩; exact yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx hlam₀ hlam⟩
  have hlim := hanti.tendsto_nhdsGT hbdd
  set yTilde : ℝ := sSup (yPlus π d x '' Ioi lam₀)
  have hyT_le : yTilde ≤ yMinus π d x lam₀ := by
    refine csSup_le (nonempty_Ioi.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx hlam₀ hlam
  have hyT0 : 0 ≤ yTilde := by
    obtain ⟨_, _, h1, h2, _⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx
      (by linarith : 0 < lam₀ + 1)
    exact (h1.trans h2).trans (le_csSup hbdd ⟨lam₀ + 1, lt_add_one lam₀, rfl⟩)
  have hyT_max : yTilde ∈ lagrangeMaxSet π d x lam₀ := by
    refine ⟨hyT0, fun z hz ↦ ?_⟩
    have hlhs : Tendsto (fun lam ↦ π x * d x z - lam * z) (𝓝[>] lam₀)
        (𝓝 (lagrangeVal π d x lam₀ z)) :=
      (by fun_prop : Continuous fun lam ↦ π x * d x z - lam * z).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hrhs : Tendsto (fun lam ↦ π x * d x yTilde - lam * yPlus π d x lam) (𝓝[>] lam₀)
        (𝓝 (lagrangeVal π d x lam₀ yTilde)) :=
      tendsto_const_nhds.sub
        ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    obtain ⟨_, hyP_mem, hyM0, hyMP, _⟩ :=
      yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hlam₀.trans hlam)
    have hd_le := mul_le_mul_of_nonneg_left
      (hd_mono x hx (hyM0.trans hyMP) hyT0 (le_csSup hbdd ⟨lam, hlam, rfl⟩)) (hπ.1 x hx)
    have hopt := hyP_mem.2 z hz
    dsimp only [lagrangeVal] at hopt; linarith
  obtain ⟨hcomp, _, _⟩ := isCompact_and_nonempty_lagrangeMaxSet hπ hd hd_mono hd_rcont hx hlam₀
  rwa [le_antisymm hyT_le (csInf_le hcomp.bddBelow hyT_max)] at hlim

private lemma tendsto_yMinus_nhdsLT {X : Type*} [MeasureSpace X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    {x : X} (hx : x ∈ s) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Tendsto (yMinus π d x) (𝓝[<] lam₀) (𝓝 (yPlus π d x lam₀)) := by
  have hne_Ioo : (Ioo (lam₀ / 2) lam₀).Nonempty := nonempty_Ioo.mpr (half_lt_self hlam₀)
  have hanti : AntitoneOn (yMinus π d x) (Ioo (lam₀ / 2) lam₀) := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx
        ((half_pos hlam₀).trans hb.1)).2.2.2.1.trans
        (yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx ((half_pos hlam₀).trans ha.1) hlt)
  have hbdd : BddBelow (yMinus π d x '' Ioo (lam₀ / 2) lam₀) := ⟨yPlus π d x lam₀, by
    rintro _ ⟨lam, hlam, rfl⟩
    exact yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx ((half_pos hlam₀).trans hlam.1) hlam.2⟩
  have hlim := hanti.tendsto_nhdsWithin_Ioo_left hne_Ioo hbdd
  set yHat : ℝ := sInf (yMinus π d x '' Ioo (lam₀ / 2) lam₀)
  have hyP_le : yPlus π d x lam₀ ≤ yHat := by
    refine le_csInf (hne_Ioo.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx ((half_pos hlam₀).trans hlam.1) hlam.2
  obtain ⟨_, _, hyM0_0, hyMP_0, _⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam₀
  have hyHat0 : 0 ≤ yHat := (hyM0_0.trans hyMP_0).trans hyP_le
  have hyM_within : Tendsto (yMinus π d x) (𝓝[<] lam₀) (𝓝[Ici yHat] yHat) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim <| by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
      exact csInf_le hbdd ⟨lam, hlam, rfl⟩
  have hd_tendsto := (hd_rcont x hx yHat hyHat0).tendsto.comp hyM_within
  have hyHat_max : yHat ∈ lagrangeMaxSet π d x lam₀ := by
    refine ⟨hyHat0, fun z hz ↦ ?_⟩
    have hlhs : Tendsto (fun lam ↦ π x * d x z - lam * z) (𝓝[<] lam₀)
        (𝓝 (lagrangeVal π d x lam₀ z)) :=
      (by fun_prop : Continuous fun lam ↦ π x * d x z - lam * z).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hrhs : Tendsto (fun lam ↦ π x * d x (yMinus π d x lam) - lam * yMinus π d x lam)
        (𝓝[<] lam₀) (𝓝 (lagrangeVal π d x lam₀ yHat)) :=
      (tendsto_const_nhds.mul hd_tendsto).sub
        ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
    exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx
      ((half_pos hlam₀).trans hlam.1)).1.2 z hz
  obtain ⟨hcomp, _, _⟩ := isCompact_and_nonempty_lagrangeMaxSet hπ hd hd_mono hd_rcont hx hlam₀
  rwa [le_antisymm (le_csSup hcomp.bddAbove hyHat_max) hyP_le] at hlim

private lemma tendsto_qPlus_nhdsGT {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Tendsto (qPlus s π d) (𝓝[>] lam₀) (𝓝 (qMinus s π d lam₀)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ π x / lam₀) ?_ ?_
    (hπ.integrable_restrict.div_const lam₀) ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (aestronglyMeasurable_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas
      (hlam₀.trans hlam)).2
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ :=
      yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hlam₀.trans hlam)
    rw [Real.norm_of_nonneg (hyM0.trans hyMP)]
    exact hyPB.trans (div_le_div_of_nonneg_left (hπ.1 x hx) hlam₀ hlam.le)
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact tendsto_yPlus_nhdsGT hπ hd hd_mono hd_rcont hx hlam₀

private lemma tendsto_qPlus_nhdsLT {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Tendsto (qPlus s π d) (𝓝[<] lam₀) (𝓝 (qPlus s π d lam₀)) := by
  have hlim_M : Tendsto (qMinus s π d) (𝓝[<] lam₀) (𝓝 (qPlus s π d lam₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ π x / (lam₀ / 2)) ?_ ?_
      (hπ.integrable_restrict.div_const (lam₀ / 2)) ?_
    · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
      exact (aestronglyMeasurable_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas
        ((half_pos hlam₀).trans hlam.1)).1
    · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
      filter_upwards [ae_restrict_mem hs] with x hx
      obtain ⟨_, _, hyM0, hyMP, hyPB⟩ :=
        yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx ((half_pos hlam₀).trans hlam.1)
      rw [Real.norm_of_nonneg hyM0]
      exact (hyMP.trans hyPB).trans
        (div_le_div_of_nonneg_left (hπ.1 x hx) (half_pos hlam₀) hlam.1.le)
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact tendsto_yMinus_nhdsLT hπ hd hd_mono hd_rcont hx hlam₀
  have hshift : Tendsto (fun lam ↦ 2 * lam - lam₀) (𝓝[<] lam₀) (𝓝[<] lam₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim0 : Tendsto (fun lam ↦ 2 * lam - lam₀) (𝓝[<] lam₀) (𝓝 (2 * lam₀ - lam₀)) :=
        (by fun_prop : Continuous fun lam ↦ 2 * lam - lam₀).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      rwa [show 2 * lam₀ - lam₀ = lam₀ by ring] at hlim0
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlt : lam < lam₀ := hlam; change 2 * lam - lam₀ < lam₀; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim_M.comp hshift) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
    have hlam_pos : 0 < lam := (half_pos hlam₀).trans hlam.1
    exact (qPlus_le_qMinus_of_lt hs hπ hd hd_mono hd_rcont hd_meas hlam_pos hlam.2).trans
      (qMinus_qPlus_bounds hs hπ hd hd_mono hd_rcont hd_meas hlam_pos).2.1
  · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlam₀)] with lam hlam
    exact qPlus_le_qMinus_of_lt hs hπ hd hd_mono hd_rcont hd_meas
      (by linarith [hlam.1]) (by linarith [hlam.2])

private lemma aemeasurable_detection_comp {X : Type*} [MeasureSpace X] {s : Set X}
    (hs : MeasurableSet s) {d : X → ℝ → ℝ}
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {f : X → ℝ} (hf_nonneg : ∀ x ∈ s, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f (volume.restrict s)) :
    AEStronglyMeasurable (fun x ↦ d x (f x)) (volume.restrict s) := by
  let f_m : X → ℝ := fun x ↦ max 0 (hf_meas.aemeasurable.mk f x)
  have hf_m_meas : Measurable f_m := measurable_const.max hf_meas.aemeasurable.measurable_mk
  have hf_m_ae : ∀ᵐ x ∂volume.restrict s, f_m x = f x := by
    filter_upwards [ae_restrict_mem hs, hf_meas.aemeasurable.ae_eq_mk] with x hx hfx
    dsimp only [f_m]; rw [← hfx, max_eq_right (hf_nonneg x hx)]
  let gridVal : ℕ → ℕ → ℝ := fun k m ↦ ((m : ℝ) + 1) / (2 : ℝ) ^ k
  have hgrid_nonneg : ∀ k m, 0 ≤ gridVal k m := fun _ _ ↦ by positivity
  let d_rep : ℕ → ℕ → X → ℝ := fun k m ↦
    (hd_meas (gridVal k m) (hgrid_nonneg k m)).aemeasurable.mk (fun x ↦ d x (gridVal k m))
  have hd_rep_m : ∀ k m, Measurable (d_rep k m) :=
    fun k m ↦ (hd_meas (gridVal k m) (hgrid_nonneg k m)).aemeasurable.measurable_mk
  have hd_rep_ae : ∀ᵐ x ∂volume.restrict s, ∀ k m, d_rep k m x = d x (gridVal k m) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro m
    exact ((hd_meas (gridVal k m) (hgrid_nonneg k m)).aemeasurable.ae_eq_mk).symm
  let seq : ℕ → X → ℝ := fun k x ↦ d_rep k (Nat.floor (f_m x * (2 : ℝ) ^ k)) x
  have hseq_m : ∀ k, Measurable (seq k) := fun k ↦ by
    have hidx_m := (hf_m_meas.mul_const ((2 : ℝ) ^ k)).nat_floor
    refine measurable_of_tendsto_metrizable
      (f := fun N x ↦ ∑ m ∈ Finset.range N,
        if Nat.floor (f_m x * (2 : ℝ) ^ k) = m then d_rep k m x else 0)
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦
        Measurable.ite (hidx_m (measurableSet_singleton m)) (hd_rep_m k m) measurable_const)
      (tendsto_pi_nhds.mpr fun x ↦
        tendsto_atTop_of_eventually_const (i₀ := Nat.floor (f_m x * (2 : ℝ) ^ k) + 1) fun N hN ↦ ?_)
    rw [Finset.sum_eq_single (Nat.floor (f_m x * (2 : ℝ) ^ k))]
    · simp [seq]
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hN)).elim
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hseq_m k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs, hf_m_ae, hd_rep_ae] with x hx hfx hd_eq
  let u : ℕ → ℝ := fun k ↦ ((Nat.floor (f x * (2 : ℝ) ^ k) : ℝ) + 1) / (2 : ℝ) ^ k
  have hseq_eq : (fun k ↦ seq k x) = fun k ↦ d x (u k) := by
    ext k; dsimp only [seq, gridVal, u]; rw [hd_eq, hfx]
  rw [hseq_eq]
  have hu_ge : ∀ k, f x ≤ u k := fun k ↦
    (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one (f x * (2 : ℝ) ^ k)).le
  have hu_le : ∀ k, u k ≤ f x + 1 / (2 : ℝ) ^ k := fun k ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv : (Nat.floor (f x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k ≤ f x :=
      (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg (hf_nonneg x hx) hpow.le))
    dsimp only [u]; rw [add_div]; linarith
  have hzero : Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) = fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k := by
      ext k; simp [one_div]
    exact heq ▸ tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hu_lim : Tendsto u atTop (𝓝 (f x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hzero) hu_ge hu_le
  exact (hd_rcont x hx (f x) (hf_nonneg x hx)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim (Eventually.of_forall hu_ge))

private noncomputable def gammaBall {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → ℝ) (d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (lam r : ℝ) : ℝ :=
  qMinus s π d lam +
    ∫ x in s, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
      (fun z ↦ yPlus π d z lam - yMinus π d z lam) x

private lemma gammaBall_props {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    {lam : ℝ} (hlam : 0 < lam) :
    gammaBall s π d lam 0 = qMinus s π d lam ∧
      MonotoneOn (gammaBall s π d lam) (Ici 0) ∧
      ContinuousOn (gammaBall s π d lam) (Ici 0) ∧
      Tendsto (gammaBall s π d lam) atTop (𝓝 (qPlus s π d lam)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  obtain ⟨hintM, hintP⟩ := integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas hlam
  let diffFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ yPlus π d x lam - yMinus π d x lam
  have hdiff_int : Integrable diffFn (volume.restrict s) := hintP.sub hintM
  have hdiff_nonneg : ∀ x ∈ s, 0 ≤ diffFn x := fun x hx ↦
    sub_nonneg.mpr (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam).2.2.2.1
  have hdiff_bound : ∀ x ∈ s, ‖diffFn x‖ ≤ π x / lam := fun x hx ↦ by
    obtain ⟨_, _, hyM0, hyMP, hyPB⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hyMP)]; linarith
  refine ⟨by simp [gammaBall], ?_, ?_, ?_⟩
  · intro r₁ _ r₂ _ hr
    refine add_le_add_right ?_ _
    refine integral_mono_ae
      (hdiff_int.indicator measurableSet_ball) (hdiff_int.indicator measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    by_cases hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁
    · have hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
        Metric.ball_subset_ball hr hx1
      simp [hx1, hx2]
    · by_cases hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
      · simp only [indicator_of_notMem hx1, indicator_of_mem hx2]
        exact hdiff_nonneg x hx
      · simp [hx1, hx2]
  · intro r₀ _
    refine continuousWithinAt_const.add ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ π x / lam)
      (Eventually.of_forall fun _ ↦ (hdiff_int.indicator measurableSet_ball).aestronglyMeasurable)
      ?_ (hπ.integrable_restrict.div_const lam) ?_
    · refine Eventually.of_forall fun r ↦ ?_
      filter_upwards [ae_restrict_mem hs] with x hx
      by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
      · simp only [indicator_of_mem hxb]; exact hdiff_bound x hx
      · simp only [indicator_of_notMem hxb, norm_zero, div_nonneg (hπ.1 x hx) hlam.le]
    · have hsphere0 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀) = 0 :=
        Measure.addHaar_sphere volume 0 r₀
      have hae_not_sphere : ∀ᵐ x ∂volume.restrict s,
          x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
        rw [ae_iff, Measure.restrict_apply' hs]
        exact measure_mono_null (by intro x ⟨h1, _⟩; simpa using h1) hsphere0
      filter_upwards [hae_not_sphere] with x hx_not_sphere
      have hne_norm : ‖x‖ ≠ r₀ := by simpa [Metric.mem_sphere] using hx_not_sphere
      rcases lt_or_gt_of_ne hne_norm with hlt | hgt
      · refine (tendsto_congr' ?_).mpr tendsto_const_nhds
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with r hr
        have hx_r : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by simpa using hr
        have hx_r0 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by simpa using hlt
        simp [hx_r, hx_r0]
      · refine (tendsto_congr' ?_).mpr tendsto_const_nhds
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with r hr
        have hx_r : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
          simp [not_lt.mpr hr.le]
        have hx_r0 : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
          simp [not_lt.mpr hgt.le]
        simp [hx_r, hx_r0]
  · have hlim_int : Tendsto
        (fun r : ℝ ↦ ∫ x in s, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator diffFn x)
        atTop (𝓝 (∫ x in s, diffFn x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ π x / lam)
        (Eventually.of_forall fun _ ↦ (hdiff_int.indicator measurableSet_ball).aestronglyMeasurable)
        ?_ (hπ.integrable_restrict.div_const lam) ?_
      · refine Eventually.of_forall fun r ↦ ?_
        filter_upwards [ae_restrict_mem hs] with x hx
        by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
        · simp only [indicator_of_mem hxb]; exact hdiff_bound x hx
        · simp only [indicator_of_notMem hxb, norm_zero, div_nonneg (hπ.1 x hx) hlam.le]
      · refine Eventually.of_forall fun x ↦ (tendsto_congr' ?_).mpr tendsto_const_nhds
        filter_upwards [eventually_gt_atTop ‖x‖] with r hr
        have hx_r : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by simpa using hr
        simp [hx_r]
    have htarget : qMinus s π d lam + ∫ x in s, diffFn x = qPlus s π d lam := by
      dsimp only [diffFn, qMinus, qPlus]; rw [integral_sub hintP hintM]; ring
    exact htarget ▸ tendsto_const_nhds.add hlim_int

/-- Existence of a uniformly optimal dynamic search plan on `EuclideanSpace ℝ (Fin n)` (`0 < n`)
equipped with Lebesgue `volume` over a measurable possibility region `s` whenever `d x` is
monotone and right-continuous on `[0, ∞)` for every `x ∈ s`, `x ↦ d x y` is a.e. strongly
measurable on `volume.restrict s` for every `y ≥ 0`, and `E` is nonnegative and monotone on
`[0, ∞)`. -/
theorem exists_uniformlyOptimalPlan_euclidean {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    ∃ φStar, IsUniformlyOptimalPlan volume s π d E φStar := by
  classical
  let seqLam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hseqLam_pos : ∀ k, 0 < seqLam k := fun _ ↦ by positivity
  let seqTerm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal (yPlus π d x (seqLam k))
  let yInfENN : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ⨆ k : ℕ, seqTerm k x
  have hySeq_mono : ∀ x ∈ s, Monotone (fun k ↦ seqTerm k x) := fun x hx i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine ENNReal.ofReal_le_ofReal ?_
      have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt
      have hlam_lt : seqLam j < seqLam i :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact (yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx (hseqLam_pos j) hlam_lt).trans
        (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hseqLam_pos j)).2.2.2.1
  have hySeq_aem : ∀ k, AEMeasurable (seqTerm k) (volume.restrict s) := fun k ↦
    ((aestronglyMeasurable_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas
      (hseqLam_pos k)).2.aemeasurable).ennreal_ofReal
  have hyInf_aem : AEMeasurable yInfENN (volume.restrict s) := AEMeasurable.iSup hySeq_aem
  let qSeq : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (qPlus s π d (seqLam k))
  let Q₀ : ℝ≥0∞ := ⨆ k : ℕ, qSeq k
  have hlintegral_yInf : ∫⁻ x in s, yInfENN x = Q₀ := by
    have hmono_ae : ∀ᵐ x ∂volume.restrict s, Monotone (fun k ↦ seqTerm k x) := by
      filter_upwards [ae_restrict_mem hs] with x hx using hySeq_mono x hx
    rw [show (∫⁻ x in s, yInfENN x) = ⨆ k, ∫⁻ x in s, seqTerm k x from
      lintegral_iSup' hySeq_aem hmono_ae]
    congr 1 with k
    obtain ⟨_, hintP⟩ :=
      integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas (hseqLam_pos k)
    have hnn : 0 ≤ᵐ[volume.restrict s] fun x ↦ yPlus π d x (seqLam k) := by
      filter_upwards [ae_restrict_mem hs] with x hx
      obtain ⟨_, _, h1, h2, _⟩ :=
        yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx (hseqLam_pos k)
      exact h1.trans h2
    exact (ofReal_integral_eq_lintegral_ofReal hintP hnn).symm
  let N : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ s | Q₀ < ⊤ ∧ yInfENN x = ⊤}
  have hN_null : volume N = 0 := by
    by_cases hQ_top : Q₀ < ⊤
    · have hae_fin := ae_lt_top' hyInf_aem (hlintegral_yInf ▸ hQ_top.ne)
      rw [ae_iff, Measure.restrict_apply' hs] at hae_fin
      refine measure_mono_null (fun x hx ↦ ?_) hae_fin
      exact ⟨not_lt.mpr (top_le_iff.mpr hx.2.2), hx.1⟩
    · have hN_empty : N = ∅ := by ext x; simp [N, hQ_top]
      simp [hN_empty]
  have hae_notN : ∀ᵐ x ∂volume.restrict s, x ∉ N := by
    rw [ae_iff, Measure.restrict_apply' hs]
    refine measure_mono_null (fun x hx ↦ ?_) hN_null
    simpa using hx.1
  let yInfReal : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (yInfENN x).toReal
  have hyP_le_yInfReal : ∀ x ∈ s \ N, ∀ lam > 0, Q₀ < ⊤ → yPlus π d x lam ≤ yInfReal x := by
    intro x ⟨hxs, hxN⟩ lam hlam hQ_top
    have hne_top : yInfENN x ≠ ⊤ := fun htop ↦ hxN ⟨hxs, hQ_top, htop⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / lam)
    have hlam_gt : seqLam k < lam :=
      (one_div_lt (by positivity : (0 : ℝ) < (k : ℝ) + 1) hlam).mpr (by linarith)
    have hle := (yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hxs (hseqLam_pos k) hlam_gt).trans
      (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hxs (hseqLam_pos k)).2.2.2.1
    have hle_enn : ENNReal.ofReal (yPlus π d x lam) ≤ yInfENN x :=
      (ENNReal.ofReal_le_ofReal hle).trans (le_iSup (fun j ↦ seqTerm j x) k)
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_enn
  let LamSet : ℝ → Set ℝ := fun K ↦ {lam : ℝ | 0 < lam ∧ K ≤ qPlus s π d lam}
  let lamK : ℝ → ℝ := fun K ↦ sSup (LamSet K)
  have hlamK_props : ∀ {K : ℝ}, 0 < K → ENNReal.ofReal K < Q₀ →
      0 < lamK K ∧ lamK K ≤ 1 / K ∧ qMinus s π d (lamK K) ≤ K ∧ K ≤ qPlus s π d (lamK K) := by
    intro K hK hKQ
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hKQ
    have hq_pos : K < qPlus s π d (seqLam k) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hK.le).mp hk
    have hmem_k : seqLam k ∈ LamSet K := ⟨hseqLam_pos k, hq_pos.le⟩
    have hne_Lam : (LamSet K).Nonempty := ⟨seqLam k, hmem_k⟩
    have hlam_ub_fn : ∀ lam ∈ LamSet K, lam ≤ 1 / K := fun lam hlam ↦ by
      have hle : K ≤ 1 / lam := hlam.2.trans
        (qMinus_qPlus_bounds hs hπ hd hd_mono hd_rcont hd_meas hlam.1).2.2
      exact (le_one_div hlam.1 hK).mpr hle
    have hbdd_Lam : BddAbove (LamSet K) := ⟨1 / K, hlam_ub_fn⟩
    have hlamK_pos : 0 < lamK K := (hseqLam_pos k).trans_le (le_csSup hbdd_Lam hmem_k)
    have hlamK_ub : lamK K ≤ 1 / K := csSup_le hne_Lam hlam_ub_fn
    have hqM_le : qMinus s π d (lamK K) ≤ K := by
      refine le_of_tendsto (tendsto_qPlus_nhdsGT hs hπ hd hd_mono hd_rcont hd_meas hlamK_pos) ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      by_contra hnot
      have hge : K ≤ qPlus s π d lam := le_of_not_ge hnot
      have hle_sup : lam ≤ lamK K := le_csSup hbdd_Lam ⟨hlamK_pos.trans hlam, hge⟩
      have hlt_sup : lamK K < lam := hlam
      linarith
    have hqP_ge : K ≤ qPlus s π d (lamK K) := by
      by_cases hmem_sup : lamK K ∈ LamSet K
      · exact hmem_sup.2
      · refine ge_of_tendsto (tendsto_qPlus_nhdsLT hs hπ hd hd_mono hd_rcont hd_meas hlamK_pos) ?_
        filter_upwards [Ioo_mem_nhdsLT hlamK_pos] with lam hlam
        obtain ⟨lam', hlam'_mem, hlam'_gt⟩ := exists_lt_of_lt_csSup hne_Lam hlam.2
        exact hlam'_mem.2.trans <|
          (qPlus_le_qMinus_of_lt hs hπ hd hd_mono hd_rcont hd_meas hlam.1 hlam'_gt).trans
            (qMinus_qPlus_bounds hs hπ hd hd_mono hd_rcont hd_meas hlam.1).2.1
    exact ⟨hlamK_pos, hlamK_ub, hqM_le, hqP_ge⟩
  have hlamK_anti : ∀ {K₁ K₂ : ℝ}, 0 < K₁ → K₁ ≤ K₂ → ENNReal.ofReal K₂ < Q₀ →
      lamK K₂ ≤ lamK K₁ := by
    intro K₁ K₂ hK₁ hK12 hK2Q
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hK2Q
    have hq_pos : K₂ < qPlus s π d (seqLam k) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hK₁.trans_le hK12).le).mp hk
    have hne₂ : (LamSet K₂).Nonempty := ⟨seqLam k, hseqLam_pos k, hq_pos.le⟩
    have hbdd₁ : BddAbove (LamSet K₁) := ⟨1 / K₁, fun lam hlam ↦ (le_one_div hlam.1 hK₁).mpr <|
      hlam.2.trans (qMinus_qPlus_bounds hs hπ hd hd_mono hd_rcont hd_meas hlam.1).2.2⟩
    exact csSup_le_csSup hbdd₁ hne₂ (fun _ ⟨hpos, hge⟩ ↦ ⟨hpos, hK12.trans hge⟩)
  have hsat_ineq : ∀ x ∈ s \ N, ∀ y ≥ 0, Q₀ < ⊤ → π x * d x y ≤ π x * d x (yInfReal x) := by
    intro x hx y hy hQ_top
    have hseq_zero : Tendsto seqLam atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlhs : Tendsto (fun k : ℕ ↦ π x * d x y - seqLam k * y) atTop (𝓝 (π x * d x y)) := by
      simpa using (tendsto_const_nhds (x := π x * d x y)).sub (hseq_zero.mul_const y)
    refine le_of_tendsto_of_tendsto' hlhs tendsto_const_nhds fun k ↦ ?_
    obtain ⟨_, hyP_mem, hyM0, hyMP, _⟩ :=
      yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx.1 (hseqLam_pos k)
    have hopt := hyP_mem.2 y hy
    have hyP_le := hyP_le_yInfReal x hx (seqLam k) (hseqLam_pos k) hQ_top
    have hd_le := mul_le_mul_of_nonneg_left
      (hd_mono x hx.1 (hyM0.trans hyMP) ENNReal.toReal_nonneg hyP_le) (hπ.1 x hx.1)
    have hterm_nn := mul_nonneg (hseqLam_pos k).le (hyM0.trans hyMP)
    dsimp only [lagrangeVal] at hopt; linarith
  let gammaExt : ℝ → ℝ≥0∞ → ℝ := fun lam R ↦
    if R = ⊤ then qPlus s π d lam else gammaBall s π d lam R.toReal
  let ballExt : ℝ≥0∞ → Set (EuclideanSpace ℝ (Fin n)) := fun R ↦
    if R = ⊤ then Set.univ else Metric.ball 0 R.toReal
  have hballExt_mono : Monotone ballExt := fun R₁ R₂ hle ↦ by
    by_cases hR₂ : R₂ = ⊤
    · simp [ballExt, hR₂]
    · have hR₁ : R₁ ≠ ⊤ := ne_top_of_le_ne_top hR₂ hle
      simp only [ballExt, hR₁, hR₂, ↓reduceIte]
      exact Metric.ball_subset_ball (ENNReal.toReal_mono hR₂ hle)
  let rK : ℝ → ℝ≥0∞ := fun K ↦ sInf {R : ℝ≥0∞ | K ≤ gammaExt (lamK K) R}
  have hrK_spec : ∀ {K : ℝ}, 0 < K → ENNReal.ofReal K < Q₀ →
      gammaExt (lamK K) (rK K) = K := by
    intro K hK hKQ
    obtain ⟨hlam_pos, _, hqM_le, hqP_ge⟩ := hlamK_props hK hKQ
    obtain ⟨hg0, hg_mono, hg_cont, hg_lim⟩ :=
      gammaBall_props hn hs hπ hd hd_mono hd_rcont hd_meas hlam_pos
    let S_K : Set ℝ≥0∞ := {R : ℝ≥0∞ | K ≤ gammaExt (lamK K) R}
    have htop_mem : (⊤ : ℝ≥0∞) ∈ S_K := by simp [S_K, gammaExt, hqP_ge]
    by_cases hfin : ∃ r ≥ 0, K ≤ gammaBall s π d (lamK K) r
    · obtain ⟨r₁, hr₁0, hr₁K⟩ := hfin
      have hr₁_mem : ENNReal.ofReal r₁ ∈ S_K := by
        simp [S_K, gammaExt, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₁0, hr₁K]
      have hrK_ne_top : rK K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le hr₁_mem)
      set r₀ : ℝ := (rK K).toReal
      have hr₀_nn : 0 ≤ r₀ := ENNReal.toReal_nonneg
      have hrK_eq : rK K = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal hrK_ne_top).symm
      simp only [gammaExt, hrK_ne_top, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt_g : K < gammaBall s π d (lamK K) r₀ := not_le.mp hgt
        have hr₀_pos : 0 < r₀ := by
          by_contra hr₀_le
          have hr₀_zero : r₀ = 0 := le_antisymm (not_lt.mp hr₀_le) hr₀_nn
          rw [hr₀_zero, hg0] at hlt_g; linarith
        have hev := (hg_cont r₀ hr₀_nn).eventually (Ioi_mem_nhds hlt_g)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
        let r' : ℝ := max 0 (r₀ - δ / 2)
        have hr'0 : 0 ≤ r' := le_max_left _ _
        have hr'_lt : r' < r₀ := max_lt hr₀_pos (by linarith)
        have hr'_dist : dist r' r₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt)]
          have : r₀ - δ / 2 ≤ r' := le_max_right _ _; linarith
        have hK_lt_r' := hδ_spec hr'_dist hr'0
        have hr'_mem : ENNReal.ofReal r' ∈ S_K := by
          simp [S_K, gammaExt, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr'0, hK_lt_r'.le]
        have hle_inf : rK K ≤ ENNReal.ofReal r' := sInf_le hr'_mem
        rw [hrK_eq] at hle_inf
        linarith [(ENNReal.ofReal_le_ofReal_iff hr'0).mp hle_inf]
      · by_contra hlt_g
        have hgt_K : gammaBall s π d (lamK K) r₀ < K := not_le.mp hlt_g
        have hev := (hg_cont r₀ hr₀_nn).eventually (Iio_mem_nhds hgt_K)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
        set r' : ℝ := r₀ + δ / 2 with hr'_def
        have hr'_pos : 0 < r' := by rw [hr'_def]; linarith
        have hr'_gt : rK K < ENNReal.ofReal r' := by
          rw [hrK_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr (by rw [hr'_def]; linarith)
        obtain ⟨R, hR_mem, hR_lt⟩ := exists_lt_of_csInf_lt ⟨⊤, htop_mem⟩ hr'_gt
        have hR_ne_top : R ≠ ⊤ := ne_top_of_lt hR_lt
        have hR_le : R.toReal ≤ r' := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR_lt.le
          rwa [ENNReal.toReal_ofReal hr'_pos.le] at this
        have hK_le_R : K ≤ gammaBall s π d (lamK K) R.toReal := by
          have hR_mem' : K ≤ gammaExt (lamK K) R := hR_mem
          simpa [gammaExt, hR_ne_top] using hR_mem'
        have hR_le_r' := hg_mono ENNReal.toReal_nonneg hr'_pos.le hR_le
        have hr'_dist : dist r' r₀ < δ := by
          rw [Real.dist_eq, hr'_def, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
          linarith
        linarith [hδ_spec hr'_dist hr'_pos.le]
    · push Not at hfin
      have hS_eq : S_K = {⊤} := by
        ext R
        refine ⟨fun hR ↦ ?_, fun hR ↦ by rw [mem_singleton_iff.mp hR]; exact htop_mem⟩
        by_contra hne
        have hR' : K ≤ gammaExt (lamK K) R := hR
        have hge_K : K ≤ gammaBall s π d (lamK K) R.toReal := by
          have hne' : R ≠ ⊤ := by simpa using hne
          dsimp only [gammaExt] at hR'
          split_ifs at hR' with heq
          · exact (hne' heq).elim
          · exact hR'
        linarith [hfin R.toReal ENNReal.toReal_nonneg]
      have hrK_top : rK K = ⊤ := by change sInf S_K = ⊤; rw [hS_eq, sInf_singleton]
      simp only [gammaExt, hrK_top, ↓reduceIte]
      refine le_antisymm (le_of_tendsto hg_lim ?_) hqP_ge
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr using (hfin r hr).le
  have hrK_mono_same_lam : ∀ {K₁ K₂ : ℝ}, K₁ ≤ K₂ → lamK K₁ = lamK K₂ → rK K₁ ≤ rK K₂ := by
    intro K₁ K₂ hK12 hlam_eq
    refine sInf_le_sInf fun R hR ↦ ?_
    change K₁ ≤ gammaExt (lamK K₁) R; rw [hlam_eq]; exact hK12.trans hR
  let fStar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun K x ↦
    if x ∈ s then
      if K ≤ 0 then 0
      else if ENNReal.ofReal K < Q₀ then
        if x ∈ N then 0
        else if x ∈ ballExt (rK K) then yPlus π d x (lamK K)
        else yMinus π d x (lamK K)
      else
        (if x ∈ N then 0 else yInfReal x) + (K - Q₀.toReal) * π x
    else 0
  have hfStar_nonneg : ∀ {K : ℝ}, 0 ≤ K → ∀ x ∈ s, 0 ≤ fStar K x := by
    intro K hK x hx
    simp only [fStar, hx, ↓reduceIte]
    split_ifs with hK0 hKQ hxN hxB
    · exact le_rfl
    · exact le_rfl
    · obtain ⟨hlam_pos, _, _, _⟩ := hlamK_props (not_le.mp hK0) hKQ
      obtain ⟨_, _, h1, h2, _⟩ := yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam_pos
      exact h1.trans h2
    · obtain ⟨hlam_pos, _, _, _⟩ := hlamK_props (not_le.mp hK0) hKQ
      exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam_pos).2.2.1
    · have hQ_le : Q₀ ≤ ENNReal.ofReal K := not_lt.mp hKQ
      have hQ_real : Q₀.toReal ≤ K := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le
        rwa [ENNReal.toReal_ofReal hK] at this
      exact add_nonneg le_rfl (mul_nonneg (sub_nonneg.mpr hQ_real) (hπ.1 x hx))
    · have hQ_le : Q₀ ≤ ENNReal.ofReal K := not_lt.mp hKQ
      have hQ_real : Q₀.toReal ≤ K := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le
        rwa [ENNReal.toReal_ofReal hK] at this
      exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (sub_nonneg.mpr hQ_real) (hπ.1 x hx))
  have hfStar_out : ∀ K, ∀ x ∉ s, fStar K x = 0 := fun K x hx ↦ by simp [fStar, hx]
  have hyInf_int : Q₀ < ⊤ →
      Integrable (fun x ↦ if x ∈ N then (0 : ℝ) else yInfReal x) (volume.restrict s) := by
    intro hQ_top
    refine (integrable_toReal_of_lintegral_ne_top hyInf_aem (hlintegral_yInf ▸ hQ_top.ne)).congr ?_
    filter_upwards [hae_notN] with x hxN
    simp [hxN, yInfReal]
  have hfStar_int_and_cost : ∀ {K : ℝ}, 0 ≤ K →
      IntegrableOn (fStar K) s volume ∧ effortCost volume s (fStar K) = K := by
    intro K hK
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · have hzero : EqOn (fStar 0) 0 s := fun x hx ↦ by simp [fStar, hx]
      refine ⟨integrableOn_zero.congr_fun hzero.symm hs, ?_⟩
      rw [effortCost_def, setIntegral_congr_fun hs hzero]; simp
    · have hnot_le : ¬K ≤ 0 := not_le.mpr hK_pos
      by_cases hKQ : ENNReal.ofReal K < Q₀
      · obtain ⟨hlam_pos, _, _, _⟩ := hlamK_props hK_pos hKQ
        obtain ⟨hintM, hintP⟩ :=
          integrableOn_yMinus_and_yPlus hs hπ hd hd_mono hd_rcont hd_meas hlam_pos
        let diffK : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun z ↦ yPlus π d z (lamK K) - yMinus π d z (lamK K)
        let g : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ yMinus π d x (lamK K) + (ballExt (rK K)).indicator diffK x
        have hb_meas : MeasurableSet (ballExt (rK K)) := by
          dsimp only [ballExt]; split_ifs <;> simp [measurableSet_ball]
        have hg_int : Integrable g (volume.restrict s) :=
          hintM.add ((hintP.sub hintM).indicator hb_meas)
        have hfg_ae : g =ᵐ[volume.restrict s] fStar K := by
          filter_upwards [ae_restrict_mem hs, hae_notN] with x hx hxN
          simp only [g, diffK, fStar, hx, hnot_le, hKQ, hxN, ↓reduceIte]
          by_cases hxB : x ∈ ballExt (rK K) <;> simp [hxB]
        refine ⟨hg_int.congr hfg_ae, ?_⟩
        rw [effortCost_def, ← integral_congr_ae hfg_ae]
        have hint_val : ∫ x in s, g x = gammaExt (lamK K) (rK K) := by
          have hind_int : Integrable (fun x ↦ (ballExt (rK K)).indicator diffK x)
              (volume.restrict s) := (hintP.sub hintM).indicator hb_meas
          have hg_split : ∫ x in s, g x =
              (∫ x in s, yMinus π d x (lamK K)) +
                ∫ x in s, (ballExt (rK K)).indicator diffK x :=
            integral_add hintM hind_int
          rw [hg_split]
          by_cases htop : rK K = ⊤
          · have hb_univ : ballExt (rK K) = Set.univ := by simp [ballExt, htop]
            have hgam_top : gammaExt (lamK K) (rK K) = qPlus s π d (lamK K) := by
              simp [gammaExt, htop]
            rw [hb_univ, hgam_top, indicator_univ, integral_sub hintP hintM]
            dsimp only [qMinus, qPlus]; ring
          · have hb_ball : ballExt (rK K) = Metric.ball 0 (rK K).toReal := by
              simp [ballExt, htop]
            have hgam_fin : gammaExt (lamK K) (rK K) =
                qMinus s π d (lamK K) +
                  ∫ x in s, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (rK K).toReal).indicator
                    diffK x := by
              simp [gammaExt, htop, gammaBall, qMinus, diffK]
            rw [hb_ball, hgam_fin]
            rfl
        rw [hint_val, hrK_spec hK_pos hKQ]
      · have hQ_top : Q₀ < ⊤ := (not_lt.mp hKQ).trans_lt ENNReal.ofReal_lt_top
        let g : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ (if x ∈ N then 0 else yInfReal x) + (K - Q₀.toReal) * π x
        have hg1_int := hyInf_int hQ_top
        have hg2_int := hπ.integrable_restrict.const_mul (K - Q₀.toReal)
        have hg_int : IntegrableOn g s volume := hg1_int.add hg2_int
        have hfg_eq : EqOn (fStar K) g s := fun x hx ↦ by simp [fStar, g, hx, hnot_le, hKQ]
        refine ⟨hg_int.congr_fun hfg_eq.symm hs, ?_⟩
        rw [effortCost_def, setIntegral_congr_fun hs hfg_eq, integral_add hg1_int hg2_int,
          integral_const_mul, hπ.2.2.2, mul_one]
        have hyInf_ae_eq : (fun x ↦ if x ∈ N then (0 : ℝ) else yInfReal x) =ᵐ[volume.restrict s]
            yInfReal := by filter_upwards [hae_notN] with x hxN; simp [hxN]
        have hae_fin := ae_lt_top' hyInf_aem (hlintegral_yInf ▸ hQ_top.ne)
        rw [integral_congr_ae hyInf_ae_eq, integral_toReal hyInf_aem hae_fin, hlintegral_yInf]
        ring
  have hfStar_mono : ∀ {K₁ K₂ : ℝ}, 0 ≤ K₁ → K₁ ≤ K₂ → ∀ x ∈ s, fStar K₁ x ≤ fStar K₂ x := by
    intro K₁ K₂ hK₁ hK12 x hx
    rcases eq_or_lt_of_le hK12 with rfl | hlt_K
    · exact le_rfl
    rcases eq_or_lt_of_le hK₁ with rfl | hK₁_pos
    · have hf0 : fStar 0 x = 0 := by simp [fStar, hx]
      rw [hf0]
      exact hfStar_nonneg hK12 x hx
    have hK₂_pos : 0 < K₂ := hK₁_pos.trans hlt_K
    have hnot1 : ¬K₁ ≤ 0 := not_le.mpr hK₁_pos
    have hnot2 : ¬K₂ ≤ 0 := not_le.mpr hK₂_pos
    by_cases hK2Q : ENNReal.ofReal K₂ < Q₀
    · have hK1Q : ENNReal.ofReal K₁ < Q₀ := (ENNReal.ofReal_le_ofReal hK12).trans_lt hK2Q
      simp only [fStar, hx, hnot1, hnot2, hK1Q, hK2Q, ↓reduceIte]
      by_cases hxN : x ∈ N
      · simp [hxN]
      simp only [hxN, ↓reduceIte]
      have hlam_le := hlamK_anti hK₁_pos hK12 hK2Q
      obtain ⟨hlam1_pos, _, _, _⟩ := hlamK_props hK₁_pos hK1Q
      obtain ⟨hlam2_pos, _, _, _⟩ := hlamK_props hK₂_pos hK2Q
      rcases eq_or_lt_of_le hlam_le with hlam_eq | hlam_lt
      · have hb_sub := hballExt_mono (hrK_mono_same_lam hK12 hlam_eq.symm)
        rw [← hlam_eq]
        have hyMP := (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam2_pos).2.2.2.1
        by_cases hxB1 : x ∈ ballExt (rK K₁)
        · simp [hxB1, hb_sub hxB1]
        · by_cases hxB2 : x ∈ ballExt (rK K₂) <;> simp [hxB1, hxB2, hyMP]
      · have hy1_le_P1 : (if x ∈ ballExt (rK K₁) then yPlus π d x (lamK K₁)
            else yMinus π d x (lamK K₁)) ≤ yPlus π d x (lamK K₁) := by
          split_ifs
          · exact le_rfl
          · exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam1_pos).2.2.2.1
        have hyM2_le_y2 : yMinus π d x (lamK K₂) ≤
            (if x ∈ ballExt (rK K₂) then yPlus π d x (lamK K₂) else yMinus π d x (lamK K₂)) := by
          split_ifs
          · exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam2_pos).2.2.2.1
          · exact le_rfl
        exact hy1_le_P1.trans <|
          (yPlus_le_yMinus_of_lt hπ hd hd_mono hd_rcont hx hlam2_pos hlam_lt).trans hyM2_le_y2
    · have hQ_le_K2 : Q₀ ≤ ENNReal.ofReal K₂ := not_lt.mp hK2Q
      have hQ_top : Q₀ < ⊤ := hQ_le_K2.trans_lt ENNReal.ofReal_lt_top
      have hQ_real_K2 : Q₀.toReal ≤ K₂ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le_K2
        rwa [ENNReal.toReal_ofReal hK₂_pos.le] at this
      by_cases hK1Q : ENNReal.ofReal K₁ < Q₀
      · simp only [fStar, hx, hnot1, hnot2, hK1Q, hK2Q, ↓reduceIte]
        by_cases hxN : x ∈ N
        · simp only [hxN, ↓reduceIte, zero_add]
          exact mul_nonneg (sub_nonneg.mpr hQ_real_K2) (hπ.1 x hx)
        · simp only [hxN, ↓reduceIte]
          obtain ⟨hlam1_pos, _, _, _⟩ := hlamK_props hK₁_pos hK1Q
          have hy1_le_P1 : (if x ∈ ballExt (rK K₁) then yPlus π d x (lamK K₁)
              else yMinus π d x (lamK K₁)) ≤ yPlus π d x (lamK K₁) := by
            split_ifs
            · exact le_rfl
            · exact (yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam1_pos).2.2.2.1
          have hP1_le_inf := hyP_le_yInfReal x ⟨hx, hxN⟩ (lamK K₁) hlam1_pos hQ_top
          have hextra_nn := mul_nonneg (sub_nonneg.mpr hQ_real_K2) (hπ.1 x hx)
          linarith
      · simp only [fStar, hx, hnot1, hnot2, hK1Q, hK2Q, ↓reduceIte]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (sub_le_sub_right hK12 Q₀.toReal) (hπ.1 x hx)) _
  have hfStar_opt : ∀ {K : ℝ} (hK : 0 ≤ K) {f : EuclideanSpace ℝ (Fin n) → ℝ},
      IsAllocationOn volume s f → effortCost volume s f ≤ K →
      subjectiveDetectionProb volume s π d f ≤
        subjectiveDetectionProb volume s π d (fStar K) := by
    intro K hK f hf hcost
    obtain ⟨hfStar_int, hfStar_cost⟩ := hfStar_int_and_cost hK
    have hm_df := aemeasurable_detection_comp hs hd_rcont hd_meas hf.1 hf.2.2.aestronglyMeasurable
    have hm_dfStar := aemeasurable_detection_comp hs hd_rcont hd_meas (hfStar_nonneg hK)
      hfStar_int.aestronglyMeasurable
    have hint_df := integrableOn_detection_mul hπ hd hf.1 hm_df
    have hint_dfStar := integrableOn_detection_mul hπ hd (hfStar_nonneg hK) hm_dfStar
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · have hcost0 : ∫ x in s, f x = 0 := le_antisymm hcost (effortCost_nonneg hf)
      have hf_nn : 0 ≤ᵐ[volume.restrict s] f := by
        filter_upwards [ae_restrict_mem hs] with x hx using hf.1 x hx
      have hf_ae0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf.2.2).mp hcost0
      have hprob0 : subjectiveDetectionProb volume s π d f = 0 := by
        rw [subjectiveDetectionProb_def]
        have hae_z : (fun x ↦ d x (f x) * π x) =ᵐ[volume.restrict s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_mem hs, hf_ae0] with x hx hfx
          simp [hfx, hd.2 x hx]
        rw [integral_congr_ae hae_z, integral_zero]
      rw [hprob0]
      exact subjectiveDetectionProb_nonneg hπ hd (hfStar_nonneg le_rfl)
    · have hnot_le : ¬K ≤ 0 := not_le.mpr hK_pos
      by_cases hKQ : ENNReal.ofReal K < Q₀
      · obtain ⟨hlam_pos, _, _, _⟩ := hlamK_props hK_pos hKQ
        have hpt : ∀ᵐ x ∂volume.restrict s,
            d x (f x) * π x - lamK K * f x ≤
              d x (fStar K x) * π x - lamK K * fStar K x := by
          filter_upwards [ae_restrict_mem hs, hae_notN] with x hx hxN
          obtain ⟨hyM_mem, hyP_mem, _, _, _⟩ :=
            yMinus_mem_and_yPlus_mem hπ hd hd_mono hd_rcont hx hlam_pos
          have hfStar_mem : fStar K x ∈ lagrangeMaxSet π d x (lamK K) := by
            simp only [fStar, hx, hnot_le, hKQ, hxN, ↓reduceIte]
            split_ifs
            · exact hyP_mem
            · exact hyM_mem
          have hopt := hfStar_mem.2 (f x) (hf.1 x hx)
          dsimp only [lagrangeVal] at hopt; linarith
        have hint_le := integral_mono_ae (hint_df.sub (hf.2.2.const_mul (lamK K)))
          (hint_dfStar.sub (hfStar_int.const_mul (lamK K))) hpt
        have hsub1 : ∫ x in s, (d x (f x) * π x - lamK K * f x) =
            subjectiveDetectionProb volume s π d f - lamK K * effortCost volume s f := by
          rw [integral_sub hint_df (hf.2.2.const_mul (lamK K)), integral_const_mul,
            subjectiveDetectionProb_def, effortCost_def]
        have hsub2 : ∫ x in s, (d x (fStar K x) * π x - lamK K * fStar K x) =
            subjectiveDetectionProb volume s π d (fStar K) -
              lamK K * effortCost volume s (fStar K) := by
          rw [integral_sub hint_dfStar (hfStar_int.const_mul (lamK K)), integral_const_mul,
            subjectiveDetectionProb_def, effortCost_def]
        have hint_le' : ∫ x in s, (d x (f x) * π x - lamK K * f x) ≤
            ∫ x in s, (d x (fStar K x) * π x - lamK K * fStar K x) := hint_le
        rw [hsub1, hsub2, hfStar_cost] at hint_le'
        linarith [mul_le_mul_of_nonneg_left hcost hlam_pos.le]
      · have hQ_le : Q₀ ≤ ENNReal.ofReal K := not_lt.mp hKQ
        have hQ_top : Q₀ < ⊤ := hQ_le.trans_lt ENNReal.ofReal_lt_top
        have hQ_real : Q₀.toReal ≤ K := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le
          rwa [ENNReal.toReal_ofReal hK] at this
        rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def]
        refine integral_mono_ae hint_df hint_dfStar ?_
        filter_upwards [ae_restrict_mem hs, hae_notN] with x hx hxN
        have hsat := hsat_ineq x ⟨hx, hxN⟩ (f x) (hf.1 x hx) hQ_top
        have hfStar_val : fStar K x = yInfReal x + (K - Q₀.toReal) * π x := by
          simp [fStar, hx, hnot_le, hKQ, hxN]
        have hyInf_le : yInfReal x ≤ fStar K x := by
          rw [hfStar_val]
          exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hQ_real) (hπ.1 x hx))
        have hd_mono_step := mul_le_mul_of_nonneg_left
          (hd_mono x hx ENNReal.toReal_nonneg (hfStar_nonneg hK x hx) hyInf_le) (hπ.1 x hx)
        linarith
  refine ⟨fun x t ↦ fStar (E t) x,
    ⟨⟨fun t ht ↦ ⟨hfStar_nonneg (hE_nonneg t ht), hfStar_out (E t),
        (hfStar_int_and_cost (hE_nonneg t ht)).1⟩,
      fun x hx t₁ ht₁ t₂ ht₂ hle ↦ hfStar_mono (hE_nonneg t₁ ht₁) (hE_mono ht₁ ht₂ hle) x hx⟩,
      fun t ht ↦ (hfStar_int_and_cost (hE_nonneg t ht)).2⟩,
    fun φ hφ t ht ↦ hfStar_opt (hE_nonneg t ht) (hφ.1.1 t ht) (hφ.2 t ht).le⟩

/-- Existence of a uniformly optimal dynamic search plan on `EuclideanSpace ℝ (Fin n)` (`0 < n`)
equipped with Lebesgue `volume` over a measurable possibility region `s` for any effort schedule
`hE : IsEffortSchedule E`. -/
theorem exists_uniformlyOptimalPlan_euclidean_of_isEffortSchedule {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan volume s π d E φStar :=
  exists_uniformlyOptimalPlan_euclidean hn hs hπ hd hd_mono hd_rcont hd_meas hE.1 hE.2.1

end ContinuousExistence

end Optimization.OptimalSearch
