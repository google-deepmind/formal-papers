/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stratified Function Families and Minimax Approximation

This module develops the real-analysis theory of increasingly and decreasingly stratified families
of functions `φ : ℝ → ℝ → ℝ` on parameter sets `P` and spatial domains `S`, together with the
repaired Malešević–Mihailović (2021) minimax existence, uniqueness, and optimality theorems.

In the repaired formulation of Malešević–Mihailović (2021), parameterwise continuity of
`p ↦ φ p x` and of the right-endpoint boundary limit `p ↦ φ_b p` is required on the closed
parameter interval `Set.Icc c d`, uniqueness of the equioscillating parameter `p₀` holds over
`Set.Ioo c d`, and the minimax lower bound `φ_b p₀ ≤ M` holds across all `p ∈ Set.Ioi 0`. We
establish both the totalization-free `ENNReal` `⨅ ⨆` characterization (without external
`BddAbove` assumptions) and the real `sInf`/`sSup` identity when every `|φ p|` is bounded above
on `Set.Ioo a b`.

## Main declarations

* `Real.IsIncreasinglyStratified`, `Real.IsDecreasinglyStratified`,
  `Real.isIncreasinglyStratified_def`, `Real.isIncreasinglyStratified_iff`,
  `Real.isDecreasinglyStratified_def`, `Real.isDecreasinglyStratified_iff`: predicates for
  strictly increasing and strictly decreasing parameter stratification with definitional and
  equivalence characterizations.
* `Real.isDecreasinglyStratified_Icc_iff_increasinglyStratified`: parameter-reflection symmetry
  `q ↦ c + d - q` between decreasingly and increasingly stratified families on `Set.Icc c d`.
* `Real.existsUnique_minimax_of_increasinglyStratified`,
  `Real.existsUnique_minimax_of_decreasinglyStratified`: repaired Malešević–Mihailović existence,
  uniqueness on `Set.Ioo c d`, equioscillation sign and bound properties, and global `Set.Ioi 0`
  minimax optimality.
* `Real.minimax_iInf_iSup_ennreal_of_increasinglyStratified`,
  `Real.minimax_iInf_iSup_ennreal_of_decreasinglyStratified`: unrestricted `ENNReal` `⨅ ⨆`
  minimax identities without external `BddAbove` assumptions.
* `Real.minimax_sInf_sSup_of_increasinglyStratified`,
  `Real.minimax_sInf_sSup_of_decreasinglyStratified`: real `sInf`/`sSup` minimax identities under
  explicit `BddAbove` hypotheses on `Set.Ioi 0`.

## References

* Bojan Banjac, Branko Malesevic, Milos Micovic, Bojana Mihailovic, Milica Savatovic, *The best
  possible constants approach for Wilker-Cusa-Huygens inequalities via stratification*,
  arXiv:2404.05733 (2024) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped ENNReal Topology

namespace Real

/-! ### 1. Stratified function families and basic API -/

/-- A function family `φ : ℝ → ℝ → ℝ` is increasingly stratified with parameter domain `P` and
spatial domain `S` if `p ↦ φ p x` is strictly increasing on `P` for every `x ∈ S`. -/
public def IsIncreasinglyStratified (φ : ℝ → ℝ → ℝ) (P S : Set ℝ) : Prop :=
  ∀ x ∈ S, StrictMonoOn (fun p ↦ φ p x) P

/-- A function family `φ : ℝ → ℝ → ℝ` is decreasingly stratified with parameter domain `P` and
spatial domain `S` if `p ↦ φ p x` is strictly decreasing on `P` for every `x ∈ S`. -/
public def IsDecreasinglyStratified (φ : ℝ → ℝ → ℝ) (P S : Set ℝ) : Prop :=
  ∀ x ∈ S, StrictAntiOn (fun p ↦ φ p x) P

/-- Definitional expansion of `Real.IsIncreasinglyStratified`. -/
public theorem isIncreasinglyStratified_def (φ : ℝ → ℝ → ℝ) (P S : Set ℝ) :
    IsIncreasinglyStratified φ P S = ∀ x ∈ S, StrictMonoOn (fun p ↦ φ p x) P := by
  rfl

/-- Definitional expansion of `Real.IsDecreasinglyStratified`. -/
public theorem isDecreasinglyStratified_def (φ : ℝ → ℝ → ℝ) (P S : Set ℝ) :
    IsDecreasinglyStratified φ P S = ∀ x ∈ S, StrictAntiOn (fun p ↦ φ p x) P := by
  rfl

/-- Equivalence characterization of `Real.IsIncreasinglyStratified`. -/
public theorem isIncreasinglyStratified_iff {φ : ℝ → ℝ → ℝ} {P S : Set ℝ} :
    IsIncreasinglyStratified φ P S ↔
      ∀ x ∈ S, ∀ p₁ ∈ P, ∀ p₂ ∈ P, (p₁ < p₂ ↔ φ p₁ x < φ p₂ x) := by
  rw [isIncreasinglyStratified_def]
  exact ⟨fun h x hx p₁ hp₁ p₂ hp₂ ↦ ((h x hx).lt_iff_lt hp₁ hp₂).symm,
    fun h x hx p₁ hp₁ p₂ hp₂ hp ↦ (h x hx p₁ hp₁ p₂ hp₂).mp hp⟩

/-- Equivalence characterization of `Real.IsDecreasinglyStratified`. -/
public theorem isDecreasinglyStratified_iff {φ : ℝ → ℝ → ℝ} {P S : Set ℝ} :
    IsDecreasinglyStratified φ P S ↔
      ∀ x ∈ S, ∀ p₁ ∈ P, ∀ p₂ ∈ P, (p₁ < p₂ ↔ φ p₂ x < φ p₁ x) := by
  rw [isDecreasinglyStratified_def]
  exact ⟨fun h x hx p₁ hp₁ p₂ hp₂ ↦ ((h x hx).lt_iff_gt hp₂ hp₁).symm,
    fun h x hx p₁ hp₁ p₂ hp₂ hp ↦ (h x hx p₁ hp₁ p₂ hp₂).mp hp⟩

/-- Parameter-reflection symmetry on `Set.Icc c d` between decreasingly and increasingly
stratified families. -/
public theorem isDecreasinglyStratified_Icc_iff_increasinglyStratified {φ : ℝ → ℝ → ℝ}
    {c d : ℝ} {S : Set ℝ} :
    IsDecreasinglyStratified φ (Set.Icc c d) S ↔
      IsIncreasinglyStratified (fun q x ↦ φ (c + d - q) x) (Set.Icc c d) S := by
  simp only [isDecreasinglyStratified_iff, isIncreasinglyStratified_iff]
  have hmap : ∀ {q}, q ∈ Set.Icc c d → c + d - q ∈ Set.Icc c d :=
    fun hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩
  constructor
  · intro h x hx q₁ hq₁ q₂ hq₂
    have hlt : q₁ < q₂ ↔ c + d - q₂ < c + d - q₁ := by constructor <;> intro <;> linarith
    exact hlt.trans (h x hx _ (hmap hq₂) _ (hmap hq₁))
  · intro h x hx p₁ hp₁ p₂ hp₂
    have hlt : p₁ < p₂ ↔ c + d - p₂ < c + d - p₁ := by constructor <;> intro <;> linarith
    have heq : ∀ p, φ (c + d - (c + d - p)) x = φ p x := fun p ↦ by congr 1; ring
    simpa [heq] using hlt.trans (h x hx _ (hmap hp₂) _ (hmap hp₁))

/-! ### 2. Internal compactness, continuity, and extremum helpers -/

section Helpers

private lemma exists_isLocalExtr_between {f : ℝ → ℝ} {u v w : ℝ} (huw : u < w) (hwv : w < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hfu : f u < f w) (hfv : f v < f w) :
    ∃ M ∈ Set.Ioo u v, IsLocalExtr f M ∧ f w ≤ f M := by
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (huw.trans hwv).le)
    hcont
  have hwM : f w ≤ f M := hmax ⟨huw.le, hwv.le⟩
  have hMu : M ≠ u := fun h ↦ by subst h; linarith
  have hMv : M ≠ v := fun h ↦ by subst h; linarith
  have hIoo : M ∈ Set.Ioo u v := ⟨lt_of_le_of_ne hM.1 hMu.symm, lt_of_le_of_ne hM.2 hMv⟩
  exact ⟨M, hIoo, IsMaxFilter.isExtrFilter (hmax.isLocalMax (Icc_mem_nhds hIoo.1 hIoo.2)), hwM⟩

private lemma strict_min_left {f : ℝ → ℝ} {a b t y : ℝ} (ht : t ∈ Set.Ioo a b)
    (hy : y ∈ Set.Ioo a b) (hyt : y < t) (hcont : ContinuousOn f (Set.Ioo a b))
    (hmin : IsLocalMin f t) (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) : f t < f y := by
  by_contra hle; push Not at hle
  have hsub : Set.Icc y t ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩
  obtain ⟨M, hM_mem, hM_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hyt.le)
    (hcont.mono hsub)
  by_cases hgt : f t < f M
  · have hM_ne_y : M ≠ y := fun h ↦ by subst h; linarith
    have hM_ne_t : M ≠ t := fun h ↦ by subst h; linarith
    have hIoo : M ∈ Set.Ioo y t :=
      ⟨lt_of_le_of_ne hM_mem.1 hM_ne_y.symm, lt_of_le_of_ne hM_mem.2 hM_ne_t⟩
    exact hM_ne_t (hextr M (hsub hM_mem)
      (IsMaxFilter.isExtrFilter (hM_max.isLocalMax (Icc_mem_nhds hIoo.1 hIoo.2))))
  · push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin
    let z : ℝ := max ((y + t) / 2) (t - δ / 2)
    have hzy : y < z := lt_max_of_lt_left (by linarith)
    have hzt : z < t := max_lt (by linarith) (by linarith)
    have hz_dist : dist z t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzt)]
      linarith [le_max_right ((y + t) / 2) (t - δ / 2)]
    have hfz_max : IsMaxOn f (Set.Icc y t) z :=
      fun w hw ↦ (hM_max hw).trans (hgt.trans (hδ hz_dist))
    exact hzt.ne (hextr z (hsub ⟨hzy.le, hzt.le⟩)
      (IsMaxFilter.isExtrFilter (hfz_max.isLocalMax (Icc_mem_nhds hzy hzt))))

private lemma strict_min_of_isLocalMin_unique_isLocalExtr {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Ioo a b)) (hmin : IsLocalMin f t)
    (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) :
    ∀ y ∈ Set.Ioo a b, y ≠ t → f t < f y := by
  intro y hy hne
  rcases lt_or_gt_of_ne hne with hyt | hty
  · exact strict_min_left ht hy hyt hcont hmin hextr
  · let g : ℝ → ℝ := fun x ↦ f (-x)
    have hg_cont : ContinuousOn g (Set.Ioo (-b) (-a)) :=
      hcont.comp continuousOn_neg fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hg_min : IsLocalMin g (-t) := by
      have hmin' : IsLocalMin f (-(-t)) := by simpa [neg_neg] using hmin
      exact hmin'.comp_of_tendsto (continuous_neg.continuousAt (x := -t)).tendsto
    have hg_extr : ∀ u ∈ Set.Ioo (-b) (-a), IsLocalExtr g u → u = -t := by
      intro u hu hexu
      have htend : Tendsto (fun x : ℝ ↦ -x) (𝓝 (-u)) (𝓝 u) := by
        simpa [neg_neg] using (continuous_neg.continuousAt (x := -u)).tendsto
      have hfu : IsLocalExtr f (-u) := by
        rcases hexu with h | h
        · refine Or.inl ?_
          change ∀ᶠ x in 𝓝 (-u), f (-u) ≤ f x
          simpa [g, neg_neg] using htend.eventually h
        · refine Or.inr ?_
          change ∀ᶠ x in 𝓝 (-u), f x ≤ f (-u)
          simpa [g, neg_neg] using htend.eventually h
      linarith [hextr (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hfu]
    simpa [g, neg_neg] using strict_min_left (f := g) (y := -y)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (by linarith) hg_cont hg_min hg_extr

private lemma neg_at_min_of_tendsto_zero {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 0))
    (hmin : IsLocalMin f t) (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) : f t < 0 := by
  by_contra hnonneg; push Not at hnonneg
  let y : ℝ := (a + t) / 2
  have hyt : y < t := by dsimp [y]; linarith [ht.1]
  have hy_mem : y ∈ Set.Ioo a b := ⟨by dsimp [y]; linarith [ht.1], by linarith [ht.2]⟩
  have hfy_pos : 0 < f y := hnonneg.trans_lt
    (strict_min_of_isLocalMin_unique_isLocalExtr ht hcont hmin hextr y hy_mem hyt.ne)
  obtain ⟨x₁, hx₁_lt, hx₁_Ioo⟩ := Filter.Eventually.exists
    ((ha.eventually (Iio_mem_nhds hfy_pos)).and (Ioo_mem_nhdsGT hy_mem.1))
  have hsub : Set.Icc x₁ t ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨lt_of_lt_of_le hx₁_Ioo.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩
  have hft_lt : f t < f y :=
    strict_min_of_isLocalMin_unique_isLocalExtr ht hcont hmin hextr y hy_mem hyt.ne
  obtain ⟨M, hM_Ioo, hM_extr, _⟩ :=
    exists_isLocalExtr_between hx₁_Ioo.2 hyt (hcont.mono hsub) hx₁_lt hft_lt
  exact hM_Ioo.2.ne (hextr M (hsub ⟨hM_Ioo.1.le, hM_Ioo.2.le⟩) hM_extr)

private lemma le_on_Ioo_of_tendsto_bounds {f : ℝ → ℝ} {a b t B : ℝ} (ht : t ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 0))
    (hb : Tendsto f (𝓝[<] b) (𝓝 B)) (hB : 0 < B) (hmin : IsLocalMin f t)
    (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t) : ∀ x ∈ Set.Ioo a b, f x ≤ B := by
  have hft_neg : f t < 0 := neg_at_min_of_tendsto_zero ht hcont ha hmin hextr
  intro x hx
  by_contra hgt; push Not at hgt
  obtain ⟨x₁, hx₁_lt, hx₁_Ioo⟩ := Filter.Eventually.exists
    ((ha.eventually (Iio_mem_nhds (hB.trans hgt))).and (Ioo_mem_nhdsGT hx.1))
  obtain ⟨x₂, hx₂_lt, hx₂_Ioo⟩ := Filter.Eventually.exists
    ((hb.eventually (Iio_mem_nhds hgt)).and (Ioo_mem_nhdsLT hx.2))
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨lt_of_lt_of_le hx₁_Ioo.1 hz.1, lt_of_le_of_lt hz.2 hx₂_Ioo.2⟩
  obtain ⟨M, hM_Ioo, hM_extr, hfx_le⟩ :=
    exists_isLocalExtr_between hx₁_Ioo.2 hx₂_Ioo.1 (hcont.mono hsub) hx₁_lt hx₂_lt
  have hMt : M = t := hextr M (hsub ⟨hM_Ioo.1.le, hM_Ioo.2.le⟩) hM_extr
  subst hMt; linarith

private noncomputable def extIcc (φ : ℝ → ℝ → ℝ) (φ_b : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ → ℝ :=
  fun p x ↦ if x = a then 0 else if x = b then φ_b p else φ p x

private lemma continuousOn_extIcc {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ} {a b p : ℝ} (hab : a < b)
    (hcont : ContinuousOn (φ p) (Set.Ioo a b)) (ha : Tendsto (φ p) (𝓝[>] a) (𝓝 0))
    (hb : Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p))) :
    ContinuousOn (extIcc φ φ_b a b p) (Set.Icc a b) := by
  intro x hx
  by_cases hxa : x = a
  · rw [hxa, ContinuousWithinAt]; simp only [extIcc, ↓reduceIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ha ε hε
    refine ⟨min δ (b - a), lt_min hδ_pos (sub_pos.mpr hab), fun y hy hdist ↦ ?_⟩
    by_cases hya : y = a
    · simp [hya, extIcc, hε]
    · have hy_gt : a < y := lt_of_le_of_ne hy.1 (Ne.symm hya)
      have hy_lt : y < b := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)] at hdist
        linarith [min_le_right δ (b - a)]
      simp only [extIcc, hy_gt.ne', hy_lt.ne, ↓reduceIte]
      exact hδ hy_gt (lt_of_lt_of_le hdist (min_le_left _ _))
  · by_cases hxb : x = b
    · rw [hxb, ContinuousWithinAt]; simp only [extIcc, hab.ne', ↓reduceIte]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb ε hε
      refine ⟨min δ (b - a), lt_min hδ_pos (sub_pos.mpr hab), fun y hy hdist ↦ ?_⟩
      by_cases hyb : y = b
      · simp [hyb, extIcc, hab.ne', hε]
      · have hy_lt : y < b := lt_of_le_of_ne hy.2 hyb
        have hy_gt : a < y := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hdist
          linarith [min_le_right δ (b - a)]
        simp only [extIcc, hy_gt.ne', hy_lt.ne, ↓reduceIte]
        exact hδ hy_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    · have hx_Ioo : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
      have hcat : ContinuousAt (φ p) x :=
        (hcont x hx_Ioo).continuousAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2)
      exact (hcat.congr (Eventually.mono (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2) fun y hy ↦ by
        simp [extIcc, hy.1.ne', hy.2.ne])).continuousWithinAt

private lemma continuousOn_sInf_Icc {ψ : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hmono : ∀ x ∈ Set.Icc a b, MonotoneOn (fun p ↦ ψ p x) (Set.Icc c d))
    (hcont_p : ∀ x ∈ Set.Icc a b, ContinuousOn (fun p ↦ ψ p x) (Set.Icc c d))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (ψ p) (Set.Icc a b)) :
    MonotoneOn (fun p ↦ sInf (ψ p '' Set.Icc a b)) (Set.Icc c d) ∧
      ContinuousOn (fun p ↦ sInf (ψ p '' Set.Icc a b)) (Set.Icc c d) := by
  let g : ℝ → ℝ := fun p ↦ sInf (ψ p '' Set.Icc a b)
  have hne_ab : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hg_att : ∀ p ∈ Set.Icc c d, ∃ x₀ ∈ Set.Icc a b, ψ p x₀ = g p := by
    intro p hp
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_ab (hcont_x p hp)
    exact ⟨x₀, hx₀, le_antisymm
      (le_csInf (hne_ab.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
      (csInf_le ⟨ψ p x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x₀, hx₀, rfl⟩)⟩
  have hg_le : ∀ p ∈ Set.Icc c d, ∀ x ∈ Set.Icc a b, g p ≤ ψ p x := fun p hp x hx ↦ by
    obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn hne_ab (hcont_x p hp)
    exact csInf_le ⟨ψ p z₀, by rintro _ ⟨w, hw, rfl⟩; exact hz₀_min hw⟩ ⟨x, hx, rfl⟩
  have hg_mono : MonotoneOn g (Set.Icc c d) := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦
    le_csInf (hne_ab.image _) fun _ ⟨y, hy, heq⟩ ↦
      heq ▸ (hg_le p₁ hp₁ y hy).trans (hmono y hy hp₁ hp₂ hp₁₂)
  refine ⟨hg_mono, fun p₀ hp₀ ↦ ?_⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hg_att p₀ hp₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hcont_p x₀ hx₀ p₀ hp₀) ε hε
  have hupper : ∀ p ∈ Set.Icc c d, dist p p₀ < δ₁ → g p < g p₀ + ε := fun p hp hdist ↦ by
    have hdf := hδ₁ hp hdist; rw [Real.dist_eq, abs_lt] at hdf
    linarith [hg_le p hp x₀ hx₀, hx₀_eq]
  by_cases hpc : p₀ = c
  · exact ⟨δ₁, hδ₁_pos, fun p hp hdist ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hg_mono hp₀ hp (hpc ▸ hp.1)], by linarith [hupper p hp hdist]⟩⟩
  · have hcp₀ : c < p₀ := lt_of_le_of_ne hp₀.1 (Ne.symm hpc)
    have hcov_pt : ∀ x : ℝ, ∃ p_x r_x : ℝ, x ∈ Set.Icc a b → p_x ∈ Set.Icc c d ∧ p_x < p₀ ∧
        0 < r_x ∧ ∀ y ∈ Set.Icc a b, dist y x < r_x → g p₀ - ε < ψ p_x y := by
      intro x; by_cases hx : x ∈ Set.Icc a b
      · obtain ⟨δ_x, hδx_pos, hδx⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp (hcont_p x hx p₀ hp₀) (ε / 2) (half_pos hε)
        let step := min (δ_x / 2) ((p₀ - c) / 2)
        have hstep : 0 < step := lt_min (half_pos hδx_pos) (half_pos (sub_pos.mpr hcp₀))
        let p_x := p₀ - step
        have hmem : p_x ∈ Set.Icc c d :=
          ⟨by linarith [min_le_right (δ_x / 2) ((p₀ - c) / 2)], by linarith [hp₀.2]⟩
        have hlt : p_x < p₀ := by dsimp [p_x]; linarith
        have hdist : dist p_x p₀ < δ_x := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          dsimp [p_x]; linarith [min_le_left (δ_x / 2) ((p₀ - c) / 2)]
        have hdiff := hδx hmem hdist; rw [Real.dist_eq, abs_lt] at hdiff
        have hgt : g p₀ - ε / 2 < ψ p_x x := by linarith [hg_le p₀ hp₀ x hx, hdiff.1]
        obtain ⟨r_x, hrx_pos, hrx⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp (hcont_x p_x hmem x hx) (ε / 2) (half_pos hε)
        exact ⟨p_x, r_x, fun _ ↦ ⟨hmem, hlt, hrx_pos, fun y hy hdy ↦ by
          have hyd := hrx hy hdy; rw [Real.dist_eq, abs_lt] at hyd; linarith [hyd.1]⟩⟩
      · exact ⟨c, 1, fun h ↦ absurd h hx⟩
    choose p_x r_x hpr using hcov_pt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun x _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (hpr x hx).2.2.1))
    let sf := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.left_mem_Icc.mpr hab))
      exact ⟨x, hs_fin.mem_toFinset.mpr hx⟩
    let p_star := sf.sup' hsf_ne p_x
    have hp_star_lt : p_star < p₀ := (Finset.sup'_lt_iff hsf_ne).mpr fun x hx ↦
      (hpr x (hs_sub (hs_fin.mem_toFinset.mp hx))).2.1
    refine ⟨min δ₁ (p₀ - p_star), lt_min hδ₁_pos (sub_pos.mpr hp_star_lt), fun p hp hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, by linarith [hupper p hp (lt_of_lt_of_le hdist (min_le_left _ _))]⟩
    have hds := lt_of_lt_of_le hdist (min_le_right _ _); rw [Real.dist_eq, abs_lt] at hds
    obtain ⟨y_p, hy_mem, hy_eq⟩ := hg_att p hp
    obtain ⟨x, hx_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hy_mem)
    have h1 := (hpr x (hs_sub hx_s)).2.2.2 y_p hy_mem hy_ball
    have h2 := hmono y_p hy_mem (hpr x (hs_sub hx_s)).1 hp
      ((Finset.le_sup' p_x (hs_fin.mem_toFinset.mpr hx_s)).trans (by linarith [hds.1]))
    linarith [hy_eq]

private lemma minimax_ennreal_eq_of_bounds {φ : ℝ → ℝ → ℝ} {a b p₀ d₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioi 0)
    (hle : ∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ d₀)
    (hopt : ∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → d₀ ≤ M) :
    ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo a b, ENNReal.ofReal |φ p x| := by
  refine le_antisymm (le_iInf₂ fun p hp ↦ ?_)
    (iInf₂_le_of_le p₀ hp₀ (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hle x hx)))
  set S : ℝ≥0∞ := ⨆ x ∈ Set.Ioo a b, ENNReal.ofReal |φ p x|
  by_cases htop : S = ⊤
  · simp [htop]
  · have hle_M : ∀ x ∈ Set.Ioo a b, |φ p x| ≤ S.toReal := fun x hx ↦ by
      have h1 : ENNReal.ofReal |φ p x| ≤ ENNReal.ofReal S.toReal := by
        rw [ENNReal.ofReal_toReal htop]
        exact le_iSup₂ (f := fun x (_ : x ∈ Set.Ioo a b) ↦ ENNReal.ofReal |φ p x|) x hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    calc ENNReal.ofReal d₀ ≤ ENNReal.ofReal S.toReal :=
        ENNReal.ofReal_le_ofReal (hopt p hp _ hle_M)
      _ = S := ENNReal.ofReal_toReal htop

private lemma minimax_sInf_sSup_eq_of_bounds {φ : ℝ → ℝ → ℝ} {a b p₀ d₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Ioi 0)
    (hsup : sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = d₀)
    (hopt : ∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → d₀ ≤ M)
    (hbdd : ∀ p ∈ Set.Ioi 0, BddAbove ((fun x ↦ |φ p x|) '' Set.Ioo a b)) :
    d₀ = sInf ((fun p ↦ sSup ((fun x ↦ |φ p x|) '' Set.Ioo a b)) '' Set.Ioi 0) := by
  have hlb : ∀ y ∈ (fun p ↦ sSup ((fun x ↦ |φ p x|) '' Set.Ioo a b)) '' Set.Ioi 0, d₀ ≤ y := by
    rintro _ ⟨p, hp, rfl⟩; exact hopt p hp _ fun x hx ↦ le_csSup (hbdd p hp) ⟨x, hx, rfl⟩
  exact le_antisymm (le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ hlb)
    ((csInf_le ⟨d₀, hlb⟩ ⟨p₀, hp₀, rfl⟩).trans hsup.le)

end Helpers

/-! ### 3. Repaired Malešević–Mihailović minimax theorems -/

section Minimax

private lemma existsUnique_minimax_Icc_of_increasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hstrat : IsIncreasinglyStratified φ (Set.Icc c d) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hc_lt : ∃ x ∈ Set.Ioo a b, φ c x < -φ_b c) (hd_pos : 0 < φ_b d)
    (hd_lt : ∀ x ∈ Set.Ioo a b, -φ_b d < φ d x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      0 < φ_b p₀ ∧ φ p₀ t₀ < 0 ∧ (∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ φ_b p₀) ∧
      sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = φ_b p₀) := by
  have ha_all : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[>] a) (𝓝 0) := fun p hp ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha_c ha_d ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      exact (hstrat x hx).monotoneOn (Set.left_mem_Icc.mpr hcd.le) hp hp.1
    · filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      exact (hstrat x hx).monotoneOn hp (Set.right_mem_Icc.mpr hcd.le) hp.2
  have hmono_b : MonotoneOn φ_b (Set.Icc c d) := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
    refine le_of_tendsto_of_tendsto (hb p₁ hp₁) (hb p₂ hp₂) ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact (hstrat x hx).monotoneOn hp₁ hp₂ hp₁₂
  let ψ := extIcc φ φ_b a b
  have hψ_cont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (ψ p) (Set.Icc a b) :=
    fun p hp ↦ continuousOn_extIcc hab (hcont_x p hp) (ha_all p hp) (hb p hp)
  have hψ_mono_p : ∀ x ∈ Set.Icc a b, MonotoneOn (fun p ↦ ψ p x) (Set.Icc c d) := by
    intro x hx p₁ hp₁ p₂ hp₂ hp₁₂
    by_cases hxa : x = a; · simp [ψ, extIcc, hxa]
    by_cases hxb : x = b; · simp [ψ, extIcc, hab.ne', hxb, hmono_b hp₁ hp₂ hp₁₂]
    have hx_Ioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    simp only [ψ, extIcc, hx_Ioo.1.ne', hx_Ioo.2.ne, ↓reduceIte]
    exact (hstrat x hx_Ioo).monotoneOn hp₁ hp₂ hp₁₂
  have hψ_cont_p : ∀ x ∈ Set.Icc a b, ContinuousOn (fun p ↦ ψ p x) (Set.Icc c d) := by
    intro x hx
    by_cases hxa : x = a; · simpa [ψ, extIcc, hxa] using continuousOn_const
    by_cases hxb : x = b; · simpa [ψ, extIcc, hab.ne', hxb] using hcont_b
    have hx_Ioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    simpa [ψ, extIcc, hx_Ioo.1.ne', hx_Ioo.2.ne] using hcont_p x hx_Ioo
  obtain ⟨_, hg_cont⟩ := continuousOn_sInf_Icc hab.le hψ_mono_p hψ_cont_p hψ_cont_x
  let g : ℝ → ℝ := fun p ↦ sInf (ψ p '' Set.Icc a b)
  let h : ℝ → ℝ := fun p ↦ -g p - φ_b p
  have hh_cont : ContinuousOn h (Set.Icc c d) := hg_cont.neg.sub hcont_b
  have hbdd_ψ : ∀ p ∈ Set.Icc c d, BddBelow (ψ p '' Set.Icc a b) := fun p hp ↦ by
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) (hψ_cont_x p hp)
    exact ⟨ψ p x₀, by rintro _ ⟨y, hy, rfl⟩; exact hx₀ hy⟩
  have hm_eval : ∀ p ∈ Set.Ioo c d, ∀ t ∈ Set.Ioo a b, IsLocalMin (φ p) t →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t) →
      φ p t < 0 ∧ g p = φ p t ∧ -g p = |φ p t| := by
    intro p hp t ht hmin hextr
    have hp_Icc : p ∈ Set.Icc c d := Set.Ioo_subset_Icc_self hp
    have hneg := neg_at_min_of_tendsto_zero ht (hcont_x p hp_Icc) (ha_all p hp_Icc) hmin hextr
    have hle_b : φ p t ≤ φ_b p := ge_of_tendsto (hb p hp_Icc) (by
      filter_upwards [Ioo_mem_nhdsLT hab] with x hx
      by_cases hxt : x = t
      · rw [hxt]
      · exact (strict_min_of_isLocalMin_unique_isLocalExtr ht (hcont_x p hp_Icc) hmin hextr
          x hx hxt).le)
    have hg_eq : g p = φ p t := le_antisymm
      (csInf_le (hbdd_ψ p hp_Icc) ⟨t, Set.Ioo_subset_Icc_self ht,
        by simp [ψ, extIcc, ht.1.ne', ht.2.ne]⟩)
      (le_csInf ((Set.nonempty_Icc.mpr hab.le).image _) (by
        rintro _ ⟨y, hy, rfl⟩
        by_cases hya : y = a; · simp [ψ, extIcc, hya, hneg.le]
        by_cases hyb : y = b; · simp [ψ, extIcc, hab.ne', hyb, hle_b]
        have hy_Ioo : y ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩
        simp only [ψ, extIcc, hy_Ioo.1.ne', hy_Ioo.2.ne, ↓reduceIte]
        by_cases hyt : y = t
        · rw [hyt]
        · exact (strict_min_of_isLocalMin_unique_isLocalExtr ht (hcont_x p hp_Icc) hmin hextr
            y hy_Ioo hyt).le))
    exact ⟨hneg, hg_eq, by rw [hg_eq, abs_of_neg hneg]⟩
  have hh_anti : StrictAntiOn h (Set.Ioo c d) := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
    obtain ⟨t₁, ht₁, hmin₁, hextr₁⟩ := hlextr p₁ hp₁
    obtain ⟨t₂, ht₂, hmin₂, hextr₂⟩ := hlextr p₂ hp₂
    obtain ⟨_, hg₁, _⟩ := hm_eval p₁ hp₁ t₁ ht₁ hmin₁ hextr₁
    obtain ⟨_, hg₂, _⟩ := hm_eval p₂ hp₂ t₂ ht₂ hmin₂ hextr₂
    have hlt_φ := hstrat t₂ ht₂ (Set.Ioo_subset_Icc_self hp₁) (Set.Ioo_subset_Icc_self hp₂) hp₁₂
    have hle_φ : φ p₁ t₁ ≤ φ p₁ t₂ := by
      by_cases h12 : t₁ = t₂
      · rw [h12]
      · exact (strict_min_of_isLocalMin_unique_isLocalExtr ht₁
          (hcont_x p₁ (Set.Ioo_subset_Icc_self hp₁)) hmin₁ hextr₁ t₂ ht₂ (Ne.symm h12)).le
    have hb_le := hmono_b (Set.Ioo_subset_Icc_self hp₁) (Set.Ioo_subset_Icc_self hp₂) hp₁₂.le
    dsimp [h]; linarith
  have hhc_pos : 0 < h c := by
    obtain ⟨x_c, hx_c, hxc_lt⟩ := hc_lt
    have hle_c : g c ≤ φ c x_c := csInf_le (hbdd_ψ c (Set.left_mem_Icc.mpr hcd.le))
      ⟨x_c, Set.Ioo_subset_Icc_self hx_c, by simp [ψ, extIcc, hx_c.1.ne', hx_c.2.ne]⟩
    dsimp [h]; linarith
  have hhd_neg : h d < 0 := by
    obtain ⟨x_d, hx_d, hx_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
      (hψ_cont_x d (Set.right_mem_Icc.mpr hcd.le))
    have hgd_eq : g d = ψ d x_d := le_antisymm
      (csInf_le (hbdd_ψ d (Set.right_mem_Icc.mpr hcd.le)) ⟨x_d, hx_d, rfl⟩)
      (le_csInf ((Set.nonempty_Icc.mpr hab.le).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact hx_min hy))
    have hgd_gt : -φ_b d < g d := by
      rw [hgd_eq]
      by_cases hxa : x_d = a; · simp only [ψ, extIcc, hxa, ↓reduceIte]; linarith
      by_cases hxb : x_d = b; · simp only [ψ, extIcc, hxb, hab.ne', ↓reduceIte]; linarith
      have hx_Ioo : x_d ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hx_d.1 (Ne.symm hxa), lt_of_le_of_ne hx_d.2 hxb⟩
      simpa [ψ, extIcc, hx_Ioo.1.ne', hx_Ioo.2.ne] using hd_lt x_d hx_Ioo
    dsimp [h]; linarith
  obtain ⟨p₀, hp₀_Icc, hp₀_zero⟩ := intermediate_value_Icc' hcd.le hh_cont
    (⟨hhd_neg.le, hhc_pos.le⟩ : (0 : ℝ) ∈ Set.Icc (h d) (h c))
  have hp₀_Ioo : p₀ ∈ Set.Ioo c d :=
    ⟨lt_of_le_of_ne hp₀_Icc.1 fun h' ↦ by subst h'; linarith,
      lt_of_le_of_ne hp₀_Icc.2 fun h' ↦ by subst h'; linarith⟩
  obtain ⟨t₀, ht₀, hmin₀, hextr₀⟩ := hlextr p₀ hp₀_Ioo
  obtain ⟨_, _, hm₀⟩ := hm_eval p₀ hp₀_Ioo t₀ ht₀ hmin₀ hextr₀
  have heq₀ : |φ p₀ t₀| = φ_b p₀ := by dsimp [h] at hp₀_zero; linarith
  refine ⟨⟨p₀, ⟨hp₀_Ioo, t₀, ht₀, hmin₀, hextr₀, heq₀⟩,
      fun p₁ ⟨hp₁, t₁, ht₁, hmin₁, hextr₁, heq₁⟩ ↦ ?_⟩,
    fun p hp t ht hmin hextr heq ↦ ?_⟩
  · obtain ⟨_, _, hm₁⟩ := hm_eval p₁ hp₁ t₁ ht₁ hmin₁ hextr₁
    have hp₁_zero : h p₁ = 0 := by dsimp [h]; linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h10 | h01
    · have := hh_anti hp₁ hp₀_Ioo h10; linarith
    · have := hh_anti hp₀_Ioo hp₁ h01; linarith
  · have hp_Icc : p ∈ Set.Icc c d := Set.Ioo_subset_Icc_self hp
    obtain ⟨hneg_t, _, _⟩ := hm_eval p hp t ht hmin hextr
    have hb_pos : 0 < φ_b p := by rw [← heq, abs_of_neg hneg_t]; linarith
    have hle_all : ∀ x ∈ Set.Ioo a b, |φ p x| ≤ φ_b p := fun x hx ↦ abs_le.mpr ⟨by
      have hmin_le : φ p t ≤ φ p x := by
        by_cases hxt : x = t
        · rw [hxt]
        · exact (strict_min_of_isLocalMin_unique_isLocalExtr ht (hcont_x p hp_Icc) hmin hextr
            x hx hxt).le
      linarith [abs_of_neg hneg_t],
      le_on_Ioo_of_tendsto_bounds ht (hcont_x p hp_Icc) (ha_all p hp_Icc) (hb p hp_Icc)
        hb_pos hmin hextr x hx⟩
    refine ⟨hb_pos, hneg_t, hle_all, le_antisymm (csSup_le ((Set.nonempty_Ioo.mpr hab).image _)
      (by rintro _ ⟨x, hx, rfl⟩; exact hle_all x hx))
      (le_csSup ⟨φ_b p, by rintro _ ⟨x, hx, rfl⟩; exact hle_all x hx⟩ ⟨t, ht, heq⟩)⟩

/-- Repaired Malešević–Mihailović minimax existence, uniqueness on `Set.Ioo c d`, equioscillation
bounds, and global `Set.Ioi 0` optimality for an increasingly stratified family. -/
public theorem existsUnique_minimax_of_increasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hc_lt : ∃ x ∈ Set.Ioo a b, φ c x < -φ_b c) (hd_pos : 0 < φ_b d)
    (hd_lt : ∀ x ∈ Set.Ioo a b, -φ_b d < φ d x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      0 < φ_b p₀ ∧ φ p₀ t₀ < 0 ∧ (∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ φ_b p₀) ∧
      sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = φ_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → φ_b p₀ ≤ M)) := by
  have hsub : Set.Icc c d ⊆ Set.Ioi 0 := fun _ hp ↦ hc.trans_le hp.1
  obtain ⟨huniq, hprop⟩ := existsUnique_minimax_Icc_of_increasinglyStratified hab hcd
    (fun x hx ↦ (hstrat x hx).mono hsub) hcont_x hcont_p ha_c ha_d hb hcont_b hlextr
    hc_lt hd_pos hd_lt
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨hb_pos, hneg₀, hle₀, hsup₀⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  refine ⟨hb_pos, hneg₀, hle₀, hsup₀, fun p hp M hM ↦ ?_⟩
  by_cases hle_p : p ≤ p₀
  · have hmono := (hstrat t₀ ht₀).monotoneOn hp (hsub (Set.Ioo_subset_Icc_self hp₀)) hle_p
    linarith [abs_of_neg hneg₀, neg_le_abs (φ p t₀), hM t₀ ht₀]
  · push Not at hle_p
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx_gt, hx_Ioo⟩ := Filter.Eventually.exists
      (((hb p₀ (Set.Ioo_subset_Icc_self hp₀)).eventually
        (Ioi_mem_nhds (sub_lt_self (φ_b p₀) hε))).and (Ioo_mem_nhdsLT hab))
    have hlt := hstrat x hx_Ioo (hsub (Set.Ioo_subset_Icc_self hp₀)) hp hle_p
    linarith [le_abs_self (φ p x), hM x hx_Ioo]

/-- Repaired Malešević–Mihailović minimax existence, uniqueness on `Set.Ioo c d`, equioscillation
bounds, and global `Set.Ioi 0` optimality for a decreasingly stratified family. -/
public theorem existsUnique_minimax_of_decreasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hd_lt : ∃ x ∈ Set.Ioo a b, φ d x < -φ_b d) (hc_pos : 0 < φ_b c)
    (hc_lt : ∀ x ∈ Set.Ioo a b, -φ_b c < φ c x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      0 < φ_b p₀ ∧ φ p₀ t₀ < 0 ∧ (∀ x ∈ Set.Ioo a b, |φ p₀ x| ≤ φ_b p₀) ∧
      sSup ((fun x ↦ |φ p₀ x|) '' Set.Ioo a b) = φ_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo a b, |φ p x| ≤ M) → φ_b p₀ ≤ M)) := by
  let ψ : ℝ → ℝ → ℝ := fun q x ↦ φ (c + d - q) x
  let ψ_b : ℝ → ℝ := fun q ↦ φ_b (c + d - q)
  have hsub : Set.Icc c d ⊆ Set.Ioi 0 := fun _ hp ↦ hc.trans_le hp.1
  have hmap_Icc : ∀ {q}, q ∈ Set.Icc c d → c + d - q ∈ Set.Icc c d :=
    fun hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hmap_Ioo : ∀ {q}, q ∈ Set.Ioo c d → c + d - q ∈ Set.Ioo c d :=
    fun hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hstrat_ψ : IsIncreasinglyStratified ψ (Set.Icc c d) (Set.Ioo a b) :=
    isDecreasinglyStratified_Icc_iff_increasinglyStratified.mp fun x hx ↦ (hstrat x hx).mono hsub
  have hcont_ref : Continuous (fun q : ℝ ↦ c + d - q) := continuous_const.sub continuous_id
  have hψ_c : ψ c = φ d := by ext x; dsimp [ψ]; congr 1; ring
  have hψ_d : ψ d = φ c := by ext x; dsimp [ψ]; congr 1; ring
  have hψ_bc : ψ_b c = φ_b d := by dsimp [ψ_b]; congr 1; ring
  have hψ_bd : ψ_b d = φ_b c := by dsimp [ψ_b]; congr 1; ring
  obtain ⟨⟨q₀, ⟨hq₀, t₀, ht₀, hmin₀, hextr₀, heq₀⟩, huniq_ψ⟩, hprop_ψ⟩ :=
    existsUnique_minimax_Icc_of_increasinglyStratified hab hcd hstrat_ψ
      (fun q hq ↦ hcont_x _ (hmap_Icc hq))
      (fun x hx ↦ (hcont_p x hx).comp hcont_ref.continuousOn fun _ hq ↦ hmap_Icc hq)
      (hψ_c ▸ ha_d) (hψ_d ▸ ha_c) (fun q hq ↦ hb _ (hmap_Icc hq))
      (hcont_b.comp hcont_ref.continuousOn fun _ hq ↦ hmap_Icc hq)
      (fun q hq ↦ hlextr _ (hmap_Ioo hq)) (by simpa [hψ_c, hψ_bc] using hd_lt)
      (by simpa [hψ_bd] using hc_pos) (by simpa [hψ_d, hψ_bd] using hc_lt)
  refine ⟨⟨c + d - q₀, ⟨hmap_Ioo hq₀, t₀, ht₀, hmin₀, hextr₀, heq₀⟩,
      fun p₁ ⟨hp₁, t₁, ht₁, h⟩ ↦ ?_⟩,
    fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  · have hq₁ : c + d - p₁ = q₀ := huniq_ψ (c + d - p₁) ⟨hmap_Ioo hp₁, t₁, ht₁,
      by have heq_p : c + d - (c + d - p₁) = p₁ := by ring
         simpa [ψ, ψ_b, heq_p] using h⟩
    linarith
  · have heq_p : c + d - (c + d - p₀) = p₀ := by ring
    obtain ⟨hb_pos, hneg₀, hle₀, hsup₀⟩ := hprop_ψ (c + d - p₀) (hmap_Ioo hp₀) t₀ ht₀
      (by simpa [ψ, heq_p] using hmin₀) (by simpa [ψ, heq_p] using hextr₀)
      (by simpa [ψ, ψ_b, heq_p] using heq₀)
    simp only [ψ, heq_p] at hb_pos hneg₀ hle₀ hsup₀
    refine ⟨hb_pos, hneg₀, hle₀, hsup₀, fun p hp M hM ↦ ?_⟩
    by_cases hle_p : p₀ ≤ p
    · have hanti := (hstrat t₀ ht₀).antitoneOn (hsub (Set.Ioo_subset_Icc_self hp₀)) hp hle_p
      linarith [abs_of_neg hneg₀, neg_le_abs (φ p t₀), hM t₀ ht₀]
    · push Not at hle_p
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hx_gt, hx_Ioo⟩ := Filter.Eventually.exists
        (((hb p₀ (Set.Ioo_subset_Icc_self hp₀)).eventually
          (Ioi_mem_nhds (sub_lt_self (φ_b p₀) hε))).and (Ioo_mem_nhdsLT hab))
      have hlt := hstrat x hx_Ioo hp (hsub (Set.Ioo_subset_Icc_self hp₀)) hle_p
      linarith [le_abs_self (φ p x), hM x hx_Ioo]

/-- Unrestricted `ENNReal` `⨅ ⨆` minimax identity for increasingly stratified families without
external `BddAbove` assumptions. -/
public theorem minimax_iInf_iSup_ennreal_of_increasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hc_lt : ∃ x ∈ Set.Ioo a b, φ c x < -φ_b c) (hd_pos : 0 < φ_b d)
    (hd_lt : ∀ x ∈ Set.Ioo a b, -φ_b d < φ d x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      ENNReal.ofReal |φ p₀ t₀| =
        ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo a b, ENNReal.ofReal |φ p x|) := by
  obtain ⟨huniq, hprop⟩ := existsUnique_minimax_of_increasinglyStratified hab hc hcd hstrat
    hcont_x hcont_p ha_c ha_d hb hcont_b hlextr hc_lt hd_pos hd_lt
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨_, _, hle₀, _, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  rw [heq₀]; exact minimax_ennreal_eq_of_bounds (hc.trans hp₀.1) hle₀ hopt

/-- Unrestricted `ENNReal` `⨅ ⨆` minimax identity for decreasingly stratified families without
external `BddAbove` assumptions. -/
public theorem minimax_iInf_iSup_ennreal_of_decreasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hd_lt : ∃ x ∈ Set.Ioo a b, φ d x < -φ_b d) (hc_pos : 0 < φ_b c)
    (hc_lt : ∀ x ∈ Set.Ioo a b, -φ_b c < φ c x) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      ENNReal.ofReal |φ p₀ t₀| =
        ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo a b, ENNReal.ofReal |φ p x|) := by
  obtain ⟨huniq, hprop⟩ := existsUnique_minimax_of_decreasinglyStratified hab hc hcd hstrat
    hcont_x hcont_p ha_c ha_d hb hcont_b hlextr hd_lt hc_pos hc_lt
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨_, _, hle₀, _, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  rw [heq₀]; exact minimax_ennreal_eq_of_bounds (hc.trans hp₀.1) hle₀ hopt

/-- Real `sInf`/`sSup` minimax identity for increasingly stratified families when `|φ p|` is
bounded above on `Set.Ioo a b` for every `p ∈ Set.Ioi 0`. -/
public theorem minimax_sInf_sSup_of_increasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hc_lt : ∃ x ∈ Set.Ioo a b, φ c x < -φ_b c) (hd_pos : 0 < φ_b d)
    (hd_lt : ∀ x ∈ Set.Ioo a b, -φ_b d < φ d x)
    (hbdd : ∀ p ∈ Set.Ioi 0, BddAbove ((fun x ↦ |φ p x|) '' Set.Ioo a b)) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      |φ p₀ t₀| = sInf ((fun p ↦ sSup ((fun x ↦ |φ p x|) '' Set.Ioo a b)) '' Set.Ioi 0)) := by
  obtain ⟨huniq, hprop⟩ := existsUnique_minimax_of_increasinglyStratified hab hc hcd hstrat
    hcont_x hcont_p ha_c ha_d hb hcont_b hlextr hc_lt hd_pos hd_lt
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨_, _, _, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  rw [heq₀]; exact minimax_sInf_sSup_eq_of_bounds (hc.trans hp₀.1) hsup₀ hopt hbdd

/-- Real `sInf`/`sSup` minimax identity for decreasingly stratified families when `|φ p|` is
bounded above on `Set.Ioo a b` for every `p ∈ Set.Ioi 0`. -/
public theorem minimax_sInf_sSup_of_decreasinglyStratified {φ : ℝ → ℝ → ℝ} {φ_b : ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hstrat : IsDecreasinglyStratified φ (Set.Ioi 0) (Set.Ioo a b))
    (hcont_x : ∀ p ∈ Set.Icc c d, ContinuousOn (φ p) (Set.Ioo a b))
    (hcont_p : ∀ x ∈ Set.Ioo a b, ContinuousOn (fun p ↦ φ p x) (Set.Icc c d))
    (ha_c : Tendsto (φ c) (𝓝[>] a) (𝓝 0)) (ha_d : Tendsto (φ d) (𝓝[>] a) (𝓝 0))
    (hb : ∀ p ∈ Set.Icc c d, Tendsto (φ p) (𝓝[<] b) (𝓝 (φ_b p)))
    (hcont_b : ContinuousOn φ_b (Set.Icc c d))
    (hlextr : ∀ p ∈ Set.Ioo c d, ∃ t ∈ Set.Ioo a b,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p) u → u = t)
    (hd_lt : ∃ x ∈ Set.Ioo a b, φ d x < -φ_b d) (hc_pos : 0 < φ_b c)
    (hc_lt : ∀ x ∈ Set.Ioo a b, -φ_b c < φ c x)
    (hbdd : ∀ p ∈ Set.Ioi 0, BddAbove ((fun x ↦ |φ p x|) '' Set.Ioo a b)) :
    (∃! p₀ ∈ Set.Ioo c d, ∃ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ ∧
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) ∧ |φ p₀ t₀| = φ_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo c d, ∀ t₀ ∈ Set.Ioo a b, IsLocalMin (φ p₀) t₀ →
      (∀ u ∈ Set.Ioo a b, IsLocalExtr (φ p₀) u → u = t₀) → |φ p₀ t₀| = φ_b p₀ →
      |φ p₀ t₀| = sInf ((fun p ↦ sSup ((fun x ↦ |φ p x|) '' Set.Ioo a b)) '' Set.Ioi 0)) := by
  obtain ⟨huniq, hprop⟩ := existsUnique_minimax_of_decreasinglyStratified hab hc hcd hstrat
    hcont_x hcont_p ha_c ha_d hb hcont_b hlextr hd_lt hc_pos hc_lt
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨_, _, _, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  rw [heq₀]; exact minimax_sInf_sSup_eq_of_bounds (hc.trans hp₀.1) hsup₀ hopt hbdd

end Minimax

/-! ### 4. Concrete polynomial non-vacuity witness -/

section Witness

private lemma quad_not_isLocalExtr_of_ne {f : ℝ → ℝ} {p t u : ℝ} (hp : 0 < p) (hut : u ≠ t)
    (hquad : ∀ x : ℝ, f x - f t = p * (x - t) ^ 2) : ¬ IsLocalExtr f u := by
  intro hex
  have habs_pos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hut.symm)
  rcases hex with hu_min | hu_max
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hu_min
    let r : ℝ := min (1 / 2) (δ / (2 * |t - u|))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_lt : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z : ℝ := u + r * (t - u)
    have hz_dist : dist z u < δ := by
      rw [Real.dist_eq, show z - u = r * (t - u) by dsimp [z]; ring, abs_mul,
        abs_of_pos hr_pos]
      calc r * |t - u| ≤ (δ / (2 * |t - u|)) * |t - u| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) habs_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have h1 : (z - t) ^ 2 = (1 - r) ^ 2 * (u - t) ^ 2 := by dsimp [z]; ring
    have h2 : (1 - r) ^ 2 < 1 := by nlinarith
    have hle : f u ≤ f z := hδ hz_dist
    have hneg : f z - f u = p * ((1 - r) ^ 2 - 1) * (u - t) ^ 2 := by
      have hz := hquad z; have hu := hquad u; rw [h1] at hz; linarith
    have hpos_sq : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
    have hlt_zero : p * ((1 - r) ^ 2 - 1) * (u - t) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr h2)) hpos_sq
    linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hu_max
    let r : ℝ := δ / (2 * |t - u|)
    have hr_pos : 0 < r := by positivity
    let z : ℝ := u - r * (t - u)
    have hz_dist : dist z u < δ := by
      rw [Real.dist_eq, show z - u = -(r * (t - u)) by dsimp [z]; ring, abs_neg, abs_mul,
        abs_of_pos hr_pos]
      calc r * |t - u| = δ / 2 := by dsimp [r]; field_simp
        _ < δ := half_lt_self hδ_pos
    have h1 : (z - t) ^ 2 = (1 + r) ^ 2 * (u - t) ^ 2 := by dsimp [z]; ring
    have h2 : 1 < (1 + r) ^ 2 := by nlinarith
    have hle : f z ≤ f u := hδ hz_dist
    have hpos : f z - f u = p * ((1 + r) ^ 2 - 1) * (u - t) ^ 2 := by
      have hz := hquad z; have hu := hquad u; rw [h1] at hz; linarith
    have hpos_sq : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
    have hgt_zero : 0 < p * ((1 + r) ^ 2 - 1) * (u - t) ^ 2 :=
      mul_pos (mul_pos hp (sub_pos.mpr h2)) hpos_sq
    linarith

/-- Concrete polynomial non-vacuity witness for
`Real.existsUnique_minimax_of_increasinglyStratified` and
`Real.minimax_iInf_iSup_ennreal_of_increasinglyStratified` on `φ p x = -x + p * x ^ 2` over
`Set.Ioo 0 1` with `c = 1 / 2` and `d = 2`, realizing unique minimax parameter
`p₀ = (1 + √2) / 2`, interior minimum `t₀ = √2 - 1`, and minimax value `d₀ = (√2 - 1) / 2`. -/
theorem stratifiedMinimax_poly_witness :
    let φ : ℝ → ℝ → ℝ := fun p x ↦ -x + p * x ^ 2
    let p₀ : ℝ := (1 + Real.sqrt 2) / 2
    let t₀ : ℝ := Real.sqrt 2 - 1
    let d₀ : ℝ := (Real.sqrt 2 - 1) / 2
    IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) ∧
    p₀ ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsLocalMin (φ p₀) t₀ ∧ (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₀) u → u = t₀) ∧
    |φ p₀ t₀| = d₀ ∧
    (∀ p₁ ∈ Set.Ioo (1 / 2 : ℝ) 2, (∃ t₁ ∈ Set.Ioo 0 1, IsLocalMin (φ p₁) t₁ ∧
      (∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₁) u → u = t₁) ∧ |φ p₁ t₁| = p₁ - 1) → p₁ = p₀) ∧
    ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo 0 1, ENNReal.ofReal |φ p x| := by
  let φ : ℝ → ℝ → ℝ := fun p x ↦ -x + p * x ^ 2
  let φ_b : ℝ → ℝ := fun p ↦ p - 1
  have hcont_fn : ∀ p : ℝ, Continuous (φ p) :=
    fun p ↦ continuous_neg.add (continuous_const.mul (continuous_pow 2))
  have hstrat : IsIncreasinglyStratified φ (Set.Ioi 0) (Set.Ioo 0 1) := by
    rw [isIncreasinglyStratified_iff]
    intro x hx p₁ _ p₂ _
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlextr : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioo 0 1,
      IsLocalMin (φ p) t ∧ ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p) u → u = t := by
    intro p hp
    let t : ℝ := 1 / (2 * p)
    have hp_pos : 0 < p := by linarith [hp.1]
    have ht_mem : t ∈ Set.Ioo 0 1 :=
      ⟨by dsimp [t]; positivity, by dsimp [t]; rw [div_lt_one (by linarith)]; linarith [hp.1]⟩
    have hquad : ∀ x : ℝ, φ p x - φ p t = p * (x - t) ^ 2 := fun x ↦ by
      dsimp [φ, t]; field_simp; ring
    exact ⟨t, ht_mem, Filter.Eventually.of_forall fun x ↦
      by linarith [hquad x, mul_nonneg hp_pos.le (sq_nonneg (x - t))],
      fun u _ hexu ↦ by_contra fun hut ↦ quad_not_isLocalExtr_of_ne hp_pos hut hquad hexu⟩
  obtain ⟨⟨p₀_ex, _, huniq⟩, henn⟩ := minimax_iInf_iSup_ennreal_of_increasinglyStratified
    (φ_b := φ_b) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 2) hstrat (fun p _ ↦ (hcont_fn p).continuousOn)
    (fun _ _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
    (by simpa [φ] using
      ((hcont_fn (1 / 2)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa [φ] using
      ((hcont_fn 2).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (fun p _ ↦ by
      have h1 : φ p 1 = φ_b p := by dsimp [φ, φ_b]; ring
      simpa [h1] using
        ((hcont_fn p).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds)
    (continuous_id.sub continuous_const).continuousOn hlextr
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [φ, φ_b]; norm_num⟩
    (by dsimp [φ, φ_b]; norm_num)
    (fun x _ ↦ by dsimp [φ, φ_b]; nlinarith [sq_nonneg (x - 1 / 4)])
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt_2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let p₀ : ℝ := (1 + Real.sqrt 2) / 2
  let t₀ : ℝ := Real.sqrt 2 - 1
  let d₀ : ℝ := (Real.sqrt 2 - 1) / 2
  have hp₀_mem : p₀ ∈ Set.Ioo (1 / 2 : ℝ) 2 := ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨t₀', _, _, hextr₀'⟩ := hlextr p₀ hp₀_mem
  have ht₀_eq_1div : t₀ = 1 / (2 * p₀) := by
    dsimp [p₀, t₀]; rw [eq_div_iff (by linarith)]; nlinarith [hsq2]
  have hφ_p₀_t₀ : φ p₀ t₀ = -d₀ := by dsimp [φ, p₀, t₀, d₀]; nlinarith [hsq2]
  have hφ_b_p₀ : φ_b p₀ = d₀ := by dsimp [φ_b, p₀, d₀]; ring
  have hquad₀ : ∀ x : ℝ, φ p₀ x - φ p₀ t₀ = p₀ * (x - t₀) ^ 2 := fun x ↦ by
    rw [ht₀_eq_1div]; dsimp [φ]; field_simp [show p₀ ≠ 0 by linarith [hp₀_mem.1]]; ring
  have hmin₀ : IsLocalMin (φ p₀) t₀ := Filter.Eventually.of_forall fun x ↦
    by linarith [hquad₀ x, mul_nonneg (by linarith [hp₀_mem.1] : 0 ≤ p₀) (sq_nonneg (x - t₀))]
  have hextr₀ : ∀ u ∈ Set.Ioo 0 1, IsLocalExtr (φ p₀) u → u = t₀ :=
    fun u hu hex ↦ (hextr₀' u hu hex).trans (hextr₀' t₀ ht₀_mem (Or.inl hmin₀)).symm
  have h_abs : |φ p₀ t₀| = d₀ := by
    rw [hφ_p₀_t₀, abs_of_neg (by dsimp [d₀]; linarith), neg_neg]
  have heq₀ : |φ p₀ t₀| = φ_b p₀ := by rw [h_abs, hφ_b_p₀]
  have hinf_eq := henn p₀ hp₀_mem t₀ ht₀_mem hmin₀ hextr₀ heq₀
  have hp₀_eq : p₀ = p₀_ex := huniq p₀ ⟨hp₀_mem, t₀, ht₀_mem, hmin₀, hextr₀, heq₀⟩
  refine ⟨hstrat, hp₀_mem, ht₀_mem, hmin₀, hextr₀, ?_, ?_, ?_⟩
  · change |φ p₀ t₀| = d₀
    exact h_abs
  · intro p₁ hp₁ ⟨t₁, ht₁, hmin₁, hextr₁, heq₁⟩
    exact (huniq p₁ ⟨hp₁, t₁, ht₁, hmin₁, hextr₁, heq₁⟩).trans hp₀_eq.symm
  · change ENNReal.ofReal d₀ = ⨅ p ∈ Set.Ioi 0, ⨆ x ∈ Set.Ioo 0 1, ENNReal.ofReal |φ p x|
    rw [← h_abs]
    exact hinf_eq

end Witness

end Real
