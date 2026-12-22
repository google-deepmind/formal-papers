/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.ConeExcess
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Metric $C$-Increase, Exact Surjection Bounds, and Lipschitz Perturbation Stability

This module defines metric $C$-increase and its quantitative moduli for set-valued maps in metric
and normed vector spaces, together with exact linear open-covering bounds and additive Lipschitz
perturbation stability:

1. **Metric $C$-increase and exact moduli**: `VariationalAnalysis.IsMetricallyCIncreasingAtWith`,
   `VariationalAnalysis.IsMetricallyCIncreasingAt`, `VariationalAnalysis.exactCIncreaseBound`,
   `VariationalAnalysis.mapCIncreaseInf`, and `VariationalAnalysis.problemCIncreaseInf`.
2. **Additive Lipschitz perturbation stability**:
   `VariationalAnalysis.exactCIncreaseBound_add_ge_of_hausdorffLip`.
3. **Exact linear surjection bound**: `VariationalAnalysis.exactSurjectionBound`, equivalence with
   Banach-space surjectivity (`exactSurjectionBound_pos_iff_surjective`), and the Banach adjoint
   infimum formula (`exactSurjectionBound_eq_iInf_sphere_adjoint`).
4. **Non-vacuity witnesses on $\mathbb{R}$**: exact moduli and positive/negative witnesses.

## Main declarations

- `VariationalAnalysis.IsMetricallyCIncreasingAtWith`,
  `VariationalAnalysis.IsMetricallyCIncreasingAt`, `VariationalAnalysis.exactCIncreaseBound`,
  `VariationalAnalysis.mapCIncreaseInf`, `VariationalAnalysis.problemCIncreaseInf`.
- `VariationalAnalysis.exactCIncreaseBound_add_ge_of_hausdorffLip`.
- `VariationalAnalysis.exactSurjectionBound`,
  `VariationalAnalysis.exactSurjectionBound_pos_iff_surjective`,
  `VariationalAnalysis.exactSurjectionBound_eq_iInf_sphere_adjoint`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal Pointwise Topology

namespace VariationalAnalysis

/-! ### Metric $C$-Increase and Exact Moduli -/

section MetricCIncrease

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Add Y]

/-- A set-valued map `G : X → Set Y` is metrically $C$-increasing at `x₀ : X` with constant
`α > 1` if there exists `δ > 0` such that for all `r ∈ (0, δ]` there exists `u ∈ closedBall x₀ r`
with `closedEnlargement (G u) (α * r) ⊆ closedEnlargement (G x₀ + C) r`. -/
def IsMetricallyCIncreasingAtWith (G : X → Set Y) (C : Set Y) (x₀ : X) (α : ℝ) : Prop :=
  1 < α ∧ ∃ δ > 0, ∀ r ∈ Set.Ioc 0 δ,
    ∃ u ∈ closedBall x₀ r, closedEnlargement (G u) (α * r) ⊆ closedEnlargement (G x₀ + C) r

lemma isMetricallyCIncreasingAtWith_def (G : X → Set Y) (C : Set Y) (x₀ : X) (α : ℝ) :
    IsMetricallyCIncreasingAtWith G C x₀ α = (1 < α ∧ ∃ δ > 0, ∀ r ∈ Set.Ioc 0 δ,
      ∃ u ∈ closedBall x₀ r,
        closedEnlargement (G u) (α * r) ⊆ closedEnlargement (G x₀ + C) r) := by rfl

@[simp, grind =] lemma isMetricallyCIncreasingAtWith_iff {G : X → Set Y} {C : Set Y} {x₀ : X}
    {α : ℝ} : IsMetricallyCIncreasingAtWith G C x₀ α ↔
      1 < α ∧ ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∃ u ∈ closedBall x₀ r,
        closedEnlargement (G u) (α * r) ⊆ closedEnlargement (G x₀ + C) r := by
  simp [IsMetricallyCIncreasingAtWith]

/-- Extracting `1 < α` from `IsMetricallyCIncreasingAtWith`. -/
lemma IsMetricallyCIncreasingAtWith.one_lt {G : X → Set Y} {C : Set Y} {x₀ : X} {α : ℝ}
    (h : IsMetricallyCIncreasingAtWith G C x₀ α) : 1 < α :=
  (isMetricallyCIncreasingAtWith_iff.mp h).1

/-- Decreasing `α` (while keeping `1 < α'`) preserves `IsMetricallyCIncreasingAtWith`. -/
theorem IsMetricallyCIncreasingAtWith.mono {G : X → Set Y} {C : Set Y} {x₀ : X} {α α' : ℝ}
    (h : IsMetricallyCIncreasingAtWith G C x₀ α) (hα' : 1 < α') (hlea : α' ≤ α) :
    IsMetricallyCIncreasingAtWith G C x₀ α' := by
  obtain ⟨_, δ, hδ, H⟩ := isMetricallyCIncreasingAtWith_iff.mp h
  refine isMetricallyCIncreasingAtWith_iff.mpr ⟨hα', δ, hδ, fun r hr0 hrδ ↦ ?_⟩
  obtain ⟨u, hu, hsub⟩ := H r hr0 hrδ
  exact ⟨u, hu, (closedEnlargement_mono_right (G u) (mul_le_mul_of_nonneg_right hlea hr0.le)).trans
    hsub⟩

/-- `G` is metrically $C$-increasing at `x₀` if `IsMetricallyCIncreasingAtWith G C x₀ α` holds
for some `α : ℝ`. -/
def IsMetricallyCIncreasingAt (G : X → Set Y) (C : Set Y) (x₀ : X) : Prop :=
  ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α

lemma isMetricallyCIncreasingAt_def (G : X → Set Y) (C : Set Y) (x₀ : X) :
    IsMetricallyCIncreasingAt G C x₀ = ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α := by rfl

@[simp, grind =] lemma isMetricallyCIncreasingAt_iff {G : X → Set Y} {C : Set Y} {x₀ : X} :
    IsMetricallyCIncreasingAt G C x₀ ↔ ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α := by rfl

/-- Exact modulus of metric $C$-increase of `G` at `x₀`. -/
noncomputable def exactCIncreaseBound (G : X → Set Y) (C : Set Y) (x₀ : X) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α ∧ q = ENNReal.ofReal α}

lemma exactCIncreaseBound_def (G : X → Set Y) (C : Set Y) (x₀ : X) :
    exactCIncreaseBound G C x₀ = sSup {q : ℝ≥0∞ |
      ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α ∧ q = ENNReal.ofReal α} := by rfl

/-- Any witnessing rate `α` gives `ENNReal.ofReal α ≤ exactCIncreaseBound G C x₀`. -/
lemma ofReal_le_exactCIncreaseBound {G : X → Set Y} {C : Set Y} {x₀ : X} {α : ℝ}
    (h : IsMetricallyCIncreasingAtWith G C x₀ α) :
    ENNReal.ofReal α ≤ exactCIncreaseBound G C x₀ := by
  rw [exactCIncreaseBound_def]; exact le_sSup ⟨α, h, rfl⟩

/-- Any `α > 1` strictly below `exactCIncreaseBound G C x₀` witnesses
`IsMetricallyCIncreasingAtWith G C x₀ α`. -/
theorem isMetricallyCIncreasingAtWith_of_lt_exactCIncreaseBound {G : X → Set Y} {C : Set Y}
    {x₀ : X} {α : ℝ} (hα : 1 < α) (hlt : ENNReal.ofReal α < exactCIncreaseBound G C x₀) :
    IsMetricallyCIncreasingAtWith G C x₀ α := by
  rw [exactCIncreaseBound_def] at hlt
  obtain ⟨_, ⟨α', hα', rfl⟩, hq⟩ := lt_sSup_iff.mp hlt
  exact hα'.mono hα ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα'.one_lt)).mp hq).le

/-- `1 < exactCIncreaseBound G C x₀` if and only if `G` is metrically $C$-increasing at `x₀`. -/
theorem one_lt_exactCIncreaseBound_iff {G : X → Set Y} {C : Set Y} {x₀ : X} :
    1 < exactCIncreaseBound G C x₀ ↔ IsMetricallyCIncreasingAt G C x₀ := by
  constructor
  · intro h
    rw [exactCIncreaseBound_def] at h
    obtain ⟨_, ⟨α, hα, rfl⟩, _⟩ := lt_sSup_iff.mp h
    exact isMetricallyCIncreasingAt_iff.mpr ⟨α, hα⟩
  · intro h
    obtain ⟨α, hα⟩ := isMetricallyCIncreasingAt_iff.mp h
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα.one_lt)).mpr hα.one_lt
    exact h1.trans_le (ofReal_le_exactCIncreaseBound hα)

/-- `exactCIncreaseBound G C x₀ = 0` iff `G` is not metrically $C$-increasing at `x₀`. -/
theorem exactCIncreaseBound_eq_zero_iff {G : X → Set Y} {C : Set Y} {x₀ : X} :
    exactCIncreaseBound G C x₀ = 0 ↔ ¬ IsMetricallyCIncreasingAt G C x₀ := by
  refine ⟨fun h0 hinc ↦ ?_, fun hnot ↦ ?_⟩
  · have hgt : (1 : ℝ≥0∞) < exactCIncreaseBound G C x₀ :=
      one_lt_exactCIncreaseBound_iff.mpr hinc
    simp [h0] at hgt
  · rw [exactCIncreaseBound_def, show {q : ℝ≥0∞ |
        ∃ α : ℝ, IsMetricallyCIncreasingAtWith G C x₀ α ∧ q = ENNReal.ofReal α} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ ⟨α, hα, _⟩ ↦
        hnot (isMetricallyCIncreasingAt_iff.mpr ⟨α, hα⟩), sSup_empty, bot_eq_zero]

/-- Infimum of `exactCIncreaseBound G C z` over infeasible points `z : X` (`¬ G z ⊆ C`). -/
noncomputable def mapCIncreaseInf (G : X → Set Y) (C : Set Y) : ℝ≥0∞ :=
  ⨅ z ∈ {z : X | ¬ G z ⊆ C}, exactCIncreaseBound G C z

/-- Unfolding formula for `VariationalAnalysis.mapCIncreaseInf`. -/
lemma mapCIncreaseInf_def (G : X → Set Y) (C : Set Y) :
    mapCIncreaseInf G C = ⨅ z ∈ {z : X | ¬ G z ⊆ C}, exactCIncreaseBound G C z := by rfl

/-- At every infeasible point `z`, `mapCIncreaseInf G C ≤ exactCIncreaseBound G C z`. -/
lemma mapCIncreaseInf_le_exactCIncreaseBound {G : X → Set Y} {C : Set Y} {z : X}
    (hn : ¬ G z ⊆ C) : mapCIncreaseInf G C ≤ exactCIncreaseBound G C z := by
  rw [mapCIncreaseInf_def]; exact iInf₂_le z hn

/-- Lower-bound characterization of `mapCIncreaseInf G C`. -/
lemma le_mapCIncreaseInf_iff {G : X → Set Y} {C : Set Y} {r : ℝ≥0∞} :
    r ≤ mapCIncreaseInf G C ↔ ∀ z : X, ¬ G z ⊆ C → r ≤ exactCIncreaseBound G C z := by
  simp [mapCIncreaseInf_def, le_iInf_iff]

/-- Infimum of `exactCIncreaseBound (F p) C x` over infeasible pairs `(p, x)` where
`¬ F p x ⊆ C`. -/
noncomputable def problemCIncreaseInf {P : Type*} (F : P → X → Set Y) (C : Set Y) : ℝ≥0∞ :=
  ⨅ q ∈ {q : P × X | ¬ F q.1 q.2 ⊆ C}, exactCIncreaseBound (F q.1) C q.2

lemma problemCIncreaseInf_def {P : Type*} (F : P → X → Set Y) (C : Set Y) :
    problemCIncreaseInf F C =
      ⨅ q ∈ {q : P × X | ¬ F q.1 q.2 ⊆ C}, exactCIncreaseBound (F q.1) C q.2 := by rfl

/-- At every infeasible pair `(p, x)`, `problemCIncreaseInf F C ≤ exactCIncreaseBound (F p) C x`. -/
lemma problemCIncreaseInf_le_exactCIncreaseBound {P : Type*} (F : P → X → Set Y) (C : Set Y)
    {p : P} {x : X} (hn : ¬ F p x ⊆ C) :
    problemCIncreaseInf F C ≤ exactCIncreaseBound (F p) C x := by
  rw [problemCIncreaseInf_def]; exact iInf₂_le (p, x) hn

/-- Lower-bound characterization of `problemCIncreaseInf F C`. -/
lemma le_problemCIncreaseInf_iff {P : Type*} {F : P → X → Set Y} {C : Set Y} {r : ℝ≥0∞} :
    r ≤ problemCIncreaseInf F C ↔
      ∀ p : P, ∀ x : X, ¬ F p x ⊆ C → r ≤ exactCIncreaseBound (F p) C x := by
  simp [problemCIncreaseInf_def, le_iInf_iff]

/-- The parametric infimum `problemCIncreaseInf F C` bounds each slice infimum
`mapCIncreaseInf (F p) C` from below. -/
lemma problemCIncreaseInf_le_mapCIncreaseInf {P : Type*} (F : P → X → Set Y) (C : Set Y)
    (p : P) : problemCIncreaseInf F C ≤ mapCIncreaseInf (F p) C :=
  le_mapCIncreaseInf_iff.mpr fun _ hz ↦ problemCIncreaseInf_le_exactCIncreaseBound F C hz

end MetricCIncrease

/-! ### Additive Lipschitz Perturbation Stability -/

section Perturbation

private lemma isMetricallyCIncreasingAtWith_add_of_hausdorffLip
    {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {G H : X → Set Y} {C : Set Y} {x₀ : X} {γ₀ γ₁ ℓ ltilde : ℝ}
    (hG : IsMetricallyCIncreasingAtWith G C x₀ γ₁) (hγ₀₁ : γ₀ < γ₁)
    (hℓ0 : 0 ≤ ℓ) (hℓlt : ℓ < ltilde) (hltilde1 : ltilde < 1)
    (hprod : 1 < (1 - ltilde) * γ₀)
    (hHlip : ∃ δ₀ > 0, ∀ u ∈ closedBall x₀ δ₀,
      eExcess (H u) (H x₀) ≤ ENNReal.ofReal (ℓ * dist u x₀)) :
    IsMetricallyCIncreasingAtWith (fun x ↦ G x + H x) C x₀ ((1 - ltilde) * γ₀) := by
  obtain ⟨_, δ₁, hδ₁, Hstep⟩ := isMetricallyCIncreasingAtWith_iff.mp hG
  obtain ⟨δ₀, hδ₀, Hlip⟩ := hHlip
  refine isMetricallyCIncreasingAtWith_iff.mpr
    ⟨hprod, min δ₀ δ₁, lt_min hδ₀ hδ₁, fun r hr0 hrδ ↦ ?_⟩
  have h1l_pos : 0 < 1 - ltilde := sub_pos.mpr hltilde1
  have h1l_le : 1 - ltilde ≤ 1 := by linarith [hℓ0.trans_lt hℓlt]
  have hγ₀_gt1 : 1 < γ₀ := by
    have hmul : (1 - ltilde) * γ₀ ≤ 1 * γ₀ := mul_le_mul_of_nonneg_right h1l_le (by
      by_contra! hle
      have : (1 - ltilde) * γ₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1l_pos.le hle.le
      linarith)
    linarith
  let s : ℝ := (1 - ltilde) * r
  have hs_pos : 0 < s := mul_pos h1l_pos hr0
  have hs_le_r : s ≤ r := mul_le_of_le_one_left hr0.le h1l_le
  obtain ⟨u, hu_s, hsub_G⟩ := Hstep s hs_pos (hs_le_r.trans (hrδ.trans (min_le_right _ _)))
  refine ⟨u, closedBall_subset_closedBall hs_le_r hu_s, fun y hy_mem ↦ ?_⟩
  have hy := mem_closedEnlargement_iff.mp hy_mem
  have hu_dist : dist u x₀ ≤ s := by simpa [mem_closedBall] using hu_s
  have hexc_H : eExcess (H u) (H x₀) < ENNReal.ofReal (ltilde * r) := by
    have hu_δ₀ : u ∈ closedBall x₀ δ₀ := by
      rw [mem_closedBall]; exact hu_dist.trans (hs_le_r.trans (hrδ.trans (min_le_left _ _)))
    refine (Hlip u hu_δ₀).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (hℓ0.trans_lt hℓlt) hr0)]
    have hlt_prod : ℓ * (1 - ltilde) < ltilde :=
      (mul_le_mul_of_nonneg_left h1l_le hℓ0).trans_lt (by simpa using hℓlt)
    calc
      ℓ * dist u x₀ ≤ ℓ * ((1 - ltilde) * r) := mul_le_mul_of_nonneg_left hu_dist hℓ0
      _ = (ℓ * (1 - ltilde)) * r := (mul_assoc _ _ _).symm
      _ < ltilde * r := mul_lt_mul_of_pos_right hlt_prod hr0
  have hy_lt : infEDist y (G u + H u) < ENNReal.ofReal (γ₁ * s) :=
    hy.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (zero_lt_one.trans (hγ₀_gt1.trans hγ₀₁))
      hs_pos)).mpr (by calc (1 - ltilde) * γ₀ * r = γ₀ * s := by dsimp [s]; ring
        _ < γ₁ * s := mul_lt_mul_of_pos_right hγ₀₁ hs_pos))
  obtain ⟨_, ⟨g, hg, h, hh, rfl⟩, hyp⟩ := infEDist_lt_iff.mp hy_lt
  have hyh_mem : y - h ∈ closedEnlargement (G u) (γ₁ * s) := by
    refine mem_closedEnlargement_iff.mpr
      ⟨mul_nonneg (zero_lt_one.trans (hγ₀_gt1.trans hγ₀₁)).le hs_pos.le,
      (infEDist_le_edist_of_mem hg).trans ?_⟩
    have hed : edist y (g + h) = ENNReal.ofReal ‖y - (g + h)‖ := by rw [edist_dist, dist_eq_norm]
    have hnorm : ‖y - h - g‖ = ‖y - (g + h)‖ := by congr 1; abel
    rw [edist_dist, dist_eq_norm, hnorm, ← hed]; exact hyp.le
  obtain ⟨h₀, hh₀, hhh₀⟩ := infEDist_lt_iff.mp ((infEDist_le_eExcess hh).trans_lt hexc_H)
  refine mem_closedEnlargement_iff.mpr ⟨hr0.le, ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  have hε_pos : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  obtain ⟨_, ⟨g₀, hg₀, c, hc, rfl⟩, hyhq⟩ := infEDist_lt_iff.mp
    ((mem_closedEnlargement_iff.mp (hsub_G hyh_mem)).2.trans_lt
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top hε_pos.ne'))
  calc
    infEDist y ((G x₀ + H x₀) + C)
      ≤ edist y ((g₀ + h₀) + c) :=
        infEDist_le_edist_of_mem ⟨g₀ + h₀, Set.add_mem_add hg₀ hh₀, c, hc, rfl⟩
    _ ≤ edist (y - h) (g₀ + c) + edist h h₀ := by
        simp only [edist_dist, dist_eq_norm]
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          calc ‖y - (g₀ + h₀ + c)‖ = ‖(y - h - (g₀ + c)) + (h - h₀)‖ := by congr 1; abel
            _ ≤ ‖y - h - (g₀ + c)‖ + ‖h - h₀‖ := norm_add_le _ _)
    _ ≤ (ENNReal.ofReal s + ε) + ENNReal.ofReal (ltilde * r) := add_le_add hyhq.le hhh₀.le
    _ = ENNReal.ofReal (s + ltilde * r) + ε := by
        rw [add_assoc, add_comm (ε : ℝ≥0∞), ← add_assoc,
          ← ENNReal.ofReal_add hs_pos.le (mul_pos (hℓ0.trans_lt hℓlt) hr0).le]
    _ = ENNReal.ofReal r + ε := by congr 2; dsimp [s]; ring

/-- **Additive Lipschitz perturbation stability**: if `1 < exactCIncreaseBound G C x₀`,
`0 ≤ ℓ`, `ENNReal.ofReal ℓ < 1 - (exactCIncreaseBound G C x₀)⁻¹`, and `H` is
`ℓ`-Hausdorff-Lipschitz near `x₀`, then
`(1 - ENNReal.ofReal ℓ) * exactCIncreaseBound G C x₀ ≤`
`exactCIncreaseBound (fun x ↦ G x + H x) C x₀`. -/
theorem exactCIncreaseBound_add_ge_of_hausdorffLip
    {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {G H : X → Set Y} {C : Set Y} {x₀ : X} {ℓ : ℝ}
    (hGinc : 1 < exactCIncreaseBound G C x₀) (hℓ0 : 0 ≤ ℓ)
    (hℓlt : ENNReal.ofReal ℓ < 1 - (exactCIncreaseBound G C x₀)⁻¹)
    (hHlip : ∃ δ₀ > 0, ∀ u ∈ closedBall x₀ δ₀,
      eExcess (H u) (H x₀) ≤ ENNReal.ofReal (ℓ * dist u x₀)) :
    (1 - ENNReal.ofReal ℓ) * exactCIncreaseBound G C x₀ ≤
      exactCIncreaseBound (fun x ↦ G x + H x) C x₀ := by
  by_cases htop : exactCIncreaseBound G C x₀ = ⊤
  · rw [htop, ENNReal.inv_top, tsub_zero] at hℓlt
    have hℓ1 : ℓ < 1 := by simpa using hℓlt
    have hmul_top : (1 - ENNReal.ofReal ℓ) * ⊤ = ⊤ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hℓ0]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hℓ1)).ne'
    rw [htop, hmul_top, top_le_iff, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    obtain ⟨M, _, hqM, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
    let ltilde : ℝ := (ℓ + 1) / 2
    have hℓlt' : ℓ < ltilde := by dsimp [ltilde]; linarith
    have hltilde1 : ltilde < 1 := by dsimp [ltilde]; linarith
    have h1ltilde : 0 < 1 - ltilde := sub_pos.mpr hltilde1
    let γ₀ : ℝ := max (2 / (1 - ltilde)) ((M + 1) / (1 - ltilde))
    have hγ₁_gt1 : 1 < γ₀ + 1 := by
      have h1_le : 2 ≤ 2 / (1 - ltilde) :=
        (le_div_iff₀ h1ltilde).mpr (by dsimp [ltilde]; linarith)
      linarith [h1_le.trans (le_max_left (2 / (1 - ltilde)) ((M + 1) / (1 - ltilde)))]
    have hG_wit := isMetricallyCIncreasingAtWith_of_lt_exactCIncreaseBound hγ₁_gt1
      (htop ▸ ENNReal.ofReal_lt_top)
    have hprod : 1 < (1 - ltilde) * γ₀ := by
      have h := mul_le_mul_of_nonneg_left (le_max_left (2 / (1 - ltilde)) ((M + 1) / (1 - ltilde)))
        h1ltilde.le
      rw [mul_div_cancel₀ _ h1ltilde.ne'] at h; linarith
    have hM_le : M ≤ (1 - ltilde) * γ₀ := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (2 / (1 - ltilde)) ((M + 1) / (1 - ltilde)))
        h1ltilde.le
      rw [mul_div_cancel₀ _ h1ltilde.ne'] at h; linarith
    exact hqM.le.trans ((ENNReal.ofReal_le_ofReal hM_le).trans (ofReal_le_exactCIncreaseBound
      (isMetricallyCIncreasingAtWith_add_of_hausdorffLip hG_wit (lt_add_one γ₀) hℓ0
        hℓlt' hltilde1 hprod hHlip)))
  · let M : ℝ≥0∞ := exactCIncreaseBound G C x₀
    let m : ℝ := M.toReal
    have hM_eq : ENNReal.ofReal m = M := ENNReal.ofReal_toReal htop
    have hm_gt1 : 1 < m := by
      have h1_lt : ENNReal.ofReal 1 < M := by simpa using hGinc
      rw [← hM_eq] at h1_lt
      refine (ENNReal.ofReal_lt_ofReal_iff ?_).mp h1_lt
      by_contra! hm0
      rw [ENNReal.ofReal_of_nonpos hm0] at h1_lt
      exact not_lt_bot h1_lt
    have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
    have hsub_eq : 1 - M⁻¹ = ENNReal.ofReal (1 - m⁻¹) := by
      rw [← hM_eq, ← ENNReal.ofReal_inv_of_pos hm_pos, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (inv_nonneg.mpr hm_pos.le)]
    have hℓ_lt_sub : ℓ < 1 - m⁻¹ := by
      rw [hsub_eq] at hℓlt
      exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm_gt1))).mp hℓlt
    have h1l_pos : 0 < 1 - ℓ := by linarith [inv_pos.mpr hm_pos]
    have hprod_gt1 : 1 < (1 - ℓ) * m := calc
      1 = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
      _ < (1 - ℓ) * m := mul_lt_mul_of_pos_right (by linarith) hm_pos
    rw [show (1 - ENNReal.ofReal ℓ) * M = ENNReal.ofReal ((1 - ℓ) * m) by
      rw [← hM_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hℓ0,
        ← ENNReal.ofReal_mul h1l_pos.le]]
    refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    obtain ⟨r, _, hqr, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
    let α₀ : ℝ := max ((1 + (1 - ℓ) * m) / 2) r
    have hα₀_gt1 : 1 < α₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hα₀_lt : α₀ < (1 - ℓ) * m := max_lt (by linarith)
      ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hprod_gt1)).mp hr_lt)
    let γ₀ : ℝ := (α₀ / (1 - ℓ) + m) / 2
    have hdiv_gt1 : 1 < α₀ / (1 - ℓ) := (one_lt_div h1l_pos).mpr (by linarith)
    have hdiv_lt_m : α₀ / (1 - ℓ) < m := (div_lt_iff₀ h1l_pos).mpr (hα₀_lt.trans_eq (mul_comm _ _))
    have hγ₀_gt_div : α₀ / (1 - ℓ) < γ₀ := by dsimp [γ₀]; linarith
    have hγ₀_gt1 : 1 < γ₀ := hdiv_gt1.trans hγ₀_gt_div
    have hγ₀_lt_m : γ₀ < m := by dsimp [γ₀]; linarith
    let γ₁ : ℝ := (γ₀ + m) / 2
    have hγ₁_lt_M : ENNReal.ofReal γ₁ < exactCIncreaseBound G C x₀ := by
      change ENNReal.ofReal γ₁ < M; rw [← hM_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by dsimp [γ₁]; linarith)
    have hγ₀_lt_γ₁ : γ₀ < γ₁ := by dsimp [γ₁]; linarith
    have hG_wit := isMetricallyCIncreasingAtWith_of_lt_exactCIncreaseBound
      (hγ₀_gt1.trans hγ₀_lt_γ₁) hγ₁_lt_M
    let ltilde : ℝ := 1 - α₀ / γ₀
    have hα₀_div_γ₀_lt : α₀ / γ₀ < 1 - ℓ :=
      (div_lt_iff₀ (zero_lt_one.trans hγ₀_gt1)).mpr (calc
        α₀ = (1 - ℓ) * (α₀ / (1 - ℓ)) := (mul_div_cancel₀ α₀ h1l_pos.ne').symm
        _ < (1 - ℓ) * γ₀ := mul_lt_mul_of_pos_left hγ₀_gt_div h1l_pos)
    have hℓ_lt_ltilde : ℓ < ltilde := by dsimp [ltilde]; linarith
    have hltilde1 : ltilde < 1 :=
      sub_lt_self 1 (div_pos (zero_lt_one.trans hα₀_gt1) (zero_lt_one.trans hγ₀_gt1))
    have hprod_eq : (1 - ltilde) * γ₀ = α₀ := by
      dsimp [ltilde]; field_simp [(zero_lt_one.trans hγ₀_gt1).ne']; ring
    have hGH_wit := isMetricallyCIncreasingAtWith_add_of_hausdorffLip hG_wit
      hγ₀_lt_γ₁ hℓ0 hℓ_lt_ltilde hltilde1 (hprod_eq ▸ hα₀_gt1) hHlip
    rw [hprod_eq] at hGH_wit
    exact hqr.le.trans ((ENNReal.ofReal_le_ofReal (le_max_right _ r)).trans
      (ofReal_le_exactCIncreaseBound hGH_wit))

end Perturbation

/-! ### Exact Linear Surjection Bound -/

section SurjectionBound

variable {X Y : Type*}

/-- Exact linear surjection bound `sup {η > 0 | closedBall 0 η ⊆ Λ '' closedBall 0 1}` of a
continuous linear map `Λ : X →L[ℝ] Y`. -/
noncomputable def exactSurjectionBound [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (Λ : X →L[ℝ] Y) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ |
    ∃ η : ℝ, 0 < η ∧ closedBall (0 : Y) η ⊆ Λ '' closedBall (0 : X) 1 ∧ q = ENNReal.ofReal η}

lemma exactSurjectionBound_def [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (Λ : X →L[ℝ] Y) :
    exactSurjectionBound Λ = sSup {q : ℝ≥0∞ |
      ∃ η : ℝ, 0 < η ∧ closedBall (0 : Y) η ⊆ Λ '' closedBall (0 : X) 1 ∧ q = ENNReal.ofReal η} :=
  by rfl

/-- Any witnessing radius `η > 0` with `closedBall 0 η ⊆ Λ '' closedBall 0 1` satisfies
`ENNReal.ofReal η ≤ exactSurjectionBound Λ`. -/
lemma ofReal_le_exactSurjectionBound [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {Λ : X →L[ℝ] Y} {η : ℝ}
    (hη : 0 < η) (hsub : closedBall (0 : Y) η ⊆ Λ '' closedBall (0 : X) 1) :
    ENNReal.ofReal η ≤ exactSurjectionBound Λ := by
  rw [exactSurjectionBound_def]; exact le_sSup ⟨η, hη, hsub, rfl⟩

/-- Every radius strictly below `exactSurjectionBound Λ` satisfies the ball-image inclusion. -/
theorem subset_image_closedBall_of_lt_exactSurjectionBound [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Λ : X →L[ℝ] Y} {η : ℝ} (hlt : ENNReal.ofReal η < exactSurjectionBound Λ) :
    closedBall (0 : Y) η ⊆ Λ '' closedBall (0 : X) 1 := by
  rw [exactSurjectionBound_def] at hlt
  obtain ⟨_, ⟨η', hη', hsub, rfl⟩, hq⟩ := lt_sSup_iff.mp hlt
  exact (closedBall_subset_closedBall ((ENNReal.ofReal_lt_ofReal_iff hη').mp hq).le).trans hsub

/-- Between real Banach spaces, `0 < exactSurjectionBound Λ` if and only if `Λ` is surjective. -/
theorem exactSurjectionBound_pos_iff_surjective [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Λ : X →L[ℝ] Y) : 0 < exactSurjectionBound Λ ↔ Surjective Λ := by
  constructor
  · intro hpos y
    rw [exactSurjectionBound_def] at hpos
    obtain ⟨_, ⟨η, hη, hsub, rfl⟩, _⟩ := lt_sSup_iff.mp hpos
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, map_zero Λ⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy_ball : (η / ‖y‖) • y ∈ closedBall (0 : Y) η := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hy_pos.ne']
      obtain ⟨x, _, hx⟩ := hsub hy_ball
      refine ⟨(‖y‖ / η) • x, ?_⟩
      rw [map_smul, hx, smul_smul, show (‖y‖ / η) * (η / ‖y‖) = 1 by field_simp, one_smul]
  · intro hsurj
    obtain ⟨C, hC, hpre⟩ := Λ.exists_preimage_norm_le hsurj
    have hsub : closedBall (0 : Y) C⁻¹ ⊆ Λ '' closedBall (0 : X) 1 := by
      intro y hy
      rw [mem_closedBall, dist_zero_right] at hy
      obtain ⟨x, rfl, hx⟩ := hpre y
      refine ⟨x, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hx.trans ((mul_le_mul_of_nonneg_left hy hC.le).trans_eq (mul_inv_cancel₀ hC.ne'))
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)).trans_le
      (ofReal_le_exactSurjectionBound (inv_pos.mpr hC) hsub)

private lemma closedBall_subset_closure_image_closedBall [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Λ : X →L[ℝ] Y) {η : ℝ}
    (hη : ∀ yStar : StrongDual ℝ Y, η * ‖yStar‖ ≤ ‖adjointCLM Λ yStar‖) :
    closedBall (0 : Y) η ⊆ closure (Λ '' closedBall (0 : X) 1) := by
  intro y hy
  by_contra hy_not
  have hconv : Convex ℝ (Λ '' closedBall (0 : X) 1) :=
    (convex_closedBall (0 : X) 1).linear_image Λ.toLinearMap
  obtain ⟨yStar, u, hS, hyu⟩ :=
    geometric_hahn_banach_closed_point hconv.closure isClosed_closure hy_not
  have hu0 : 0 ≤ u :=
    (hS 0 (subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero Λ⟩)).le.trans_eq'
      (map_zero yStar)
  have hop : ‖adjointCLM Λ yStar‖ ≤ u := by
    refine ContinuousLinearMap.opNorm_le_bound _ hu0 fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : yStar (Λ (‖x‖⁻¹ • x)) < u := hS _ (subset_closure ⟨‖x‖⁻¹ • x, by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hx_pos.ne'], rfl⟩)
      have h2 : yStar (Λ (-(‖x‖⁻¹ • x))) < u := hS _ (subset_closure ⟨-(‖x‖⁻¹ • x), by
        rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx_pos.ne'], rfl⟩)
      rw [map_neg, map_neg] at h2
      have habs : |yStar (Λ (‖x‖⁻¹ • x))| ≤ u := abs_le.mpr ⟨by linarith, h1.le⟩
      rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)] at habs
      rw [adjointCLM_apply_apply, Real.norm_eq_abs]
      calc
        |yStar (Λ x)| = ‖x‖ * (‖x‖⁻¹ * |yStar (Λ x)|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
        _ ≤ ‖x‖ * u := mul_le_mul_of_nonneg_left habs hx_pos.le
        _ = u * ‖x‖ := mul_comm _ _
  have hy_norm : ‖y‖ ≤ η := by simpa [mem_closedBall, dist_zero_right] using hy
  have hy_upper : yStar y ≤ ‖adjointCLM Λ yStar‖ := calc
    yStar y ≤ |yStar y| := le_abs_self _
    _ ≤ ‖yStar‖ * ‖y‖ := yStar.le_opNorm y
    _ ≤ ‖yStar‖ * η := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg yStar)
    _ = η * ‖yStar‖ := mul_comm _ _
    _ ≤ ‖adjointCLM Λ yStar‖ := hη yStar
  linarith

private lemma closedBall_subset_image_closedBall_of_closure
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : X →L[ℝ] Y) {η η' : ℝ} (hη : 0 < η) (hηη' : η < η')
    (hcl : closedBall (0 : Y) η' ⊆ closure (Λ '' closedBall (0 : X) 1)) :
    closedBall (0 : Y) η ⊆ Λ '' closedBall (0 : X) 1 := by
  have hη'_pos : 0 < η' := hη.trans hηη'
  have hratio_pos : 0 < η / η' := div_pos hη hη'_pos
  have hratio_lt : η / η' < 1 := (div_lt_one hη'_pos).mpr hηη'
  set r : ℝ := (1 - η / η') / 2
  have hr_def : r = (1 - η / η') / 2 := rfl
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hstep : ∀ z : Y, ∃ x : X, ‖x‖ ≤ ‖z‖ / η' ∧ ‖z - Λ x‖ ≤ r * ‖z‖ := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp, by simp⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsz : (η' / ‖z‖) • z ∈ closedBall (0 : Y) η' := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz_pos.ne']
      obtain ⟨_, ⟨u, hu, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hcl hsz) (r * η') (mul_pos hr_pos hη'_pos)
      refine ⟨(‖z‖ / η') • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (by simpa [mem_closedBall, dist_zero_right] using hu)
      · have hdiff : z - Λ ((‖z‖ / η') • u) = (‖z‖ / η') • ((η' / ‖z‖) • z - Λ u) := by
          rw [map_smul, smul_sub, smul_smul, show (‖z‖ / η') * (η' / ‖z‖) = 1 by field_simp,
            one_smul]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        calc
          ‖z‖ / η' * dist ((η' / ‖z‖) • z) (Λ u) ≤ ‖z‖ / η' * (r * η') :=
            mul_le_mul_of_nonneg_left hdist.le (by positivity)
          _ = r * ‖z‖ := by field_simp
  choose g hg_norm hg_err using hstep
  intro y hy
  have hy_norm : ‖y‖ ≤ η := by simpa [mem_closedBall, dist_zero_right] using hy
  let ySeq : ℕ → Y := fun n ↦ Nat.rec y (fun _ w ↦ w - Λ (g w)) n
  let xSeq : ℕ → X := fun n ↦ g (ySeq n)
  have hySeq_succ (n : ℕ) : ySeq (n + 1) = ySeq n - Λ (xSeq n) := rfl
  have hy_bound (n : ℕ) : ‖ySeq n‖ ≤ r ^ n * ‖y‖ := by
    induction n with
    | zero => simp [ySeq]
    | succ n ih =>
      rw [hySeq_succ, pow_succ', mul_assoc]
      exact (hg_err (ySeq n)).trans (mul_le_mul_of_nonneg_left ih hr_pos.le)
  have hx_bound (n : ℕ) : ‖xSeq n‖ ≤ r ^ n * (η / η') := calc
    ‖xSeq n‖ ≤ ‖ySeq n‖ / η' := hg_norm (ySeq n)
    _ ≤ (r ^ n * ‖y‖) / η' := div_le_div_of_nonneg_right (hy_bound n) hη'_pos.le
    _ ≤ (r ^ n * η) / η' := by gcongr
    _ = r ^ n * (η / η') := by ring
  have hsum_bound : Summable (fun n ↦ r ^ n * (η / η')) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_right (η / η')
  have hsum_norm : Summable (fun n ↦ ‖xSeq n‖) :=
    .of_nonneg_of_le (fun n ↦ norm_nonneg _) hx_bound hsum_bound
  have hsum_x : Summable xSeq := hsum_norm.of_norm
  refine ⟨∑' n, xSeq n, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    calc
      ‖∑' n, xSeq n‖ ≤ ∑' n, ‖xSeq n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n, r ^ n * (η / η') := hsum_norm.tsum_le_tsum hx_bound hsum_bound
      _ = (∑' n, r ^ n) * (η / η') := tsum_mul_right
      _ = (1 - r)⁻¹ * (η / η') := by rw [tsum_geometric_of_lt_one hr_pos.le hr_lt]
      _ ≤ 1 := by rw [inv_mul_le_iff₀ h1r_pos, mul_one]; linarith [hr_def, hratio_lt]
  · have hlim1 : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Λ (xSeq i)) atTop (𝓝 (Λ (∑' n, xSeq n))) :=
      by simpa only [Function.comp_def, map_sum] using
        (Λ.continuous.tendsto _).comp hsum_x.hasSum.tendsto_sum_nat
    have hsum_eq (n : ℕ) : ∑ i ∈ Finset.range n, Λ (xSeq i) = y - ySeq n := by
      induction n with
      | zero => simp [ySeq]
      | succ n ih => rw [Finset.sum_range_succ, ih, hySeq_succ]; abel
    simp_rw [hsum_eq] at hlim1
    have hlim_ySeq : Tendsto ySeq atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hy_bound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const ‖y‖
    have hlim2 : Tendsto (fun n ↦ y - ySeq n) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.sub hlim_ySeq
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Banach dual characterization of the exact surjection bound**: for any continuous linear
operator `Λ : X →L[ℝ] Y` from a real Banach space `X` to a real normed space `Y`,
`exactSurjectionBound Λ = ⨅ yStar ∈ Metric.sphere 0 1, ENNReal.ofReal ‖adjointCLM Λ yStar‖`. -/
theorem exactSurjectionBound_eq_iInf_sphere_adjoint
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Λ : X →L[ℝ] Y) :
    exactSurjectionBound Λ =
      ⨅ yStar ∈ sphere (0 : StrongDual ℝ Y) 1, ENNReal.ofReal ‖adjointCLM Λ yStar‖ := by
  refine le_antisymm ?_ ?_
  · rw [exactSurjectionBound_def]
    refine sSup_le ?_
    rintro q ⟨η, hη, hsub, rfl⟩
    refine le_iInf₂ fun yStar hyStar ↦ ENNReal.ofReal_le_ofReal ?_
    have hy_norm : ‖yStar‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hyStar
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases le_or_gt c 0 with hc0 | hc0
    · exact hc0.trans (norm_nonneg _)
    · have hcη : c / η < 1 := (div_lt_one hη).mpr hc
      obtain ⟨u, hu⟩ : ∃ u : Y, c / η * ‖u‖ < ‖yStar u‖ := by
        by_contra hnot
        push Not at hnot
        have hle := yStar.opNorm_le_bound (div_nonneg hc0.le hη.le) (fun u ↦ by
          simpa only [mul_comm] using hnot u)
        linarith
      have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hy_ball : (η / ‖u‖) • u ∈ closedBall (0 : Y) η := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hu_pos.ne']
      obtain ⟨x, hx, hΛx⟩ := hsub hy_ball
      have hx_norm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
      have hcalc : c < ‖adjointCLM Λ yStar‖ := calc
        c = (η / ‖u‖) * (c / η * ‖u‖) := by field_simp
        _ < (η / ‖u‖) * ‖yStar u‖ := mul_lt_mul_of_pos_left hu (div_pos hη hu_pos)
        _ = ‖yStar (Λ x)‖ := by
          rw [hΛx, map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hη.le hu_pos.le)]
        _ ≤ ‖adjointCLM Λ yStar‖ * ‖x‖ := (adjointCLM Λ yStar).le_opNorm x
        _ ≤ ‖adjointCLM Λ yStar‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = ‖adjointCLM Λ yStar‖ := mul_one _
      exact hcalc.le
  · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    obtain ⟨η', _, hq_lt, hη'_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
    have hη'_real : 0 < η' := ENNReal.ofReal_pos.mp (bot_le.trans_lt hq_lt)
    have hdual : ∀ yStar : StrongDual ℝ Y, η' * ‖yStar‖ ≤ ‖adjointCLM Λ yStar‖ := by
      intro yStar
      rcases eq_or_ne yStar 0 with rfl | hy0
      · simp
      · have hy_pos : 0 < ‖yStar‖ := norm_pos_iff.mpr hy0
        have hs : (‖yStar‖⁻¹ • yStar) ∈ sphere (0 : StrongDual ℝ Y) 1 := by
          simp [norm_smul, hy_pos.ne']
        have hlt_iInf := hη'_lt.trans_le (iInf₂_le _ hs)
        have hlt_norm : η' < ‖adjointCLM Λ (‖yStar‖⁻¹ • yStar)‖ := by
          by_contra hle
          exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt (by simpa using hlt_iInf)
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          lt_inv_mul_iff₀ hy_pos] at hlt_norm
        rw [mul_comm]
        exact hlt_norm.le
    rcases eq_or_ne q 0 with rfl | hq0
    · exact bot_le
    · have hq_top : q ≠ ⊤ := (hq_lt.trans ENNReal.ofReal_lt_top).ne
      have hη_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      have hηη' : q.toReal < η' :=
        (ENNReal.ofReal_lt_ofReal_iff hη'_real).mp (by rwa [ENNReal.ofReal_toReal hq_top])
      have hsub := closedBall_subset_image_closedBall_of_closure Λ hη_pos hηη'
        (closedBall_subset_closure_image_closedBall Λ hdual)
      simpa [ENNReal.ofReal_toReal hq_top] using ofReal_le_exactSurjectionBound hη_pos hsub

end SurjectionBound

/-! ### Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma infEDist_Ici_real (y a : ℝ) : infEDist y (Ici a) = ENNReal.ofReal (a - y) := by
  refine le_antisymm ?_ ?_
  · rcases le_total a y with hay | hya
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hay), infEDist_zero_of_mem hay]
    · exact (infEDist_le_edist_of_mem (le_rfl : a ∈ Ici a)).trans_eq
        (by rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hya), neg_sub])
  · refine le_infEDist.mpr fun z hz ↦ ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right hz y).trans
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)))

private lemma closedEnlargement_Ici_real (a r : ℝ) (hr : 0 ≤ r) :
    closedEnlargement (Ici a) r = Ici (a - r) := by
  ext y
  simp only [mem_closedEnlargement_iff, infEDist_Ici_real, mem_Ici, hr, true_and]
  rw [ENNReal.ofReal_le_ofReal_iff hr]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma Ici_add_Ici_zero_real (a : ℝ) : Ici a + Ici (0 : ℝ) = Ici a := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨a, le_rfl, z - a, sub_nonneg.mpr hz, by ring⟩⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact le_add_of_le_of_nonneg hx hy

/-- Positive metric $C$-increase witness: `x ↦ [p - x, ∞)` is metrically `[0, ∞)`-increasing at
every `x₀` with constant `2`. -/
theorem isMetricallyCIncreasingAtWith_Ici_sub_real (p x₀ : ℝ) :
    IsMetricallyCIncreasingAtWith (fun x : ℝ ↦ Ici (p - x)) (Ici (0 : ℝ)) x₀ 2 := by
  rw [isMetricallyCIncreasingAtWith_iff]
  refine ⟨by norm_num, 1, zero_lt_one, fun r hr0 _ ↦ ⟨x₀ - r, ?_, ?_⟩⟩
  · rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr0]
  · rw [Ici_add_Ici_zero_real, closedEnlargement_Ici_real _ _ (by positivity),
      closedEnlargement_Ici_real _ _ hr0.le]
    intro y hy; rw [mem_Ici] at hy ⊢; linarith

/-- Exact computation: `exactCIncreaseBound (fun x ↦ Ici (p - x)) (Ici 0) x₀ = 2`. -/
theorem exactCIncreaseBound_Ici_sub_real (p x₀ : ℝ) :
    exactCIncreaseBound (fun x : ℝ ↦ Ici (p - x)) (Ici (0 : ℝ)) x₀ = 2 := by
  refine le_antisymm ?_ ?_
  · rw [exactCIncreaseBound_def]
    refine sSup_le ?_
    rintro q ⟨α, hα, rfl⟩
    by_contra! hgt
    have hα2 : 2 < α := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2] at hgt
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα.one_lt)).mp hgt
    obtain ⟨_, δ, hδ, H⟩ := isMetricallyCIncreasingAtWith_iff.mp hα
    obtain ⟨u, hu, hsub⟩ := H δ hδ le_rfl
    rw [Ici_add_Ici_zero_real, closedEnlargement_Ici_real _ _ (by positivity),
      closedEnlargement_Ici_real _ _ hδ.le] at hsub
    have hu_ge : x₀ - δ ≤ u := by
      rw [mem_closedBall, Real.dist_eq] at hu; linarith [(abs_le.mp hu).1]
    have hmem : p - u - α * δ ∈ Ici (p - x₀ - δ) := hsub (le_rfl : p - u - α * δ ∈ Ici _)
    rw [mem_Ici] at hmem; nlinarith
  · simpa using ofReal_le_exactCIncreaseBound (isMetricallyCIncreasingAtWith_Ici_sub_real p x₀)

/-- Lower bound witness: `2 ≤ exactCIncreaseBound (fun x ↦ Ici (p - x)) (Ici 0) x₀`. -/
theorem two_le_exactCIncreaseBound_Ici_sub_real (p x₀ : ℝ) :
    2 ≤ exactCIncreaseBound (fun x : ℝ ↦ Ici (p - x)) (Ici (0 : ℝ)) x₀ :=
  (exactCIncreaseBound_Ici_sub_real p x₀).symm.le

/-- Exact problem infimum witness on `ℝ`:
`problemCIncreaseInf (fun p x ↦ Ici (p - x)) (Ici 0) = 2`. -/
theorem problemCIncreaseInf_Ici_sub_real :
    problemCIncreaseInf (fun p x : ℝ ↦ Ici (p - x)) (Ici (0 : ℝ)) = 2 := by
  refine le_antisymm ?_ ?_
  · have hn : ¬ Ici ((0 : ℝ) - 1) ⊆ Ici (0 : ℝ) := by
      intro h; have := h (le_rfl : (0 : ℝ) - 1 ∈ Ici _); rw [mem_Ici] at this; linarith
    exact (problemCIncreaseInf_le_exactCIncreaseBound (fun p x : ℝ ↦ Ici (p - x))
      (Ici (0 : ℝ)) hn).trans_eq (exactCIncreaseBound_Ici_sub_real 0 1)
  · rw [le_problemCIncreaseInf_iff]
    intro p x _; exact two_le_exactCIncreaseBound_Ici_sub_real p x

/-- Negative witness for `IsMetricallyCIncreasingAt`: a constant singleton map fails metric
$C$-increase for `C = [0, ∞)` on `ℝ`. -/
theorem not_isMetricallyCIncreasingAt_const_real (y₀ x₀ : ℝ) :
    ¬ IsMetricallyCIncreasingAt (fun _ : ℝ ↦ ({y₀} : Set ℝ)) (Ici (0 : ℝ)) x₀ := by
  intro hinc
  obtain ⟨α, hα⟩ := isMetricallyCIncreasingAt_iff.mp hinc
  obtain ⟨hα1, δ, hδ, H⟩ := isMetricallyCIncreasingAtWith_iff.mp hα
  obtain ⟨_, _, hsub⟩ := H δ hδ le_rfl
  have hadd : ({y₀} : Set ℝ) + Ici (0 : ℝ) = Ici y₀ := by
    ext z; simp only [Set.singleton_add, Set.image_add_left, Set.mem_preimage, mem_Ici]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hadd, closedEnlargement_Ici_real _ _ hδ.le, closedEnlargement_singleton] at hsub
  have hmem : y₀ - α * δ ∈ Ici (y₀ - δ) := hsub (by
    rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos (mul_pos (zero_lt_one.trans hα1) hδ)])
  rw [mem_Ici] at hmem; nlinarith

/-- Concrete evaluation of `exactSurjectionBound` on `ContinuousLinearMap.id ℝ ℝ`. -/
theorem exactSurjectionBound_id_real :
    exactSurjectionBound (ContinuousLinearMap.id ℝ ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [exactSurjectionBound_def]
    refine sSup_le ?_
    rintro q ⟨η, hη, hsub, rfl⟩
    have hmem : η ∈ closedBall (0 : ℝ) η := by
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hη.le]
    obtain ⟨x, hx, rfl⟩ := hsub hmem
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    simpa using ENNReal.ofReal_le_ofReal ((le_abs_self x).trans hx)
  · have hsub : closedBall (0 : ℝ) 1 ⊆
        (ContinuousLinearMap.id ℝ ℝ) '' closedBall (0 : ℝ) 1 := fun y hy ↦ ⟨y, hy, rfl⟩
    simpa using ofReal_le_exactSurjectionBound zero_lt_one hsub

/-- Concrete evaluation of `exactSurjectionBound` on the zero operator `0 : ℝ →L[ℝ] ℝ`. -/
theorem exactSurjectionBound_zero_real :
    exactSurjectionBound (0 : ℝ →L[ℝ] ℝ) = 0 := by
  rw [← nonpos_iff_eq_zero, exactSurjectionBound_def]
  refine sSup_le ?_
  rintro q ⟨η, hη, hsub, rfl⟩
  have hmem : η ∈ (0 : ℝ →L[ℝ] ℝ) '' closedBall (0 : ℝ) 1 := hsub (by
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hη.le])
  obtain ⟨_, _, h0⟩ := hmem
  simp at h0
  linarith

end Witnesses

end VariationalAnalysis
