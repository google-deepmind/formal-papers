module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted Logarithmic Water-Filling and Separable Convex Resource Allocation

Separable constrained resource allocation over finite index sets `s : Finset ι`:

1. **Weighted Logarithmic Water-Filling**:
   - `Optimization.waterLevelTotal` and `Optimization.waterfillingAlloc`: closed-form water-filling
     response `max 0 (w k / lam - 1 / g k)` with nonnegativity and sum identities.
   - `Optimization.existsUnique_waterLevel`: existence and uniqueness of a positive water level
     `lam > 0` meeting a positive total budget `P > 0` when weights `w` and channel gains `g` are
     strictly positive on nonempty `s`.
   - `Optimization.isMaxOn_waterfillingAlloc_log`, `Optimization.isMaxOn_waterfillingAlloc_logb`,
     `Optimization.eq_on_of_isMaxOn_waterfillingAlloc`, and
     `Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb`: global optimality and uniqueness on `s`
     for natural and base-2 logarithmic sum-rate utilities over the simplex/budget cap.
2. **Separable Linear-Over-Quadratic Resource Allocation**:
   - `Optimization.quadResourceMultiplier`, `Optimization.quadResourceAlloc`, and
     `Optimization.IsQuadResourceKKT`: closed-form dual multiplier, primal allocation, and
     Karush–Kuhn–Tucker optimality conditions for maximizing `∑ k ∈ s, b k * y k` subject to
     `0 ≤ y k` and `∑ k ∈ s, a k * y k ^ 2 ≤ P`.
   - `Optimization.isQuadResourceMax_iff_kkt` and `Optimization.existsUnique_quadResourceMax`:
     necessary and sufficient KKT characterization together with unique closed-form multiplier and
     unique-on-`s` global maximizer.
3. **Separable Linear Objective under Strictly Convex Resource Cost**:
   - `Optimization.existsUnique_strictConvexResourceMax_kkt`: unique dual multiplier `nu > 0` and
     unique-on-`s` KKT complementarity allocation maximizing `∑ k ∈ s, y k` subject to `0 ≤ y k`
     and `∑ k ∈ s, φ k (y k) ≤ P` for differentiable costs `φ k` with strictly increasing
     nonnegative derivatives `φ' k` on `[0, ∞)` and coercive growth.
   - `Optimization.existsUnique_strictConvexResourceMax_of_const_deriv_zero` and
     `Optimization.existsUnique_strictConvexResourceMax`: strict interior positivity
     `0 < x k ∧ nu * φ' k (x k) = 1` across all `k ∈ s` when `φ' k 0` is constant across `s` and, in
     particular, when `φ' k 0 = 0`.
4. **Concrete `Fin 2` Witnesses**:
   - `Optimization.exists_waterfilling_witness_fin2`,
     `Optimization.exists_quadResource_witness_fin2`,
     `Optimization.exists_strictConvexResource_witness_fin2`, and
     `Optimization.exists_strictConvexResource_boundary_witness_fin2`.

## Main declarations

- `Optimization.waterLevelTotal`, `Optimization.waterLevelTotal_def`,
  `Optimization.waterLevelTotal_empty`, `Optimization.waterfillingAlloc`,
  `Optimization.waterfillingAlloc_def`, `Optimization.waterfillingAlloc_apply`,
  `Optimization.waterfillingAlloc_nonneg`, `Optimization.sum_waterfillingAlloc`,
  `Optimization.waterfillingAlloc_mem_feasible`, `Optimization.existsUnique_waterLevel`,
  `Optimization.isMaxOn_waterfillingAlloc_log`,
  `Optimization.eq_on_of_isMaxOn_waterfillingAlloc`, `Optimization.isMaxOn_waterfillingAlloc_logb`,
  `Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb`.
- `Optimization.quadResourceMultiplier`, `Optimization.quadResourceMultiplier_def`,
  `Optimization.quadResourceMultiplier_empty`, `Optimization.quadResourceAlloc`,
  `Optimization.quadResourceAlloc_def`, `Optimization.quadResourceAlloc_apply`,
  `Optimization.IsQuadResourceKKT`, `Optimization.isQuadResourceKKT_def`,
  `Optimization.isQuadResourceKKT_iff`, `Optimization.quadResourceMultiplier_pos`,
  `Optimization.sum_mul_quadResourceAlloc_sq`, `Optimization.isQuadResourceKKT_quadResourceAlloc`,
  `Optimization.isQuadResourceMax_iff_kkt`, `Optimization.existsUnique_quadResourceMax`.
- `Optimization.existsUnique_strictConvexResourceMax_kkt`,
  `Optimization.existsUnique_strictConvexResourceMax_of_const_deriv_zero`,
  `Optimization.existsUnique_strictConvexResourceMax`.
- `Optimization.exists_waterfilling_witness_fin2`, `Optimization.exists_quadResource_witness_fin2`,
  `Optimization.exists_strictConvexResource_witness_fin2`,
  `Optimization.exists_strictConvexResource_boundary_witness_fin2`.

## References

* Cheol Jeong, Chang-Jae Chun, Won-Yong Shin, Il-Min Kim, *Transport Capacity Optimization for
  Resource Allocation in Tera-IoT Networks*, arXiv:2201.12548 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

/-! ### Weighted Logarithmic Water-Filling -/

section WeightedWaterfilling

variable {ι : Type*}

/-- Total allocated budget `∑ k ∈ s, max 0 (w k / lam - 1 / g k)` at water level `lam`. -/
noncomputable def waterLevelTotal (w g : ι → ℝ) (s : Finset ι) (lam : ℝ) : ℝ :=
  ∑ k ∈ s, max 0 (w k / lam - 1 / g k)

lemma waterLevelTotal_def (w g : ι → ℝ) (s : Finset ι) (lam : ℝ) :
    waterLevelTotal w g s lam = ∑ k ∈ s, max 0 (w k / lam - 1 / g k) := rfl

@[simp, grind =]
lemma waterLevelTotal_empty (w g : ι → ℝ) (lam : ℝ) :
    waterLevelTotal w g ∅ lam = 0 := by simp [waterLevelTotal_def]

/-- Coordinatewise weighted water-filling allocation `max 0 (w k / lam - 1 / g k)`. -/
noncomputable def waterfillingAlloc (w g : ι → ℝ) (lam : ℝ) (k : ι) : ℝ :=
  max 0 (w k / lam - 1 / g k)

lemma waterfillingAlloc_def (w g : ι → ℝ) (lam : ℝ) :
    waterfillingAlloc w g lam = fun k ↦ max 0 (w k / lam - 1 / g k) := rfl

@[simp, grind =]
lemma waterfillingAlloc_apply (w g : ι → ℝ) (lam : ℝ) (k : ι) :
    waterfillingAlloc w g lam k = max 0 (w k / lam - 1 / g k) := rfl

/-- Every coordinate of `Optimization.waterfillingAlloc` is nonnegative. -/
theorem waterfillingAlloc_nonneg (w g : ι → ℝ) (lam : ℝ) (k : ι) :
    0 ≤ waterfillingAlloc w g lam k :=
  le_max_left _ _

/-- Summing `Optimization.waterfillingAlloc` over `s` recovers `Optimization.waterLevelTotal`. -/
theorem sum_waterfillingAlloc (w g : ι → ℝ) (s : Finset ι) (lam : ℝ) :
    ∑ k ∈ s, waterfillingAlloc w g lam k = waterLevelTotal w g s lam := rfl

/-- When `waterLevelTotal w g s lam = P`, `waterfillingAlloc w g lam` belongs to the budget-capped
nonnegative orthant `{p | (∀ k ∈ s, 0 ≤ p k) ∧ ∑ k ∈ s, p k ≤ P}`. -/
theorem waterfillingAlloc_mem_feasible (w g : ι → ℝ) {s : Finset ι} {P lam : ℝ}
    (htot : waterLevelTotal w g s lam = P) :
    waterfillingAlloc w g lam ∈ {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k) ∧ ∑ k ∈ s, p k ≤ P} :=
  ⟨fun k _ ↦ waterfillingAlloc_nonneg w g lam k, by rw [sum_waterfillingAlloc, htot]⟩

private lemma continuousOn_waterLevelTotal {w g : ι → ℝ} {s : Finset ι} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (waterLevelTotal w g s) (Icc a b) := by
  refine continuousOn_finsetSum s fun k _ ↦
    (continuous_const.max continuous_id).comp_continuousOn ?_
  exact (continuousOn_const.div continuousOn_id
    fun x (hx : x ∈ Icc a b) ↦ (lt_of_lt_of_le ha hx.1).ne').sub continuousOn_const

private lemma waterLevelTotal_strictAnti_of_pos {w g : ι → ℝ} {s : Finset ι}
    (hw : ∀ k ∈ s, 0 < w k) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hpos : 0 < waterLevelTotal w g s lam₂) :
    waterLevelTotal w g s lam₂ < waterLevelTotal w g s lam₁ := by
  have hex : ∃ k ∈ s, 0 < max 0 (w k / lam₂ - 1 / g k) := by
    by_contra hno
    push Not at hno
    have hle0 : waterLevelTotal w g s lam₂ ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨k₁, hk₁, hk₁_pos⟩ := hex
  have hk₁_sub : 0 < w k₁ / lam₂ - 1 / g k₁ := by
    rcases le_total 0 (w k₁ / lam₂ - 1 / g k₁) with hle | hge
    · rwa [max_eq_right hle] at hk₁_pos
    · rw [max_eq_left hge] at hk₁_pos
      exact absurd hk₁_pos (lt_irrefl 0)
  have hk₁_lt : max 0 (w k₁ / lam₂ - 1 / g k₁) < max 0 (w k₁ / lam₁ - 1 / g k₁) := by
    have hdiv_lt : w k₁ / lam₂ < w k₁ / lam₁ :=
      div_lt_div_of_pos_left (hw k₁ hk₁) hlam₁ hlt
    rw [max_eq_right hk₁_sub.le]
    exact lt_of_lt_of_le (sub_lt_sub_right hdiv_lt _) (le_max_right _ _)
  rw [waterLevelTotal_def, waterLevelTotal_def]
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₁, hk₁, hk₁_lt⟩
  exact max_le_max_left _
    (sub_le_sub_right (div_le_div_of_nonneg_left (hw k hk).le hlam₁ hlt.le) _)

/-- Existence and uniqueness of a positive water level `lam > 0` satisfying
`waterLevelTotal w g s lam = P` for nonempty `s`, positive weights `w`, positive gains `g`, and
positive total budget `P`. -/
theorem existsUnique_waterLevel {w g : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hP : 0 < P) :
    ∃! lam : ℝ, 0 < lam ∧ waterLevelTotal w g s lam = P := by
  let lam₁ : ℝ := s.sup' hs fun k ↦ w k * g k
  obtain ⟨k₀, hk₀⟩ := hs
  have hlam₁_pos : 0 < lam₁ :=
    lt_of_lt_of_le (mul_pos (hw k₀ hk₀) (hg k₀ hk₀)) (Finset.le_sup' (fun k ↦ w k * g k) hk₀)
  have htot_lam₁ : waterLevelTotal w g s lam₁ = 0 := by
    rw [waterLevelTotal_def]
    refine Finset.sum_eq_zero fun k hk ↦ max_eq_left ?_
    have hle : w k * g k ≤ lam₁ := Finset.le_sup' (fun j ↦ w j * g j) hk
    have hdiv : w k / lam₁ ≤ 1 / g k := by
      rw [div_le_div_iff₀ hlam₁_pos (hg k hk), one_mul]
      exact hle
    linarith
  let lam₀ : ℝ := w k₀ / (P + 1 / g k₀)
  have hden₀ : 0 < P + 1 / g k₀ := add_pos hP (one_div_pos.mpr (hg k₀ hk₀))
  have hlam₀_pos : 0 < lam₀ := div_pos (hw k₀ hk₀) hden₀
  have hlam₀_le : lam₀ ≤ lam₁ := by
    have hlt : lam₀ < w k₀ * g k₀ := by
      rw [div_lt_iff₀ hden₀]
      have hmul : w k₀ * g k₀ * (1 / g k₀) = w k₀ := by
        field_simp [(hg k₀ hk₀).ne']
      nlinarith [mul_pos (hw k₀ hk₀) (hg k₀ hk₀)]
    exact hlt.le.trans (Finset.le_sup' (fun k ↦ w k * g k) hk₀)
  have htot_lam₀ : P ≤ waterLevelTotal w g s lam₀ := by
    rw [waterLevelTotal_def]
    have hk₀_val : max 0 (w k₀ / lam₀ - 1 / g k₀) = P := by
      have hdiv : w k₀ / lam₀ = P + 1 / g k₀ := by
        dsimp only [lam₀]
        field_simp [(hw k₀ hk₀).ne', hden₀.ne']
      rw [hdiv, add_sub_cancel_right]
      exact max_eq_right hP.le
    calc P = max 0 (w k₀ / lam₀ - 1 / g k₀) := hk₀_val.symm
      _ ≤ ∑ k ∈ s, max 0 (w k / lam₀ - 1 / g k) :=
        Finset.single_le_sum (f := fun k ↦ max 0 (w k / lam₀ - 1 / g k))
          (fun _ _ ↦ le_max_left _ _) hk₀
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hlam₀_le (continuousOn_waterLevelTotal hlam₀_pos)
      ⟨by linarith [htot_lam₁], htot_lam₀⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam_mem.1
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have hlt_sum := waterLevelTotal_strictAnti_of_pos hw hlam'_pos hlt (hlam_eq.symm ▸ hP)
    linarith
  · rfl
  · have hlt_sum := waterLevelTotal_strictAnti_of_pos hw hlam_pos hgt (hlam'_eq.symm ▸ hP)
    linarith

private lemma waterfilling_pointwise_bound {wk gk lam pk : ℝ}
    (hwk : 0 < wk) (hgk : 0 < gk) (hlam : 0 < lam) (hpk : 0 ≤ pk) :
    let pStar := max 0 (wk / lam - 1 / gk)
    wk * Real.log (1 + gk * pk) ≤ wk * Real.log (1 + gk * pStar) + lam * (pk - pStar) ∧
      (pk ≠ pStar →
        wk * Real.log (1 + gk * pk) < wk * Real.log (1 + gk * pStar) + lam * (pk - pStar)) := by
  intro pStar
  have hpStar : 0 ≤ pStar := le_max_left _ _
  have ha : 0 < 1 + gk * pk := by positivity
  have hb : 0 < 1 + gk * pStar := by positivity
  have hlog_le : Real.log (1 + gk * pk) - Real.log (1 + gk * pStar) ≤
      gk * (pk - pStar) / (1 + gk * pStar) := by
    rw [← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : (1 + gk * pk) / (1 + gk * pStar) - 1 = gk * (pk - pStar) / (1 + gk * pStar) := by
      field_simp [hb.ne']
      ring
    linarith
  have hslope_le : (wk * gk / (1 + gk * pStar)) * (pk - pStar) ≤ lam * (pk - pStar) := by
    rcases le_total (wk / lam - 1 / gk) 0 with hle | hge
    · have hp0 : pStar = 0 := max_eq_left hle
      have hwg : wk * gk ≤ lam := by
        have hdiv : wk / lam ≤ 1 / gk := by linarith
        rw [div_le_div_iff₀ hlam hgk, one_mul] at hdiv
        exact hdiv
      have hcoeff : wk * gk / (1 + gk * pStar) ≤ lam := by simpa [hp0] using hwg
      have hdiff : 0 ≤ pk - pStar := by linarith
      exact mul_le_mul_of_nonneg_right hcoeff hdiff
    · have hpg : pStar = wk / lam - 1 / gk := max_eq_right hge
      have hb_eq : 1 + gk * pStar = wk * gk / lam := by
        rw [hpg]
        field_simp [hlam.ne', hgk.ne']
        ring
      have hcoeff : wk * gk / (1 + gk * pStar) = lam := by
        rw [hb_eq]
        field_simp [hlam.ne', hgk.ne', hwk.ne']
      rw [hcoeff]
  have hmain_le : wk * Real.log (1 + gk * pk) ≤
      wk * Real.log (1 + gk * pStar) + lam * (pk - pStar) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hwk.le
    have hrew : wk * (gk * (pk - pStar) / (1 + gk * pStar)) =
        (wk * gk / (1 + gk * pStar)) * (pk - pStar) := by ring
    linarith
  refine ⟨hmain_le, fun hne ↦ ?_⟩
  have hab_ne : (1 + gk * pk) / (1 + gk * pStar) ≠ 1 := by
    intro heq
    have h1 : 1 + gk * pk = 1 + gk * pStar := (div_eq_one_iff_eq hb.ne').mp heq
    exact hne (mul_left_cancel₀ hgk.ne' (by linarith))
  have hlog_lt : Real.log (1 + gk * pk) - Real.log (1 + gk * pStar) <
      gk * (pk - pStar) / (1 + gk * pStar) := by
    rw [← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_lt_sub_one_of_pos (div_pos ha hb) hab_ne
    have h2 : (1 + gk * pk) / (1 + gk * pStar) - 1 = gk * (pk - pStar) / (1 + gk * pStar) := by
      field_simp [hb.ne']
      ring
    linarith
  have hmul_lt := mul_lt_mul_of_pos_left hlog_lt hwk
  have hrew : wk * (gk * (pk - pStar) / (1 + gk * pStar)) =
      (wk * gk / (1 + gk * pStar)) * (pk - pStar) := by ring
  linarith

/-- Global optimality of `Optimization.waterfillingAlloc` for weighted natural-logarithmic sum
utility `p ↦ ∑ k ∈ s, w k * Real.log (1 + g k * p k)` on the budget-capped nonnegative orthant. -/
theorem isMaxOn_waterfillingAlloc_log {w g : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hlam : 0 < lam)
    (htot : waterLevelTotal w g s lam = P) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k) ∧ ∑ k ∈ s, p k ≤ P} (waterfillingAlloc w g lam) := by
  intro p hp
  change ∑ k ∈ s, w k * Real.log (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.log (1 + g k * waterfillingAlloc w g lam k)
  have hsum_le : ∑ k ∈ s, w k * Real.log (1 + g k * p k) ≤
      ∑ k ∈ s, (w k * Real.log (1 + g k * waterfillingAlloc w g lam k) +
        lam * (p k - waterfillingAlloc w g lam k)) :=
    Finset.sum_le_sum fun k hk ↦
      (waterfilling_pointwise_bound (hw k hk) (hg k hk) hlam (hp.1 k hk)).1
  have hsplit : ∑ k ∈ s, (w k * Real.log (1 + g k * waterfillingAlloc w g lam k) +
      lam * (p k - waterfillingAlloc w g lam k)) =
      (∑ k ∈ s, w k * Real.log (1 + g k * waterfillingAlloc w g lam k)) +
        lam * (∑ k ∈ s, p k - P) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_waterfillingAlloc w g s lam, htot]
  have hbudget : lam * (∑ k ∈ s, p k - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hp.2)
  linarith

/-- Uniqueness on `s` of the global maximizer for weighted natural-logarithmic sum utility. -/
theorem eq_on_of_isMaxOn_waterfillingAlloc {w g : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hlam : 0 < lam)
    (htot : waterLevelTotal w g s lam = P)
    {p : ι → ℝ} (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p (waterfillingAlloc w g lam) s := by
  intro k₀ hk₀
  by_contra hne
  have hsum_lt : ∑ k ∈ s, w k * Real.log (1 + g k * p k) <
      ∑ k ∈ s, (w k * Real.log (1 + g k * waterfillingAlloc w g lam k) +
        lam * (p k - waterfillingAlloc w g lam k)) :=
    Finset.sum_lt_sum
      (fun k hk ↦ (waterfilling_pointwise_bound (hw k hk) (hg k hk) hlam (hp.1 k hk)).1)
      ⟨k₀, hk₀, (waterfilling_pointwise_bound (hw k₀ hk₀) (hg k₀ hk₀) hlam (hp.1 k₀ hk₀)).2 hne⟩
  have hsplit : ∑ k ∈ s, (w k * Real.log (1 + g k * waterfillingAlloc w g lam k) +
      lam * (p k - waterfillingAlloc w g lam k)) =
      (∑ k ∈ s, w k * Real.log (1 + g k * waterfillingAlloc w g lam k)) +
        lam * (∑ k ∈ s, p k - P) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_waterfillingAlloc w g s lam, htot]
  have hbudget : lam * (∑ k ∈ s, p k - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hp.2)
  have hopt := hmax (waterfillingAlloc_mem_feasible w g htot)
  change ∑ k ∈ s, w k * Real.log (1 + g k * waterfillingAlloc w g lam k) ≤
      ∑ k ∈ s, w k * Real.log (1 + g k * p k) at hopt
  linarith

private lemma sum_mul_logb_two_eq (w g p : ι → ℝ) (s : Finset ι) :
    ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) =
      (∑ k ∈ s, w k * Real.log (1 + g k * p k)) / Real.log 2 := by
  simp only [Real.logb, mul_div_assoc', ← Finset.sum_div]

/-- Global optimality of `Optimization.waterfillingAlloc` for weighted base-2 logarithmic sum
utility `p ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k)` on the budget-capped nonnegative
orthant. -/
theorem isMaxOn_waterfillingAlloc_logb {w g : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hlam : 0 < lam)
    (htot : waterLevelTotal w g s lam = P) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k) ∧ ∑ k ∈ s, p k ≤ P} (waterfillingAlloc w g lam) := by
  intro p hp
  change ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.logb 2 (1 + g k * waterfillingAlloc w g lam k)
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq]
  exact div_le_div_of_nonneg_right
    (isMaxOn_waterfillingAlloc_log hw hg hlam htot hp) (Real.log_pos one_lt_two).le

/-- Uniqueness on `s` of the global maximizer for weighted base-2 logarithmic sum utility. -/
theorem eq_on_of_isMaxOn_waterfillingAlloc_logb {w g : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hlam : 0 < lam)
    (htot : waterLevelTotal w g s lam = P)
    {p : ι → ℝ} (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p (waterfillingAlloc w g lam) s := by
  refine eq_on_of_isMaxOn_waterfillingAlloc hw hg hlam htot hp fun q hq ↦ ?_
  have hq' : ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k) ≤
      ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) := hmax hq
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq] at hq'
  exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hq'

end WeightedWaterfilling

/-! ### Separable Linear-Over-Quadratic Resource Allocation -/

section QuadraticResourceAllocation

variable {ι : Type*}

/-- Closed-form dual multiplier `√(∑ k ∈ s, b k ^ 2 / a k) / (2 * √P)` for separable linear-over-
quadratic resource allocation. -/
noncomputable def quadResourceMultiplier (a b : ι → ℝ) (s : Finset ι) (P : ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ s, b k ^ 2 / a k) / (2 * Real.sqrt P)

lemma quadResourceMultiplier_def (a b : ι → ℝ) (s : Finset ι) (P : ℝ) :
    quadResourceMultiplier a b s P = Real.sqrt (∑ k ∈ s, b k ^ 2 / a k) / (2 * Real.sqrt P) := rfl

@[simp, grind =]
lemma quadResourceMultiplier_empty (a b : ι → ℝ) (P : ℝ) :
    quadResourceMultiplier a b ∅ P = 0 := by simp [quadResourceMultiplier_def]

/-- Closed-form primal allocation `b k / (2 * nu * a k)` at dual multiplier `nu`. -/
noncomputable def quadResourceAlloc (a b : ι → ℝ) (nu : ℝ) (k : ι) : ℝ :=
  b k / (2 * nu * a k)

lemma quadResourceAlloc_def (a b : ι → ℝ) (nu : ℝ) :
    quadResourceAlloc a b nu = fun k ↦ b k / (2 * nu * a k) := rfl

@[simp, grind =]
lemma quadResourceAlloc_apply (a b : ι → ℝ) (nu : ℝ) (k : ι) :
    quadResourceAlloc a b nu k = b k / (2 * nu * a k) := rfl

/-- First-order Karush–Kuhn–Tucker conditions for maximizing `∑ k ∈ s, b k * x k` subject to
`0 ≤ x k` on `s` and `∑ k ∈ s, a k * x k ^ 2 ≤ P`. -/
def IsQuadResourceKKT (a b : ι → ℝ) (s : Finset ι) (P : ℝ) (x lam : ι → ℝ) (nu : ℝ) : Prop :=
  (∀ k ∈ s, 0 ≤ x k) ∧ (∑ k ∈ s, a k * x k ^ 2 ≤ P) ∧ (∀ k ∈ s, 0 ≤ lam k) ∧ 0 ≤ nu ∧
    (∀ k ∈ s, lam k * x k = 0) ∧ nu * (∑ k ∈ s, a k * x k ^ 2 - P) = 0 ∧
    (∀ k ∈ s, -b k - lam k + 2 * nu * a k * x k = 0)

lemma isQuadResourceKKT_def (a b : ι → ℝ) (s : Finset ι) (P : ℝ) (x lam : ι → ℝ) (nu : ℝ) :
    IsQuadResourceKKT a b s P x lam nu =
      ((∀ k ∈ s, 0 ≤ x k) ∧ (∑ k ∈ s, a k * x k ^ 2 ≤ P) ∧ (∀ k ∈ s, 0 ≤ lam k) ∧ 0 ≤ nu ∧
        (∀ k ∈ s, lam k * x k = 0) ∧ nu * (∑ k ∈ s, a k * x k ^ 2 - P) = 0 ∧
        (∀ k ∈ s, -b k - lam k + 2 * nu * a k * x k = 0)) := rfl

@[simp, grind =]
lemma isQuadResourceKKT_iff (a b : ι → ℝ) (s : Finset ι) (P : ℝ) (x lam : ι → ℝ) (nu : ℝ) :
    IsQuadResourceKKT a b s P x lam nu ↔
      (∀ k ∈ s, 0 ≤ x k) ∧ (∑ k ∈ s, a k * x k ^ 2 ≤ P) ∧ (∀ k ∈ s, 0 ≤ lam k) ∧ 0 ≤ nu ∧
        (∀ k ∈ s, lam k * x k = 0) ∧ nu * (∑ k ∈ s, a k * x k ^ 2 - P) = 0 ∧
        (∀ k ∈ s, -b k - lam k + 2 * nu * a k * x k = 0) := Iff.rfl

section KKTProjections
variable {a b : ι → ℝ} {s : Finset ι} {P : ℝ} {x lam : ι → ℝ} {nu : ℝ}

/-- Primal nonnegativity on `s` from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.x_nonneg (h : IsQuadResourceKKT a b s P x lam nu) {k : ι} (hk : k ∈ s) :
    0 ≤ x k := h.1 k hk

/-- Quadratic budget feasibility from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.quad_le (h : IsQuadResourceKKT a b s P x lam nu) :
    ∑ k ∈ s, a k * x k ^ 2 ≤ P := h.2.1

/-- Dual nonnegativity on `s` from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.lam_nonneg (h : IsQuadResourceKKT a b s P x lam nu) {k : ι}
    (hk : k ∈ s) : 0 ≤ lam k := h.2.2.1 k hk

/-- Dual multiplier nonnegativity from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.nu_nonneg (h : IsQuadResourceKKT a b s P x lam nu) : 0 ≤ nu :=
  h.2.2.2.1

/-- Coordinate complementary slackness from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.comp_slack_x (h : IsQuadResourceKKT a b s P x lam nu) {k : ι}
    (hk : k ∈ s) : lam k * x k = 0 := h.2.2.2.2.1 k hk

/-- Budget complementary slackness from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.comp_slack_nu (h : IsQuadResourceKKT a b s P x lam nu) :
    nu * (∑ k ∈ s, a k * x k ^ 2 - P) = 0 := h.2.2.2.2.2.1

/-- First-order stationarity from `Optimization.IsQuadResourceKKT`. -/
theorem IsQuadResourceKKT.stationarity (h : IsQuadResourceKKT a b s P x lam nu) {k : ι}
    (hk : k ∈ s) : -b k - lam k + 2 * nu * a k * x k = 0 := h.2.2.2.2.2.2 k hk

end KKTProjections

private lemma quadResource_gap_bound {a b : ι → ℝ} {s : Finset ι} {P : ℝ} {x lam y : ι → ℝ}
    {nu : ℝ} (hkkt : IsQuadResourceKKT a b s P x lam nu)
    (hy : y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, a k * z k ^ 2 ≤ P}) :
    nu * ∑ k ∈ s, a k * (x k - y k) ^ 2 ≤ ∑ k ∈ s, b k * x k - ∑ k ∈ s, b k * y k := by
  have hterm : ∀ k ∈ s, b k * x k - b k * y k =
      nu * (a k * x k ^ 2) - nu * (a k * y k ^ 2) + nu * (a k * (x k - y k) ^ 2) +
        lam k * y k - lam k * x k := by
    intro k hk
    have hstat := hkkt.stationarity hk
    have hb : b k = 2 * nu * a k * x k - lam k := by linarith
    rw [hb]
    ring
  have hsum : ∑ k ∈ s, b k * x k - ∑ k ∈ s, b k * y k =
      nu * (∑ k ∈ s, a k * x k ^ 2 - P) + nu * (P - ∑ k ∈ s, a k * y k ^ 2) +
        nu * ∑ k ∈ s, a k * (x k - y k) ^ 2 + ∑ k ∈ s, lam k * y k - ∑ k ∈ s, lam k * x k := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h1 : nu * (∑ k ∈ s, a k * x k ^ 2 - P) = 0 := hkkt.comp_slack_nu
  have h2 : 0 ≤ nu * (P - ∑ k ∈ s, a k * y k ^ 2) :=
    mul_nonneg hkkt.nu_nonneg (sub_nonneg.mpr hy.2)
  have h3 : 0 ≤ ∑ k ∈ s, lam k * y k :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hkkt.lam_nonneg hk) (hy.1 k hk)
  have h4 : ∑ k ∈ s, lam k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hkkt.comp_slack_x hk
  linarith

private lemma sum_sq_div_pos {a b : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) :
    0 < ∑ k ∈ s, b k ^ 2 / a k :=
  Finset.sum_pos' (fun k hk ↦ div_nonneg (sq_nonneg _) (ha k hk).le)
    (let ⟨k₀, hk₀⟩ := hs; ⟨k₀, hk₀, div_pos (sq_pos_of_pos (hb k₀ hk₀)) (ha k₀ hk₀)⟩)

/-- Positivity of `Optimization.quadResourceMultiplier` under nonempty `s`, positive quadratic
weights `a`, positive linear weights `b`, and positive budget `P`. -/
theorem quadResourceMultiplier_pos {a b : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) (hP : 0 < P) :
    0 < quadResourceMultiplier a b s P := by
  rw [quadResourceMultiplier_def]
  exact div_pos (Real.sqrt_pos.mpr (sum_sq_div_pos hs ha hb))
    (mul_pos two_pos (Real.sqrt_pos.mpr hP))

private lemma sum_mul_quadResourceAlloc_sq_eq {a b : ι → ℝ} {s : Finset ι}
    (ha : ∀ k ∈ s, 0 < a k) {nu : ℝ} (hnu : nu ≠ 0) :
    ∑ k ∈ s, a k * (quadResourceAlloc a b nu k) ^ 2 =
      (∑ k ∈ s, b k ^ 2 / a k) / (4 * nu ^ 2) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [quadResourceAlloc_apply]
  field_simp [(ha k hk).ne', hnu]
  ring

/-- Exact quadratic budget saturation at `Optimization.quadResourceMultiplier`. -/
theorem sum_mul_quadResourceAlloc_sq {a b : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) (hP : 0 < P) :
    ∑ k ∈ s, a k * (quadResourceAlloc a b (quadResourceMultiplier a b s P) k) ^ 2 = P := by
  set S : ℝ := ∑ k ∈ s, b k ^ 2 / a k
  have hS : 0 < S := sum_sq_div_pos hs ha hb
  have hnu : quadResourceMultiplier a b s P ≠ 0 :=
    (quadResourceMultiplier_pos hs ha hb hP).ne'
  rw [sum_mul_quadResourceAlloc_sq_eq ha hnu, quadResourceMultiplier_def]
  have hsq : 4 * (Real.sqrt S / (2 * Real.sqrt P)) ^ 2 = S / P := by
    rw [div_pow, mul_pow, Real.sq_sqrt hS.le, Real.sq_sqrt hP.le]
    ring
  rw [hsq, div_div_eq_mul_div, mul_div_cancel_left₀ P hS.ne']

/-- The closed-form allocation `quadResourceAlloc a b (quadResourceMultiplier a b s P)` together
with `lam = 0` and `nu = quadResourceMultiplier a b s P` satisfies `IsQuadResourceKKT`. -/
theorem isQuadResourceKKT_quadResourceAlloc {a b : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) (hP : 0 < P) :
    IsQuadResourceKKT a b s P
      (quadResourceAlloc a b (quadResourceMultiplier a b s P)) 0
      (quadResourceMultiplier a b s P) := by
  set nu : ℝ := quadResourceMultiplier a b s P
  have hnu : 0 < nu := quadResourceMultiplier_pos hs ha hb hP
  have hsat : ∑ k ∈ s, a k * (quadResourceAlloc a b nu k) ^ 2 = P :=
    sum_mul_quadResourceAlloc_sq hs ha hb hP
  refine ⟨fun k hk ↦ ?_, hsat.le, fun _ _ ↦ le_rfl, hnu.le, fun _ _ ↦ zero_mul _,
    by rw [hsat, sub_self, mul_zero], fun k hk ↦ ?_⟩
  · exact div_nonneg (hb k hk).le (mul_nonneg (mul_nonneg two_pos.le hnu.le) (ha k hk).le)
  · rw [quadResourceAlloc_apply, Pi.zero_apply, sub_zero]
    have hprod : 2 * nu * a k * (b k / (2 * nu * a k)) = b k := by
      field_simp [hnu.ne', (ha k hk).ne']
    linarith

/-- Necessary and sufficient KKT optimality characterization for separable linear-over-quadratic
resource allocation. -/
theorem isQuadResourceMax_iff_kkt {a b : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) (hP : 0 < P)
    (x : ι → ℝ) :
    (x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, a k * y k ^ 2 ≤ P} ∧
      IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, b k * y k)
        {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, a k * y k ^ 2 ≤ P} x) ↔
    ∃ lam : ι → ℝ, ∃ nu : ℝ, IsQuadResourceKKT a b s P x lam nu := by
  constructor
  · rintro ⟨hx_feas, hx_max⟩
    set nu : ℝ := quadResourceMultiplier a b s P
    set xStar : ι → ℝ := quadResourceAlloc a b nu
    have hnu : 0 < nu := quadResourceMultiplier_pos hs ha hb hP
    have hkktStar := isQuadResourceKKT_quadResourceAlloc hs ha hb hP
    have hgap := quadResource_gap_bound hkktStar hx_feas
    have hxStar_feas : xStar ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, a k * y k ^ 2 ≤ P} :=
      ⟨fun k hk ↦ hkktStar.x_nonneg hk, hkktStar.quad_le⟩
    have hle : ∑ k ∈ s, b k * xStar k ≤ ∑ k ∈ s, b k * x k := hx_max hxStar_feas
    have hsum_le : nu * ∑ k ∈ s, a k * (xStar k - x k) ^ 2 ≤ 0 := by linarith
    have hsum_nn : 0 ≤ ∑ k ∈ s, a k * (xStar k - x k) ^ 2 :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk).le (sq_nonneg _)
    have hsum_zero : ∑ k ∈ s, a k * (xStar k - x k) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsum_le hnu) hsum_nn
    have hcoord : ∀ k ∈ s, x k = xStar k := by
      intro k hk
      have hk0 : a k * (xStar k - x k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          mul_nonneg (ha j hj).le (sq_nonneg _)).mp hsum_zero k hk
      have hsq0 : (xStar k - x k) ^ 2 = 0 := (mul_eq_zero.mp hk0).resolve_left (ha k hk).ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    refine ⟨0, nu, fun k hk ↦ ?_, ?_, fun _ _ ↦ le_rfl, hnu.le, fun _ _ ↦ zero_mul _, ?_,
      fun k hk ↦ ?_⟩
    · rw [hcoord k hk]; exact hkktStar.x_nonneg hk
    · have hsum_eq : ∑ k ∈ s, a k * x k ^ 2 = ∑ k ∈ s, a k * xStar k ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcoord k hk]
      rw [hsum_eq]; exact hkktStar.quad_le
    · have hsum_eq : ∑ k ∈ s, a k * x k ^ 2 = ∑ k ∈ s, a k * xStar k ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcoord k hk]
      rw [hsum_eq]; exact hkktStar.comp_slack_nu
    · rw [hcoord k hk]; exact hkktStar.stationarity hk
  · rintro ⟨lam, nu, hkkt⟩
    refine ⟨⟨fun k hk ↦ hkkt.x_nonneg hk, hkkt.quad_le⟩, fun y hy ↦ ?_⟩
    change ∑ k ∈ s, b k * y k ≤ ∑ k ∈ s, b k * x k
    have hgap := quadResource_gap_bound hkkt hy
    have hnn : 0 ≤ nu * ∑ k ∈ s, a k * (x k - y k) ^ 2 :=
      mul_nonneg hkkt.nu_nonneg
        (Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk).le (sq_nonneg _))
    linarith

/-- Closed-form global optimality and uniqueness on `s` for separable linear-over-quadratic
resource allocation. -/
theorem existsUnique_quadResourceMax {a b : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hs : s.Nonempty) (ha : ∀ k ∈ s, 0 < a k) (hb : ∀ k ∈ s, 0 < b k) (hP : 0 < P) :
    let nu := quadResourceMultiplier a b s P
    let x := quadResourceAlloc a b nu
    0 < nu ∧ ∑ k ∈ s, a k * x k ^ 2 = P ∧
      (∀ nu' : ℝ, 0 < nu' → ∑ k ∈ s, a k * (quadResourceAlloc a b nu' k) ^ 2 = P → nu' = nu) ∧
      x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, a k * y k ^ 2 ≤ P} ∧
      IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, b k * y k)
        {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, a k * y k ^ 2 ≤ P} x ∧
      (∀ y : ι → ℝ, y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, a k * z k ^ 2 ≤ P} →
        IsMaxOn (fun z : ι → ℝ ↦ ∑ k ∈ s, b k * z k)
          {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, a k * z k ^ 2 ≤ P} y → Set.EqOn y x s) := by
  intro nu x
  have hnu : 0 < nu := quadResourceMultiplier_pos hs ha hb hP
  have hsat : ∑ k ∈ s, a k * x k ^ 2 = P := sum_mul_quadResourceAlloc_sq hs ha hb hP
  have hkkt := isQuadResourceKKT_quadResourceAlloc hs ha hb hP
  have hopt := (isQuadResourceMax_iff_kkt hs ha hb hP x).mpr ⟨0, nu, hkkt⟩
  refine ⟨hnu, hsat, fun nu' hnu' hsat' ↦ ?_, hopt.1, hopt.2, fun y hy hy_max ↦ ?_⟩
  · rw [sum_mul_quadResourceAlloc_sq_eq ha hnu'.ne'] at hsat'
    have hsat_eq : (∑ k ∈ s, b k ^ 2 / a k) / (4 * nu ^ 2) = P := by
      have hsat0 := hsat
      rw [sum_mul_quadResourceAlloc_sq_eq ha hnu.ne'] at hsat0
      exact hsat0
    have hS : 0 < ∑ k ∈ s, b k ^ 2 / a k := sum_sq_div_pos hs ha hb
    have hsq : nu' ^ 2 = nu ^ 2 := by
      have h4 : 4 * nu' ^ 2 = 4 * nu ^ 2 := by
        have h1' : (∑ k ∈ s, b k ^ 2 / a k) = P * (4 * nu' ^ 2) :=
          (div_eq_iff (by positivity)).mp hsat'
        have h2' : (∑ k ∈ s, b k ^ 2 / a k) = P * (4 * nu ^ 2) :=
          (div_eq_iff (by positivity)).mp hsat_eq
        exact mul_left_cancel₀ hP.ne' (h1'.symm.trans h2')
      linarith
    nlinarith
  · intro k hk
    have hgap := quadResource_gap_bound hkkt hy
    have hle : ∑ j ∈ s, b j * x j ≤ ∑ j ∈ s, b j * y j := hy_max hopt.1
    have hsum_le : nu * ∑ j ∈ s, a j * (x j - y j) ^ 2 ≤ 0 := by linarith
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j * (x j - y j) ^ 2 :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (ha j hj).le (sq_nonneg _)
    have hsum_zero : ∑ j ∈ s, a j * (x j - y j) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsum_le hnu) hsum_nn
    have hk0 : a k * (x k - y k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (ha j hj).le (sq_nonneg _)).mp hsum_zero k hk
    have hsq0 : (x k - y k) ^ 2 = 0 := (mul_eq_zero.mp hk0).resolve_left (ha k hk).ne'
    linarith [sq_eq_zero_iff.mp hsq0]

end QuadraticResourceAllocation

/-! ### Separable Linear Objective under Strictly Convex Resource Cost -/

section StrictConvexResourceAllocation

variable {ι : Type*}

private lemma strictConvex_tangent_lt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hmono : StrictMonoOn f' (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    f' x * (y - x) < f y - f x := by
  have hcont : ContinuousOn f (Ici 0) := fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hsub : Icc x y ⊆ Ici 0 := fun z hz ↦ hx.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f y - f x = f' c * (y - x) :=
      ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hslope).symm
    have hfc : f' x < f' c := hmono hx (hx.trans hc.1.le) hc.1
    rw [hdiff]
    exact mul_lt_mul_of_pos_right hfc (sub_pos.mpr hxy)
  · have hsub : Icc y x ⊆ Ici 0 := fun z hz ↦ hy.trans hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hyx (hcont.mono hsub)
      fun z hz ↦ hderiv z (hsub (Ioo_subset_Icc_self hz))
    have hdiff : f x - f y = f' c * (x - y) :=
      ((eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp hslope).symm
    have hfc : f' c < f' x := hmono (hy.trans hc.1.le) hx hc.2
    have hlt : f x - f y < f' x * (x - y) := by
      rw [hdiff]
      exact mul_lt_mul_of_pos_right hfc (sub_pos.mpr hyx)
    linarith

private lemma strictConvex_tangent_le {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hmono : StrictMonoOn f' (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f' x * (y - x) ≤ f y - f x := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · exact (strictConvex_tangent_lt hderiv hmono hx hy hne).le

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hmono : StrictMonoOn f' (Ici 0))
    (hf'0 : 0 ≤ f' 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have htan := strictConvex_tangent_le hderiv hmono le_rfl hx
  rw [hf0, sub_zero, sub_zero] at htan
  exact le_trans (mul_nonneg hf'0 hx) htan

private noncomputable def kktPoint (f' : ℝ → ℝ) (α : ℝ) : ℝ := by
  classical
  exact if h : f' 0 < α ∧ ∃ x : ℝ, 0 < x ∧ f' x = α then Classical.choose h.2 else 0

private lemma kktPoint_of_le (f' : ℝ → ℝ) {α : ℝ} (hle : α ≤ f' 0) :
    kktPoint f' α = 0 := by
  classical
  dsimp only [kktPoint]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hle)
  · rfl

private lemma kktPoint_nonneg (f' : ℝ → ℝ) (α : ℝ) : 0 ≤ kktPoint f' α := by
  classical
  dsimp only [kktPoint]
  split_ifs with h
  · exact (Classical.choose_spec h.2).1.le
  · exact le_rfl

private lemma kktPoint_spec_of_gt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    {α : ℝ} (hα0 : f' 0 < α) (hB : ∃ B ≥ 0, α < f' B) :
    0 < kktPoint f' α ∧ f' (kktPoint f' α) = α := by
  classical
  obtain ⟨B, hB0, hαB⟩ := hB
  have hB_pos : 0 < B := by
    rcases eq_or_lt_of_le hB0 with rfl | hpos
    · linarith
    · exact hpos
  obtain ⟨x, hx_mem, hx_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hB_pos.le
    (fun z hz ↦ (hderiv z hz.1).hasDerivWithinAt) hα0 hαB
  have hex : ∃ y : ℝ, 0 < y ∧ f' y = α := ⟨x, hx_mem.1, hx_eq⟩
  have hcond : f' 0 < α ∧ ∃ y : ℝ, 0 < y ∧ f' y = α := ⟨hα0, hex⟩
  have hdef : kktPoint f' α = Classical.choose hcond.2 := by
    dsimp only [kktPoint]
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec hcond.2

private lemma kktPoint_comp_slack {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    {α : ℝ} (hB : ∃ B ≥ 0, α < f' B) :
    0 ≤ kktPoint f' α ∧ α ≤ f' (kktPoint f' α) ∧
      kktPoint f' α * (f' (kktPoint f' α) - α) = 0 := by
  rcases le_or_gt α (f' 0) with hle | hgt
  · rw [kktPoint_of_le f' hle]
    exact ⟨le_rfl, hle, zero_mul _⟩
  · obtain ⟨B, hB0, hαB⟩ := hB
    have hB_pos : 0 < B := by
      rcases eq_or_lt_of_le hB0 with rfl | hpos
      · linarith
      · exact hpos
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hB_pos.le
      (fun z hz ↦ (hderiv z hz.1).hasDerivWithinAt) hgt hαB
    have hcond : f' 0 < α ∧ ∃ y : ℝ, 0 < y ∧ f' y = α := ⟨hgt, ⟨x, hx_mem.1, hx_eq⟩⟩
    have hdef : kktPoint f' α = Classical.choose hcond.2 := by
      classical
      dsimp only [kktPoint]
      split_ifs
      rfl
    obtain ⟨hpos, heq⟩ := hdef ▸ Classical.choose_spec hcond.2
    exact ⟨hpos.le, heq.ge, by rw [heq, sub_self, mul_zero]⟩

private lemma kktPoint_continuousOn {f f' : ℝ → ℝ}
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hmono : StrictMonoOn f' (Ici 0)) :
    ContinuousOn (kktPoint f') {α : ℝ | 0 < α ∧ ∃ B ≥ 0, α < f' B} := by
  rw [Metric.continuousOn_iff]
  intro α₀ hα₀ ε hε
  rcases lt_trichotomy α₀ (f' 0) with hlt | heq | hgt
  · refine ⟨f' 0 - α₀, sub_pos.mpr hlt, fun α _ hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hα_lt : α < f' 0 := by linarith
    simpa [Real.dist_eq, kktPoint_of_le f' hα_lt.le, kktPoint_of_le f' hlt.le] using hε
  · have h2 : kktPoint f' α₀ = 0 := kktPoint_of_le f' heq.le
    let u : ℝ := ε / 2
    have hu : 0 < u := half_pos hε
    have hfu : α₀ < f' u := by
      rw [heq]
      exact hmono le_rfl hu.le hu
    refine ⟨f' u - α₀, sub_pos.mpr hfu, fun α hα hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hα_lt : α < f' u := by linarith
    rcases le_or_gt α (f' 0) with hle | hgt'
    · simpa [Real.dist_eq, kktPoint_of_le f' hle, h2] using hε
    · obtain ⟨hx_pos, hx_eq⟩ := kktPoint_spec_of_gt hderiv hgt' hα.2
      have hx_lt : kktPoint f' α < u :=
        (hmono.lt_iff_lt hx_pos.le hu.le).mp (by rw [hx_eq]; exact hα_lt)
      rw [Real.dist_eq, h2, sub_zero, abs_of_pos hx_pos]
      change kktPoint f' α < ε / 2 at hx_lt
      linarith
  · obtain ⟨hx₀_pos, hx₀_eq⟩ := kktPoint_spec_of_gt hderiv hgt hα₀.2
    let x₀ : ℝ := kktPoint f' α₀
    have hx₀_pos' : 0 < x₀ := hx₀_pos
    let l : ℝ := max 0 (x₀ - ε / 2)
    let r : ℝ := x₀ + ε / 2
    have hl_nn : 0 ≤ l := le_max_left _ _
    have hl_lt : l < x₀ := max_lt hx₀_pos' (by linarith)
    have hr_gt : x₀ < r := by dsimp only [r]; linarith
    have hfl : f' l < α₀ := by
      rw [← hx₀_eq]
      exact hmono hl_nn hx₀_pos'.le hl_lt
    have hfr : α₀ < f' r := by
      rw [← hx₀_eq]
      exact hmono hx₀_pos'.le (hx₀_pos'.le.trans hr_gt.le) hr_gt
    refine ⟨min (α₀ - f' l) (f' r - α₀), lt_min (sub_pos.mpr hfl) (sub_pos.mpr hfr),
      fun α hα hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hα_gt : f' l < α := by linarith [min_le_left (α₀ - f' l) (f' r - α₀)]
    have hα_lt : α < f' r := by linarith [min_le_right (α₀ - f' l) (f' r - α₀)]
    have hα_gt0 : f' 0 < α := lt_of_le_of_lt (hmono.monotoneOn le_rfl hl_nn hl_nn) hα_gt
    obtain ⟨hx_pos, hx_eq⟩ := kktPoint_spec_of_gt hderiv hα_gt0 hα.2
    have hx_gt : l < kktPoint f' α :=
      (hmono.lt_iff_lt hl_nn hx_pos.le).mp (by rw [hx_eq]; exact hα_gt)
    have hx_lt : kktPoint f' α < r :=
      (hmono.lt_iff_lt hx_pos.le (hx₀_pos'.le.trans hr_gt.le)).mp (by rw [hx_eq]; exact hα_lt)
    rw [Real.dist_eq, abs_lt]
    have hl_ge : x₀ - ε / 2 ≤ l := le_max_right _ _
    change kktPoint f' α < x₀ + ε / 2 at hx_lt
    change -(ε) < kktPoint f' α - x₀ ∧ kktPoint f' α - x₀ < ε
    constructor <;> linarith

private lemma strictConvexResource_kkt_unique {f' : ℝ → ℝ}
    (hmono : StrictMonoOn f' (Ici 0)) {nu x₁ x₂ : ℝ} (hnu : 0 < nu)
    (hx₁ : 0 ≤ x₁ ∧ 1 ≤ nu * f' x₁ ∧ x₁ * (nu * f' x₁ - 1) = 0)
    (hx₂ : 0 ≤ x₂ ∧ 1 ≤ nu * f' x₂ ∧ x₂ * (nu * f' x₂ - 1) = 0) :
    x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · have hx₂_pos : 0 < x₂ := lt_of_le_of_lt hx₁.1 hlt
    have h2 : nu * f' x₂ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx₂.2.2).resolve_left hx₂_pos.ne')
    have hlt' : nu * f' x₁ < nu * f' x₂ := mul_lt_mul_of_pos_left (hmono hx₁.1 hx₂.1 hlt) hnu
    linarith [hx₁.2.1]
  · rfl
  · have hx₁_pos : 0 < x₁ := lt_of_le_of_lt hx₂.1 hgt
    have h1 : nu * f' x₁ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx₁.2.2).resolve_left hx₁_pos.ne')
    have hlt' : nu * f' x₂ < nu * f' x₁ := mul_lt_mul_of_pos_left (hmono hx₂.1 hx₁.1 hgt) hnu
    linarith [hx₂.2.1]

private lemma strictConvexResource_optimality {s : Finset ι} {P nu : ℝ}
    {φ φ' : ι → ℝ → ℝ} {x : ι → ℝ}
    (hderiv : ∀ k ∈ s, ∀ t ≥ 0, HasDerivAt (φ k) (φ' k t) t)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hnu : 0 < nu)
    (hx : ∀ k ∈ s, 0 ≤ x k ∧ 1 ≤ nu * φ' k (x k) ∧ x k * (nu * φ' k (x k) - 1) = 0)
    (hsat : ∑ k ∈ s, φ k (x k) = P) :
    x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} ∧
      IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, y k)
        {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} x ∧
      (∀ y : ι → ℝ, y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} →
        IsMaxOn (fun z : ι → ℝ ↦ ∑ k ∈ s, z k)
          {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} y → Set.EqOn y x s) := by
  have hx_feas : x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} :=
    ⟨fun k hk ↦ (hx k hk).1, hsat.le⟩
  have hpoint : ∀ k ∈ s, ∀ yk ≥ 0,
      yk - x k ≤ nu * (φ k yk - φ k (x k)) ∧
        (yk ≠ x k → yk - x k < nu * (φ k yk - φ k (x k))) := by
    intro k hk yk hyk
    obtain ⟨hxk, hge1, hcs⟩ := hx k hk
    have hcs' : (nu * φ' k (x k) - 1) * (yk - x k) = (nu * φ' k (x k) - 1) * yk := by
      linear_combination -hcs
    have hlin : yk - x k ≤ nu * φ' k (x k) * (yk - x k) := by
      have hnn : 0 ≤ (nu * φ' k (x k) - 1) * yk := mul_nonneg (sub_nonneg.mpr hge1) hyk
      linarith
    have htan_le := mul_le_mul_of_nonneg_left
      (strictConvex_tangent_le (hderiv k hk) (hmono k hk) hxk hyk) hnu.le
    refine ⟨by linarith, fun hne ↦ ?_⟩
    have htan_lt := mul_lt_mul_of_pos_left
      (strictConvex_tangent_lt (hderiv k hk) (hmono k hk) hxk hyk hne.symm) hnu
    linarith
  have hx_max : IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, y k)
      {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} x := by
    intro y hy
    change ∑ k ∈ s, y k ≤ ∑ k ∈ s, x k
    have hsum : ∑ k ∈ s, (y k - x k) ≤ ∑ k ∈ s, nu * (φ k (y k) - φ k (x k)) :=
      Finset.sum_le_sum fun k hk ↦ (hpoint k hk (y k) (hy.1 k hk)).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsat] at hsum
    have hle : nu * (∑ k ∈ s, φ k (y k) - P) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnu.le (sub_nonpos.mpr hy.2)
    linarith
  refine ⟨hx_feas, hx_max, fun y hy hy_max k₀ hk₀ ↦ ?_⟩
  by_contra hne
  have hsum : ∑ k ∈ s, (y k - x k) < ∑ k ∈ s, nu * (φ k (y k) - φ k (x k)) :=
    Finset.sum_lt_sum (fun k hk ↦ (hpoint k hk (y k) (hy.1 k hk)).1)
      ⟨k₀, hk₀, (hpoint k₀ hk₀ (y k₀) (hy.1 k₀ hk₀)).2 hne⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsat] at hsum
  have hle : nu * (∑ k ∈ s, φ k (y k) - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hnu.le (sub_nonpos.mpr hy.2)
  have hopt : ∑ k ∈ s, x k ≤ ∑ k ∈ s, y k := hy_max hx_feas
  linarith

private lemma exists_high_alpha_strictConvexResource {s : Finset ι} {P : ℝ}
    {φ φ' : ι → ℝ → ℝ} (hs : s.Nonempty)
    (hφ0 : ∀ k ∈ s, φ k 0 = 0)
    (hderiv : ∀ k ∈ s, ∀ x ≥ 0, HasDerivAt (φ k) (φ' k x) x)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hderiv0 : ∀ k ∈ s, 0 ≤ φ' k 0)
    (htend : ∀ k ∈ s, Tendsto (φ k) atTop atTop) :
    ∃ αHigh : ℝ, 0 < αHigh ∧ (∀ k ∈ s, ∃ B ≥ 0, αHigh < φ' k B) ∧
      P < ∑ k ∈ s, φ k (kktPoint (φ' k) αHigh) := by
  classical
  have hR_ex : ∀ k : ι, ∃ R : ℝ, 1 ≤ R ∧ (k ∈ s → P < φ k R) := by
    intro k
    by_cases hk : k ∈ s
    · obtain ⟨M, hM⟩ := eventually_atTop.mp ((htend k hk).eventually (eventually_gt_atTop P))
      exact ⟨max 1 M, le_max_left _ _, fun _ ↦ hM _ (le_max_right _ _)⟩
    · exact ⟨1, le_rfl, fun h ↦ absurd h hk⟩
  choose R hR1 hRP using hR_ex
  let αHigh : ℝ := s.inf' hs fun k ↦ φ' k (R k)
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ φ' k (R k)
  have hαHigh_eq : αHigh = φ' k₀ (R k₀) := hk₀_eq
  have hR0 : 0 < R k₀ := lt_of_lt_of_le one_pos (hR1 k₀)
  have hαHigh_pos : 0 < αHigh := by
    rw [hαHigh_eq]
    exact lt_of_le_of_lt (hderiv0 k₀ hk₀) (hmono k₀ hk₀ le_rfl hR0.le hR0)
  have hB : ∀ k ∈ s, ∃ B ≥ 0, αHigh < φ' k B := by
    intro k hk
    have hRk0 : 0 ≤ R k := zero_le_one.trans (hR1 k)
    have hRk1_nn : 0 ≤ R k + 1 := by linarith
    have hRk1_lt : R k < R k + 1 := by linarith
    exact ⟨R k + 1, hRk1_nn, lt_of_le_of_lt (Finset.inf'_le (fun j ↦ φ' j (R j)) hk)
      (hmono k hk hRk0 hRk1_nn hRk1_lt)⟩
  have hlt0 : φ' k₀ 0 < αHigh := by
    rw [hαHigh_eq]
    exact hmono k₀ hk₀ le_rfl hR0.le hR0
  obtain ⟨hx₀_pos, hx₀_eq⟩ := kktPoint_spec_of_gt (hderiv k₀ hk₀) hlt0 (hB k₀ hk₀)
  have hx₀_eq_R : kktPoint (φ' k₀) αHigh = R k₀ :=
    (hmono k₀ hk₀).injOn hx₀_pos.le hR0.le (hx₀_eq.trans hαHigh_eq)
  have hterm_nn : ∀ k ∈ s, 0 ≤ φ k (kktPoint (φ' k) αHigh) := fun k hk ↦
    nonneg_of_deriv_nonneg (hφ0 k hk) (hderiv k hk) (hmono k hk) (hderiv0 k hk)
      (kktPoint_nonneg (φ' k) αHigh)
  refine ⟨αHigh, hαHigh_pos, hB, ?_⟩
  calc P < φ k₀ (R k₀) := hRP k₀ hk₀
    _ = φ k₀ (kktPoint (φ' k₀) αHigh) := by rw [hx₀_eq_R]
    _ ≤ ∑ k ∈ s, φ k (kktPoint (φ' k) αHigh) := Finset.single_le_sum hterm_nn hk₀

private lemma exists_low_alpha_strictConvexResource {s : Finset ι} {P αHigh : ℝ}
    {φ φ' : ι → ℝ → ℝ} (hs : s.Nonempty) (hP : 0 < P) (hαHigh_pos : 0 < αHigh)
    (hB : ∀ k ∈ s, ∃ B ≥ 0, αHigh < φ' k B)
    (hφ0 : ∀ k ∈ s, φ k 0 = 0)
    (hderiv : ∀ k ∈ s, ∀ x ≥ 0, HasDerivAt (φ k) (φ' k x) x)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hderiv0 : ∀ k ∈ s, 0 ≤ φ' k 0) :
    ∃ αLow : ℝ, 0 < αLow ∧ αLow ≤ αHigh ∧
      ∑ k ∈ s, φ k (kktPoint (φ' k) αLow) < P := by
  classical
  have hη_ex : ∀ k : ι, ∃ η : ℝ, 0 < η ∧
      (k ∈ s → ∀ t ∈ Icc (0 : ℝ) η, φ k t < P / (s.card + 1)) := by
    intro k
    by_cases hk : k ∈ s
    · have hcont0 : ContinuousAt (φ k) 0 := (hderiv k hk 0 le_rfl).continuousAt
      have hdiv_pos : 0 < P / (s.card + 1) := by positivity
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 (P / (s.card + 1)) hdiv_pos
      refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), fun _ t ht ↦ ?_⟩
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      have hval := hball hdist
      rw [Real.dist_eq, hφ0 k hk, sub_zero] at hval
      exact lt_of_le_of_lt (le_abs_self _) hval
    · exact ⟨1, one_pos, fun h ↦ absurd h hk⟩
  choose η hη_pos hη_lt using hη_ex
  let αLow : ℝ := min (αHigh / 2) (s.inf' hs fun k ↦ φ' k (η k))
  have hαLow_pos : 0 < αLow := by
    refine lt_min (half_pos hαHigh_pos) ?_
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ φ' k (η k)
    change 0 < s.inf' hs fun k ↦ φ' k (η k)
    rw [hk₀_eq]
    exact lt_of_le_of_lt (hderiv0 k₀ hk₀) (hmono k₀ hk₀ le_rfl (hη_pos k₀).le (hη_pos k₀))
  have hαLow_le : αLow ≤ αHigh := (min_le_left _ _).trans (half_le_self hαHigh_pos.le)
  have hterm_lt : ∀ k ∈ s, φ k (kktPoint (φ' k) αLow) < P / (s.card + 1) := by
    intro k hk
    rcases le_or_gt αLow (φ' k 0) with hle | hgt
    · rw [kktPoint_of_le (φ' k) hle]
      exact hη_lt k hk 0 ⟨le_rfl, (hη_pos k).le⟩
    · obtain ⟨B, hB0, hαHigh_B⟩ := hB k hk
      obtain ⟨hx_pos, hx_eq⟩ :=
        kktPoint_spec_of_gt (hderiv k hk) hgt ⟨B, hB0, lt_of_le_of_lt hαLow_le hαHigh_B⟩
      have hle_η : kktPoint (φ' k) αLow ≤ η k := by
        refine (hmono k hk).le_iff_le hx_pos.le (hη_pos k).le |>.mp ?_
        rw [hx_eq]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ φ' j (η j)) hk)
      exact hη_lt k hk (kktPoint (φ' k) αLow) ⟨hx_pos.le, hle_η⟩
  have hsum_lt : ∑ k ∈ s, φ k (kktPoint (φ' k) αLow) < ∑ _k ∈ s, P / (s.card + 1) :=
    Finset.sum_lt_sum (fun k hk ↦ (hterm_lt k hk).le)
      (let ⟨k₀, hk₀⟩ := hs; ⟨k₀, hk₀, hterm_lt k₀ hk₀⟩)
  have hcard_lt : ∑ _k ∈ s, P / (s.card + 1) < P := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨αLow, hαLow_pos, hαLow_le, hsum_lt.trans hcard_lt⟩

/-- General KKT existence, global optimality, and uniqueness-on-`s` theorem for maximizing a
separable linear objective `∑ k ∈ s, y k` subject to `0 ≤ y k` and `∑ k ∈ s, φ k (y k) ≤ P`
under differentiable costs `φ k` with strictly increasing nonnegative derivatives `φ' k` on
`[0, ∞)` and coercive growth. -/
theorem existsUnique_strictConvexResourceMax_kkt {s : Finset ι} {P : ℝ}
    {φ φ' : ι → ℝ → ℝ}
    (hs : s.Nonempty) (hP : 0 < P)
    (hφ0 : ∀ k ∈ s, φ k 0 = 0)
    (hderiv : ∀ k ∈ s, ∀ x ≥ 0, HasDerivAt (φ k) (φ' k x) x)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hderiv0 : ∀ k ∈ s, 0 ≤ φ' k 0)
    (htend : ∀ k ∈ s, Tendsto (φ k) atTop atTop) :
    ∃ nu : ℝ, 0 < nu ∧
      (∀ nu' : ℝ, 0 < nu' →
        (∃ x' : ι → ℝ,
          (∀ k ∈ s, 0 ≤ x' k ∧ 1 ≤ nu' * φ' k (x' k) ∧ x' k * (nu' * φ' k (x' k) - 1) = 0) ∧
          ∑ k ∈ s, φ k (x' k) = P) → nu' = nu) ∧
      ∃ x : ι → ℝ,
        (∀ k ∈ s, 0 ≤ x k ∧ 1 ≤ nu * φ' k (x k) ∧ x k * (nu * φ' k (x k) - 1) = 0) ∧
        ∑ k ∈ s, φ k (x k) = P ∧
        (∀ x' : ι → ℝ,
          (∀ k ∈ s, 0 ≤ x' k ∧ 1 ≤ nu * φ' k (x' k) ∧ x' k * (nu * φ' k (x' k) - 1) = 0) →
          Set.EqOn x' x s) ∧
        x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} ∧
        IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, y k)
          {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} x ∧
        (∀ y : ι → ℝ, y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} →
          IsMaxOn (fun z : ι → ℝ ↦ ∑ k ∈ s, z k)
            {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} y → Set.EqOn y x s) := by
  obtain ⟨αHigh, hαHigh_pos, hB, hP_lt_GHigh⟩ :=
    exists_high_alpha_strictConvexResource hs hφ0 hderiv hmono hderiv0 htend
  obtain ⟨αLow, hαLow_pos, hαLow_le, hGLow_lt_P⟩ :=
    exists_low_alpha_strictConvexResource hs hP hαHigh_pos hB hφ0 hderiv hmono hderiv0
  let A : Set ℝ := {α : ℝ | 0 < α ∧ ∀ k ∈ s, ∃ B ≥ 0, α < φ' k B}
  let G : ℝ → ℝ := fun α ↦ ∑ k ∈ s, φ k (kktPoint (φ' k) α)
  have hIcc_sub : Icc αLow αHigh ⊆ A := by
    intro α hα
    refine ⟨lt_of_lt_of_le hαLow_pos hα.1, fun k hk ↦ ?_⟩
    obtain ⟨B, hB0, hαHigh_B⟩ := hB k hk
    exact ⟨B, hB0, lt_of_le_of_lt hα.2 hαHigh_B⟩
  have hG_cont : ContinuousOn G A := by
    refine continuousOn_finsetSum s fun k hk ↦ ?_
    have hcont_φ : ContinuousOn (φ k) (Ici 0) :=
      fun t ht ↦ (hderiv k hk t ht).continuousAt.continuousWithinAt
    have hcont_kkt : ContinuousOn (kktPoint (φ' k)) A :=
      (kktPoint_continuousOn (hderiv k hk) (hmono k hk)).mono fun α hα ↦ ⟨hα.1, hα.2 k hk⟩
    exact hcont_φ.comp hcont_kkt fun α _ ↦ kktPoint_nonneg (φ' k) α
  obtain ⟨αStar, hαStar_mem, hαStar_eq⟩ :=
    intermediate_value_Icc hαLow_le (hG_cont.mono hIcc_sub) ⟨hGLow_lt_P.le, hP_lt_GHigh.le⟩
  have hαStar_A : αStar ∈ A := hIcc_sub hαStar_mem
  have hαStar_pos : 0 < αStar := hαStar_A.1
  let nu : ℝ := αStar⁻¹
  let x : ι → ℝ := fun k ↦ kktPoint (φ' k) αStar
  have hnu : 0 < nu := inv_pos.mpr hαStar_pos
  have hx_kkt : ∀ k ∈ s, 0 ≤ x k ∧ 1 ≤ nu * φ' k (x k) ∧ x k * (nu * φ' k (x k) - 1) = 0 := by
    intro k hk
    obtain ⟨hx_nn, hle, hcs⟩ := kktPoint_comp_slack (hderiv k hk) (hαStar_A.2 k hk)
    refine ⟨hx_nn, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hle hnu.le
      rwa [inv_mul_cancel₀ hαStar_pos.ne'] at hmul
    · have hrew : x k * (nu * φ' k (x k) - 1) = nu * (x k * (φ' k (x k) - αStar)) := by
        dsimp only [nu]
        field_simp [hαStar_pos.ne']
      rw [hrew, hcs, mul_zero]
  have hsat : ∑ k ∈ s, φ k (x k) = P := hαStar_eq
  obtain ⟨hx_feas, hx_max, hx_uniq⟩ :=
    strictConvexResource_optimality hderiv hmono hnu hx_kkt hsat
  refine ⟨nu, hnu, fun nu' hnu' ⟨x', hx'_kkt, hsat'⟩ ↦ ?_,
    x, hx_kkt, hsat, fun x' hx'_kkt k hk ↦
      strictConvexResource_kkt_unique (hmono k hk) hnu (hx'_kkt k hk) (hx_kkt k hk),
    hx_feas, hx_max, hx_uniq⟩
  obtain ⟨hx'_feas, hx'_max, _⟩ :=
    strictConvexResource_optimality hderiv hmono hnu' hx'_kkt hsat'
  have hEqOn : Set.EqOn x' x s := hx_uniq x' hx'_feas hx'_max
  have hex_pos : ∃ k ∈ s, 0 < x k := by
    by_contra hno
    push Not at hno
    have hx0 : ∀ k ∈ s, x k = 0 := fun k hk ↦ le_antisymm (hno k hk) (hx_kkt k hk).1
    have hsum0 : ∑ k ∈ s, φ k (x k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hx0 k hk, hφ0 k hk]
    linarith
  obtain ⟨k₁, hk₁, hxk₁_pos⟩ := hex_pos
  have hcs1 : nu * φ' k₁ (x k₁) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hx_kkt k₁ hk₁).2.2).resolve_left hxk₁_pos.ne')
  have hxk₁'_eq : x' k₁ = x k₁ := hEqOn hk₁
  have hcs1' : nu' * φ' k₁ (x k₁) = 1 := by
    have h := (hx'_kkt k₁ hk₁).2.2
    rw [hxk₁'_eq] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hxk₁_pos.ne')
  have hφ'k₁_pos : 0 < φ' k₁ (x k₁) :=
    lt_of_le_of_lt (hderiv0 k₁ hk₁) (hmono k₁ hk₁ le_rfl hxk₁_pos.le hxk₁_pos)
  exact mul_right_cancel₀ hφ'k₁_pos.ne' (hcs1'.trans hcs1.symm)

/-- Strictly positive interior optimality when `φ' k 0` is constant across `k ∈ s` and
nonnegative. -/
theorem existsUnique_strictConvexResourceMax_of_const_deriv_zero {s : Finset ι} {P : ℝ}
    {φ φ' : ι → ℝ → ℝ}
    (hs : s.Nonempty) (hP : 0 < P)
    (hφ0 : ∀ k ∈ s, φ k 0 = 0)
    (hderiv : ∀ k ∈ s, ∀ x ≥ 0, HasDerivAt (φ k) (φ' k x) x)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hderiv0 : ∀ k ∈ s, 0 ≤ φ' k 0)
    (hconst : ∀ j ∈ s, ∀ k ∈ s, φ' j 0 = φ' k 0)
    (htend : ∀ k ∈ s, Tendsto (φ k) atTop atTop) :
    ∃ nu : ℝ, 0 < nu ∧
      (∀ nu' : ℝ, 0 < nu' →
        (∃ x' : ι → ℝ, (∀ k ∈ s, 0 < x' k ∧ nu' * φ' k (x' k) = 1) ∧
          ∑ k ∈ s, φ k (x' k) = P) → nu' = nu) ∧
      ∃ x : ι → ℝ,
        (∀ k ∈ s, 0 < x k ∧ nu * φ' k (x k) = 1) ∧
        ∑ k ∈ s, φ k (x k) = P ∧
        (∀ x' : ι → ℝ, (∀ k ∈ s, 0 < x' k ∧ nu * φ' k (x' k) = 1) → Set.EqOn x' x s) ∧
        x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} ∧
        IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, y k)
          {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} x ∧
        (∀ y : ι → ℝ, y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} →
          IsMaxOn (fun z : ι → ℝ ↦ ∑ k ∈ s, z k)
            {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} y → Set.EqOn y x s) := by
  obtain ⟨nu, hnu, hnu_uniq, x, hx_kkt, hsat, hx_uniq, hx_feas, hx_max, hx_opt_uniq⟩ :=
    existsUnique_strictConvexResourceMax_kkt hs hP hφ0 hderiv hmono hderiv0 htend
  have hex_pos : ∃ k₀ ∈ s, 0 < x k₀ := by
    by_contra hno
    push Not at hno
    have hx0 : ∀ k ∈ s, x k = 0 := fun k hk ↦ le_antisymm (hno k hk) (hx_kkt k hk).1
    have hsum0 : ∑ k ∈ s, φ k (x k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hx0 k hk, hφ0 k hk]
    linarith
  obtain ⟨k₀, hk₀, hxk₀_pos⟩ := hex_pos
  have hk₀_eq : nu * φ' k₀ (x k₀) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hx_kkt k₀ hk₀).2.2).resolve_left hxk₀_pos.ne')
  have hlt1 : ∀ k ∈ s, nu * φ' k 0 < 1 := by
    intro k hk
    rw [hconst k hk k₀ hk₀, ← hk₀_eq]
    exact mul_lt_mul_of_pos_left (hmono k₀ hk₀ le_rfl hxk₀_pos.le hxk₀_pos) hnu
  have hx_int : ∀ k ∈ s, 0 < x k ∧ nu * φ' k (x k) = 1 := by
    intro k hk
    obtain ⟨hx_nn, hge1, hcs⟩ := hx_kkt k hk
    have hx_ne : x k ≠ 0 := by
      intro hx0
      rw [hx0] at hge1
      linarith [hlt1 k hk]
    exact ⟨lt_of_le_of_ne hx_nn hx_ne.symm,
      sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_left hx_ne)⟩
  refine ⟨nu, hnu, fun nu' hnu' ⟨x', hx'_int, hsat'⟩ ↦
    hnu_uniq nu' hnu' ⟨x', fun k hk ↦ ⟨(hx'_int k hk).1.le, (hx'_int k hk).2.ge,
      by rw [(hx'_int k hk).2, sub_self, mul_zero]⟩, hsat'⟩,
    x, hx_int, hsat, fun x' hx'_int ↦
      hx_uniq x' fun k hk ↦ ⟨(hx'_int k hk).1.le, (hx'_int k hk).2.ge,
        by rw [(hx'_int k hk).2, sub_self, mul_zero]⟩,
    hx_feas, hx_max, hx_opt_uniq⟩

/-- Interior strictly positive existence, global optimality, and uniqueness-on-`s` theorem for
maximizing `∑ k ∈ s, y k` subject to `0 ≤ y k` and `∑ k ∈ s, φ k (y k) ≤ P` when `φ' k 0 = 0`. -/
theorem existsUnique_strictConvexResourceMax {s : Finset ι} {P : ℝ}
    {φ φ' : ι → ℝ → ℝ}
    (hs : s.Nonempty) (hP : 0 < P)
    (hφ0 : ∀ k ∈ s, φ k 0 = 0)
    (hderiv : ∀ k ∈ s, ∀ x ≥ 0, HasDerivAt (φ k) (φ' k x) x)
    (hmono : ∀ k ∈ s, StrictMonoOn (φ' k) (Ici 0))
    (hderiv0 : ∀ k ∈ s, φ' k 0 = 0)
    (htend : ∀ k ∈ s, Tendsto (φ k) atTop atTop) :
    ∃ nu : ℝ, 0 < nu ∧
      (∀ nu' : ℝ, 0 < nu' →
        (∃ x' : ι → ℝ, (∀ k ∈ s, 0 < x' k ∧ nu' * φ' k (x' k) = 1) ∧
          ∑ k ∈ s, φ k (x' k) = P) → nu' = nu) ∧
      ∃ x : ι → ℝ,
        (∀ k ∈ s, 0 < x k ∧ nu * φ' k (x k) = 1) ∧
        ∑ k ∈ s, φ k (x k) = P ∧
        (∀ x' : ι → ℝ, (∀ k ∈ s, 0 < x' k ∧ nu * φ' k (x' k) = 1) → Set.EqOn x' x s) ∧
        x ∈ {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} ∧
        IsMaxOn (fun y : ι → ℝ ↦ ∑ k ∈ s, y k)
          {y : ι → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧ ∑ k ∈ s, φ k (y k) ≤ P} x ∧
        (∀ y : ι → ℝ, y ∈ {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} →
          IsMaxOn (fun z : ι → ℝ ↦ ∑ k ∈ s, z k)
            {z : ι → ℝ | (∀ k ∈ s, 0 ≤ z k) ∧ ∑ k ∈ s, φ k (z k) ≤ P} y → Set.EqOn y x s) :=
  existsUnique_strictConvexResourceMax_of_const_deriv_zero hs hP hφ0 hderiv hmono
    (fun k hk ↦ (hderiv0 k hk).ge) (fun j hj k hk ↦ (hderiv0 j hj).trans (hderiv0 k hk).symm) htend

end StrictConvexResourceAllocation

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` weighted water-filling witness with weights `(2, 1)`, unit gains `(1, 1)`,
budget `P = 1`, unique water level `lam = 1`, active first channel `p* 0 = 1 > 0`, inactive
second channel `p* 1 = 0`, and unique global optimality for both `Real.log` and `Real.logb 2`. -/
theorem exists_waterfilling_witness_fin2 :
    ∃ (w g : Fin 2 → ℝ) (P lam : ℝ),
      (∀ k : Fin 2, 0 < w k) ∧ (∀ k : Fin 2, 0 < g k) ∧ 0 < P ∧ 0 < lam ∧
      waterLevelTotal w g Finset.univ lam = P ∧
      waterfillingAlloc w g lam 0 = 1 ∧ waterfillingAlloc w g lam 1 = 0 ∧
      IsMaxOn (fun p : Fin 2 → ℝ ↦ ∑ k : Fin 2, w k * Real.log (1 + g k * p k))
        {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k) ∧ ∑ k : Fin 2, p k ≤ P}
        (waterfillingAlloc w g lam) ∧
      IsMaxOn (fun p : Fin 2 → ℝ ↦ ∑ k : Fin 2, w k * Real.logb 2 (1 + g k * p k))
        {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k) ∧ ∑ k : Fin 2, p k ≤ P}
        (waterfillingAlloc w g lam) := by
  let w : Fin 2 → ℝ := ![2, 1]
  let g : Fin 2 → ℝ := ![1, 1]
  have hw : ∀ k : Fin 2, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hg : ∀ k : Fin 2, 0 < g k := fun k ↦ by fin_cases k <;> norm_num [g]
  have htot : waterLevelTotal w g Finset.univ 1 = 1 := by
    simp [waterLevelTotal_def, Fin.sum_univ_two, w, g]
    norm_num
  have hp0 : waterfillingAlloc w g 1 0 = 1 := by simp [w, g]; norm_num
  have hp1 : waterfillingAlloc w g 1 1 = 0 := by simp [w, g]
  have hset : {p : Fin 2 → ℝ | (∀ k ∈ Finset.univ, 0 ≤ p k) ∧ ∑ k : Fin 2, p k ≤ 1} =
      {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k) ∧ ∑ k : Fin 2, p k ≤ 1} := by
    ext p
    simp
  have hlog := isMaxOn_waterfillingAlloc_log (fun k _ ↦ hw k) (fun k _ ↦ hg k) one_pos htot
  have hlogb := isMaxOn_waterfillingAlloc_logb (fun k _ ↦ hw k) (fun k _ ↦ hg k) one_pos htot
  rw [hset] at hlog hlogb
  exact ⟨w, g, 1, 1, hw, hg, one_pos, one_pos, htot, hp0, hp1, hlog, hlogb⟩

/-- Concrete `Fin 2` linear-over-quadratic witness with `a = (1, 4)`, `b = (3, 8)`, `P = 1`,
closed-form multiplier `nu = 5 / 2`, unique global maximizer `x* = (3 / 5, 2 / 5)` attaining
optimal value `5`, and explicit KKT certificate. -/
theorem exists_quadResource_witness_fin2 :
    ∃ (a b x : Fin 2 → ℝ) (P nu : ℝ),
      (∀ k : Fin 2, 0 < a k) ∧ (∀ k : Fin 2, 0 < b k) ∧ 0 < P ∧
      nu = quadResourceMultiplier a b Finset.univ P ∧ nu = 5 / 2 ∧
      x = quadResourceAlloc a b nu ∧ x 0 = 3 / 5 ∧ x 1 = 2 / 5 ∧
      IsQuadResourceKKT a b Finset.univ P x 0 nu ∧
      ∑ k : Fin 2, b k * x k = 5 ∧
      IsMaxOn (fun y : Fin 2 → ℝ ↦ ∑ k : Fin 2, b k * y k)
        {y : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ y k) ∧ ∑ k : Fin 2, a k * y k ^ 2 ≤ P} x := by
  let a : Fin 2 → ℝ := ![1, 4]
  let b : Fin 2 → ℝ := ![3, 8]
  have ha : ∀ k : Fin 2, 0 < a k := fun k ↦ by fin_cases k <;> norm_num [a]
  have hb : ∀ k : Fin 2, 0 < b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have hnu_eq : quadResourceMultiplier a b Finset.univ 1 = 5 / 2 := by
    rw [quadResourceMultiplier_def]
    have hsum : ∑ k : Fin 2, b k ^ 2 / a k = 25 := by
      simp [Fin.sum_univ_two, a, b]
      norm_num
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  let nu : ℝ := quadResourceMultiplier a b Finset.univ 1
  let x : Fin 2 → ℝ := quadResourceAlloc a b nu
  have hx0 : x 0 = 3 / 5 := by
    simp [x, nu, hnu_eq, a, b]
    norm_num
  have hx1 : x 1 = 2 / 5 := by
    simp [x, nu, hnu_eq, a, b]
    norm_num
  have hobj : ∑ k : Fin 2, b k * x k = 5 := by
    simp [Fin.sum_univ_two, hx0, hx1, b]
    norm_num
  have hkkt := isQuadResourceKKT_quadResourceAlloc Finset.univ_nonempty
    (fun k _ ↦ ha k) (fun k _ ↦ hb k) one_pos
  have hmax := ((isQuadResourceMax_iff_kkt Finset.univ_nonempty
    (fun k _ ↦ ha k) (fun k _ ↦ hb k) one_pos x).mpr ⟨0, nu, hkkt⟩).2
  have hset : {y : Fin 2 → ℝ | (∀ k ∈ Finset.univ, 0 ≤ y k) ∧ ∑ k : Fin 2, a k * y k ^ 2 ≤ 1} =
      {y : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ y k) ∧ ∑ k : Fin 2, a k * y k ^ 2 ≤ 1} := by
    ext y
    simp
  rw [hset] at hmax
  exact ⟨a, b, x, 1, nu, ha, hb, one_pos, rfl, hnu_eq, rfl, hx0, hx1, hkkt, hobj, hmax⟩

/-- Concrete `Fin 2` strictly convex cubic-cost witness with `φ₀(t) = t^3`, `φ₁(t) = 4 t^3`,
and `P = 12`, where `nu = 1 / 12` and `x* = (2, 1)` uniquely achieve the interior KKT
optimum `3`. -/
theorem exists_strictConvexResource_witness_fin2 :
    ∃ (φ φ' : Fin 2 → ℝ → ℝ) (P nu : ℝ) (x : Fin 2 → ℝ),
      0 < P ∧ 0 < nu ∧ nu = 1 / 12 ∧ x 0 = 2 ∧ x 1 = 1 ∧
      (∀ k : Fin 2, φ k 0 = 0) ∧
      (∀ k : Fin 2, ∀ t ≥ 0, HasDerivAt (φ k) (φ' k t) t) ∧
      (∀ k : Fin 2, StrictMonoOn (φ' k) (Ici 0)) ∧
      (∀ k : Fin 2, φ' k 0 = 0) ∧
      (∀ k : Fin 2, Tendsto (φ k) atTop atTop) ∧
      (∀ k : Fin 2, 0 < x k ∧ nu * φ' k (x k) = 1) ∧
      ∑ k : Fin 2, φ k (x k) = P ∧
      IsMaxOn (fun y : Fin 2 → ℝ ↦ ∑ k : Fin 2, y k)
        {y : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ y k) ∧ ∑ k : Fin 2, φ k (y k) ≤ P} x := by
  let φ : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then t ^ 3 else 4 * t ^ 3
  let φ' : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then 3 * t ^ 2 else 12 * t ^ 2
  let x : Fin 2 → ℝ := ![2, 1]
  have hφ0 : ∀ k : Fin 2, φ k 0 = 0 := fun k ↦ by fin_cases k <;> simp [φ]
  have hderiv : ∀ k : Fin 2, ∀ t ≥ 0, HasDerivAt (φ k) (φ' k t) t := by
    intro k t _
    fin_cases k
    · convert hasDerivAt_pow 3 t using 1 <;> simp [φ, φ']
    · convert (hasDerivAt_pow 3 t).const_mul 4 using 1
      · ext y; simp [φ]
      · simp [φ']; ring
  have hmono : ∀ k : Fin 2, StrictMonoOn (φ' k) (Ici 0) := by
    intro k u hu v _ huv
    fin_cases k <;> dsimp only [φ'] <;> split_ifs <;> nlinarith [show 0 ≤ u from hu]
  have hderiv0 : ∀ k : Fin 2, φ' k 0 = 0 := fun k ↦ by fin_cases k <;> simp [φ']
  have htend : ∀ k : Fin 2, Tendsto (φ k) atTop atTop := by
    intro k
    fin_cases k
    · exact tendsto_pow_atTop (show 3 ≠ 0 by norm_num)
    · exact tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_pow_atTop (show 3 ≠ 0 by norm_num))
  have hkkt : ∀ k : Fin 2, 0 < x k ∧ (1 / 12 : ℝ) * φ' k (x k) = 1 := by
    intro k
    fin_cases k
    · simp [x, φ']; norm_num
    · simp [x, φ']
  have hsat : ∑ k : Fin 2, φ k (x k) = 12 := by
    simp [Fin.sum_univ_two, φ, x]
    norm_num
  have hopt := strictConvexResource_optimality (s := Finset.univ)
    (fun k _ ↦ hderiv k) (fun k _ ↦ hmono k) (by norm_num : (0 : ℝ) < 1 / 12)
    (fun k _ ↦ ⟨(hkkt k).1.le, (hkkt k).2.ge, by rw [(hkkt k).2, sub_self, mul_zero]⟩) hsat
  have hmax := hopt.2.1
  have hset : {y : Fin 2 → ℝ | (∀ k ∈ Finset.univ, 0 ≤ y k) ∧ ∑ k : Fin 2, φ k (y k) ≤ 12} =
      {y : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ y k) ∧ ∑ k : Fin 2, φ k (y k) ≤ 12} := by
    ext y
    simp
  rw [hset] at hmax
  exact ⟨φ, φ', 12, 1 / 12, x, by norm_num, by norm_num, rfl, rfl, rfl,
    hφ0, hderiv, hmono, hderiv0, htend, hkkt, hsat, hmax⟩

/-- Sharpness witness for `existsUnique_strictConvexResourceMax`: when `0 ≤ φ' k 0` holds
without `φ' k 0 = 0` (`φ₀(t) = t + t^2`, `φ₁(t) = 10 t + t^2`, `P = 1 / 100`), all hypotheses of
`existsUnique_strictConvexResourceMax_kkt` hold, yet no `nu > 0` and `x` can satisfy the strict
interior condition `(∀ k, 0 < x k ∧ nu * φ' k (x k) = 1) ∧ ∑ k, φ k (x k) = P` because the
second coordinate is active on the boundary `x 1 = 0`. -/
theorem exists_strictConvexResource_boundary_witness_fin2 :
    ∃ (φ φ' : Fin 2 → ℝ → ℝ) (P : ℝ),
      0 < P ∧
      (∀ k : Fin 2, φ k 0 = 0) ∧
      (∀ k : Fin 2, ∀ t ≥ 0, HasDerivAt (φ k) (φ' k t) t) ∧
      (∀ k : Fin 2, StrictMonoOn (φ' k) (Ici 0)) ∧
      (∀ k : Fin 2, 0 ≤ φ' k 0) ∧
      (∀ k : Fin 2, Tendsto (φ k) atTop atTop) ∧
      ¬ ∃ (nu : ℝ) (x : Fin 2 → ℝ),
        0 < nu ∧ (∀ k : Fin 2, 0 < x k ∧ nu * φ' k (x k) = 1) ∧ ∑ k : Fin 2, φ k (x k) = P := by
  let φ : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then t + t ^ 2 else 10 * t + t ^ 2
  let φ' : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then 1 + 2 * t else 10 + 2 * t
  have hφ0 : ∀ k : Fin 2, φ k 0 = 0 := fun k ↦ by fin_cases k <;> simp [φ]
  have hderiv : ∀ k : Fin 2, ∀ t ≥ 0, HasDerivAt (φ k) (φ' k t) t := by
    intro k t _
    fin_cases k
    · convert (hasDerivAt_id t).add (hasDerivAt_pow 2 t) using 1
      · ext y; simp [φ]
      · simp [φ']
    · convert ((hasDerivAt_id t).const_mul 10).add (hasDerivAt_pow 2 t) using 1
      · ext y; simp [φ]
      · simp [φ']
  have hmono : ∀ k : Fin 2, StrictMonoOn (φ' k) (Ici 0) := by
    intro k u _ v _ huv
    fin_cases k <;> dsimp only [φ'] <;> split_ifs <;> linarith
  have hderiv0 : ∀ k : Fin 2, 0 ≤ φ' k 0 := fun k ↦ by fin_cases k <;> simp [φ']
  have htend : ∀ k : Fin 2, Tendsto (φ k) atTop atTop := by
    intro k
    fin_cases k
    · exact tendsto_id.atTop_add_atTop (tendsto_pow_atTop (show 2 ≠ 0 by norm_num))
    · exact (tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id).atTop_add_atTop
        (tendsto_pow_atTop (show 2 ≠ 0 by norm_num))
  refine ⟨φ, φ', 1 / 100, by norm_num, hφ0, hderiv, hmono, hderiv0, htend, ?_⟩
  rintro ⟨nu, x, hnu, hint, hsat⟩
  have h0 := (hint 0).2
  have h1 := (hint 1).2
  simp only [φ', Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1
  have hderiv_eq : 1 + 2 * x 0 = 10 + 2 * x 1 := mul_left_cancel₀ hnu.ne' (h0.trans h1.symm)
  have hx1_pos : 0 < x 1 := (hint 1).1
  have hx0_gt : (9 / 2 : ℝ) < x 0 := by linarith
  have hsum_eq : ∑ k : Fin 2, φ k (x k) = (x 0 + x 0 ^ 2) + (10 * x 1 + x 1 ^ 2) := by
    simp [Fin.sum_univ_two, φ]
  nlinarith

end Witnesses

end Optimization
