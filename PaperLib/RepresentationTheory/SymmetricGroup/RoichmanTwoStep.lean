module

public import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanCorner
public import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew

/-!
# Bulk Single-Step Rim-Hook Decay Bounds for Roichman's Theorem

This module proves the bulk single-step rim-hook weight decay lemmas (`[2, 2]` and `[r]` for
`r ≥ 3`) on Young diagrams with `100 ≤ D.card` and bounded first row/column ratio, used in the
unconditional proof of Roichman's symmetric-group character ratio bound
(`TauCeti.roichman_spechtChar_bound`).

## Main declarations

- `PaperLib.Roichman.rimHookWeight_two_two_le`.
- `PaperLib.Roichman.rimHookWeight_single_le_of_ge_three`.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram

/-! ### 4. Bulk Single-Step Decay: Lemma B1 (`[2, 2]`) and Lemma B2 (`[r]`, `r ≥ 3`) -/

/-- Helper for Lemma B1 & B2: for a corner `c₀ = (r₀, s₀)` of `D` with `1 ≤ r₀`, `2 ≤ s₀`, and
`100 ≤ D.card`, if `L = (r₀, s₀ - 1)` is a corner of `D.erase c₀` and `ν_H = (D.erase c₀).erase L`,
then `cornerProb ν_H (r₀, s₀ - 2) ≤ 3 / 4` whenever `(r₀, s₀ - 2)` is a corner of `ν_H`. -/
private theorem cornerProb_leftTwo_le {D : YoungDiagram} {c₀ : ℕ × ℕ}
    (hcard : 100 ≤ D.card) (hc₀ : D.IsCorner c₀) (hr₀ : 1 ≤ c₀.1) (hs₀ : 2 ≤ c₀.2)
    (hL : (D.erase c₀).IsCorner (c₀.1, c₀.2 - 1))
    (hL₂ : ((D.erase c₀).erase (c₀.1, c₀.2 - 1)).IsCorner (c₀.1, c₀.2 - 2)) :
    cornerProb ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) (c₀.1, c₀.2 - 2) ≤ 3 / 4 := by
  set ν := (D.erase c₀).erase (c₀.1, c₀.2 - 1)
  have hν_card : ν.card + 2 = D.card := by
    have h1 := hc₀.card_erase; have h2 := hL.card_erase; dsimp [ν]; omega
  have hrect : (c₀.1 + 1) * (c₀.2 + 1) ≤ D.card := rect_card_le_of_mem hc₀.mem
  have harm : ∀ i < c₀.1, 2 ≤ ν.armLength (i, c₀.2 - 2) := fun i hi => by
    have hmem : (i, c₀.2) ∈ ν := by
      rw [hL.mem_erase_iff, hc₀.mem_erase_iff]
      refine ⟨⟨D.up_left_mem hi.le le_rfl hc₀.mem, ?_⟩, ?_⟩
      · intro h; have := congrArg Prod.fst h; omega
      · intro h; have := congrArg Prod.fst h; omega
    have hlt := mem_iff_lt_rowLen.mp hmem
    rw [armLength_def]
    dsimp only
    omega
  rw [cornerProb_eq_prod_hookLength hL₂]
  have hrow := prod_row_hookLength_le hL₂
  have hcol := prod_col_hookLength_le_of_missing_two_three hL₂ harm
  have hcol_nn : 0 ≤ ∏ i ∈ Finset.range c₀.1,
      (ν.hookLength (i, c₀.2 - 2) : ℝ) / ((ν.hookLength (i, c₀.2 - 2) : ℝ) - 1) :=
    Finset.prod_nonneg fun i hi => by
      have h2 : (2 : ℝ) ≤ (ν.hookLength (i, c₀.2 - 2) : ℝ) := by
        exact_mod_cast (show 2 ≤ ν.hookLength (i, c₀.2 - 2) by
          rw [hookLength_def, legLength_def, hL₂.colLen_eq_fst_add_one]
          have := Finset.mem_range.mp hi; omega)
      have h1 : (0 : ℝ) < (ν.hookLength (i, c₀.2 - 2) : ℝ) - 1 := by linarith
      positivity
  have hprod_le :
      (∏ j ∈ Finset.range (c₀.2 - 2),
          (ν.hookLength (c₀.1, j) : ℝ) / ((ν.hookLength (c₀.1, j) : ℝ) - 1)) *
        (∏ i ∈ Finset.range c₀.1,
          (ν.hookLength (i, c₀.2 - 2) : ℝ) / ((ν.hookLength (i, c₀.2 - 2) : ℝ) - 1)) ≤
        ((c₀.2 - 2 : ℕ) + 1 : ℝ) * ((c₀.1 + 3 : ℝ) / 3) :=
    mul_le_mul hrow hcol hcol_nn (by positivity)
  have hν_pos : (0 : ℝ) < (ν.card : ℝ) := by exact_mod_cast (by omega : 0 < ν.card)
  have hrectR : ((c₀.1 : ℝ) + 1) * ((c₀.2 : ℝ) + 1) ≤ (D.card : ℝ) := by exact_mod_cast hrect
  have hcardR : (100 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hcard
  have hνR : (ν.card : ℝ) = (D.card : ℝ) - 2 := by
    have : (ν.card : ℝ) + 2 = (D.card : ℝ) := by exact_mod_cast hν_card
    linarith
  have hrR : (1 : ℝ) ≤ (c₀.1 : ℝ) := by exact_mod_cast hr₀
  have hsR : (2 : ℝ) ≤ (c₀.2 : ℝ) := by exact_mod_cast hs₀
  have hs_sub : ((c₀.2 - 2 : ℕ) : ℝ) = (c₀.2 : ℝ) - 2 := by
    rw [Nat.cast_sub hs₀]; norm_num
  have hstep1 :
      (1 / (ν.card : ℝ)) *
          (∏ j ∈ Finset.range (c₀.2 - 2),
            (ν.hookLength (c₀.1, j) : ℝ) / ((ν.hookLength (c₀.1, j) : ℝ) - 1)) *
          (∏ i ∈ Finset.range c₀.1,
            (ν.hookLength (i, c₀.2 - 2) : ℝ) / ((ν.hookLength (i, c₀.2 - 2) : ℝ) - 1)) ≤
        (((c₀.2 - 2 : ℕ) + 1 : ℝ) * ((c₀.1 + 3 : ℝ) / 3)) / (ν.card : ℝ) := by
    calc
      (1 / (ν.card : ℝ)) * _ * _
        = (1 / (ν.card : ℝ)) * (_ * _) := by ring
      _ ≤ (1 / (ν.card : ℝ)) * (((c₀.2 - 2 : ℕ) + 1 : ℝ) * ((c₀.1 + 3 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = _ := by ring
  refine hstep1.trans ?_
  rw [div_le_iff₀ hν_pos, hs_sub, hνR]
  nlinarith

/-- Helper for Lemma B1: in the same configuration, if `U = (r₀ - 1, s₀)` is a corner of `ν_H`,
then `cornerProb ν_H U ≤ 91 / 100`. -/
private theorem cornerProb_up_in_nuH_le {D : YoungDiagram} {c₀ : ℕ × ℕ}
    (hcard : 100 ≤ D.card) (hc₀ : D.IsCorner c₀) (hr₀ : 1 ≤ c₀.1) (hs₀ : 2 ≤ c₀.2)
    (hL : (D.erase c₀).IsCorner (c₀.1, c₀.2 - 1))
    (hU : ((D.erase c₀).erase (c₀.1, c₀.2 - 1)).IsCorner (c₀.1 - 1, c₀.2)) :
    cornerProb ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) (c₀.1 - 1, c₀.2) ≤ 91 / 100 := by
  set ν := (D.erase c₀).erase (c₀.1, c₀.2 - 1)
  have hν_card : ν.card + 2 = D.card := by
    have h1 := hc₀.card_erase; have h2 := hL.card_erase; dsimp [ν]; omega
  have hrect : (c₀.1 + 1) * (c₀.2 + 1) ≤ D.card := rect_card_le_of_mem hc₀.mem
  have hleg : ∀ j < c₀.2 - 1, 1 ≤ ν.legLength (c₀.1 - 1, j) := fun j hj => by
    have hmem : (c₀.1, j) ∈ ν := by
      rw [hL.mem_erase_iff, hc₀.mem_erase_iff]
      refine ⟨⟨D.up_left_mem le_rfl (by omega) hc₀.mem, ?_⟩, ?_⟩
      · intro h; have := congrArg Prod.snd h; omega
      · intro h; have := congrArg Prod.snd h; omega
    have hlt := mem_iff_lt_colLen.mp hmem
    rw [legLength_def]
    dsimp only
    omega
  rw [cornerProb_eq_prod_hookLength hU]
  have hrow := prod_row_hookLength_le_of_missing_three hU (by omega) hleg
  have hcol := prod_col_hookLength_le hU
  have hcol_nn : 0 ≤ ∏ i ∈ Finset.range (c₀.1 - 1),
      (ν.hookLength (i, c₀.2) : ℝ) / ((ν.hookLength (i, c₀.2) : ℝ) - 1) :=
    Finset.prod_nonneg fun i hi => by
      have h2 : (2 : ℝ) ≤ (ν.hookLength (i, c₀.2) : ℝ) := by
        exact_mod_cast (show 2 ≤ ν.hookLength (i, c₀.2) by
          rw [hookLength_def, legLength_def, hU.colLen_eq_fst_add_one]
          have := Finset.mem_range.mp hi; omega)
      have h1 : (0 : ℝ) < (ν.hookLength (i, c₀.2) : ℝ) - 1 := by linarith
      positivity
  have hprod_le :
      (∏ j ∈ Finset.range c₀.2,
          (ν.hookLength (c₀.1 - 1, j) : ℝ) / ((ν.hookLength (c₀.1 - 1, j) : ℝ) - 1)) *
        (∏ i ∈ Finset.range (c₀.1 - 1),
          (ν.hookLength (i, c₀.2) : ℝ) / ((ν.hookLength (i, c₀.2) : ℝ) - 1)) ≤
        (2 * (c₀.2 + 2 : ℝ) / 3) * ((c₀.1 - 1 : ℕ) + 1 : ℝ) :=
    mul_le_mul hrow hcol hcol_nn (by positivity)
  have hν_pos : (0 : ℝ) < (ν.card : ℝ) := by exact_mod_cast (by omega : 0 < ν.card)
  have hrectR : ((c₀.1 : ℝ) + 1) * ((c₀.2 : ℝ) + 1) ≤ (D.card : ℝ) := by exact_mod_cast hrect
  have hcardR : (100 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hcard
  have hνR : (ν.card : ℝ) = (D.card : ℝ) - 2 := by
    have : (ν.card : ℝ) + 2 = (D.card : ℝ) := by exact_mod_cast hν_card
    linarith
  have hr_sub : ((c₀.1 - 1 : ℕ) : ℝ) + 1 = (c₀.1 : ℝ) := by
    rw [Nat.cast_sub hr₀]; norm_num
  have hrR : (1 : ℝ) ≤ (c₀.1 : ℝ) := by exact_mod_cast hr₀
  have hsR : (2 : ℝ) ≤ (c₀.2 : ℝ) := by exact_mod_cast hs₀
  have hstep1 :
      (1 / (ν.card : ℝ)) *
          (∏ j ∈ Finset.range c₀.2,
            (ν.hookLength (c₀.1 - 1, j) : ℝ) / ((ν.hookLength (c₀.1 - 1, j) : ℝ) - 1)) *
          (∏ i ∈ Finset.range (c₀.1 - 1),
            (ν.hookLength (i, c₀.2) : ℝ) / ((ν.hookLength (i, c₀.2) : ℝ) - 1)) ≤
        ((2 * (c₀.2 + 2 : ℝ) / 3) * ((c₀.1 - 1 : ℕ) + 1 : ℝ)) / (ν.card : ℝ) := by
    calc
      (1 / (ν.card : ℝ)) * _ * _
        = (1 / (ν.card : ℝ)) * (_ * _) := by ring
      _ ≤ (1 / (ν.card : ℝ)) * ((2 * (c₀.2 + 2 : ℝ) / 3) * ((c₀.1 - 1 : ℕ) + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = _ := by ring
  refine hstep1.trans ?_
  rw [div_le_iff₀ hν_pos, hr_sub, hνR]
  -- `2/3 * (s₀ + 2) * r₀ ≤ 8/9 * (r₀ + 1) * (s₀ + 1) ≤ 8/9 * n ≤ 91/100 * (n - 2)`
  have h89 : 2 * ((c₀.2 : ℝ) + 2) / 3 * (c₀.1 : ℝ) ≤
      (8 / 9 : ℝ) * (((c₀.1 : ℝ) + 1) * ((c₀.2 : ℝ) + 1)) := by
    nlinarith
  nlinarith

/-- Helper for Lemma B1: if `c₀ = (1, s₀)` is a corner of `D` with `100 ≤ D.card` and
`U = (0, s₀)` is a corner of `D.erase c₀`, then `cornerProb (D.erase c₀) U ≤ 3 / 10`. -/
private theorem cornerProb_up_of_row_one_le {D : YoungDiagram} {s₀ : ℕ}
    (hcard : 100 ≤ D.card) (hc₀ : D.IsCorner (1, s₀))
    (hU : (D.erase (1, s₀)).IsCorner (0, s₀)) :
    cornerProb (D.erase (1, s₀)) (0, s₀) ≤ 3 / 10 := by
  set μ' := D.erase (1, s₀)
  have hμ'_card : μ'.card + 1 = D.card := hc₀.card_erase
  have hrect : 2 * (s₀ + 1) ≤ D.card := by simpa using rect_card_le_of_mem hc₀.mem
  have hleg : ∀ j < s₀, 1 ≤ μ'.legLength (0, j) := fun j hj => by
    have hmem : (1, j) ∈ μ' := hc₀.mem_erase_iff.mpr
      ⟨D.up_left_mem le_rfl hj.le hc₀.mem, by intro h; have := congrArg Prod.snd h; omega⟩
    have hlt := mem_iff_lt_colLen.mp hmem
    rw [legLength_def]; dsimp only; omega
  rw [cornerProb_eq_prod_hookLength hU]
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  have hrow := prod_row_hookLength_le_of_missing_two hU hleg
  have hμ'_pos : (0 : ℝ) < (μ'.card : ℝ) := by exact_mod_cast (by omega : 0 < μ'.card)
  have hμ'R : (μ'.card : ℝ) = (D.card : ℝ) - 1 := by
    have : (μ'.card : ℝ) + 1 = (D.card : ℝ) := by exact_mod_cast hμ'_card
    linarith
  have hrectR : 2 * ((s₀ : ℝ) + 1) ≤ (D.card : ℝ) := by exact_mod_cast hrect
  have hcardR : (100 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hcard
  calc
    1 / (μ'.card : ℝ) *
        ∏ j ∈ Finset.range s₀, (μ'.hookLength (0, j) : ℝ) / ((μ'.hookLength (0, j) : ℝ) - 1)
      ≤ 1 / (μ'.card : ℝ) * ((s₀ + 2 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hrow (by positivity)
    _ ≤ 3 / 10 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hμ'_pos, hμ'R]
        nlinarith

/-- Helper for Lemma B1: when `s₀ ≥ 2`, `f^{ν_H} / f^D ≥ 1 / 10`, and
`cornerProb D c₀ > 3999 / 4000`, every corner of `ν_H` has corner probability `≤ 91 / 100`. -/
private theorem rimHookWeight_two_nuH_le {D : YoungDiagram} {c₀ : ℕ × ℕ}
    (hcard : 100 ≤ D.card) (hc₀ : D.IsCorner c₀) (hr₀ : 1 ≤ c₀.1) (hs₀ : 2 ≤ c₀.2)
    (hp₀ : 3999 / 4000 < cornerProb D c₀)
    (hL : (D.erase c₀).IsCorner (c₀.1, c₀.2 - 1))
    (hwt : (TauCeti.standardCount D : ℝ) / 10 ≤
      (TauCeti.standardCount ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) : ℝ)) :
    (rimHookWeight ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) [2] : ℝ) ≤
      (91 / 100 : ℝ) * (TauCeti.standardCount ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) : ℝ) := by
  set ν := (D.erase c₀).erase (c₀.1, c₀.2 - 1)
  have hν_card : 2 ≤ ν.card := by
    have h1 := hc₀.card_erase; have h2 := hL.card_erase; dsimp [ν]; omega
  refine rimHookWeight_two_le_of_forall_cornerProb_le hν_card fun c' hc' => ?_
  have hcor' := mem_corners.mp hc'
  by_cases hU : c' = (c₀.1 - 1, c₀.2)
  · subst hU
    exact cornerProb_up_in_nuH_le hcard hc₀ hr₀ hs₀ hL hcor'
  · by_cases hL₂ : c' = (c₀.1, c₀.2 - 2)
    · subst hL₂
      exact (cornerProb_leftTwo_le hcard hc₀ hr₀ hs₀ hL hcor').trans (by norm_num)
    · -- `c'` must be a corner of `D` distinct from `c₀`
      have hc'D : c' ∈ D := mem_of_mem_erase (mem_of_mem_erase hcor'.mem)
      have hc'_ne : c' ≠ c₀ := (hc₀.mem_erase_iff.mp (mem_of_mem_erase hcor'.mem)).2
      have hc'_neL : c' ≠ (c₀.1, c₀.2 - 1) := (hL.mem_erase_iff.mp hcor'.mem).2
      have hc'_corD : D.IsCorner c' := by
        rw [isCorner_def]
        refine ⟨hc'D, fun hr => ?_, fun hb => ?_⟩
        · have hnot : (c'.1, c'.2 + 1) ∉ ν := hcor'.right_notMem
          rw [hL.mem_erase_iff, hc₀.mem_erase_iff] at hnot
          have hor : (c'.1, c'.2 + 1) = c₀ ∨ (c'.1, c'.2 + 1) = (c₀.1, c₀.2 - 1) := by tauto
          rcases hor with heq | heq
          · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            exact hc'_neL (Prod.ext h1 (by omega))
          · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            exact hL₂ (Prod.ext h1 (by omega))
        · have hnot : (c'.1 + 1, c'.2) ∉ ν := hcor'.below_notMem
          rw [hL.mem_erase_iff, hc₀.mem_erase_iff] at hnot
          have hor : (c'.1 + 1, c'.2) = c₀ ∨ (c'.1 + 1, c'.2) = (c₀.1, c₀.2 - 1) := by tauto
          rcases hor with heq | heq
          · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            exact hU (Prod.ext (by omega) h2)
          · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            -- `(c₀.1 - 1, c₀.2) ∈ ν`, contradicting `hcor'.right_notMem`
            have hmemU : (c'.1, c'.2 + 1) ∈ ν := by
              have hcoords : (c'.1, c'.2 + 1) = (c₀.1 - 1, c₀.2) := Prod.ext (by omega) (by omega)
              rw [hcoords, hL.mem_erase_iff, hc₀.mem_erase_iff]
              refine ⟨⟨D.up_left_mem (Nat.sub_le _ 1) le_rfl hc₀.mem, ?_⟩, ?_⟩
              · intro h; have := congrArg Prod.fst h; omega
              · intro h; have := congrArg Prod.fst h; omega
            exact hcor'.right_notMem hmemU
      -- Bound `cornerProb D c' < 1 / 4000`
      have hpair : cornerProb D c' + cornerProb D c₀ ≤ 1 := by
        rw [← sum_cornerProb_eq_one (by omega : 0 < D.card)]
        have hsub : ({c', c₀} : Finset (ℕ × ℕ)) ⊆ D.corners := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_corners.mpr (by assumption)
        calc
          cornerProb D c' + cornerProb D c₀
            = ∑ x ∈ ({c', c₀} : Finset (ℕ × ℕ)), cornerProb D x := by
                rw [Finset.sum_pair hc'_ne]
          _ ≤ ∑ x ∈ D.corners, cornerProb D x :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cornerProb_nonneg D _
      have hp'_lt : cornerProb D c' < 1 / 4000 := by linarith
      -- Compare `f^{ν.erase c'} ≤ f^{D.erase c'}`
      have hle_er : ν.erase c' ≤ D.erase c' := fun x hx =>
        hc'_corD.mem_erase_iff.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx)),
          (hcor'.mem_erase_iff.mp hx).2⟩
      have hmono : (TauCeti.standardCount (ν.erase c') : ℝ) ≤
          (TauCeti.standardCount (D.erase c') : ℝ) := by
        exact_mod_cast standardCount_mono hle_er
      have hfD_pos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
        Nat.cast_pos.mpr (standardCount_pos D)
      have hfν_pos : (0 : ℝ) < (TauCeti.standardCount ν : ℝ) :=
        Nat.cast_pos.mpr (standardCount_pos ν)
      rw [cornerProb_def] at hp'_lt ⊢
      rw [div_lt_iff₀ hfD_pos] at hp'_lt
      rw [div_le_iff₀ hfν_pos]
      nlinarith

/-- **Lemma B1 (Bulk two-transposition decay)**: if `100 ≤ D.card` and
`max(D.rowLen 0, D.colLen 0) ≤ (1999 / 2000) * D.card`, then
`rimHookWeight D [2, 2] ≤ (3999 / 4000) * standardCount D`. -/
theorem rimHookWeight_two_two_le {D : YoungDiagram} (hcard : 100 ≤ D.card)
    (hrow : 2000 * D.rowLen 0 ≤ 1999 * D.card)
    (hcol : 2000 * D.colLen 0 ≤ 1999 * D.card) :
    (rimHookWeight D [2, 2] : ℝ) ≤ (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) := by
  classical
  by_cases hcase1 : ∀ c ∈ D.corners, cornerProb D c ≤ 3999 / 4000
  · -- Case 1: `W(D; [2, 2]) ≤ W(D; [2]) ≤ (3999 / 4000) * f^D`
    have hstep : rimHookWeight D [2, 2] ≤ rimHookWeight D [2] := by
      rw [rimHookWeight_cons, rimHookWeight_cons]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [rimHookWeight_nil]
      exact rimHookWeight_le_standardCount ν [2]
    have h1 : (rimHookWeight D [2, 2] : ℝ) ≤ (rimHookWeight D [2] : ℝ) := by exact_mod_cast hstep
    exact h1.trans (rimHookWeight_two_le_of_forall_cornerProb_le (by omega) hcase1)
  · -- Case 2: there exists a dominant corner `c₀ = (r₀, s₀)` with `cornerProb D c₀ > 3999 / 4000`
    push Not at hcase1
    obtain ⟨c₀, hc₀_mem, hp₀⟩ := hcase1
    have hc₀ := mem_corners.mp hc₀_mem
    have hrect_lb : (3999 / 4000 : ℝ) * (D.card : ℝ) < ((c₀.1 + 1 : ℝ) * (c₀.2 + 1 : ℝ)) := by
      have h1 := cornerProb_le_rect hc₀
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 0 < D.card)
      have := lt_of_lt_of_le hp₀ h1
      rwa [lt_div_iff₀ hD_pos] at this
    have hc₀1_le : c₀.1 + 1 ≤ D.colLen 0 := by
      have hmem : (c₀.1, 0) ∈ D := D.up_left_mem le_rfl (Nat.zero_le _) hc₀.mem
      exact mem_iff_lt_colLen.mp hmem
    have hc₀2_le : c₀.2 + 1 ≤ D.rowLen 0 := by
      have hmem : (0, c₀.2) ∈ D := D.up_left_mem (Nat.zero_le _) le_rfl hc₀.mem
      exact mem_iff_lt_rowLen.mp hmem
    have hr₀ : 1 ≤ c₀.1 := by
      by_contra h0
      have hr : c₀.1 = 0 := by omega
      rw [hr] at hrect_lb
      have hrowR : 2000 * (D.rowLen 0 : ℝ) ≤ 1999 * (D.card : ℝ) := by exact_mod_cast hrow
      have hc2R : (c₀.2 : ℝ) + 1 ≤ (D.rowLen 0 : ℝ) := by exact_mod_cast hc₀2_le
      nlinarith
    have hs₀ : 1 ≤ c₀.2 := by
      by_contra h0
      have hs : c₀.2 = 0 := by omega
      rw [hs] at hrect_lb
      have hcolR : 2000 * (D.colLen 0 : ℝ) ≤ 1999 * (D.card : ℝ) := by exact_mod_cast hcol
      have hc1R : (c₀.1 : ℝ) + 1 ≤ (D.colLen 0 : ℝ) := by exact_mod_cast hc₀1_le
      nlinarith
    have hmax_ge2 : 2 ≤ c₀.1 ∨ 2 ≤ c₀.2 := by
      by_contra h11
      have h1 : c₀.1 = 1 := by omega
      have h2 : c₀.2 = 1 := by omega
      rw [h1, h2] at hrect_lb
      have hcardR : (100 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hcard
      norm_num at hrect_lb
      linarith
    -- Define `ν_H` and `ν_V` and their indicator weights `a_H`, `a_V`
    let L : ℕ × ℕ := (c₀.1, c₀.2 - 1)
    let U : ℕ × ℕ := (c₀.1 - 1, c₀.2)
    let ν_H : YoungDiagram := (D.erase c₀).erase L
    let ν_V : YoungDiagram := (D.erase c₀).erase U
    let a_H : ℝ := if (D.erase c₀).IsCorner L then (TauCeti.standardCount ν_H : ℝ) else 0
    let a_V : ℝ := if (D.erase c₀).IsCorner U then (TauCeti.standardCount ν_V : ℝ) else 0
    have haH_nn : 0 ≤ a_H := by dsimp [a_H]; split_ifs <;> positivity
    have haV_nn : 0 ≤ a_V := by dsimp [a_V]; split_ifs <;> positivity
    have hfD_pos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
      Nat.cast_pos.mpr (standardCount_pos D)
    -- Bound `W(D; [2]) ≤ a_H + a_V + (f^D - f^{D.erase c₀})`
    have hW2_bound : (rimHookWeight D [2] : ℝ) ≤
        a_H + a_V + ((TauCeti.standardCount D : ℝ) - (TauCeti.standardCount (D.erase c₀) : ℝ)) := by
      rw [rimHookWeight_two_eq_sum_nonCorner, Nat.cast_sum, ← Finset.add_sum_erase _ _ hc₀_mem]
      -- Term for `c₀`: `B c₀ ⊆ {L, U}`
      have hc₀_term : (∑ c₂ ∈ (D.erase c₀).corners.filter (· ∉ D.corners),
            (TauCeti.standardCount ((D.erase c₀).erase c₂) : ℝ)) ≤ a_H + a_V := by
        have hLU_ne : L ≠ U := fun h => by
          have := congrArg Prod.fst h; dsimp only [L, U] at this; omega
        have hsub : (D.erase c₀).corners.filter (· ∉ D.corners) ⊆
            (({L, U} : Finset (ℕ × ℕ)).filter fun x => (D.erase c₀).IsCorner x) := by
          intro c₂ hc₂
          rw [Finset.mem_filter, mem_corners, mem_corners] at hc₂
          have hadj := (isRimHook_erase_erase_of_not_isCorner hc₀ hc₂.1 hc₂.2).1
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, hc₂.1⟩
          rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        calc
          ∑ c₂ ∈ (D.erase c₀).corners.filter (· ∉ D.corners),
              (TauCeti.standardCount ((D.erase c₀).erase c₂) : ℝ)
            ≤ ∑ c₂ ∈ ({L, U} : Finset (ℕ × ℕ)).filter (fun x => (D.erase c₀).IsCorner x),
                (TauCeti.standardCount ((D.erase c₀).erase c₂) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ c₂ ∈ ({L, U} : Finset (ℕ × ℕ)),
                if (D.erase c₀).IsCorner c₂ then
                  (TauCeti.standardCount ((D.erase c₀).erase c₂) : ℝ) else 0 :=
              Finset.sum_filter _ _
          _ = a_H + a_V := by rw [Finset.sum_pair hLU_ne]
      -- Terms for `c₁ ≠ c₀`: each `∑_{c₂ ∈ B c₁} f^{(D.erase c₁).erase c₂} ≤ f^{D.erase c₁}`
      have hrest : (∑ c₁ ∈ D.corners.erase c₀,
            (∑ c₂ ∈ (D.erase c₁).corners.filter (· ∉ D.corners),
              TauCeti.standardCount ((D.erase c₁).erase c₂) : ℕ) : ℝ) ≤
          (TauCeti.standardCount D : ℝ) - (TauCeti.standardCount (D.erase c₀) : ℝ) := by
        have hnat : ∑ c₁ ∈ D.corners.erase c₀,
              ∑ c₂ ∈ (D.erase c₁).corners.filter (· ∉ D.corners),
                TauCeti.standardCount ((D.erase c₁).erase c₂) ≤
            ∑ c₁ ∈ D.corners.erase c₀, TauCeti.standardCount (D.erase c₁) := by
          refine Finset.sum_le_sum fun c₁ hc₁ => ?_
          have hcor₁ := mem_corners.mp (Finset.mem_erase.mp hc₁).2
          have hE_pos : 0 < (D.erase c₁).card := by have := hcor₁.card_erase; omega
          rw [TauCeti.standardCount_eq_sum_corners hE_pos]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hsum_eq : ∑ c₁ ∈ D.corners.erase c₀, TauCeti.standardCount (D.erase c₁) +
            TauCeti.standardCount (D.erase c₀) = TauCeti.standardCount D := by
          rw [add_comm,
            Finset.add_sum_erase D.corners (fun x => TauCeti.standardCount (D.erase x)) hc₀_mem,
            ← TauCeti.standardCount_eq_sum_corners (by omega : 0 < D.card)]
        have h1 : (∑ c₁ ∈ D.corners.erase c₀,
              (∑ c₂ ∈ (D.erase c₁).corners.filter (· ∉ D.corners),
                TauCeti.standardCount ((D.erase c₁).erase c₂) : ℕ) : ℝ) ≤
            (∑ c₁ ∈ D.corners.erase c₀, (TauCeti.standardCount (D.erase c₁) : ℝ)) := by
          exact_mod_cast hnat
        have h2 : (∑ c₁ ∈ D.corners.erase c₀, (TauCeti.standardCount (D.erase c₁) : ℝ)) +
            (TauCeti.standardCount (D.erase c₀) : ℝ) = (TauCeti.standardCount D : ℝ) := by
          exact_mod_cast hsum_eq
        linarith
      have hcast0 : ((∑ c₂ ∈ (D.erase c₀).corners.filter (· ∉ D.corners),
            TauCeti.standardCount ((D.erase c₀).erase c₂) : ℕ) : ℝ) ≤ a_H + a_V := by
        simpa [Nat.cast_sum] using hc₀_term
      linarith
    have hp₀_mul : (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) <
        (TauCeti.standardCount (D.erase c₀) : ℝ) := by
      rw [cornerProb_def] at hp₀
      rwa [lt_div_iff₀ hfD_pos] at hp₀
    -- Subcase A: `a_H + a_V ≤ (19 / 20) * f^D`
    by_cases hsum_small : a_H + a_V ≤ (19 / 20 : ℝ) * (TauCeti.standardCount D : ℝ)
    · have hstep : (rimHookWeight D [2, 2] : ℝ) ≤ (rimHookWeight D [2] : ℝ) := by
        exact_mod_cast (by
          rw [rimHookWeight_cons, rimHookWeight_cons]
          refine Finset.sum_le_sum fun ν _ => ?_
          rw [rimHookWeight_nil]
          exact rimHookWeight_le_standardCount ν [2] : rimHookWeight D [2, 2] ≤ rimHookWeight D [2])
      linarith
    -- Subcase B: `a_H + a_V > (19 / 20) * f^D`
    push Not at hsum_small
    -- Helper: saving on a single `ν ∈ rimHookRemovals D 2`
    have hsave : ∀ ν ∈ rimHookRemovals D 2,
        (rimHookWeight ν [2] : ℝ) ≤ (91 / 100 : ℝ) * (TauCeti.standardCount ν : ℝ) →
        (TauCeti.standardCount D : ℝ) / 10 ≤ (TauCeti.standardCount ν : ℝ) →
        (rimHookWeight D [2, 2] : ℝ) ≤ (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) := by
      intro ν hν hdec hbig
      have hW2_le : (rimHookWeight D [2] : ℝ) ≤ (TauCeti.standardCount D : ℝ) := by
        exact_mod_cast rimHookWeight_le_standardCount D [2]
      have hsplit : (rimHookWeight D [2, 2] : ℝ) ≤
          (rimHookWeight D [2] : ℝ) - (9 / 100 : ℝ) * (TauCeti.standardCount ν : ℝ) := by
        rw [rimHookWeight_cons, rimHookWeight_cons, Nat.cast_sum, Nat.cast_sum,
          ← Finset.add_sum_erase _ _ hν, ← Finset.add_sum_erase _ _ hν]
        have hrest : ∑ μ ∈ (rimHookRemovals D 2).erase ν, (rimHookWeight μ [2] : ℝ) ≤
            ∑ μ ∈ (rimHookRemovals D 2).erase ν, (rimHookWeight μ [] : ℝ) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [rimHookWeight_nil]
          exact_mod_cast rimHookWeight_le_standardCount μ [2]
        rw [rimHookWeight_nil]
        linarith
      linarith
    -- Check if `s₀ ≥ 2` and `a_H ≥ f^D / 10`
    by_cases hH_good : 2 ≤ c₀.2 ∧ (TauCeti.standardCount D : ℝ) / 10 ≤ a_H
    · have hL_cor : (D.erase c₀).IsCorner L := by
        by_contra hnot
        simp only [a_H, ite_eq_right hnot] at hH_good
        linarith
      have hL_notD : ¬ D.IsCorner L := fun h =>
        h.right_notMem (by
          change (c₀.1, c₀.2 - 1 + 1) ∈ D
          rw [Nat.sub_add_cancel hs₀]; exact hc₀.mem)
      have hνH_mem : ν_H ∈ rimHookRemovals D 2 :=
        (isRimHook_erase_erase_of_not_isCorner hc₀ hL_cor hL_notD).2
      have hwt : (TauCeti.standardCount D : ℝ) / 10 ≤ (TauCeti.standardCount ν_H : ℝ) := by
        simpa [a_H, hL_cor] using hH_good.2
      exact hsave ν_H hνH_mem
        (rimHookWeight_two_nuH_le hcard hc₀ hr₀ hH_good.1 hp₀ hL_cor hwt) hwt
    -- Otherwise check if `r₀ ≥ 2` and `a_V ≥ f^D / 10` (symmetric by transpose!)
    by_cases hV_good : 2 ≤ c₀.1 ∧ (TauCeti.standardCount D : ℝ) / 10 ≤ a_V
    · have hU_cor : (D.erase c₀).IsCorner U := by
        by_contra hnot
        simp only [a_V, ite_eq_right hnot] at hV_good
        linarith
      have hU_notD : ¬ D.IsCorner U := fun h =>
        h.below_notMem (by
          change (c₀.1 - 1 + 1, c₀.2) ∈ D
          rw [Nat.sub_add_cancel hr₀]; exact hc₀.mem)
      have hνV_mem : ν_V ∈ rimHookRemovals D 2 :=
        (isRimHook_erase_erase_of_not_isCorner hc₀ hU_cor hU_notD).2
      have hwt : (TauCeti.standardCount D : ℝ) / 10 ≤ (TauCeti.standardCount ν_V : ℝ) := by
        simpa [a_V, hU_cor] using hV_good.2
      -- Apply `rimHookWeight_two_nuH_le` to `D.transpose` and `c₀.swap`!
      have hc₀t : D.transpose.IsCorner c₀.swap := by simpa using hc₀
      have hcardt : 100 ≤ D.transpose.card := by simpa [card_transpose] using hcard
      have hp₀t : 3999 / 4000 < cornerProb D.transpose c₀.swap := by
        rwa [cornerProb_transpose]
      have her1 : D.transpose.erase c₀.swap = (D.erase c₀).transpose := by
        ext ⟨i, j⟩; simp [mem_transpose, mem_erase]
      have hLt : (D.transpose.erase c₀.swap).IsCorner (c₀.swap.1, c₀.swap.2 - 1) := by
        rw [her1]; simpa [U] using hU_cor
      have her2 : (D.transpose.erase c₀.swap).erase (c₀.swap.1, c₀.swap.2 - 1) = ν_V.transpose := by
        ext ⟨i, j⟩; simp [ν_V, U, mem_transpose, mem_erase]
      have hwtt : (TauCeti.standardCount D.transpose : ℝ) / 10 ≤
          (TauCeti.standardCount
            ((D.transpose.erase c₀.swap).erase (c₀.swap.1, c₀.swap.2 - 1)) : ℝ) := by
        rw [her2, TauCeti.standardCount_transpose, TauCeti.standardCount_transpose]
        exact hwt
      have hdec_t := rimHookWeight_two_nuH_le hcardt hc₀t hs₀ hV_good.1 hp₀t hLt hwtt
      rw [her2, rimHookWeight_transpose, TauCeti.standardCount_transpose] at hdec_t
      exact hsave ν_V hνV_mem hdec_t hwt
    -- Both failed: impossible!
    exfalso
    rcases hmax_ge2 with hr2 | hs2
    · have haV_lt : a_V < (TauCeti.standardCount D : ℝ) / 10 := by
        by_contra hge; push Not at hge; exact hV_good ⟨hr2, hge⟩
      by_cases hs2' : 2 ≤ c₀.2
      · have haH_lt : a_H < (TauCeti.standardCount D : ℝ) / 10 := by
          by_contra hge; push Not at hge; exact hH_good ⟨hs2', hge⟩
        linarith
      · -- `c₀.2 = 1`: bound `a_H ≤ (3 / 10) * f^D` by transpose of `cornerProb_up_of_row_one_le`
        have hs1 : c₀.2 = 1 := by omega
        have haH_le : a_H ≤ (3 / 10 : ℝ) * (TauCeti.standardCount D : ℝ) := by
          dsimp [a_H]
          split_ifs with hL_cor
          · have hc₀_eq : c₀ = (c₀.1, 1) := Prod.ext rfl hs1
            have hc₀t : D.transpose.IsCorner (1, c₀.1) := by
              have : c₀.swap = (1, c₀.1) := Prod.ext hs1 rfl
              rw [← this]; simpa using hc₀
            have her1 : D.transpose.erase (1, c₀.1) = (D.erase c₀).transpose := by
              have : c₀.swap = (1, c₀.1) := Prod.ext hs1 rfl
              rw [← this]
              ext ⟨i, j⟩; simp [mem_transpose, mem_erase]
            have hUt : (D.transpose.erase (1, c₀.1)).IsCorner (0, c₀.1) := by
              rw [her1]
              have : L.swap = (0, c₀.1) := Prod.ext (by simp [L, hs1]) rfl
              rw [← this]; simpa using hL_cor
            have hp_le := cornerProb_up_of_row_one_le (by simpa [card_transpose] using hcard)
              hc₀t hUt
            have her2 : (D.transpose.erase (1, c₀.1)).erase (0, c₀.1) = ν_H.transpose := by
              have h1 : c₀.swap = (1, c₀.1) := Prod.ext hs1 rfl
              have h2 : L.swap = (0, c₀.1) := Prod.ext (by simp [L, hs1]) rfl
              rw [← h1, ← h2]
              ext ⟨i, j⟩; simp [ν_H, mem_transpose, mem_erase]
            rw [cornerProb_def, her2, her1, TauCeti.standardCount_transpose,
              TauCeti.standardCount_transpose] at hp_le
            have hE_le :
                (TauCeti.standardCount (D.erase c₀) : ℝ) ≤ (TauCeti.standardCount D : ℝ) := by
              exact_mod_cast standardCount_mono (erase_le D c₀)
            have hE_pos : (0 : ℝ) < (TauCeti.standardCount (D.erase c₀) : ℝ) :=
              Nat.cast_pos.mpr (standardCount_pos _)
            rw [div_le_iff₀ hE_pos] at hp_le
            linarith
          · positivity
        linarith
    · have haH_lt : a_H < (TauCeti.standardCount D : ℝ) / 10 := by
        by_contra hge; push Not at hge; exact hH_good ⟨hs2, hge⟩
      by_cases hr2' : 2 ≤ c₀.1
      · have haV_lt : a_V < (TauCeti.standardCount D : ℝ) / 10 := by
          by_contra hge; push Not at hge; exact hV_good ⟨hr2', hge⟩
        linarith
      · -- `c₀.1 = 1`: bound `a_V ≤ (3 / 10) * f^D` by `cornerProb_up_of_row_one_le`
        have hr1 : c₀.1 = 1 := by omega
        have haV_le : a_V ≤ (3 / 10 : ℝ) * (TauCeti.standardCount D : ℝ) := by
          dsimp [a_V]
          split_ifs with hU_cor
          · have hc₀' : D.IsCorner (1, c₀.2) := by
              have : c₀ = (1, c₀.2) := Prod.ext hr1 rfl
              rwa [← this]
            have hU' : (D.erase (1, c₀.2)).IsCorner (0, c₀.2) := by
              have h1 : c₀ = (1, c₀.2) := Prod.ext hr1 rfl
              have h2 : U = (0, c₀.2) := Prod.ext (by simp [U, hr1]) rfl
              rwa [← h1, ← h2]
            have hp_le := cornerProb_up_of_row_one_le hcard hc₀' hU'
            have h1 : c₀ = (1, c₀.2) := Prod.ext hr1 rfl
            have h2 : U = (0, c₀.2) := Prod.ext (by simp [U, hr1]) rfl
            rw [cornerProb_def, ← h1, ← h2] at hp_le
            have hE_le :
                (TauCeti.standardCount (D.erase c₀) : ℝ) ≤ (TauCeti.standardCount D : ℝ) := by
              exact_mod_cast standardCount_mono (erase_le D c₀)
            have hE_pos : (0 : ℝ) < (TauCeti.standardCount (D.erase c₀) : ℝ) :=
              Nat.cast_pos.mpr (standardCount_pos _)
            rw [div_le_iff₀ hE_pos] at hp_le
            linarith
          · positivity
        linarith

/-- Helper for Lemma B2: a horizontal `r`-rim-hook (`r ≥ 3`, meeting a single row `a`) has
rightmost cell `c₁ = (a, D.rowLen a - 1)` a corner of `D`, `L = (a, c₁.2 - 1)` a corner of
`D.erase c₁`, `L₂ = (a, c₁.2 - 2)` a corner of `(D.erase c₁).erase L`, and
`ν ≤ ((D.erase c₁).erase L).erase L₂`. -/
private theorem horiz_rimHook_le_erase_three {D ν : YoungDiagram} {r : ℕ}
    (hr : 3 ≤ r) (hν : ν ∈ rimHookRemovals D r) (hrow1 : (D.rimHookRows ν).card = 1) :
    ∃ c₁ ∈ D.corners, 2 ≤ c₁.2 ∧
      (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) ∧
      ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).IsCorner (c₁.1, c₁.2 - 2) ∧
      ν ≤ ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).erase (c₁.1, c₁.2 - 2) ∧
      ν.rowLen c₁.1 = D.rowLen c₁.1 - r ∧
      (∀ i ≠ c₁.1, ν.rowLen i = D.rowLen i) := by
  rw [mem_rimHookRemovals] at hν
  obtain ⟨a, b, hab_le, hab⟩ := hν.1.exists_rimHookRows_eq_Icc
  have hba : b = a := by
    rw [hab, Nat.card_Icc] at hrow1; omega
  subst b
  have hcard_row := hν.1.card_add_rowLen hab
  have hlen_ge : r ≤ D.rowLen a := by omega
  have hν_len : ν.rowLen a = D.rowLen a - r := by omega
  have hother : ∀ i ≠ a, ν.rowLen i = D.rowLen i := fun i hi =>
    rowLen_eq_of_notMem_rimHookRows hν.1.le (by rw [hab]; simp; omega)
  have hnext_le : D.rowLen (a + 1) ≤ D.rowLen a - r := by
    have := ν.rowLen_anti a (a + 1) (Nat.le_succ a)
    rw [hother (a + 1) (by omega), hν_len] at this
    exact this
  let c₁ : ℕ × ℕ := (a, D.rowLen a - 1)
  have hc₁ : D.IsCorner c₁ := by
    rw [isCorner_def]
    refine ⟨mem_iff_lt_rowLen.mpr (by omega),
      fun h => by have := mem_iff_lt_rowLen.mp h; dsimp only [c₁] at this; omega,
      fun h => by have := mem_iff_lt_rowLen.mp h; dsimp only [c₁] at this; omega⟩
  have hL : (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) := by
    rw [isCorner_def]
    refine ⟨hc₁.mem_erase_iff.mpr ⟨mem_iff_lt_rowLen.mpr (by dsimp only [c₁]; omega),
        by intro h; have := congrArg Prod.snd h; dsimp only [c₁] at this; omega⟩,
      fun h => by
        have := hc₁.mem_erase_iff.mp h
        have hlt := mem_iff_lt_rowLen.mp this.1
        dsimp only [c₁] at hlt this
        exact this.2 (Prod.ext rfl (by omega)),
      fun h => by
        have := mem_iff_lt_rowLen.mp (mem_of_mem_erase h)
        dsimp only [c₁] at this; omega⟩
  have hL₂ : ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).IsCorner (c₁.1, c₁.2 - 2) := by
    rw [isCorner_def]
    refine ⟨hL.mem_erase_iff.mpr ⟨hc₁.mem_erase_iff.mpr
          ⟨mem_iff_lt_rowLen.mpr (by dsimp only [c₁]; omega),
          by intro h; have := congrArg Prod.snd h; dsimp only [c₁] at this; omega⟩,
        by intro h; have := congrArg Prod.snd h; dsimp only [c₁] at this; omega⟩,
      fun h => by
        have h1 := hL.mem_erase_iff.mp h
        have h2 := hc₁.mem_erase_iff.mp h1.1
        have hlt := mem_iff_lt_rowLen.mp h2.1
        have : c₁.2 - 2 + 1 = c₁.2 - 1 := by dsimp only [c₁]; omega
        exact h1.2 (Prod.ext rfl this),
      fun h => by
        have := mem_iff_lt_rowLen.mp (mem_of_mem_erase (mem_of_mem_erase h))
        dsimp only [c₁] at this; omega⟩
  have hle3 : ν ≤ ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).erase (c₁.1, c₁.2 - 2) := by
    refine le_of_forall_rowLen_le fun i => ?_
    rw [hL₂.rowLen_erase, hL.rowLen_erase, hc₁.rowLen_erase]
    by_cases hi : a = i
    · subst hi; simp [c₁, hν_len]; omega
    · simp [c₁, hi, hother i (Ne.symm hi)]
  exact ⟨c₁, mem_corners.mpr hc₁, by dsimp [c₁]; omega, hL, hL₂, hle3, hν_len, hother⟩

/-- **Lemma B2 (Bulk single-cycle decay for `r ≥ 3`)**: if `100 ≤ D.card`,
`max(D.rowLen 0, D.colLen 0) ≤ (1999 / 2000) * D.card`, and `3 ≤ r ≤ D.card`, then
`rimHookWeight D [r] ≤ (7999 / 8000) * standardCount D`. -/
theorem rimHookWeight_single_le_of_ge_three {D : YoungDiagram} {r : ℕ}
    (hcard : 100 ≤ D.card)
    (hrow : 2000 * D.rowLen 0 ≤ 1999 * D.card)
    (hcol : 2000 * D.colLen 0 ≤ 1999 * D.card)
    (hr : 3 ≤ r) (hrD : r ≤ D.card) :
    (rimHookWeight D [r] : ℝ) ≤ (7999 / 8000 : ℝ) * (TauCeti.standardCount D : ℝ) := by
  classical
  let H := (rimHookRemovals D r).filter fun ν => (D.rimHookRows ν).card = 1
  let V := (rimHookRemovals D r).filter fun ν => (D.transpose.rimHookRows ν.transpose).card = 1
  let S := H ∪ V
  let B := (rimHookRemovals D r) \ S
  -- Notice `H` and `V` are disjoint since `r ≥ 3` cannot fit in 1 row AND 1 column
  have hHV_disj : Disjoint H V := by
    rw [Finset.disjoint_left]
    intro ν hH hV
    rw [Finset.mem_filter, mem_rimHookRemovals] at hH hV
    have h1 := horiz_rimHook_le_erase_three hr (mem_rimHookRemovals.mpr hH.1) hH.2
    rcases h1 with ⟨c₁, hc₁_mem, hc12, _, _, _, hν_len, _⟩
    have hrow_ge3 : 3 ≤ D.rowLen c₁.1 := by
      have := (mem_corners.mp hc₁_mem).rowLen_eq_snd_add_one; omega
    -- Row `c₁.1` loses `r ≥ 3` cells, so at least 3 columns are met
    have hcol_le1 : (D.transpose.rimHookRows ν.transpose).card = 1 := hV.2
    have hm1 : D.rowLen c₁.1 - 1 ∈ D.transpose.rimHookRows ν.transpose := by
      rw [mem_rimHookRows, rowLen_transpose, rowLen_transpose]
      have h1 : (c₁.1, D.rowLen c₁.1 - 1) ∈ D := mem_iff_lt_rowLen.mpr (by omega)
      have h2 : (c₁.1, D.rowLen c₁.1 - 1) ∉ ν := fun hm => by
        have := mem_iff_lt_rowLen.mp hm; omega
      have := mem_iff_lt_colLen.mp h1
      have : ¬ c₁.1 < ν.colLen (D.rowLen c₁.1 - 1) := fun hm => h2 (mem_iff_lt_colLen.mpr hm)
      omega
    have hm2 : D.rowLen c₁.1 - 2 ∈ D.transpose.rimHookRows ν.transpose := by
      rw [mem_rimHookRows, rowLen_transpose, rowLen_transpose]
      have h1 : (c₁.1, D.rowLen c₁.1 - 2) ∈ D := mem_iff_lt_rowLen.mpr (by omega)
      have h2 : (c₁.1, D.rowLen c₁.1 - 2) ∉ ν := fun hm => by
        have := mem_iff_lt_rowLen.mp hm; omega
      have := mem_iff_lt_colLen.mp h1
      have : ¬ c₁.1 < ν.colLen (D.rowLen c₁.1 - 2) := fun hm => h2 (mem_iff_lt_colLen.mpr hm)
      omega
    have hsub : ({D.rowLen c₁.1 - 1, D.rowLen c₁.1 - 2} : Finset ℕ) ⊆
        D.transpose.rimHookRows ν.transpose := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hne : D.rowLen c₁.1 - 1 ≠ D.rowLen c₁.1 - 2 := by omega
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hcol_le1] at this
    omega
  -- Every `ν ∈ B` is bent, hence has `≥ 2` skew SYTs
  have hB_bent : ∀ ν ∈ B, 2 ≤ Fintype.card (TauCeti.SkewStandardYoungTableau ν D) := by
    intro ν hν
    rw [Finset.mem_sdiff, mem_rimHookRemovals] at hν
    have hnotH : (D.rimHookRows ν).card ≠ 1 := fun h =>
      hν.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_rimHookRemovals.mpr hν.1, h⟩))
    have hnotV : (D.transpose.rimHookRows ν.transpose).card ≠ 1 := fun h =>
      hν.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_rimHookRemovals.mpr hν.1, h⟩))
    have hposR : 0 < (D.rimHookRows ν).card := Finset.card_pos.mpr hν.1.1.rimHookRows_nonempty
    have hposC : 0 < (D.transpose.rimHookRows ν.transpose).card :=
      Finset.card_pos.mpr (isRimHook_transpose_iff.mpr hν.1.1).rimHookRows_nonempty
    exact two_le_card_skewSYT_of_bent hν.1.1 (by omega) (by omega) (by omega)
  -- Key skew-SYT inequality: `2 * W(D; [r]) ≤ f^D + ∑_{ν ∈ S} f^ν`
  have htwo_W : 2 * rimHookWeight D [r] ≤
      TauCeti.standardCount D + ∑ ν ∈ S, TauCeti.standardCount ν := by
    have hS_sub : S ⊆ rimHookRemovals D r :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hW_split : rimHookWeight D [r] =
        (∑ ν ∈ S, TauCeti.standardCount ν) + ∑ ν ∈ B, TauCeti.standardCount ν := by
      rw [rimHookWeight_cons]
      simp_rw [rimHookWeight_nil]
      exact (Finset.sum_sdiff hS_sub).symm.trans (add_comm _ _)
    have hbr := standardCount_eq_sum_skewSYT_mul r D hrD
    have hsub_all : rimHookRemovals D r ⊆ subdiagramsOfSub D r := fun ν hν => by
      rw [mem_rimHookRemovals] at hν; rw [mem_subdiagramsOfSub]; exact ⟨hν.1.le, hν.2⟩
    have hskew : (∑ ν ∈ S, TauCeti.standardCount ν) + 2 * ∑ ν ∈ B, TauCeti.standardCount ν ≤
        TauCeti.standardCount D := by
      rw [hbr]
      calc
        (∑ ν ∈ S, TauCeti.standardCount ν) + 2 * ∑ ν ∈ B, TauCeti.standardCount ν
          = (∑ ν ∈ S, 1 * TauCeti.standardCount ν) + ∑ ν ∈ B, 2 * TauCeti.standardCount ν := by
              simp [Finset.mul_sum]
        _ ≤ (∑ ν ∈ S, Fintype.card (TauCeti.SkewStandardYoungTableau ν D) *
                TauCeti.standardCount ν) +
              ∑ ν ∈ B, Fintype.card (TauCeti.SkewStandardYoungTableau ν D) *
                TauCeti.standardCount ν := by
              refine add_le_add (Finset.sum_le_sum fun ν hν => ?_)
                (Finset.sum_le_sum fun ν hν => ?_)
              · have hmem := mem_rimHookRemovals.mp (hS_sub hν)
                exact Nat.mul_le_mul_right _ (card_skewSYT_pos hmem.1.le)
              · exact Nat.mul_le_mul_right _ (hB_bent ν hν)
        _ = ∑ ν ∈ rimHookRemovals D r,
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν := by
              rw [add_comm]; exact Finset.sum_sdiff hS_sub
        _ ≤ ∑ ν ∈ subdiagramsOfSub D r,
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν :=
              Finset.sum_le_sum_of_subset hsub_all
    omega
  -- It suffices to prove `∑_{ν ∈ S} f^ν ≤ (3999 / 4000) * f^D`!
  suffices hS_le : (∑ ν ∈ S, (TauCeti.standardCount ν : ℝ)) ≤
      (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) by
    have htwo_R : 2 * (rimHookWeight D [r] : ℝ) ≤
        (TauCeti.standardCount D : ℝ) + ∑ ν ∈ S, (TauCeti.standardCount ν : ℝ) := by
      exact_mod_cast htwo_W
    linarith
  rw [Finset.sum_union hHV_disj]
  -- Map `H` injectively into `D.corners` via the unique row `a`, and `V` injectively via transpose!
  -- Even simpler: define `cornerOfH : H → D.corners` and `cornerOfV : V → D.corners`.
  -- For each `ν ∈ H`, pick its unique corner `c₁ ∈ D.corners` (row `a = min' (rimHookRows)`).
  have hH_map : ∀ ν ∈ H, ∃ c₁ ∈ D.corners, 2 ≤ c₁.2 ∧
      (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) ∧
      ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).IsCorner (c₁.1, c₁.2 - 2) ∧
      ν ≤ ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).erase (c₁.1, c₁.2 - 2) ∧
      D.rimHookRows ν = {c₁.1} := fun ν hν => by
    rw [Finset.mem_filter] at hν
    obtain ⟨c₁, hc₁, hs₂, hL, hL₂, hle3, hν_len, hother⟩ :=
      horiz_rimHook_le_erase_three hr hν.1 hν.2
    refine ⟨c₁, hc₁, hs₂, hL, hL₂, hle3, ?_⟩
    ext i
    rw [mem_rimHookRows, Finset.mem_singleton]
    by_cases hi : i = c₁.1
    · subst hi
      have hcard_r := (mem_rimHookRemovals.mp hν.1).2
      have hlen_ge : 3 ≤ D.rowLen c₁.1 := by
        have := (mem_corners.mp hc₁).rowLen_eq_snd_add_one; omega
      simp [hν_len]; omega
    · simp [hi, hother i hi]
  -- For each `c₁ ∈ D.corners`, at most one `ν ∈ H` has `D.rimHookRows ν = {c₁.1}`
  have hH_inj : ∀ ν₁ ∈ H, ∀ ν₂ ∈ H, D.rimHookRows ν₁ = D.rimHookRows ν₂ → ν₁ = ν₂ := by
    intro ν₁ h₁ ν₂ h₂ hrows
    obtain ⟨c₁, _, _, _, _, _, hlen1, hoth1⟩ :=
      horiz_rimHook_le_erase_three hr (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₁).2
    obtain ⟨c₂, _, _, _, _, _, hlen2, hoth2⟩ :=
      horiz_rimHook_le_erase_three hr (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2
    have h1 : c₁.1 ∈ D.rimHookRows ν₁ := by
      rw [mem_rimHookRows, hlen1]
      have hcard_pos : 0 < D.rowLen c₁.1 := by
        have := (mem_corners.mp (by assumption : c₁ ∈ D.corners)).rowLen_eq_snd_add_one; omega
      omega
    have h2 : c₁.1 ∈ D.rimHookRows ν₂ := hrows ▸ h1
    rw [mem_rimHookRows] at h2
    have heq_row : c₁.1 = c₂.1 := by
      by_contra hne
      rw [hoth2 c₁.1 hne] at h2
      omega
    apply rowLen_injective
    funext i
    by_cases hi : i = c₁.1
    · subst hi; rw [hlen1, heq_row, hlen2]
    · rw [hoth1 i hi, hoth2 i (heq_row ▸ hi)]
  -- Symmetrically for `V` via transpose!
  have hV_map : ∀ ν ∈ V, ∃ c₁ ∈ D.corners, 2 ≤ c₁.1 ∧
      (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) ∧
      ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).IsCorner (c₁.1 - 2, c₁.2) ∧
      ν ≤ ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase (c₁.1 - 2, c₁.2) ∧
      D.transpose.rimHookRows ν.transpose = {c₁.2} := fun ν hν => by
    rw [Finset.mem_filter] at hν
    have hνt : ν.transpose ∈ rimHookRemovals D.transpose r := by
      rw [mem_rimHookRemovals] at hν ⊢
      exact ⟨isRimHook_transpose_iff.mpr hν.1.1, by simpa [card_transpose] using hν.1.2⟩
    obtain ⟨ct, hct, hct2, hLt, hL₂t, hle3t, hν_len, hother⟩ :=
      horiz_rimHook_le_erase_three hr hνt hν.2
    let c₁ : ℕ × ℕ := ct.swap
    have hc₁ : c₁ ∈ D.corners := by
      rw [mem_corners] at hct ⊢
      have : c₁.swap = ct := Prod.swap_swap ct
      simpa [this] using hct
    have her1 : D.transpose.erase ct = (D.erase c₁).transpose := by
      ext ⟨i, j⟩; simp [c₁, mem_transpose, mem_erase, Prod.swap]
    have hU : (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) := by
      rw [her1] at hLt
      have hsw : (c₁.1 - 1, c₁.2).swap = (ct.1, ct.2 - 1) := rfl
      rw [← hsw] at hLt
      simpa using hLt
    have her2 : (D.transpose.erase ct).erase (ct.1, ct.2 - 1) =
        ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).transpose := by
      ext ⟨i, j⟩; simp [c₁, mem_transpose, mem_erase, Prod.swap]
    have hU₂ : ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).IsCorner (c₁.1 - 2, c₁.2) := by
      rw [her2] at hL₂t
      have hsw : (c₁.1 - 2, c₁.2).swap = (ct.1, ct.2 - 2) := rfl
      rw [← hsw] at hL₂t
      simpa using hL₂t
    have her3 : ((D.transpose.erase ct).erase (ct.1, ct.2 - 1)).erase (ct.1, ct.2 - 2) =
        (((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase (c₁.1 - 2, c₁.2)).transpose := by
      ext ⟨i, j⟩; simp [c₁, mem_transpose, mem_erase, Prod.swap]
    have hle3 : ν ≤ ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase (c₁.1 - 2, c₁.2) := by
      rw [her3] at hle3t
      intro x hx
      have hx' : x.swap ∈ ν.transpose := by simpa [mem_transpose] using hx
      simpa [mem_transpose] using hle3t hx'
    refine ⟨c₁, hc₁, hct2, hU, hU₂, hle3, ?_⟩
    ext j
    rw [mem_rimHookRows, Finset.mem_singleton]
    by_cases hj : j = ct.1
    · subst hj
      have hlen_ge : 3 ≤ D.transpose.rowLen ct.1 := by
        have := (mem_corners.mp hct).rowLen_eq_snd_add_one; omega
      dsimp only [c₁]
      rw [hν_len]
      constructor
      · intro _; rfl
      · intro _; omega
    · simp [c₁, hj, hother j hj]
  have hV_inj : ∀ ν₁ ∈ V, ∀ ν₂ ∈ V,
      D.transpose.rimHookRows ν₁.transpose = D.transpose.rimHookRows ν₂.transpose → ν₁ = ν₂ := by
    intro ν₁ h₁ ν₂ h₂ hcols
    have h1t : ν₁.transpose ∈ rimHookRemovals D.transpose r := by
      rw [Finset.mem_filter, mem_rimHookRemovals] at h₁
      rw [mem_rimHookRemovals]
      exact ⟨isRimHook_transpose_iff.mpr h₁.1.1, by simpa [card_transpose] using h₁.1.2⟩
    have h2t : ν₂.transpose ∈ rimHookRemovals D.transpose r := by
      rw [Finset.mem_filter, mem_rimHookRemovals] at h₂
      rw [mem_rimHookRemovals]
      exact ⟨isRimHook_transpose_iff.mpr h₂.1.1, by simpa [card_transpose] using h₂.1.2⟩
    obtain ⟨c₁, hc₁, _, _, _, _, hlen1, hoth1⟩ :=
      horiz_rimHook_le_erase_three hr h1t (Finset.mem_filter.mp h₁).2
    obtain ⟨c₂, _, _, _, _, _, hlen2, hoth2⟩ :=
      horiz_rimHook_le_erase_three hr h2t (Finset.mem_filter.mp h₂).2
    have hm1 : c₁.1 ∈ D.transpose.rimHookRows ν₁.transpose := by
      rw [mem_rimHookRows, hlen1]
      have := (mem_corners.mp hc₁).rowLen_eq_snd_add_one; omega
    have hm2 : c₁.1 ∈ D.transpose.rimHookRows ν₂.transpose := hcols ▸ hm1
    rw [mem_rimHookRows] at hm2
    have heq_r : c₁.1 = c₂.1 := by
      by_contra hne
      rw [hoth2 c₁.1 hne] at hm2; omega
    have ht_eq : ν₁.transpose = ν₂.transpose := by
      apply rowLen_injective
      funext j
      by_cases hj : j = c₁.1
      · subst hj; rw [hlen1, heq_r, hlen2]
      · rw [hoth1 j hj, hoth2 j (heq_r ▸ hj)]
    simpa [transpose_transpose] using congrArg transpose ht_eq
  -- Bound `∑_{ν ∈ H} f^ν + ∑_{ν ∈ V} f^ν` in Case 1 and Case 2
  by_cases hcase1 : ∀ c ∈ D.corners, cornerProb D c ≤ 3999 / 4000
  · -- Case 1: embed `H ∪ V` into `rimHookRemovals D 2` (horizontal -> `ν_H`, vertical -> `ν_V`)
    -- Sum bounded by `rimHookWeight D [2] ≤ (3999 / 4000) * f^D`
    have hsum_le_W2 :
        (∑ ν ∈ H, TauCeti.standardCount ν) + ∑ ν ∈ V, TauCeti.standardCount ν ≤
          rimHookWeight D [2] := by
      rw [rimHookWeight_two_eq_sum_nonCorner]
      -- Bound `∑_{ν ∈ H} f^ν` by `∑_{c₁ ∈ D.corners} (if L ∈ B c₁ then f^{ν_H} else 0)`
      -- and `∑_{ν ∈ V} f^ν` by `∑_{c₁ ∈ D.corners} (if U ∈ B c₁ then f^{ν_V} else 0)`!
      let fH : ℕ × ℕ → ℕ := fun c₁ =>
        if 2 ≤ c₁.2 ∧ (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) then
          TauCeti.standardCount ((D.erase c₁).erase (c₁.1, c₁.2 - 1))
        else 0
      let fV : ℕ × ℕ → ℕ := fun c₁ =>
        if 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) then
          TauCeti.standardCount ((D.erase c₁).erase (c₁.1 - 1, c₁.2))
        else 0
      have hH_le : ∑ ν ∈ H, TauCeti.standardCount ν ≤ ∑ c₁ ∈ D.corners, fH c₁ := by
        let g : YoungDiagram → ℕ × ℕ := fun ν =>
          if hν : ν ∈ H then (hH_map ν hν).choose else (0, 0)
        have hg_mem : ∀ ν ∈ H, g ν ∈ D.corners := fun ν hν => by
          simp only [g, dite_eq_left hν]; exact (hH_map ν hν).choose_spec.1
        have hg_inj : Set.InjOn g H := fun ν₁ h₁ ν₂ h₂ heq => by
          rw [Finset.mem_coe] at h₁ h₂
          simp only [g, dite_eq_left h₁, dite_eq_left h₂] at heq
          have hr1 := (hH_map ν₁ h₁).choose_spec.2.2.2.2.2
          have hr2 := (hH_map ν₂ h₂).choose_spec.2.2.2.2.2
          exact hH_inj ν₁ h₁ ν₂ h₂ (by rw [hr1, hr2, heq])
        calc
          ∑ ν ∈ H, TauCeti.standardCount ν
            ≤ ∑ ν ∈ H, fH (g ν) := by
              refine Finset.sum_le_sum fun ν hν => ?_
              simp only [g, dite_eq_left hν]
              have hs := (hH_map ν hν).choose_spec
              have hcond : 2 ≤ (hH_map ν hν).choose.2 ∧
                  (D.erase (hH_map ν hν).choose).IsCorner
                    ((hH_map ν hν).choose.1, (hH_map ν hν).choose.2 - 1) :=
                ⟨hs.2.1, hs.2.2.1⟩
              simp only [fH, ite_eq_left hcond]
              exact standardCount_mono (hs.2.2.2.2.1.trans (erase_le _ _))
          _ = ∑ c₁ ∈ H.image g, fH c₁ := (Finset.sum_image (by simpa [Set.InjOn] using hg_inj)).symm
          _ ≤ ∑ c₁ ∈ D.corners, fH c₁ :=
              Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hg_mem)
      have hV_le : ∑ ν ∈ V, TauCeti.standardCount ν ≤ ∑ c₁ ∈ D.corners, fV c₁ := by
        let g : YoungDiagram → ℕ × ℕ := fun ν =>
          if hν : ν ∈ V then (hV_map ν hν).choose else (0, 0)
        have hg_mem : ∀ ν ∈ V, g ν ∈ D.corners := fun ν hν => by
          simp only [g, dite_eq_left hν]; exact (hV_map ν hν).choose_spec.1
        have hg_inj : Set.InjOn g V := fun ν₁ h₁ ν₂ h₂ heq => by
          rw [Finset.mem_coe] at h₁ h₂
          simp only [g, dite_eq_left h₁, dite_eq_left h₂] at heq
          have hr1 := (hV_map ν₁ h₁).choose_spec.2.2.2.2.2
          have hr2 := (hV_map ν₂ h₂).choose_spec.2.2.2.2.2
          exact hV_inj ν₁ h₁ ν₂ h₂ (by rw [hr1, hr2, heq])
        calc
          ∑ ν ∈ V, TauCeti.standardCount ν
            ≤ ∑ ν ∈ V, fV (g ν) := by
              refine Finset.sum_le_sum fun ν hν => ?_
              simp only [g, dite_eq_left hν]
              have hs := (hV_map ν hν).choose_spec
              have hcond : 2 ≤ (hV_map ν hν).choose.1 ∧
                  (D.erase (hV_map ν hν).choose).IsCorner
                    ((hV_map ν hν).choose.1 - 1, (hV_map ν hν).choose.2) :=
                ⟨hs.2.1, hs.2.2.1⟩
              simp only [fV, ite_eq_left hcond]
              exact standardCount_mono (hs.2.2.2.2.1.trans (erase_le _ _))
          _ = ∑ c₁ ∈ V.image g, fV c₁ := (Finset.sum_image (by simpa [Set.InjOn] using hg_inj)).symm
          _ ≤ ∑ c₁ ∈ D.corners, fV c₁ :=
              Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hg_mem)
      calc
        (∑ ν ∈ H, TauCeti.standardCount ν) + ∑ ν ∈ V, TauCeti.standardCount ν
          ≤ (∑ c₁ ∈ D.corners, fH c₁) + ∑ c₁ ∈ D.corners, fV c₁ := add_le_add hH_le hV_le
        _ = ∑ c₁ ∈ D.corners, (fH c₁ + fV c₁) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ c₁ ∈ D.corners, ∑ c₂ ∈ (D.erase c₁).corners.filter (· ∉ D.corners),
              TauCeti.standardCount ((D.erase c₁).erase c₂) := by
            refine Finset.sum_le_sum fun c₁ hc₁ => ?_
            have hcor₁ := mem_corners.mp hc₁
            let T := (D.erase c₁).corners.filter (· ∉ D.corners)
            by_cases hH1 : 2 ≤ c₁.2 ∧ (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1)
            · have hL_in : (c₁.1, c₁.2 - 1) ∈ T := by
                rw [Finset.mem_filter, mem_corners, mem_corners]
                refine ⟨hH1.2, fun h => h.right_notMem ?_⟩
                change (c₁.1, c₁.2 - 1 + 1) ∈ D
                rw [Nat.sub_add_cancel (by omega)]; exact hcor₁.mem
              by_cases hV1 : 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2)
              · have hU_in : (c₁.1 - 1, c₁.2) ∈ T := by
                  rw [Finset.mem_filter, mem_corners, mem_corners]
                  refine ⟨hV1.2, fun h => h.below_notMem ?_⟩
                  change (c₁.1 - 1 + 1, c₁.2) ∈ D
                  rw [Nat.sub_add_cancel (by omega)]; exact hcor₁.mem
                have hne : (c₁.1, c₁.2 - 1) ≠ (c₁.1 - 1, c₁.2) := fun h => by
                  have := congrArg Prod.fst h; omega
                simp only [fH, fV, ite_eq_left hH1, ite_eq_left hV1]
                rw [← Finset.sum_pair
                  (f := fun c₂ => TauCeti.standardCount ((D.erase c₁).erase c₂)) hne]
                refine Finset.sum_le_sum_of_subset fun x hx => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              · simp only [fH, fV, ite_eq_left hH1, ite_eq_right hV1, add_zero]
                exact Finset.single_le_sum
                  (f := fun c₂ => TauCeti.standardCount ((D.erase c₁).erase c₂))
                  (fun _ _ => Nat.zero_le _) hL_in
            · by_cases hV1 : 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2)
              · have hU_in : (c₁.1 - 1, c₁.2) ∈ T := by
                  rw [Finset.mem_filter, mem_corners, mem_corners]
                  refine ⟨hV1.2, fun h => h.below_notMem ?_⟩
                  change (c₁.1 - 1 + 1, c₁.2) ∈ D
                  rw [Nat.sub_add_cancel (by omega)]; exact hcor₁.mem
                simp only [fH, fV, ite_eq_right hH1, ite_eq_left hV1, zero_add]
                exact Finset.single_le_sum
                  (f := fun c₂ => TauCeti.standardCount ((D.erase c₁).erase c₂))
                  (fun _ _ => Nat.zero_le _) hU_in
              · simp only [fH, fV, ite_eq_right hH1, ite_eq_right hV1, add_zero]
                exact Nat.zero_le _
    have hR : (∑ ν ∈ H, (TauCeti.standardCount ν : ℝ)) +
        ∑ ν ∈ V, (TauCeti.standardCount ν : ℝ) ≤ (rimHookWeight D [2] : ℝ) := by
      exact_mod_cast hsum_le_W2
    exact hR.trans (rimHookWeight_two_le_of_forall_cornerProb_le (by omega) hcase1)
  · -- Case 2: dominant corner `c₀ = (r₀, s₀)` with `cornerProb D c₀ > 3999 / 4000`
    push Not at hcase1
    obtain ⟨c₀, hc₀_mem, hp₀⟩ := hcase1
    have hc₀ := mem_corners.mp hc₀_mem
    have hrect_lb : (3999 / 4000 : ℝ) * (D.card : ℝ) < ((c₀.1 + 1 : ℝ) * (c₀.2 + 1 : ℝ)) := by
      have h1 := cornerProb_le_rect hc₀
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 0 < D.card)
      have := lt_of_lt_of_le hp₀ h1
      rwa [lt_div_iff₀ hD_pos] at this
    have hc₀1_le : c₀.1 + 1 ≤ D.colLen 0 :=
      mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le _) hc₀.mem)
    have hc₀2_le : c₀.2 + 1 ≤ D.rowLen 0 :=
      mem_iff_lt_rowLen.mp (D.up_left_mem (Nat.zero_le _) le_rfl hc₀.mem)
    have hr₀ : 1 ≤ c₀.1 := by
      by_contra h0; have hr0 : c₀.1 = 0 := by omega
      rw [hr0] at hrect_lb
      have hrowR : 2000 * (D.rowLen 0 : ℝ) ≤ 1999 * (D.card : ℝ) := by exact_mod_cast hrow
      have hc2R : (c₀.2 : ℝ) + 1 ≤ (D.rowLen 0 : ℝ) := by exact_mod_cast hc₀2_le
      nlinarith
    have hs₀ : 1 ≤ c₀.2 := by
      by_contra h0; have hs0 : c₀.2 = 0 := by omega
      rw [hs0] at hrect_lb
      have hcolR : 2000 * (D.colLen 0 : ℝ) ≤ 1999 * (D.card : ℝ) := by exact_mod_cast hcol
      have hc1R : (c₀.1 : ℝ) + 1 ≤ (D.colLen 0 : ℝ) := by exact_mod_cast hc₀1_le
      nlinarith
    -- Tighten upper bounds at each corner `c₁`: at `c₀`, use `f^{ν_H.erase L₂} ≤ 3/4 * f^{ν_H}`
    -- and `f^{ν_V.erase U₂} ≤ 3/4 * f^{ν_V}`; at `c₁ ≠ c₀`, sum `fH + fV ≤ f^{D.erase c₁}`!
    let fH' : ℕ × ℕ → ℝ := fun c₁ =>
      if h : 2 ≤ c₁.2 ∧ (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) ∧
          ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).IsCorner (c₁.1, c₁.2 - 2) then
        (TauCeti.standardCount (((D.erase c₁).erase (c₁.1, c₁.2 - 1)).erase (c₁.1, c₁.2 - 2)) : ℝ)
      else 0
    let fV' : ℕ × ℕ → ℝ := fun c₁ =>
      if h : 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) ∧
          ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).IsCorner (c₁.1 - 2, c₁.2) then
        (TauCeti.standardCount (((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase (c₁.1 - 2, c₁.2)) : ℝ)
      else 0
    have hH_le : ∑ ν ∈ H, (TauCeti.standardCount ν : ℝ) ≤ ∑ c₁ ∈ D.corners, fH' c₁ := by
      let g : YoungDiagram → ℕ × ℕ := fun ν =>
        if hν : ν ∈ H then (hH_map ν hν).choose else (0, 0)
      have hg_mem : ∀ ν ∈ H, g ν ∈ D.corners := fun ν hν => by
        simp only [g, dite_eq_left hν]; exact (hH_map ν hν).choose_spec.1
      have hg_inj : Set.InjOn g H := fun ν₁ h₁ ν₂ h₂ heq => by
        rw [Finset.mem_coe] at h₁ h₂
        simp only [g, dite_eq_left h₁, dite_eq_left h₂] at heq
        have hr1 := (hH_map ν₁ h₁).choose_spec.2.2.2.2.2
        have hr2 := (hH_map ν₂ h₂).choose_spec.2.2.2.2.2
        exact hH_inj ν₁ h₁ ν₂ h₂ (by rw [hr1, hr2, heq])
      calc
        ∑ ν ∈ H, (TauCeti.standardCount ν : ℝ)
          ≤ ∑ ν ∈ H, fH' (g ν) := by
            refine Finset.sum_le_sum fun ν hν => ?_
            simp only [g, dite_eq_left hν]
            have hs := (hH_map ν hν).choose_spec
            have hcond : 2 ≤ (hH_map ν hν).choose.2 ∧
                (D.erase (hH_map ν hν).choose).IsCorner
                  ((hH_map ν hν).choose.1, (hH_map ν hν).choose.2 - 1) ∧
                ((D.erase (hH_map ν hν).choose).erase
                  ((hH_map ν hν).choose.1, (hH_map ν hν).choose.2 - 1)).IsCorner
                    ((hH_map ν hν).choose.1, (hH_map ν hν).choose.2 - 2) :=
              ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
            simp only [fH', dite_eq_left hcond]
            exact_mod_cast standardCount_mono hs.2.2.2.2.1
        _ = ∑ c₁ ∈ H.image g, fH' c₁ :=
            (Finset.sum_image (by simpa [Set.InjOn] using hg_inj)).symm
        _ ≤ ∑ c₁ ∈ D.corners, fH' c₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
              fun _ _ _ => by dsimp [fH']; split_ifs <;> positivity
    have hV_le : ∑ ν ∈ V, (TauCeti.standardCount ν : ℝ) ≤ ∑ c₁ ∈ D.corners, fV' c₁ := by
      let g : YoungDiagram → ℕ × ℕ := fun ν =>
        if hν : ν ∈ V then (hV_map ν hν).choose else (0, 0)
      have hg_mem : ∀ ν ∈ V, g ν ∈ D.corners := fun ν hν => by
        simp only [g, dite_eq_left hν]; exact (hV_map ν hν).choose_spec.1
      have hg_inj : Set.InjOn g V := fun ν₁ h₁ ν₂ h₂ heq => by
        rw [Finset.mem_coe] at h₁ h₂
        simp only [g, dite_eq_left h₁, dite_eq_left h₂] at heq
        have hr1 := (hV_map ν₁ h₁).choose_spec.2.2.2.2.2
        have hr2 := (hV_map ν₂ h₂).choose_spec.2.2.2.2.2
        exact hV_inj ν₁ h₁ ν₂ h₂ (by rw [hr1, hr2, heq])
      calc
        ∑ ν ∈ V, (TauCeti.standardCount ν : ℝ)
          ≤ ∑ ν ∈ V, fV' (g ν) := by
            refine Finset.sum_le_sum fun ν hν => ?_
            simp only [g, dite_eq_left hν]
            have hs := (hV_map ν hν).choose_spec
            have hcond : 2 ≤ (hV_map ν hν).choose.1 ∧
                (D.erase (hV_map ν hν).choose).IsCorner
                  ((hV_map ν hν).choose.1 - 1, (hV_map ν hν).choose.2) ∧
                ((D.erase (hV_map ν hν).choose).erase
                  ((hV_map ν hν).choose.1 - 1, (hV_map ν hν).choose.2)).IsCorner
                    ((hV_map ν hν).choose.1 - 2, (hV_map ν hν).choose.2) :=
              ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
            simp only [fV', dite_eq_left hcond]
            exact_mod_cast standardCount_mono hs.2.2.2.2.1
        _ = ∑ c₁ ∈ V.image g, fV' c₁ :=
            (Finset.sum_image (by simpa [Set.InjOn] using hg_inj)).symm
        _ ≤ ∑ c₁ ∈ D.corners, fV' c₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
              fun _ _ _ => by dsimp [fV']; split_ifs <;> positivity
    -- Bound at `c₀`: `fH' c₀ + fV' c₀ ≤ (3 / 4) * f^{D.erase c₀}`
    have hc₀_le : fH' c₀ + fV' c₀ ≤ (3 / 4 : ℝ) * (TauCeti.standardCount (D.erase c₀) : ℝ) := by
      let bH : ℝ := if (D.erase c₀).IsCorner (c₀.1, c₀.2 - 1) then
        (TauCeti.standardCount ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) : ℝ) else 0
      let bV : ℝ := if (D.erase c₀).IsCorner (c₀.1 - 1, c₀.2) then
        (TauCeti.standardCount ((D.erase c₀).erase (c₀.1 - 1, c₀.2)) : ℝ) else 0
      have hfH'_le : fH' c₀ ≤ (3 / 4 : ℝ) * bH := by
        dsimp [fH', bH]
        split_ifs with h1 h2
        · have hp := cornerProb_leftTwo_le hcard hc₀ hr₀ h1.1 h1.2.1 h1.2.2
          rw [cornerProb_def] at hp
          have hpos : (0 : ℝ) < (TauCeti.standardCount ((D.erase c₀).erase (c₀.1, c₀.2 - 1)) : ℝ) :=
            Nat.cast_pos.mpr (standardCount_pos _)
          rwa [div_le_iff₀ hpos] at hp
        · exact absurd h1.2.1 h2
        · positivity
        · norm_num
      have hfV'_le : fV' c₀ ≤ (3 / 4 : ℝ) * bV := by
        dsimp [fV', bV]
        split_ifs with h1 h2
        · have hc₀t : D.transpose.IsCorner c₀.swap := by simpa using hc₀
          have her1 : D.transpose.erase c₀.swap = (D.erase c₀).transpose := by
            ext ⟨i, j⟩; simp [mem_transpose, mem_erase]
          have hLt : (D.transpose.erase c₀.swap).IsCorner (c₀.swap.1, c₀.swap.2 - 1) := by
            rw [her1]; simpa using h1.2.1
          have her2 : (D.transpose.erase c₀.swap).erase (c₀.swap.1, c₀.swap.2 - 1) =
              ((D.erase c₀).erase (c₀.1 - 1, c₀.2)).transpose := by
            ext ⟨i, j⟩; simp [mem_transpose, mem_erase]
          have hL₂t : ((D.transpose.erase c₀.swap).erase (c₀.swap.1, c₀.swap.2 - 1)).IsCorner
              (c₀.swap.1, c₀.swap.2 - 2) := by
            rw [her2]; simpa using h1.2.2
          have hp := cornerProb_leftTwo_le (by simpa [card_transpose] using hcard)
            hc₀t hs₀ h1.1 hLt hL₂t
          have her3 : ((D.transpose.erase c₀.swap).erase (c₀.swap.1, c₀.swap.2 - 1)).erase
              (c₀.swap.1, c₀.swap.2 - 2) =
              (((D.erase c₀).erase (c₀.1 - 1, c₀.2)).erase (c₀.1 - 2, c₀.2)).transpose := by
            ext ⟨i, j⟩; simp [mem_transpose, mem_erase]
          rw [cornerProb_def, her3, her2, TauCeti.standardCount_transpose,
            TauCeti.standardCount_transpose] at hp
          have hpos : (0 : ℝ) < (TauCeti.standardCount ((D.erase c₀).erase (c₀.1 - 1, c₀.2)) : ℝ) :=
            Nat.cast_pos.mpr (standardCount_pos _)
          rwa [div_le_iff₀ hpos] at hp
        · exact absurd h1.2.1 h2
        · positivity
        · norm_num
      have hb_sum : bH + bV ≤ (TauCeti.standardCount (D.erase c₀) : ℝ) := by
        have hE_pos : 0 < (D.erase c₀).card := by have := hc₀.card_erase; omega
        rw [TauCeti.standardCount_eq_sum_corners hE_pos, Nat.cast_sum]
        have hne : (c₀.1, c₀.2 - 1) ≠ (c₀.1 - 1, c₀.2) := fun h => by
          have := congrArg Prod.fst h; omega
        have hsub : ({(c₀.1, c₀.2 - 1), (c₀.1 - 1, c₀.2)} : Finset (ℕ × ℕ)).filter
            (fun x => (D.erase c₀).IsCorner x) ⊆ (D.erase c₀).corners := fun x hx =>
          mem_corners.mpr (Finset.mem_filter.mp hx).2
        calc
          bH + bV
            = ∑ x ∈ ({(c₀.1, c₀.2 - 1), (c₀.1 - 1, c₀.2)} : Finset (ℕ × ℕ)),
                if (D.erase c₀).IsCorner x then
                  (TauCeti.standardCount ((D.erase c₀).erase x) : ℝ) else 0 :=
                (Finset.sum_pair (f := fun x => if (D.erase c₀).IsCorner x then
                  (TauCeti.standardCount ((D.erase c₀).erase x) : ℝ) else 0) hne).symm
          _ = ∑ x ∈ ({(c₀.1, c₀.2 - 1), (c₀.1 - 1, c₀.2)} : Finset (ℕ × ℕ)).filter
                (fun x => (D.erase c₀).IsCorner x),
                (TauCeti.standardCount ((D.erase c₀).erase x) : ℝ) :=
                (Finset.sum_filter _ _).symm
          _ ≤ ∑ x ∈ (D.erase c₀).corners, (TauCeti.standardCount ((D.erase c₀).erase x) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      linarith
    -- Bound at `c₁ ≠ c₀`: `fH' c₁ + fV' c₁ ≤ f^{D.erase c₁}`
    have hother_le : ∀ c₁ ∈ D.corners.erase c₀,
        fH' c₁ + fV' c₁ ≤ (TauCeti.standardCount (D.erase c₁) : ℝ) := fun c₁ hc₁ => by
      have hcor₁ := mem_corners.mp (Finset.mem_erase.mp hc₁).2
      have hE_pos : 0 < (D.erase c₁).card := by have := hcor₁.card_erase; omega
      rw [TauCeti.standardCount_eq_sum_corners hE_pos, Nat.cast_sum]
      by_cases h1 : 2 ≤ c₁.2 ∧ (D.erase c₁).IsCorner (c₁.1, c₁.2 - 1) ∧
          ((D.erase c₁).erase (c₁.1, c₁.2 - 1)).IsCorner (c₁.1, c₁.2 - 2)
      · have hL_le : (TauCeti.standardCount (((D.erase c₁).erase (c₁.1, c₁.2 - 1)).erase
            (c₁.1, c₁.2 - 2)) : ℝ) ≤
            (TauCeti.standardCount ((D.erase c₁).erase (c₁.1, c₁.2 - 1)) : ℝ) := by
          exact_mod_cast standardCount_mono (erase_le _ _)
        by_cases h2 : 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) ∧
            ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).IsCorner (c₁.1 - 2, c₁.2)
        · have hU_le : (TauCeti.standardCount (((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase
              (c₁.1 - 2, c₁.2)) : ℝ) ≤
              (TauCeti.standardCount ((D.erase c₁).erase (c₁.1 - 1, c₁.2)) : ℝ) := by
            exact_mod_cast standardCount_mono (erase_le _ _)
          have hne : (c₁.1, c₁.2 - 1) ≠ (c₁.1 - 1, c₁.2) := fun h => by
            have := congrArg Prod.fst h; omega
          have hsub : ({(c₁.1, c₁.2 - 1), (c₁.1 - 1, c₁.2)} : Finset (ℕ × ℕ)) ⊆
              (D.erase c₁).corners := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_corners.mpr h1.2.1
            · exact mem_corners.mpr h2.2.1
          simp only [fH', fV', dite_eq_left h1, dite_eq_left h2]
          calc
            _ ≤ (TauCeti.standardCount ((D.erase c₁).erase (c₁.1, c₁.2 - 1)) : ℝ) +
                  (TauCeti.standardCount ((D.erase c₁).erase (c₁.1 - 1, c₁.2)) : ℝ) :=
                add_le_add hL_le hU_le
            _ = ∑ x ∈ ({(c₁.1, c₁.2 - 1), (c₁.1 - 1, c₁.2)} : Finset (ℕ × ℕ)),
                  (TauCeti.standardCount ((D.erase c₁).erase x) : ℝ) :=
                (Finset.sum_pair
                  (f := fun x => (TauCeti.standardCount ((D.erase c₁).erase x) : ℝ)) hne).symm
            _ ≤ ∑ x ∈ (D.erase c₁).corners, (TauCeti.standardCount ((D.erase c₁).erase x) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        · simp only [fH', fV', dite_eq_left h1, dite_eq_right h2, add_zero]
          exact hL_le.trans (Finset.single_le_sum
            (f := fun x => (TauCeti.standardCount ((D.erase c₁).erase x) : ℝ))
            (fun _ _ => by positivity) (mem_corners.mpr h1.2.1))
      · by_cases h2 : 2 ≤ c₁.1 ∧ (D.erase c₁).IsCorner (c₁.1 - 1, c₁.2) ∧
            ((D.erase c₁).erase (c₁.1 - 1, c₁.2)).IsCorner (c₁.1 - 2, c₁.2)
        · have hU_le : (TauCeti.standardCount (((D.erase c₁).erase (c₁.1 - 1, c₁.2)).erase
              (c₁.1 - 2, c₁.2)) : ℝ) ≤
              (TauCeti.standardCount ((D.erase c₁).erase (c₁.1 - 1, c₁.2)) : ℝ) := by
            exact_mod_cast standardCount_mono (erase_le _ _)
          simp only [fH', fV', dite_eq_right h1, dite_eq_left h2, zero_add]
          exact hU_le.trans (Finset.single_le_sum
            (f := fun x => (TauCeti.standardCount ((D.erase c₁).erase x) : ℝ))
            (fun _ _ => by positivity) (mem_corners.mpr h2.2.1))
        · simp only [fH', fV', dite_eq_right h1, dite_eq_right h2, add_zero]
          exact Finset.sum_nonneg fun _ _ => by positivity
    have hsum_rest : ∑ c₁ ∈ D.corners.erase c₀, (fH' c₁ + fV' c₁) ≤
        (TauCeti.standardCount D : ℝ) - (TauCeti.standardCount (D.erase c₀) : ℝ) := by
      have h1 : ∑ c₁ ∈ D.corners.erase c₀, (fH' c₁ + fV' c₁) ≤
          ∑ c₁ ∈ D.corners.erase c₀, (TauCeti.standardCount (D.erase c₁) : ℝ) :=
        Finset.sum_le_sum hother_le
      have h2 : ∑ c₁ ∈ D.corners.erase c₀, (TauCeti.standardCount (D.erase c₁) : ℝ) +
          (TauCeti.standardCount (D.erase c₀) : ℝ) = (TauCeti.standardCount D : ℝ) := by
        exact_mod_cast (by
          rw [add_comm,
            Finset.add_sum_erase D.corners (fun x => TauCeti.standardCount (D.erase x)) hc₀_mem,
            ← TauCeti.standardCount_eq_sum_corners (by omega : 0 < D.card)])
      linarith
    have hfD_pos : (0 : ℝ) < (TauCeti.standardCount D : ℝ) :=
      Nat.cast_pos.mpr (standardCount_pos D)
    have hp₀_mul : (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) <
        (TauCeti.standardCount (D.erase c₀) : ℝ) := by
      rw [cornerProb_def] at hp₀; rwa [lt_div_iff₀ hfD_pos] at hp₀
    have hE_le : (TauCeti.standardCount (D.erase c₀) : ℝ) ≤ (TauCeti.standardCount D : ℝ) := by
      exact_mod_cast standardCount_mono (erase_le D c₀)
    calc
      (∑ ν ∈ H, (TauCeti.standardCount ν : ℝ)) + ∑ ν ∈ V, (TauCeti.standardCount ν : ℝ)
        ≤ (∑ c₁ ∈ D.corners, fH' c₁) + ∑ c₁ ∈ D.corners, fV' c₁ := add_le_add hH_le hV_le
      _ = ∑ c₁ ∈ D.corners, (fH' c₁ + fV' c₁) := (Finset.sum_add_distrib).symm
      _ = (fH' c₀ + fV' c₀) + ∑ c₁ ∈ D.corners.erase c₀, (fH' c₁ + fV' c₁) :=
          (Finset.add_sum_erase _ _ hc₀_mem).symm
      _ ≤ (3 / 4 : ℝ) * (TauCeti.standardCount (D.erase c₀) : ℝ) +
            ((TauCeti.standardCount D : ℝ) - (TauCeti.standardCount (D.erase c₀) : ℝ)) :=
          add_le_add hc₀_le hsum_rest
      _ ≤ (3999 / 4000 : ℝ) * (TauCeti.standardCount D : ℝ) := by linarith

end PaperLib.Roichman

