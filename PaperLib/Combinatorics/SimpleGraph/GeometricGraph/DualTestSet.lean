module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceDefect
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarCutting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Card

/-!
# Dual Test-Set Lemma for Planar Convex-Hull Line Incidence

This module establishes the dual test-set lemma (`PaperLib.EuclideanGeometry.exists_dual_testLines`)
for finite planar point sets in `EuclideanSpace ℝ (Fin 2)` using the weighted planar
$(1/s)$-cutting theorem (`Convex.exists_weighted_planarLineCutting`) in standard and
coordinate-swapped dual frames.

## Main declarations

- `PaperLib.EuclideanGeometry.lineFunctionalMeets` (`_def`, `_iff`): affine functional
  intersection criterion for `convexHull ℝ Q`.
- `PaperLib.EuclideanGeometry.dualTestSetConst`,
  `PaperLib.EuclideanGeometry.dualTestSetConst_def`,
  `PaperLib.EuclideanGeometry.exists_dual_testLines`: dual test-set lemma producing $O(s^2)$ test
  lines and an $O(1)$-size witnessing subset outside a bad set of size at most $|P| / s$.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Finset

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry RealInnerProductSpace

/-! ### Affine Test Functionals and Dual Test-Set Lemma -/

section DualTestSet

/-- An affine functional `(v, c)` (`x ↦ inner ℝ v x - c`) meets the convex hull of `Q` when `Q`
contains points on both nonstrict sides of `{x | inner ℝ v x = c}`. -/
def lineFunctionalMeets (vc : EuclideanSpace ℝ (Fin 2) × ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ q₁ ∈ Q, inner ℝ vc.1 q₁ - vc.2 ≤ 0) ∧ (∃ q₂ ∈ Q, 0 ≤ inner ℝ vc.1 q₂ - vc.2)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.lineFunctionalMeets`. -/
theorem lineFunctionalMeets_def (vc : EuclideanSpace ℝ (Fin 2) × ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineFunctionalMeets vc Q ↔
      (∃ q₁ ∈ Q, inner ℝ vc.1 q₁ - vc.2 ≤ 0) ∧ (∃ q₂ ∈ Q, 0 ≤ inner ℝ vc.1 q₂ - vc.2) := Iff.rfl

/-- Characterization of `PaperLib.EuclideanGeometry.lineFunctionalMeets`. -/
@[grind =]
theorem lineFunctionalMeets_iff {vc : EuclideanSpace ℝ (Fin 2) × ℝ}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} :
    lineFunctionalMeets vc Q ↔
      (∃ q₁ ∈ Q, inner ℝ vc.1 q₁ - vc.2 ≤ 0) ∧ (∃ q₂ ∈ Q, 0 ≤ inner ℝ vc.1 q₂ - vc.2) := Iff.rfl

private lemma inner_fin_two (v q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v q = v 0 * q 0 + v 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def swapXY :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z 1, z 0]
  invFun w := !₂[w 1, w 0]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖(!₂[z 1, z 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma swapXY_inner (v x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (swapXY v) (swapXY x) = inner ℝ v x := by
  simp only [inner_fin_two, swapXY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def dualBox (R : ℝ) : Convex.PlanarBand :=
  ⟨some ⟨0, -4 * R⟩, some ⟨0, 4 * R⟩, ↑(-2 : ℝ), ↑(2 : ℝ)⟩

private lemma dualBox_openSet_nonempty {R : ℝ} (hR : 0 < R) :
    (dualBox R).openSet.Nonempty := by
  refine ⟨0, (Convex.PlanarBand.mem_openSet_iff _ _).mpr ?_⟩
  simp only [dualBox, WithBot.coe_lt_coe, WithTop.coe_lt_coe, Option.mem_def, Option.some.injEq]
  refine ⟨by norm_num, by norm_num, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · subst hL; simp [Convex.AffineLine2D.eval_apply]; linarith
  · subst hL; simp [Convex.AffineLine2D.eval_apply]; linarith

private lemma mem_dualBox_closedSet {R : ℝ} (hR : 0 ≤ R) {L : Convex.AffineLine2D}
    (hm : |L.slope| ≤ 1) (hb : |L.intercept| ≤ 2 * R) :
    L.dualPoint ∈ (dualBox R).closedSet := by
  rw [Convex.PlanarBand.mem_closedSet_iff]
  have hm' := abs_le.mp hm
  have hb' := abs_le.mp hb
  refine ⟨WithBot.coe_le_coe.mpr (by simp; linarith),
    WithTop.coe_le_coe.mpr (by simp; linarith), fun L' hL' ↦ ?_, fun L' hL' ↦ ?_⟩
  · simp only [dualBox, Option.mem_def, Option.some.injEq] at hL'
    subst hL'; simp [Convex.AffineLine2D.eval_apply]; linarith
  · simp only [dualBox, Option.mem_def, Option.some.injEq] at hL'
    subst hL'; simp [Convex.AffineLine2D.eval_apply]; linarith

private lemma mem_interBands_finite_bounds {B₁ B₂ B : Convex.PlanarBand}
    (hB : B ∈ Convex.interBands B₁ B₂)
    (hxL₁ : B₁.xLeft ≠ ⊥) (hxR₁ : B₁.xRight ≠ ⊤) (hb₁ : B₁.bot.isSome) (ht₁ : B₁.top.isSome) :
    B.xLeft ≠ ⊥ ∧ B.xRight ≠ ⊤ ∧ B.bot.isSome ∧ B.top.isSome := by
  rw [Convex.interBands_def] at hB
  obtain ⟨L_b, hLb⟩ := Option.isSome_iff_exists.mp hb₁
  obtain ⟨L_t, hLt⟩ := Option.isSome_iff_exists.mp ht₁
  rw [hLb, hLt] at hB
  have hmax_ne : ∀ (a : ℝ), max (max B₁.xLeft B₂.xLeft) (a : WithBot ℝ) ≠ ⊥ := fun a h ↦ by
    have : (a : WithBot ℝ) ≤ ⊥ := h ▸ le_max_right _ _
    exact WithBot.coe_ne_bot (le_bot_iff.mp this)
  have hmin_ne : ∀ (a : ℝ), min (min B₁.xRight B₂.xRight) (a : WithTop ℝ) ≠ ⊤ := fun a h ↦ by
    have : (⊤ : WithTop ℝ) ≤ (a : WithTop ℝ) := h ▸ min_le_right _ _
    exact WithTop.coe_ne_top (top_le_iff.mp this)
  have hmax₀ : max B₁.xLeft B₂.xLeft ≠ ⊥ := fun h ↦ by
    have : B₁.xLeft ≤ ⊥ := h ▸ le_max_left _ _
    exact hxL₁ (le_bot_iff.mp this)
  have hmin₀ : min B₁.xRight B₂.xRight ≠ ⊤ := fun h ↦ by
    have : (⊤ : WithTop ℝ) ≤ B₁.xRight := h ▸ min_le_left _ _
    exact hxR₁ (top_le_iff.mp this)
  let : DecidableEq Convex.PlanarBand := Classical.decEq _
  cases hb₂ : B₂.bot with
  | none =>
    cases ht₂ : B₂.top with
    | none =>
      rw [hb₂, ht₂] at hB; dsimp only at hB
      rw [Finset.mem_singleton] at hB; subst hB; exact ⟨hmax₀, hmin₀, rfl, rfl⟩
    | some R₂ =>
      rw [hb₂, ht₂] at hB
      by_cases hst : L_t.slope = R₂.slope
      · simp only [hst, ↓reduceIte] at hB
        rw [Finset.mem_singleton] at hB; subst hB; exact ⟨hmax₀, hmin₀, rfl, rfl⟩
      · by_cases hlt : L_t.slope < R₂.slope <;>
          simp only [hst, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
  | some L₂ =>
    cases ht₂ : B₂.top with
    | none =>
      rw [hb₂, ht₂] at hB
      by_cases hsb : L_b.slope = L₂.slope
      · simp only [hsb, ↓reduceIte] at hB
        rw [Finset.mem_singleton] at hB; subst hB; exact ⟨hmax₀, hmin₀, rfl, rfl⟩
      · by_cases hlb : L_b.slope < L₂.slope <;>
          simp only [hsb, hlb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
    | some R₂ =>
      rw [hb₂, ht₂] at hB
      by_cases hsb : L_b.slope = L₂.slope <;> by_cases hst : L_t.slope = R₂.slope
      · simp only [hsb, hst, ↓reduceIte] at hB
        rw [Finset.mem_singleton] at hB; subst hB; exact ⟨hmax₀, hmin₀, rfl, rfl⟩
      · by_cases hlt : L_t.slope < R₂.slope <;>
          simp only [hsb, hst, hlt, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
      · by_cases hlb : L_b.slope < L₂.slope <;>
          simp only [hsb, hst, hlb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
        · rcases hB with rfl | rfl
          · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
          · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
      · by_cases hlb : L_b.slope < L₂.slope <;> by_cases hlt : L_t.slope < R₂.slope <;>
          simp only [hsb, hst, hlb, hlt, ↓reduceIte] at hB
        all_goals
          by_cases heq : L_b.interX L₂ = L_t.interX R₂
          · simp only [heq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
            rcases hB with rfl | rfl
            · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
            · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
          · by_cases hlt' : L_b.interX L₂ < L_t.interX R₂ <;>
              simp only [heq, hlt', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hB
            · rcases hB with rfl | rfl | rfl
              · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
              · exact ⟨hmax_ne _, hmin_ne _, rfl, rfl⟩
              · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩
            · rcases hB with rfl | rfl | rfl
              · exact ⟨hmax₀, hmin_ne _, rfl, rfl⟩
              · exact ⟨hmax_ne _, hmin_ne _, rfl, rfl⟩
              · exact ⟨hmax_ne _, hmin₀, rfl, rfl⟩

private noncomputable def cornerList (B : Convex.PlanarBand) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  let xL₀ := WithBot.unbotD 0 B.xLeft
  let xR₀ := WithTop.untopD 0 B.xRight
  let Lb := B.bot.getD ⟨0, 0⟩
  let Lt := B.top.getD ⟨0, 0⟩
  let xL := @ite _ (Lb.slope < Lt.slope) (Classical.propDecidable _)
    (max xL₀ (Lb.interX Lt)) xL₀
  let xR := @ite _ (Lt.slope < Lb.slope) (Classical.propDecidable _)
    (min xR₀ (Lb.interX Lt)) xR₀
  [!₂[xL, Lb.eval xL], !₂[xL, Lt.eval xL], !₂[xR, Lb.eval xR], !₂[xR, Lt.eval xR]]

private noncomputable def cornerToFunctional (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[-c 0, 1], -c 1)

private noncomputable def bandCorners (B : Convex.PlanarBand) :
    Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  @List.toFinset _ (Classical.decEq _) ((cornerList B).map cornerToFunctional)

private lemma card_bandCorners_le (B : Convex.PlanarBand) : (bandCorners B).card ≤ 4 :=
  (@List.toFinset_card_le _ (Classical.decEq _) _).trans (by simp [cornerList])

private lemma cornerToFunctional_ne_zero (c : EuclideanSpace ℝ (Fin 2)) :
    (cornerToFunctional c).1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [cornerToFunctional] at h1

private lemma cornerToFunctional_eval (c p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (cornerToFunctional c).1 p - (cornerToFunctional c).2 =
      c 1 - (Convex.AffineLine2D.dualLine p).eval (c 0) := by
  rw [inner_fin_two]
  simp only [cornerToFunctional, Convex.AffineLine2D.dualLine_eval_eq_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cornerList_hull_mem_closedSet {B : Convex.PlanarBand}
    (hne : B.openSet.Nonempty) (hxL : B.xLeft ≠ ⊥) (hxR : B.xRight ≠ ⊤)
    (hb : B.bot.isSome) (ht : B.top.isSome) :
    (∀ c ∈ cornerList B, c ∈ B.closedSet) ∧
      ∀ u ∈ B.closedSet, ∃ w : Fin 4 → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          ∑ i : Fin 4, w i • (cornerList B)[i] = u := by
  classical
  obtain ⟨z, hz⟩ := hne
  rw [Convex.PlanarBand.mem_openSet_iff] at hz
  obtain ⟨xL₀, hxL_eq⟩ := WithBot.ne_bot_iff_exists.mp hxL
  obtain ⟨xR₀, hxR_eq⟩ := WithTop.ne_top_iff_exists.mp hxR
  obtain ⟨Lb, hLb_eq⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨Lt, hLt_eq⟩ := Option.isSome_iff_exists.mp ht
  have hxL_unbot : WithBot.unbotD 0 B.xLeft = xL₀ := by rw [← hxL_eq]; rfl
  have hxR_untop : WithTop.untopD 0 B.xRight = xR₀ := by rw [← hxR_eq]; rfl
  have hLb_get : B.bot.getD ⟨0, 0⟩ = Lb := by rw [hLb_eq]; rfl
  have hLt_get : B.top.getD ⟨0, 0⟩ = Lt := by rw [hLt_eq]; rfl
  have hzL : xL₀ < z 0 := WithBot.coe_lt_coe.mp (hxL_eq ▸ hz.1)
  have hzR : z 0 < xR₀ := WithTop.coe_lt_coe.mp (hxR_eq ▸ hz.2.1)
  have hz_bot : Lb.eval (z 0) < z 1 := hz.2.2.1 Lb (Option.mem_def.mpr hLb_eq)
  have hz_top : z 1 < Lt.eval (z 0) := hz.2.2.2 Lt (Option.mem_def.mpr hLt_eq)
  have hz_lt : Lb.eval (z 0) < Lt.eval (z 0) := hz_bot.trans hz_top
  let xL : ℝ := if Lb.slope < Lt.slope then max xL₀ (Lb.interX Lt) else xL₀
  let xR : ℝ := if Lt.slope < Lb.slope then min xR₀ (Lb.interX Lt) else xR₀
  have hdiff_id : ∀ x : ℝ, Lb.slope ≠ Lt.slope →
      Lt.eval x - Lb.eval x = (Lt.slope - Lb.slope) * (x - Lb.interX Lt) := by
    intro x hs
    have hne' : Lb.slope - Lt.slope ≠ 0 := sub_ne_zero.mpr hs
    simp only [Convex.AffineLine2D.eval_apply, Convex.AffineLine2D.interX_def]
    field_simp; ring
  have hxL_lt_z : xL < z 0 := by
    dsimp [xL]; split_ifs with hs
    · refine max_lt hzL ?_
      have hid := hdiff_id (z 0) hs.ne
      have hmul : 0 < (Lt.slope - Lb.slope) * (z 0 - Lb.interX Lt) := by linarith
      nlinarith [sub_pos.mpr hs]
    · exact hzL
  have hz_lt_xR : z 0 < xR := by
    dsimp [xR]; split_ifs with hs
    · refine lt_min hzR ?_
      have hid := hdiff_id (z 0) hs.ne'
      have hmul : 0 < (Lt.slope - Lb.slope) * (z 0 - Lb.interX Lt) := by linarith
      nlinarith [sub_neg.mpr hs]
    · exact hzR
  have hxLR : xL < xR := hxL_lt_z.trans hz_lt_xR
  have hxL_ge : xL₀ ≤ xL := by dsimp [xL]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have hxR_le : xR ≤ xR₀ := by dsimp [xR]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hle_at_xL : Lb.eval xL ≤ Lt.eval xL := by
    by_cases h1 : Lb.slope < Lt.slope
    · have hx : Lb.interX Lt ≤ xL := by dsimp [xL]; simp only [h1, ↓reduceIte, le_max_right]
      have hid := hdiff_id xL h1.ne
      have : 0 ≤ (Lt.slope - Lb.slope) * (xL - Lb.interX Lt) :=
        mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hx)
      linarith
    · by_cases h2 : Lt.slope < Lb.slope
      · have hx : xL ≤ Lb.interX Lt := by
          have : xR ≤ Lb.interX Lt := by dsimp [xR]; simp only [h2, ↓reduceIte, min_le_right]
          linarith
        have hid := hdiff_id xL h2.ne'
        have : 0 ≤ (Lt.slope - Lb.slope) * (xL - Lb.interX Lt) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2.le) (sub_nonpos.mpr hx)
        linarith
      · have hs : Lb.slope = Lt.slope := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp only [Convex.AffineLine2D.eval_apply, hs] at hz_lt ⊢
        linarith
  have hle_at_xR : Lb.eval xR ≤ Lt.eval xR := by
    by_cases h1 : Lb.slope < Lt.slope
    · have hx : Lb.interX Lt ≤ xR := by
        have : Lb.interX Lt ≤ xL := by dsimp [xL]; simp only [h1, ↓reduceIte, le_max_right]
        linarith
      have hid := hdiff_id xR h1.ne
      have : 0 ≤ (Lt.slope - Lb.slope) * (xR - Lb.interX Lt) :=
        mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hx)
      linarith
    · by_cases h2 : Lt.slope < Lb.slope
      · have hx : xR ≤ Lb.interX Lt := by dsimp [xR]; simp only [h2, ↓reduceIte, min_le_right]
        have hid := hdiff_id xR h2.ne'
        have : 0 ≤ (Lt.slope - Lb.slope) * (xR - Lb.interX Lt) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2.le) (sub_nonpos.mpr hx)
        linarith
      · have hs : Lb.slope = Lt.slope := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp only [Convex.AffineLine2D.eval_apply, hs] at hz_lt ⊢
        linarith
  have hcor_eq : cornerList B =
      [!₂[xL, Lb.eval xL], !₂[xL, Lt.eval xL], !₂[xR, Lb.eval xR], !₂[xR, Lt.eval xR]] := by
    simp only [cornerList, hxL_unbot, hxR_untop, hLb_get, hLt_get]
    rfl
  refine ⟨fun c hc ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hcor_eq] at hc
    have mkMem : ∀ {x y : ℝ}, xL ≤ x → x ≤ xR → Lb.eval x ≤ y → y ≤ Lt.eval x →
        !₂[x, y] ∈ B.closedSet := fun {x y} hxl hxr hyl hyr ↦ by
      rw [Convex.PlanarBand.mem_closedSet_iff]
      refine ⟨?_, ?_, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
      · rw [← hxL_eq, WithBot.coe_le_coe]; simp; linarith
      · rw [← hxR_eq, WithTop.coe_le_coe]; simp; linarith
      · rw [Option.mem_def, hLb_eq, Option.some.injEq] at hL; subst hL; simpa using hyl
      · rw [Option.mem_def, hLt_eq, Option.some.injEq] at hL; subst hL; simpa using hyr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact mkMem le_rfl hxLR.le le_rfl hle_at_xL
    · exact mkMem le_rfl hxLR.le hle_at_xL le_rfl
    · exact mkMem hxLR.le le_rfl le_rfl hle_at_xR
    · exact mkMem hxLR.le le_rfl hle_at_xR le_rfl
  · rw [Convex.PlanarBand.mem_closedSet_iff] at hu
    have huL₀ : xL₀ ≤ u 0 := WithBot.coe_le_coe.mp (hxL_eq ▸ hu.1)
    have huR₀ : u 0 ≤ xR₀ := WithTop.coe_le_coe.mp (hxR_eq ▸ hu.2.1)
    have hu_bot : Lb.eval (u 0) ≤ u 1 := hu.2.2.1 Lb (Option.mem_def.mpr hLb_eq)
    have hu_top : u 1 ≤ Lt.eval (u 0) := hu.2.2.2 Lt (Option.mem_def.mpr hLt_eq)
    have hu_bt : Lb.eval (u 0) ≤ Lt.eval (u 0) := hu_bot.trans hu_top
    have huL : xL ≤ u 0 := by
      dsimp [xL]; split_ifs with hs
      · refine max_le huL₀ ?_
        have hid := hdiff_id (u 0) hs.ne
        have : 0 ≤ (Lt.slope - Lb.slope) * (u 0 - Lb.interX Lt) := by linarith
        nlinarith [sub_pos.mpr hs]
      · exact huL₀
    have huR : u 0 ≤ xR := by
      dsimp [xR]; split_ifs with hs
      · refine le_min huR₀ ?_
        have hid := hdiff_id (u 0) hs.ne'
        have : 0 ≤ (Lt.slope - Lb.slope) * (u 0 - Lb.interX Lt) := by linarith
        nlinarith [sub_neg.mpr hs]
      · exact huR₀
    let α : ℝ := (u 0 - xL) / (xR - xL)
    have hxLR_pos : 0 < xR - xL := sub_pos.mpr hxLR
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr huL) hxLR_pos.le
    have hα1 : α ≤ 1 := (div_le_one hxLR_pos).mpr (by linarith)
    let b := Lb.eval (u 0)
    let t := Lt.eval (u 0)
    let β : ℝ := if b = t then 0 else (u 1 - b) / (t - b)
    have hβ0 : 0 ≤ β := by
      dsimp [β]; split_ifs with hbt
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hu_bot) (sub_pos.mpr (lt_of_le_of_ne hu_bt hbt)).le
    have hβ1 : β ≤ 1 := by
      dsimp [β]; split_ifs with hbt
      · exact zero_le_one
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hu_bt hbt))).mpr (by linarith)
    let w : Fin 4 → ℝ := ![ (1 - β) * (1 - α), β * (1 - α), (1 - β) * α, β * α ]
    refine ⟨w, fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> dsimp [w] <;> nlinarith
    · simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    · have hcomb0 : (1 - α) * xL + α * xR = u 0 := by
        dsimp [α]; have hne' : xR - xL ≠ 0 := hxLR_pos.ne'; field_simp; ring
      have hcomb_b : (1 - α) * Lb.eval xL + α * Lb.eval xR = b := by
        dsimp [b]; simp only [Convex.AffineLine2D.eval_apply]
        calc (1 - α) * (Lb.slope * xL + Lb.intercept) + α * (Lb.slope * xR + Lb.intercept)
            = Lb.slope * ((1 - α) * xL + α * xR) + Lb.intercept := by ring
          _ = Lb.slope * u 0 + Lb.intercept := by rw [hcomb0]
      have hcomb_t : (1 - α) * Lt.eval xL + α * Lt.eval xR = t := by
        dsimp [t]; simp only [Convex.AffineLine2D.eval_apply]
        calc (1 - α) * (Lt.slope * xL + Lt.intercept) + α * (Lt.slope * xR + Lt.intercept)
            = Lt.slope * ((1 - α) * xL + α * xR) + Lt.intercept := by ring
          _ = Lt.slope * u 0 + Lt.intercept := by rw [hcomb0]
      have hcomb1 : (1 - β) * b + β * t = u 1 := by
        dsimp [β]; split_ifs with hbt
        · have : u 1 = b := le_antisymm (hbt ▸ hu_top) hu_bot
          rw [this]; ring
        · have hne' : t - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbt)
          field_simp; ring
      have h0 : (∑ i : Fin 4, w i • (cornerList B)[i]) 0 = u 0 := by
        simp_rw [Fin.sum_univ_four, hcor_eq]; dsimp
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      have h1 : (∑ i : Fin 4, w i • (cornerList B)[i]) 1 = u 1 := by
        have hsimp : (∑ i : Fin 4, w i • (cornerList B)[i]) 1 =
            (1 - β) * ((1 - α) * (Lb.slope * xL + Lb.intercept) +
                α * (Lb.slope * xR + Lb.intercept)) +
              β * ((1 - α) * (Lt.slope * xL + Lt.intercept) +
                α * (Lt.slope * xR + Lt.intercept)) := by
          simp_rw [Fin.sum_univ_four, hcor_eq]; dsimp
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Convex.AffineLine2D.eval_apply]
          ring
        rw [hsimp]
        simp only [Convex.AffineLine2D.eval_apply] at hcomb_b hcomb_t
        rw [hcomb_b, hcomb_t, hcomb1]
      ext j
      fin_cases j
      · exact h0
      · exact h1

private lemma dualLine_nonCrossing_constant_sign {B : Convex.PlanarBand}
    (hne : B.openSet.Nonempty) {p : EuclideanSpace ℝ (Fin 2)}
    (hno : ¬ (Convex.AffineLine2D.dualLine p).Crosses B.openSet) :
    (∀ u ∈ B.closedSet, 0 ≤ u 1 - (Convex.AffineLine2D.dualLine p).eval (u 0)) ∨
      (∀ u ∈ B.closedSet, u 1 - (Convex.AffineLine2D.dualLine p).eval (u 0) ≤ 0) := by
  obtain ⟨z, hz⟩ := hne
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ u 1 - (Convex.AffineLine2D.dualLine p).eval (u 0)
  have hf_comb : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      f ((1 - t) • u + t • z) = (1 - t) * f u + t * f z := fun t u ↦ by
    simp only [f, Convex.AffineLine2D.dualLine_eval_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨u₁, hu₁, hneg₁⟩, ⟨u₂, hu₂, hpos₂⟩⟩
  have hex_neg : ∃ w₁ ∈ B.openSet, f w₁ < 0 := by
    by_cases hfz : f z ≤ f u₁
    · refine ⟨(1 - (1 / 2 : ℝ)) • u₁ + (1 / 2 : ℝ) • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₁ hz (by norm_num) (by norm_num),
        ?_⟩
      rw [hf_comb]; linarith
    · push Not at hfz
      let t : ℝ := min 1 ((-f u₁) / (2 * (f z - f u₁)))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg₁) (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      refine ⟨(1 - t) • u₁ + t • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₁ hz ht0 ht1, ?_⟩
      have ht_le : t * (f z - f u₁) ≤ (-f u₁) / 2 := by
        have htr : t ≤ (-f u₁) / (2 * (f z - f u₁)) := min_le_right _ _
        calc t * (f z - f u₁)
            ≤ ((-f u₁) / (2 * (f z - f u₁))) * (f z - f u₁) :=
              mul_le_mul_of_nonneg_right htr (by linarith)
          _ = (-f u₁) / 2 := by
              have hnz : f z - f u₁ ≠ 0 := by linarith
              field_simp
      rw [hf_comb]; linarith
  have hex_pos : ∃ w₂ ∈ B.openSet, 0 < f w₂ := by
    by_cases hfz : f u₂ ≤ f z
    · refine ⟨(1 - (1 / 2 : ℝ)) • u₂ + (1 / 2 : ℝ) • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₂ hz (by norm_num) (by norm_num),
        ?_⟩
      rw [hf_comb]; linarith
    · push Not at hfz
      let t : ℝ := min 1 ((f u₂) / (2 * (f u₂ - f z)))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos₂ (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      refine ⟨(1 - t) • u₂ + t • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₂ hz ht0 ht1, ?_⟩
      have ht_le : t * (f u₂ - f z) ≤ f u₂ / 2 := by
        have htr : t ≤ f u₂ / (2 * (f u₂ - f z)) := min_le_right _ _
        calc t * (f u₂ - f z)
            ≤ (f u₂ / (2 * (f u₂ - f z))) * (f u₂ - f z) :=
              mul_le_mul_of_nonneg_right htr (by linarith)
          _ = f u₂ / 2 := by
              have hnz : f u₂ - f z ≠ 0 := by linarith
              field_simp
      rw [hf_comb]; linarith
  obtain ⟨w₁, hw₁, hw₁_neg⟩ := hex_neg
  obtain ⟨w₂, hw₂, hw₂_pos⟩ := hex_pos
  exact hno (Convex.AffineLine2D.crosses_of_mem_convex
    (Convex.PlanarBand.convex_openSet B) hw₁ hw₂ (mul_neg_of_neg_of_pos hw₁_neg hw₂_pos))

private lemma mem_convexHull_coord_bounds {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {R : ℝ} (hR : ∀ p ∈ P, |p 0| ≤ R ∧ |p 1| ≤ R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    |x 0| ≤ R ∧ |x 1| ≤ R := by
  let Sbox : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ R ∧ |y 1| ≤ R}
  have hconv : Convex ℝ Sbox := by
    refine convex_iff_forall_pos.mpr fun y hy z hz a b ha hb hab ↦ ?_
    have hcoord (i : Fin 2) (hyi : |y i| ≤ R) (hzi : |z i| ≤ R) :
        |(a • y + b • z) i| ≤ R := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * y i + b * z i|
          ≤ |a * y i| + |b * z i| := abs_add_le _ _
        _ = a * |y i| + b * |z i| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
        _ ≤ a * R + b * R := by gcongr
        _ = R := by rw [← add_mul, hab, one_mul]
    exact ⟨hcoord 0 hy.1 hz.1, hcoord 1 hy.2 hz.2⟩
  exact convexHull_min (fun p hp ↦ hR p (Finset.mem_coe.mp hp)) hconv hx

private lemma dual_band_covers_line {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {R : ℝ} (hR : 0 < R) (hR_bound : ∀ p ∈ P, |p 0| ≤ R ∧ |p 1| ≤ R)
    {C : Finset Convex.PlanarBand}
    (hC_cov : ∀ u : EuclideanSpace ℝ (Fin 2), ∃ B₂ ∈ C, u ∈ B₂.closedSet)
    {s : ℕ}
    (hC_wt : ∀ B₂ ∈ C,
      ((@Finset.filter _ (fun L ↦ L.Crosses B₂.openSet) (Classical.decPred _)
        (@Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine P)).card : ℝ) ≤
        (P.card : ℝ) / (s : ℝ))
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (hne : a₁ ≠ a₂) (hslope : |a₂ 1 - a₁ 1| ≤ |a₂ 0 - a₁ 0|)
    (hmeetP : lineMeetsConvexHull a₁ a₂ P) :
    ∃ B₂ ∈ C, ∃ B ∈ Convex.interBands (dualBox R) B₂,
      B.openSet.Nonempty ∧ B.openSet ⊆ (dualBox R).openSet ∩ B₂.openSet ∧
      ∃ bad ⊆ P, (bad.card : ℝ) ≤ (P.card : ℝ) / (s : ℝ) ∧
        ∀ Q ⊆ P, lineMeetsConvexHull a₁ a₂ Q →
          (∃ vc ∈ bandCorners B, lineFunctionalMeets vc Q) ∨ Q ⊆ bad := by
  classical
  have hdx_nz : a₂ 0 - a₁ 0 ≠ 0 := by
    intro h0
    have hy0 : a₂ 1 - a₁ 1 = 0 := by
      rw [h0, abs_zero] at hslope
      exact abs_eq_zero.mp (le_antisymm hslope (abs_nonneg _))
    apply hne
    ext i; fin_cases i
    · exact (sub_eq_zero.mp h0).symm
    · exact (sub_eq_zero.mp hy0).symm
  let m : ℝ := (a₂ 1 - a₁ 1) / (a₂ 0 - a₁ 0)
  let b : ℝ := a₁ 1 - m * a₁ 0
  let L : Convex.AffineLine2D := ⟨m, b⟩
  have hL_span : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))) →
      y 1 = L.eval (y 0) := by
    intro y hy
    let Saff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {z | z 1 = L.eval (z 0)}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change (c • (p₁ -ᵥ p₂) +ᵥ p₃) 1 = L.eval ((c • (p₁ -ᵥ p₂) +ᵥ p₃) 0)
          simp only [Set.mem_ofPred_eq, Convex.AffineLine2D.eval_apply] at hp₁ hp₂ hp₃ ⊢
          simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]
          linear_combination c * hp₁ - c * hp₂ + hp₃ }
    have ha₁ : a₁ ∈ Saff := by
      change a₁ 1 = L.eval (a₁ 0)
      simp only [L, Convex.AffineLine2D.eval_apply, b]; ring
    have ha₂ : a₂ ∈ Saff := by
      change a₂ 1 = L.eval (a₂ 0)
      simp only [L, Convex.AffineLine2D.eval_apply, b, m]
      field_simp; ring
    exact (affineSpan_le.mpr (Set.pair_subset ha₁ ha₂)) hy
  have hm : |L.slope| ≤ 1 := by
    change |m| ≤ 1
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hdx_nz)).mpr hslope
  obtain ⟨x, hxspan, hxhull⟩ := lineMeetsConvexHull_iff.mp hmeetP
  have hx_bd := mem_convexHull_coord_bounds hR_bound hxhull
  have hx_line : x 1 = L.eval (x 0) := hL_span x hxspan
  have hb : |L.intercept| ≤ 2 * R := by
    have hb_eq : L.intercept = x 1 - L.slope * x 0 := by
      simp only [Convex.AffineLine2D.eval_apply] at hx_line
      change b = x 1 - m * x 0
      linarith
    rw [hb_eq]
    calc |x 1 - L.slope * x 0|
        ≤ |x 1| + |L.slope * x 0| := abs_sub _ _
      _ = |x 1| + |L.slope| * |x 0| := by rw [abs_mul]
      _ ≤ R + 1 * R := by
          gcongr
          · exact hx_bd.2
          · exact hx_bd.1
      _ = 2 * R := by ring
  have hdual_box : L.dualPoint ∈ (dualBox R).closedSet := mem_dualBox_closedSet hR.le hm hb
  obtain ⟨B₂, hB₂C, B, hB_mem, hB_ne, hB_sub, hL_B⟩ :=
    Convex.exists_mem_interBands_openSet_nonempty (dualBox_openSet_nonempty hR) hC_cov hdual_box
  have hbounds : B.xLeft ≠ ⊥ ∧ B.xRight ≠ ⊤ ∧ B.bot.isSome ∧ B.top.isSome := by
    refine mem_interBands_finite_bounds hB_mem ?_ ?_ rfl rfl
    · exact WithBot.coe_ne_bot
    · exact WithTop.coe_ne_top
  obtain ⟨hcor_mem, hcor_hull⟩ :=
    cornerList_hull_mem_closedSet hB_ne hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2
  obtain ⟨w, hw0, hw1, hw_comb⟩ := hcor_hull L.dualPoint hL_B
  let bad : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P.filter fun p ↦ (Convex.AffineLine2D.dualLine p).Crosses B₂.openSet
  have hdual_inj : Function.Injective Convex.AffineLine2D.dualLine := fun p q hpq ↦ by
    ext i; fin_cases i <;> dsimp
    · simpa using congrArg Convex.AffineLine2D.slope hpq
    · have := congrArg Convex.AffineLine2D.intercept hpq
      simp only [Convex.AffineLine2D.dualLine_intercept] at this
      linarith
  have hbad_card : (bad.card : ℝ) ≤ (P.card : ℝ) / (s : ℝ) := by
    have himg : @Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine bad =
        @Finset.filter _ (fun L ↦ L.Crosses B₂.openSet) (Classical.decPred _)
          (@Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine P) := by
      ext L'
      simp only [bad]
      rw [@Finset.mem_image _ _ (Classical.decEq _), Finset.mem_filter,
        @Finset.mem_image _ _ (Classical.decEq _)]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpP, hpcr⟩, rfl⟩
        exact ⟨⟨p, hpP, rfl⟩, hpcr⟩
      · rintro ⟨⟨p, hpP, rfl⟩, hpcr⟩
        exact ⟨p, ⟨hpP, hpcr⟩, rfl⟩
    have hcard_eq : bad.card =
        (@Finset.filter _ (fun L ↦ L.Crosses B₂.openSet) (Classical.decPred _)
          (@Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine P)).card := by
      rw [← himg]
      exact (@Finset.card_image_of_injective _ _ Convex.AffineLine2D.dualLine
        (Classical.decEq _) bad hdual_inj).symm
    rw [hcard_eq]
    exact hC_wt B₂ hB₂C
  refine ⟨B₂, hB₂C, B, hB_mem, hB_ne, hB_sub, bad, Finset.filter_subset _ _, hbad_card,
    fun Q hQP hmeetQ ↦ ?_⟩
  by_cases hQsub : Q ⊆ bad
  · exact Or.inr hQsub
  · left
    rw [Finset.not_subset] at hQsub
    obtain ⟨p, hpQ, hp_not_bad⟩ := hQsub
    have hpP : p ∈ P := hQP hpQ
    have hno_B₂ : ¬ (Convex.AffineLine2D.dualLine p).Crosses B₂.openSet := fun hcr ↦
      hp_not_bad (Finset.mem_filter.mpr ⟨hpP, hcr⟩)
    have hno_B : ¬ (Convex.AffineLine2D.dualLine p).Crosses B.openSet := fun hcr ↦ by
      obtain ⟨z, hzL, hzB⟩ := (Convex.AffineLine2D.crosses_iff _ _).mp hcr
      exact hno_B₂ ((Convex.AffineLine2D.crosses_iff _ _).mpr ⟨z, hzL, (hB_sub hzB).2⟩)
    obtain ⟨y, hy_span, hy_hull⟩ := lineMeetsConvexHull_iff.mp hmeetQ
    have hy_eval : y 1 - L.eval (y 0) = 0 := sub_eq_zero.mpr (hL_span y hy_span)
    obtain ⟨α, hα0, hα1, hy_sum⟩ := Finset.mem_convexHull'.mp hy_hull
    have hsum_α : ∑ q ∈ Q, α q * (q 1 - L.eval (q 0)) = 0 := by
      have hy0 : ∑ q ∈ Q, α q * q 0 = y 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hy_sum
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this
      have hy1 : ∑ q ∈ Q, α q * q 1 = y 1 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hy_sum
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this
      calc ∑ q ∈ Q, α q * (q 1 - L.eval (q 0))
          = ∑ q ∈ Q, (α q * q 1 - L.slope * (α q * q 0) - L.intercept * α q) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Convex.AffineLine2D.eval_apply]; ring
        _ = (∑ q ∈ Q, α q * q 1) - L.slope * (∑ q ∈ Q, α q * q 0) -
              L.intercept * (∑ q ∈ Q, α q) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = y 1 - L.eval (y 0) := by
            rw [hy1, hy0, hα1, mul_one, Convex.AffineLine2D.eval_apply]; ring
        _ = 0 := hy_eval
    have hex_le : ∃ q₁ ∈ Q, q₁ 1 - L.eval (q₁ 0) ≤ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨q₀, hq₀, hαq₀⟩ : ∃ q ∈ Q, 0 < α q := by
        by_contra hle; push Not at hle
        linarith [Finset.sum_eq_zero fun q hq ↦ le_antisymm (hle q hq) (hα0 q hq)]
      have hterm : 0 < α q₀ * (q₀ 1 - L.eval (q₀ 0)) := mul_pos hαq₀ (hno q₀ hq₀)
      have hsum_pos : 0 < ∑ q ∈ Q, α q * (q 1 - L.eval (q 0)) :=
        lt_of_lt_of_le hterm (Finset.single_le_sum (fun q hq ↦
          mul_nonneg (hα0 q hq) (hno q hq).le) hq₀)
      linarith
    have hex_ge : ∃ q₂ ∈ Q, 0 ≤ q₂ 1 - L.eval (q₂ 0) := by
      by_contra hno
      push Not at hno
      obtain ⟨q₀, hq₀, hαq₀⟩ : ∃ q ∈ Q, 0 < α q := by
        by_contra hle; push Not at hle
        linarith [Finset.sum_eq_zero fun q hq ↦ le_antisymm (hle q hq) (hα0 q hq)]
      have hterm : α q₀ * (q₀ 1 - L.eval (q₀ 0)) < 0 := mul_neg_of_pos_of_neg hαq₀ (hno q₀ hq₀)
      have hsum_neg : ∑ q ∈ Q, α q * (q 1 - L.eval (q 0)) < 0 := by
        have := Finset.add_sum_erase Q (fun q ↦ α q * (q 1 - L.eval (q 0))) hq₀
        have hrest : ∑ q ∈ Q.erase q₀, α q * (q 1 - L.eval (q 0)) ≤ 0 :=
          Finset.sum_nonpos fun q hq ↦
            mul_nonpos_of_nonneg_of_nonpos (hα0 q (Finset.mem_of_mem_erase hq))
              (hno q (Finset.mem_of_mem_erase hq)).le
        linarith
      linarith
    obtain ⟨c, hc_eq⟩ :
        ∃ c : Fin 4 → EuclideanSpace ℝ (Fin 2), ∀ i : Fin 4, c i = (cornerList B)[i] :=
      ⟨_, fun _ ↦ rfl⟩
    have hc_mem : ∀ i : Fin 4, c i ∈ B.closedSet := fun i ↦ by
      rw [hc_eq i]; exact hcor_mem _ (List.getElem_mem _)
    have hcomb_eval : ∀ q : EuclideanSpace ℝ (Fin 2),
        ∑ i : Fin 4, w i *
            (inner ℝ (cornerToFunctional (c i)).1 q - (cornerToFunctional (c i)).2) =
          q 1 - L.eval (q 0) := by
      intro q
      have h0 : L.dualPoint 0 = ∑ i : Fin 4, w i * (c i) 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw_comb
        simpa [hc_eq, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
      have h1 : L.dualPoint 1 = ∑ i : Fin 4, w i * (c i) 1 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw_comb
        simpa [hc_eq, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
      calc ∑ i : Fin 4, w i *
              (inner ℝ (cornerToFunctional (c i)).1 q - (cornerToFunctional (c i)).2)
          = ∑ i : Fin 4, w i *
              ((c i) 1 - (Convex.AffineLine2D.dualLine q).eval ((c i) 0)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [cornerToFunctional_eval]
        _ = ∑ i : Fin 4, (w i * (c i) 1 - q 0 * (w i * (c i) 0) + q 1 * w i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Convex.AffineLine2D.dualLine_eval_eq_sub]; ring
        _ = (∑ i : Fin 4, w i * (c i) 1) -
              q 0 * (∑ i : Fin 4, w i * (c i) 0) + q 1 * (∑ i : Fin 4, w i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = L.dualPoint 1 - (Convex.AffineLine2D.dualLine q).eval (L.dualPoint 0) := by
            rw [← h1, ← h0, hw1, mul_one, Convex.AffineLine2D.dualLine_eval_eq_sub]; ring
        _ = q 1 - L.eval (q 0) := Convex.AffineLine2D.dualPoint_eval_sub_eq q L
    have hcor_band : ∀ i : Fin 4, cornerToFunctional (c i) ∈ bandCorners B := fun i ↦ by
      rw [bandCorners, @List.mem_toFinset _ (Classical.decEq _), hc_eq i]
      exact List.mem_map.mpr ⟨(cornerList B)[i], List.getElem_mem _, rfl⟩
    have hex_w_pos : ∃ i : Fin 4, 0 < w i := by
      by_contra hle; push Not at hle
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (hle i) (hw0 i)]
    rcases dualLine_nonCrossing_constant_sign hB_ne hno_B with hnonneg | hnonpos
    · obtain ⟨q₁, hq₁Q, hq₁_le⟩ := hex_le
      have hsum_le : ∑ i : Fin 4, w i *
          (inner ℝ (cornerToFunctional (c i)).1 q₁ - (cornerToFunctional (c i)).2) ≤ 0 := by
        rw [hcomb_eval]; exact hq₁_le
      have hex_i : ∃ i : Fin 4,
          inner ℝ (cornerToFunctional (c i)).1 q₁ - (cornerToFunctional (c i)).2 ≤ 0 := by
        by_contra hno; push Not at hno
        obtain ⟨i₀, hi₀⟩ := hex_w_pos
        have hpos : 0 < ∑ i : Fin 4, w i *
            (inner ℝ (cornerToFunctional (c i)).1 q₁ - (cornerToFunctional (c i)).2) :=
          lt_of_lt_of_le (mul_pos hi₀ (hno i₀)) (Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (hw0 i) (hno i).le) (Finset.mem_univ i₀))
        linarith
      obtain ⟨i, hi⟩ := hex_i
      refine ⟨cornerToFunctional (c i), hcor_band i, ⟨q₁, hq₁Q, hi⟩, ⟨p, hpQ, ?_⟩⟩
      rw [cornerToFunctional_eval]
      exact hnonneg _ (hc_mem i)
    · obtain ⟨q₂, hq₂Q, hq₂_ge⟩ := hex_ge
      have hsum_ge : 0 ≤ ∑ i : Fin 4, w i *
          (inner ℝ (cornerToFunctional (c i)).1 q₂ - (cornerToFunctional (c i)).2) := by
        rw [hcomb_eval]; exact hq₂_ge
      have hex_i : ∃ i : Fin 4,
          0 ≤ inner ℝ (cornerToFunctional (c i)).1 q₂ - (cornerToFunctional (c i)).2 := by
        by_contra hno; push Not at hno
        obtain ⟨i₀, hi₀⟩ := hex_w_pos
        have hneg : ∑ i : Fin 4, w i *
            (inner ℝ (cornerToFunctional (c i)).1 q₂ - (cornerToFunctional (c i)).2) < 0 := by
          have hrest : ∑ i ∈ Finset.univ.erase i₀, w i *
              (inner ℝ (cornerToFunctional (c i)).1 q₂ - (cornerToFunctional (c i)).2) ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw0 i) (hno i).le
          have hadd := Finset.add_sum_erase Finset.univ
            (fun i : Fin 4 ↦ w i *
              (inner ℝ (cornerToFunctional (c i)).1 q₂ - (cornerToFunctional (c i)).2))
            (Finset.mem_univ i₀)
          have hterm : w i₀ *
              (inner ℝ (cornerToFunctional (c i₀)).1 q₂ - (cornerToFunctional (c i₀)).2) < 0 :=
            mul_neg_of_pos_of_neg hi₀ (hno i₀)
          linarith
        linarith
      obtain ⟨i, hi⟩ := hex_i
      refine ⟨cornerToFunctional (c i), hcor_band i, ⟨p, hpQ, ?_⟩, ⟨q₂, hq₂Q, hi⟩⟩
      rw [cornerToFunctional_eval]
      exact hnonpos _ (hc_mem i)

/-- Universal constant factor in `PaperLib.EuclideanGeometry.exists_dual_testLines`. -/
def dualTestSetConst : ℕ := 24 * Convex.cuttingConst

/-- Definitional value of `PaperLib.EuclideanGeometry.dualTestSetConst`. -/
theorem dualTestSetConst_def : dualTestSetConst = 24 * Convex.cuttingConst := by rfl

/-- **Dual test-set lemma**: for any finite planar point set `P` and `s ≥ 1`, there exists a
finite set `T` of at most `dualTestSetConst * s^2` nonzero-normal affine test functionals such
that every line meeting `convexHull ℝ P` either gets detected on `Q ⊆ P` by one of `≤ 4` fixed
test lines in `T`, or `Q` falls inside a fixed bad subset of size at most `|P| / s`. -/
theorem exists_dual_testLines (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ),
      (T.card : ℝ) ≤ (dualTestSetConst : ℝ) * (s : ℝ) ^ 2 ∧
      (∀ vc ∈ T, vc.1 ≠ 0) ∧
      ∀ {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}, a₁ ≠ a₂ → lineMeetsConvexHull a₁ a₂ P →
        ∃ T₀ ⊆ T, ∃ bad ⊆ P,
          T₀.card ≤ 4 ∧ (bad.card : ℝ) ≤ (P.card : ℝ) / (s : ℝ) ∧
          ∀ Q ⊆ P, lineMeetsConvexHull a₁ a₂ Q →
            (∃ vc ∈ T₀, lineFunctionalMeets vc Q) ∨ Q ⊆ bad := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · refine ⟨∅, by simp [dualTestSetConst], by simp, fun hne hmeet ↦ ?_⟩
    rw [lineMeetsConvexHull_iff] at hmeet
    obtain ⟨x, _, hx⟩ := hmeet
    simp at hx
  let R : ℝ := 1 + ∑ p ∈ P, (|p 0| + |p 1|)
  have hR : 0 < R := by
    have hsum_nn : 0 ≤ ∑ p ∈ P, (|p 0| + |p 1|) :=
      Finset.sum_nonneg fun p _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hR_bound : ∀ p ∈ P, |p 0| ≤ R ∧ |p 1| ≤ R := fun p hp ↦ by
    have hle := Finset.single_le_sum (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 0| + |q 1|)
      (fun q _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hp
    have h0 : 0 ≤ |p 0| := abs_nonneg _
    have h1 : 0 ≤ |p 1| := abs_nonneg _
    constructor <;> linarith
  let Pswap : Finset (EuclideanSpace ℝ (Fin 2)) := P.image swapXY
  have hR_swap : ∀ p ∈ Pswap, |p 0| ≤ R ∧ |p 1| ≤ R := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hbd := hR_bound q hq
    simpa [swapXY] using And.intro hbd.2 hbd.1
  let S₁ : Finset Convex.AffineLine2D :=
    @Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine P
  let S₂ : Finset Convex.AffineLine2D :=
    @Finset.image _ _ (Classical.decEq _) Convex.AffineLine2D.dualLine Pswap
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨C₁, hC₁_card, _, hC₁_cov, hC₁_wt⟩ :=
    Convex.exists_weighted_planarLineCutting S₁ (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hs_real
  obtain ⟨C₂, hC₂_card, _, hC₂_cov, hC₂_wt⟩ :=
    Convex.exists_weighted_planarLineCutting S₂ (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hs_real
  let T₁ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (C₁.biUnion fun B₂ ↦
      (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).biUnion bandCorners
  let T₂_pre : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (C₂.biUnion fun B₂ ↦
      (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).biUnion bandCorners
  let T₂ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    T₂_pre.image fun vc ↦ (swapXY vc.1, vc.2)
  let T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := T₁ ∪ T₂
  have hT_card_bound : ∀ (C : Finset Convex.PlanarBand),
      (((C.biUnion fun B₂ ↦
          (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).biUnion
          bandCorners).card : ℝ) ≤ 12 * (C.card : ℝ) := fun C ↦ by
    have h1 : ((C.biUnion fun B₂ ↦
        (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).biUnion
        bandCorners).card ≤
        ∑ B ∈ C.biUnion fun B₂ ↦
          (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty,
          (bandCorners B).card := Finset.card_biUnion_le
    have h2 : ∑ B ∈ C.biUnion fun B₂ ↦
          (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty,
          (bandCorners B).card ≤
        ∑ _B ∈ C.biUnion fun B₂ ↦
          (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty, 4 :=
      Finset.sum_le_sum fun B _ ↦ card_bandCorners_le B
    have h3 : (C.biUnion fun B₂ ↦
        (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).card ≤
        ∑ B₂ ∈ C, ((Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).card :=
      Finset.card_biUnion_le
    have h4 : ∑ B₂ ∈ C,
        ((Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).card ≤
        ∑ _B₂ ∈ C, 3 := Finset.sum_le_sum fun B₂ _ ↦
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Convex.card_interBands_le _ _)
    have hnat : ((C.biUnion fun B₂ ↦
        (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).biUnion
        bandCorners).card ≤ 12 * C.card := by
      have h2' : ∑ _B ∈ C.biUnion fun B₂ ↦
          (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty, 4 =
          (C.biUnion fun B₂ ↦
            (Convex.interBands (dualBox R) B₂).filter fun B ↦ B.openSet.Nonempty).card * 4 := by
        simp
      have h4' : ∑ _B₂ ∈ C, 3 = C.card * 3 := by simp
      omega
    exact_mod_cast hnat
  have hT₁_le : (T₁.card : ℝ) ≤ 12 * ((Convex.cuttingConst : ℝ) * (s : ℝ) ^ 2) :=
    (hT_card_bound C₁).trans (mul_le_mul_of_nonneg_left hC₁_card (by norm_num))
  have hT₂_le : (T₂.card : ℝ) ≤ 12 * ((Convex.cuttingConst : ℝ) * (s : ℝ) ^ 2) :=
    (show (T₂.card : ℝ) ≤ (T₂_pre.card : ℝ) by exact_mod_cast Finset.card_image_le).trans
      ((hT_card_bound C₂).trans (mul_le_mul_of_nonneg_left hC₂_card (by norm_num)))
  refine ⟨T, ?_, ?_, ?_⟩
  · calc (T.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by
          exact_mod_cast Finset.card_union_le T₁ T₂
      _ ≤ 12 * ((Convex.cuttingConst : ℝ) * (s : ℝ) ^ 2) +
            12 * ((Convex.cuttingConst : ℝ) * (s : ℝ) ^ 2) := add_le_add hT₁_le hT₂_le
      _ = (dualTestSetConst : ℝ) * (s : ℝ) ^ 2 := by
          simp only [dualTestSetConst_def, Nat.cast_mul, Nat.cast_ofNat]; ring
  · intro vc hvc
    rcases Finset.mem_union.mp hvc with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨B, _, hvcB⟩
      simp only [bandCorners, List.mem_toFinset, List.mem_map] at hvcB
      rcases hvcB with ⟨c, _, rfl⟩
      exact cornerToFunctional_ne_zero c
    · rcases Finset.mem_image.mp h2 with ⟨vc', hvc', rfl⟩
      rcases Finset.mem_biUnion.mp hvc' with ⟨B, _, hvcB⟩
      simp only [bandCorners, List.mem_toFinset, List.mem_map] at hvcB
      rcases hvcB with ⟨c, _, rfl⟩
      intro h0
      apply cornerToFunctional_ne_zero c
      have := congrArg swapXY h0
      have hss : swapXY (swapXY (cornerToFunctional c).1) = (cornerToFunctional c).1 := by
        ext i; fin_cases i <;> simp [swapXY]
      simpa [hss] using this
  · intro a₁ a₂ hne hmeetP
    have hC₁_wt' : ∀ B₂ ∈ C₁,
        ((@Finset.filter _ (fun L ↦ L.Crosses B₂.openSet) (Classical.decPred _) S₁).card : ℝ) ≤
          (P.card : ℝ) / (s : ℝ) := fun B₂ hB₂ ↦ by
      have h := hC₁_wt B₂ hB₂
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      have hS₁ : (S₁.card : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      refine h.trans (div_le_div_of_nonneg_right hS₁ (by positivity))
    have hC₂_wt' : ∀ B₂ ∈ C₂,
        ((@Finset.filter _ (fun L ↦ L.Crosses B₂.openSet) (Classical.decPred _) S₂).card : ℝ) ≤
          (Pswap.card : ℝ) / (s : ℝ) := fun B₂ hB₂ ↦ by
      have h := hC₂_wt B₂ hB₂
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      have hS₂ : (S₂.card : ℝ) ≤ (Pswap.card : ℝ) := by
        exact_mod_cast @Finset.card_image_le _ _ _ _ (Classical.decEq _)
      refine h.trans (div_le_div_of_nonneg_right hS₂ (by positivity))
    by_cases hslope : |a₂ 1 - a₁ 1| ≤ |a₂ 0 - a₁ 0|
    · obtain ⟨B₂, hB₂C, B, hB_mem, hB_ne, _, bad, hbad_sub, hbad_card, hcov⟩ :=
        dual_band_covers_line hR hR_bound hC₁_cov hC₁_wt' hne hslope hmeetP
      refine ⟨bandCorners B, ?_, bad, hbad_sub, card_bandCorners_le B, hbad_card, hcov⟩
      intro vc hvc
      exact Finset.mem_union_left T₂ (Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr
        ⟨B₂, hB₂C, Finset.mem_filter.mpr ⟨hB_mem, hB_ne⟩⟩, hvc⟩)
    · have hslope' : |swapXY a₂ 1 - swapXY a₁ 1| ≤ |swapXY a₂ 0 - swapXY a₁ 0| := by
        simpa [swapXY] using (not_le.mp hslope).le
      have hne' : swapXY a₁ ≠ swapXY a₂ := fun heq ↦ hne (swapXY.injective heq)
      have himg_eq : ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
          X.image swapXY = X.map swapXY.toLinearEquiv.toAffineEquiv.toEquiv.toEmbedding := by
        intro X; ext z
        simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
          AffineEquiv.coe_toEquiv, LinearEquiv.coe_toAffineEquiv]
        rfl
      have hmeet_swap : lineMeetsConvexHull (swapXY a₁) (swapXY a₂) Pswap := by
        dsimp [Pswap]
        rw [himg_eq]
        exact (lineMeetsConvexHull_map_affineEquiv_iff
          swapXY.toLinearEquiv.toAffineEquiv a₁ a₂ P).mpr hmeetP
      obtain ⟨B₂, hB₂C, B, hB_mem, hB_ne, _, bad', hbad'_sub, hbad'_card, hcov⟩ :=
        dual_band_covers_line hR hR_swap hC₂_cov hC₂_wt' hne' hslope' hmeet_swap
      let T₀ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
        (bandCorners B).image fun vc ↦ (swapXY vc.1, vc.2)
      let bad : Finset (EuclideanSpace ℝ (Fin 2)) := bad'.image swapXY
      have hT₀_sub : T₀ ⊆ T := by
        intro vc hvc
        rcases Finset.mem_image.mp hvc with ⟨vc', hvc', rfl⟩
        exact Finset.mem_union_right T₁ (Finset.mem_image.mpr ⟨vc', Finset.mem_biUnion.mpr
          ⟨B, Finset.mem_biUnion.mpr ⟨B₂, hB₂C, Finset.mem_filter.mpr ⟨hB_mem, hB_ne⟩⟩, hvc'⟩,
          rfl⟩)
      have hswap_invol : ∀ x : EuclideanSpace ℝ (Fin 2), swapXY (swapXY x) = x := fun x ↦ by
        ext i; fin_cases i <;> simp [swapXY]
      have hbad_sub : bad ⊆ P := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp (hbad'_sub hq) with ⟨r, hrP, rfl⟩
        simpa [hswap_invol r] using hrP
      have hPswap_card : Pswap.card = P.card :=
        Finset.card_image_of_injective P swapXY.injective
      have hbad_card : (bad.card : ℝ) ≤ (P.card : ℝ) / (s : ℝ) := by
        have h1 : (bad.card : ℝ) ≤ (bad'.card : ℝ) := by exact_mod_cast Finset.card_image_le
        rw [hPswap_card] at hbad'_card
        exact h1.trans hbad'_card
      refine ⟨T₀, hT₀_sub, bad, hbad_sub, (Finset.card_image_le).trans (card_bandCorners_le B),
        hbad_card, fun Q hQP hmeetQ ↦ ?_⟩
      have hmeetQ_swap : lineMeetsConvexHull (swapXY a₁) (swapXY a₂) (Q.image swapXY) := by
        rw [himg_eq]
        exact (lineMeetsConvexHull_map_affineEquiv_iff
          swapXY.toLinearEquiv.toAffineEquiv a₁ a₂ Q).mpr hmeetQ
      rcases hcov (Q.image swapXY) (Finset.image_subset_image hQP) hmeetQ_swap with
        ⟨vc', hvc'B, hfn⟩ | hQsub
      · left
        refine ⟨(swapXY vc'.1, vc'.2), Finset.mem_image.mpr ⟨vc', hvc'B, rfl⟩, ?_⟩
        obtain ⟨⟨y₁, hy₁, hle₁⟩, ⟨y₂, hy₂, hge₂⟩⟩ := lineFunctionalMeets_iff.mp hfn
        rcases Finset.mem_image.mp hy₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨q₂, hq₂, rfl⟩
        refine lineFunctionalMeets_iff.mpr ⟨⟨q₁, hq₁, ?_⟩, ⟨q₂, hq₂, ?_⟩⟩
        · have h1 : inner ℝ (swapXY vc'.1) q₁ = inner ℝ vc'.1 (swapXY q₁) := by
            rw [← swapXY_inner (swapXY vc'.1) q₁, hswap_invol]
          rw [h1]; exact hle₁
        · have h2 : inner ℝ (swapXY vc'.1) q₂ = inner ℝ vc'.1 (swapXY q₂) := by
            rw [← swapXY_inner (swapXY vc'.1) q₂, hswap_invol]
          rw [h2]; exact hge₂
      · right
        intro q hqQ
        exact Finset.mem_image.mpr ⟨swapXY q, hQsub (Finset.mem_image_of_mem _ hqQ), hswap_invol q⟩

end DualTestSet

end PaperLib.EuclideanGeometry

end
