module

public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBand
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Card

/-!
# Planar Band Intersection Refinement and Open-Interior Filtering

This module develops half-open segment preservation inside `Convex.PlanarBand`, horizontal
intersection refinement `Convex.interBands` of two planar bands into at most three bands, and an
open-interior filtering lemma for refining closed-band covers of $\mathbb{R}^2$.

## Main declarations

- `Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet`: half-open segment preservation
  between a closed-band point and an open-band point.
- `Convex.interBands`, `Convex.interBands_def`, `Convex.card_interBands_le`,
  `Convex.inter_closedSet_subset_biUnion_interBands`,
  `Convex.openSet_subset_inter_of_mem_interBands`,
  `Convex.exists_mem_interBands_openSet_nonempty`.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Convex

namespace PlanarBand

/-- A point strictly on the open-endpoint side of the segment from `p ∈ B.closedSet` to
`z ∈ B.openSet` lies in `B.openSet`. -/
theorem mem_openSet_lineMap_of_mem_closedSet {B : PlanarBand}
    {p z : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B.closedSet) (hz : z ∈ B.openSet)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((1 - t) • p + t • z) ∈ B.openSet := by
  rw [mem_closedSet_iff] at hp
  rw [mem_openSet_iff] at hz ⊢
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h0 : ((1 - t) • p + t • z) 0 = (1 - t) * p 0 + t * z 0 := by simp
  have h1 : ((1 - t) • p + t • z) 1 = (1 - t) * p 1 + t * z 1 := by simp
  refine ⟨?_, ?_, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · rw [h0]
    cases hxl : B.xLeft with
    | bot => exact WithBot.bot_lt_coe _
    | coe l =>
      have hpL := hp.1
      have hzL := hz.1
      rw [hxl, WithBot.coe_le_coe] at hpL
      rw [hxl, WithBot.coe_lt_coe] at hzL
      rw [WithBot.coe_lt_coe]
      nlinarith
  · rw [h0]
    cases hxr : B.xRight with
    | top => exact WithTop.coe_lt_top _
    | coe r =>
      have hpR := hp.2.1
      have hzR := hz.2.1
      rw [hxr, WithTop.coe_le_coe] at hpR
      rw [hxr, WithTop.coe_lt_coe] at hzR
      rw [WithTop.coe_lt_coe]
      nlinarith
  · rw [h0, h1]
    have hL_eval : L.eval ((1 - t) * p 0 + t * z 0) =
        (1 - t) * L.eval (p 0) + t * L.eval (z 0) := by
      simp only [AffineLine2D.eval_apply]
      ring
    have hpB := hp.2.2.1 L hL
    have hzB := hz.2.2.1 L hL
    nlinarith
  · rw [h0, h1]
    have hL_eval : L.eval ((1 - t) * p 0 + t * z 0) =
        (1 - t) * L.eval (p 0) + t * L.eval (z 0) := by
      simp only [AffineLine2D.eval_apply]
      ring
    have hpT := hp.2.2.2 L hL
    have hzT := hz.2.2.2 L hL
    nlinarith

end PlanarBand

section InterBands

private noncomputable def botSplit (o₁ o₂ : Option AffineLine2D) :
    Option ℝ × Option AffineLine2D × Option AffineLine2D :=
  match o₁, o₂ with
  | none, o => (none, o, o)
  | o, none => (none, o, o)
  | some L₁, some L₂ =>
    @ite _ (L₁.slope = L₂.slope) (Classical.propDecidable _)
      (let L := @ite _ (L₁.intercept ≤ L₂.intercept) (Classical.propDecidable _) L₂ L₁
       (none, some L, some L))
      (@ite _ (L₁.slope < L₂.slope) (Classical.propDecidable _)
        (some (L₁.interX L₂), some L₁, some L₂)
        (some (L₁.interX L₂), some L₂, some L₁))

private noncomputable def topSplit (o₁ o₂ : Option AffineLine2D) :
    Option ℝ × Option AffineLine2D × Option AffineLine2D :=
  match o₁, o₂ with
  | none, o => (none, o, o)
  | o, none => (none, o, o)
  | some L₁, some L₂ =>
    @ite _ (L₁.slope = L₂.slope) (Classical.propDecidable _)
      (let L := @ite _ (L₁.intercept ≤ L₂.intercept) (Classical.propDecidable _) L₁ L₂
       (none, some L, some L))
      (@ite _ (L₁.slope < L₂.slope) (Classical.propDecidable _)
        (some (L₁.interX L₂), some L₂, some L₁)
        (some (L₁.interX L₂), some L₁, some L₂))

private noncomputable def mergeSplits (xL : WithBot ℝ) (xR : WithTop ℝ)
    (bp tp : Option ℝ × Option AffineLine2D × Option AffineLine2D) : Finset PlanarBand :=
  match bp.1, tp.1 with
  | none, none => {⟨bp.2.1, tp.2.1, xL, xR⟩}
  | some a, none =>
    @insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
      ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩ {⟨bp.2.2, tp.2.1, max xL ↑a, xR⟩}
  | none, some b =>
    @insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
      ⟨bp.2.1, tp.2.1, xL, min xR ↑b⟩ {⟨bp.2.1, tp.2.2, max xL ↑b, xR⟩}
  | some a, some b =>
    @ite _ (a = b) (Classical.propDecidable _)
      (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
        ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩ {⟨bp.2.2, tp.2.2, max xL ↑a, xR⟩})
      (@ite _ (a < b) (Classical.propDecidable _)
        (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
          ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩
          (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
            ⟨bp.2.2, tp.2.1, max xL ↑a, min xR ↑b⟩ {⟨bp.2.2, tp.2.2, max xL ↑b, xR⟩}))
        (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
          ⟨bp.2.1, tp.2.1, xL, min xR ↑b⟩
          (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
            ⟨bp.2.1, tp.2.2, max xL ↑b, min xR ↑a⟩ {⟨bp.2.2, tp.2.2, max xL ↑a, xR⟩})))

/-- Intersection refinement of two planar bands `B₁` and `B₂` into at most `3` planar bands
split at the horizontal intersection coordinates of `B₁.bot, B₂.bot` and `B₁.top, B₂.top`. -/
noncomputable def interBands (B₁ B₂ : PlanarBand) : Finset PlanarBand :=
  mergeSplits (max B₁.xLeft B₂.xLeft) (min B₁.xRight B₂.xRight)
    (botSplit B₁.bot B₂.bot) (topSplit B₁.top B₂.top)

/-- Definitional unfolding of `Convex.interBands`. -/
theorem interBands_def (B₁ B₂ : PlanarBand) :
    interBands B₁ B₂ =
      let xL := max B₁.xLeft B₂.xLeft
      let xR := min B₁.xRight B₂.xRight
      let bp : Option ℝ × Option AffineLine2D × Option AffineLine2D :=
        match B₁.bot, B₂.bot with
        | none, o => (none, o, o)
        | o, none => (none, o, o)
        | some L₁, some L₂ =>
          @ite _ (L₁.slope = L₂.slope) (Classical.propDecidable _)
            (let L := @ite _ (L₁.intercept ≤ L₂.intercept) (Classical.propDecidable _) L₂ L₁
             (none, some L, some L))
            (@ite _ (L₁.slope < L₂.slope) (Classical.propDecidable _)
              (some (L₁.interX L₂), some L₁, some L₂)
              (some (L₁.interX L₂), some L₂, some L₁))
      let tp : Option ℝ × Option AffineLine2D × Option AffineLine2D :=
        match B₁.top, B₂.top with
        | none, o => (none, o, o)
        | o, none => (none, o, o)
        | some L₁, some L₂ =>
          @ite _ (L₁.slope = L₂.slope) (Classical.propDecidable _)
            (let L := @ite _ (L₁.intercept ≤ L₂.intercept) (Classical.propDecidable _) L₁ L₂
             (none, some L, some L))
            (@ite _ (L₁.slope < L₂.slope) (Classical.propDecidable _)
              (some (L₁.interX L₂), some L₂, some L₁)
              (some (L₁.interX L₂), some L₁, some L₂))
      match bp.1, tp.1 with
      | none, none => {⟨bp.2.1, tp.2.1, xL, xR⟩}
      | some a, none =>
        @insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
          ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩ {⟨bp.2.2, tp.2.1, max xL ↑a, xR⟩}
      | none, some b =>
        @insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
          ⟨bp.2.1, tp.2.1, xL, min xR ↑b⟩ {⟨bp.2.1, tp.2.2, max xL ↑b, xR⟩}
      | some a, some b =>
        @ite _ (a = b) (Classical.propDecidable _)
          (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
            ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩ {⟨bp.2.2, tp.2.2, max xL ↑a, xR⟩})
          (@ite _ (a < b) (Classical.propDecidable _)
            (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
              ⟨bp.2.1, tp.2.1, xL, min xR ↑a⟩
              (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
                ⟨bp.2.2, tp.2.1, max xL ↑a, min xR ↑b⟩ {⟨bp.2.2, tp.2.2, max xL ↑b, xR⟩}))
            (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
              ⟨bp.2.1, tp.2.1, xL, min xR ↑b⟩
              (@insert _ (Finset PlanarBand) (@Finset.instInsert _ (Classical.decEq _))
                ⟨bp.2.1, tp.2.2, max xL ↑b, min xR ↑a⟩
                {⟨bp.2.2, tp.2.2, max xL ↑a, xR⟩}))) := by rfl

private lemma interBands_eq_merge (B₁ B₂ : PlanarBand) :
    interBands B₁ B₂ =
      mergeSplits (max B₁.xLeft B₂.xLeft) (min B₁.xRight B₂.xRight)
        (botSplit B₁.bot B₂.bot) (topSplit B₁.top B₂.top) := rfl

private lemma eval_sub_eval_eq_mul_interX (L₁ L₂ : AffineLine2D) (hs : L₁.slope ≠ L₂.slope)
    (x : ℝ) : L₂.eval x - L₁.eval x = (L₂.slope - L₁.slope) * (x - L₁.interX L₂) := by
  have hsub : L₁.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr hs
  simp only [AffineLine2D.eval_apply, AffineLine2D.interX_def]
  field_simp
  ring

private lemma card_insert_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private lemma card_insert_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le_two _ _))

/-- The refinement `interBands B₁ B₂` has cardinality at most `3`. -/
theorem card_interBands_le (B₁ B₂ : PlanarBand) : (interBands B₁ B₂).card ≤ 3 := by
  classical
  rw [interBands_eq_merge]
  rcases botSplit B₁.bot B₂.bot with ⟨_ | a, bL, bR⟩ <;>
    rcases topSplit B₁.top B₂.top with ⟨_ | b, tL, tR⟩ <;> dsimp [mergeSplits]
  · simp
  · exact (card_insert_le_two _ _).trans (by omega)
  · exact (card_insert_le_two _ _).trans (by omega)
  · split_ifs
    · exact (card_insert_le_two _ _).trans (by omega)
    · exact card_insert_le_three _ _ _
    · exact card_insert_le_three _ _ _

private lemma botSplit_prop (o₁ o₂ : Option AffineLine2D) :
    let bp := botSplit o₁ o₂
    (∀ L ∈ bp.2.1, L ∈ o₁ ∨ L ∈ o₂) ∧ (∀ L ∈ bp.2.2, L ∈ o₁ ∨ L ∈ o₂) ∧
    (bp.1 = none → bp.2.1 = bp.2.2 ∧
      ∀ x : ℝ, (∀ L ∈ o₁, ∀ L' ∈ bp.2.1, L.eval x ≤ L'.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ bp.2.1, L.eval x ≤ L'.eval x)) ∧
    (∀ a : ℝ, bp.1 = some a →
      (∀ x : ℝ, x ≤ a → (∀ L ∈ o₁, ∀ L' ∈ bp.2.1, L.eval x ≤ L'.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ bp.2.1, L.eval x ≤ L'.eval x)) ∧
      (∀ x : ℝ, a ≤ x → (∀ L ∈ o₁, ∀ L' ∈ bp.2.2, L.eval x ≤ L'.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ bp.2.2, L.eval x ≤ L'.eval x))) := by
  classical
  cases o₁ with
  | none => cases o₂ <;> simp [botSplit]
  | some L₁ =>
    cases o₂ with
    | none => simp [botSplit]
    | some L₂ =>
      dsimp only [botSplit]
      split_ifs with hs hi hl
      · refine ⟨fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun L hL ↦ Or.inr (Option.mem_def.mp hL), fun _ ↦ ⟨rfl, fun x ↦ ?_⟩,
          fun _ _ ↦ (by contradiction)⟩
        exact ⟨fun L hL L' hL' ↦ by
            cases hL; cases hL'; simp only [AffineLine2D.eval_apply, hs]; linarith,
          fun L hL L' hL' ↦ by cases hL; cases hL'; exact le_rfl⟩
      · refine ⟨fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun L hL ↦ Or.inl (Option.mem_def.mp hL), fun _ ↦ ⟨rfl, fun x ↦ ?_⟩,
          fun _ _ ↦ (by contradiction)⟩
        exact ⟨fun L hL L' hL' ↦ by cases hL; cases hL'; exact le_rfl,
          fun L hL L' hL' ↦ by
            cases hL; cases hL'
            simp only [AffineLine2D.eval_apply, hs]; linarith [not_le.mp hi]⟩
      · refine ⟨fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun _ ↦ (by contradiction), fun a ha ↦ ?_⟩
        cases ha
        refine ⟨fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩,
          fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩⟩
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr hx)
          linarith
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : 0 ≤ (L₂.slope - L₁.slope) * (x - L₁.interX L₂) :=
            mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hx)
          linarith
        · cases hL; cases hL'; exact le_rfl
      · refine ⟨fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun _ ↦ (by contradiction), fun a ha ↦ ?_⟩
        cases ha
        have hl' : L₂.slope < L₁.slope := lt_of_le_of_ne (not_lt.mp hl) (Ne.symm hs)
        refine ⟨fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩,
          fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩⟩
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : 0 ≤ (L₂.slope - L₁.slope) * (x - L₁.interX L₂) :=
            mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl'.le) (sub_nonpos.mpr hx)
          linarith
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl'.le) (sub_nonneg.mpr hx)
          linarith

private lemma topSplit_prop (o₁ o₂ : Option AffineLine2D) :
    let tp := topSplit o₁ o₂
    (∀ L ∈ tp.2.1, L ∈ o₁ ∨ L ∈ o₂) ∧ (∀ L ∈ tp.2.2, L ∈ o₁ ∨ L ∈ o₂) ∧
    (tp.1 = none → tp.2.1 = tp.2.2 ∧
      ∀ x : ℝ, (∀ L ∈ o₁, ∀ L' ∈ tp.2.1, L'.eval x ≤ L.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ tp.2.1, L'.eval x ≤ L.eval x)) ∧
    (∀ b : ℝ, tp.1 = some b →
      (∀ x : ℝ, x ≤ b → (∀ L ∈ o₁, ∀ L' ∈ tp.2.1, L'.eval x ≤ L.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ tp.2.1, L'.eval x ≤ L.eval x)) ∧
      (∀ x : ℝ, b ≤ x → (∀ L ∈ o₁, ∀ L' ∈ tp.2.2, L'.eval x ≤ L.eval x) ∧
        (∀ L ∈ o₂, ∀ L' ∈ tp.2.2, L'.eval x ≤ L.eval x))) := by
  classical
  cases o₁ with
  | none => cases o₂ <;> simp [topSplit]
  | some L₁ =>
    cases o₂ with
    | none => simp [topSplit]
    | some L₂ =>
      dsimp only [topSplit]
      split_ifs with hs hi hl
      · refine ⟨fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun L hL ↦ Or.inl (Option.mem_def.mp hL), fun _ ↦ ⟨rfl, fun x ↦ ?_⟩,
          fun _ _ ↦ (by contradiction)⟩
        exact ⟨fun L hL L' hL' ↦ by cases hL; cases hL'; exact le_rfl,
          fun L hL L' hL' ↦ by
            cases hL; cases hL'
            simp only [AffineLine2D.eval_apply, hs]; linarith⟩
      · refine ⟨fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun L hL ↦ Or.inr (Option.mem_def.mp hL), fun _ ↦ ⟨rfl, fun x ↦ ?_⟩,
          fun _ _ ↦ (by contradiction)⟩
        exact ⟨fun L hL L' hL' ↦ by
            cases hL; cases hL'
            simp only [AffineLine2D.eval_apply, hs]; linarith [not_le.mp hi],
          fun L hL L' hL' ↦ by cases hL; cases hL'; exact le_rfl⟩
      · refine ⟨fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun _ ↦ (by contradiction), fun b hb ↦ ?_⟩
        cases hb
        refine ⟨fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩,
          fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩⟩
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr hx)
          linarith
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : 0 ≤ (L₂.slope - L₁.slope) * (x - L₁.interX L₂) :=
            mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hx)
          linarith
      · refine ⟨fun L hL ↦ Or.inl (Option.mem_def.mp hL),
          fun L hL ↦ Or.inr (Option.mem_def.mp hL),
          fun _ ↦ (by contradiction), fun b hb ↦ ?_⟩
        cases hb
        have hl' : L₂.slope < L₁.slope := lt_of_le_of_ne (not_lt.mp hl) (Ne.symm hs)
        refine ⟨fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩,
          fun x hx ↦ ⟨fun L hL L' hL' ↦ ?_, fun L hL L' hL' ↦ ?_⟩⟩
        · cases hL; cases hL'; exact le_rfl
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : 0 ≤ (L₂.slope - L₁.slope) * (x - L₁.interX L₂) :=
            mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl'.le) (sub_nonpos.mpr hx)
          linarith
        · cases hL; cases hL'
          have hid := eval_sub_eval_eq_mul_interX L₁ L₂ hs x
          have : (L₂.slope - L₁.slope) * (x - L₁.interX L₂) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl'.le) (sub_nonneg.mpr hx)
          linarith
        · cases hL; cases hL'; exact le_rfl

/-- The closed bands of `interBands B₁ B₂` cover `B₁.closedSet ∩ B₂.closedSet`. -/
theorem inter_closedSet_subset_biUnion_interBands (B₁ B₂ : PlanarBand) :
    B₁.closedSet ∩ B₂.closedSet ⊆ ⋃ B ∈ interBands B₁ B₂, B.closedSet := by
  classical
  rintro p ⟨hp1, hp2⟩
  rw [PlanarBand.mem_closedSet_iff] at hp1 hp2
  simp only [mem_iUnion, exists_prop]
  rw [interBands_eq_merge]
  have hbp := botSplit_prop B₁.bot B₂.bot
  have htp := topSplit_prop B₁.top B₂.top
  have hxL : max B₁.xLeft B₂.xLeft ≤ (p 0 : WithBot ℝ) := max_le hp1.1 hp2.1
  have hxR : (p 0 : WithTop ℝ) ≤ min B₁.xRight B₂.xRight := le_min hp1.2.1 hp2.2.1
  have hbot_mem : ∀ {o : Option AffineLine2D},
      (∀ L ∈ o, L ∈ B₁.bot ∨ L ∈ B₂.bot) → ∀ L ∈ o, L.eval (p 0) ≤ p 1 := fun ho L hL ↦
    (ho L hL).elim (hp1.2.2.1 L) (hp2.2.2.1 L)
  have htop_mem : ∀ {o : Option AffineLine2D},
      (∀ L ∈ o, L ∈ B₁.top ∨ L ∈ B₂.top) → ∀ L ∈ o, p 1 ≤ L.eval (p 0) := fun ho L hL ↦
    (ho L hL).elim (hp1.2.2.2 L) (hp2.2.2.2 L)
  rcases hbp0 : (botSplit B₁.bot B₂.bot).1 with _ | a <;>
    rcases htp0 : (topSplit B₁.top B₂.top).1 with _ | b <;>
    simp only [mergeSplits, hbp0, htp0]
  · exact ⟨_, Finset.mem_singleton_self _, (PlanarBand.mem_closedSet_iff _ _).mpr
      ⟨hxL, hxR, hbot_mem hbp.1, htop_mem htp.1⟩⟩
  · by_cases hx : p 0 ≤ b
    · exact ⟨_, Finset.mem_insert_self _ _, (PlanarBand.mem_closedSet_iff _ _).mpr
        ⟨hxL, le_min hxR (WithTop.coe_le_coe.mpr hx), hbot_mem hbp.1, htop_mem htp.1⟩⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
          (WithBot.coe_le_coe.mpr (le_of_not_ge hx)), hxR, hbot_mem hbp.1, htop_mem htp.2.1⟩⟩
  · by_cases hx : p 0 ≤ a
    · exact ⟨_, Finset.mem_insert_self _ _, (PlanarBand.mem_closedSet_iff _ _).mpr
        ⟨hxL, le_min hxR (WithTop.coe_le_coe.mpr hx), hbot_mem hbp.1, htop_mem htp.1⟩⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
          (WithBot.coe_le_coe.mpr (le_of_not_ge hx)), hxR, hbot_mem hbp.2.1, htop_mem htp.1⟩⟩
  · split_ifs with heq hlt
    · subst heq
      by_cases hx : p 0 ≤ a
      · exact ⟨_, Finset.mem_insert_self _ _, (PlanarBand.mem_closedSet_iff _ _).mpr
          ⟨hxL, le_min hxR (WithTop.coe_le_coe.mpr hx), hbot_mem hbp.1, htop_mem htp.1⟩⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
            (WithBot.coe_le_coe.mpr (le_of_not_ge hx)), hxR, hbot_mem hbp.2.1, htop_mem htp.2.1⟩⟩
    · by_cases hxa : p 0 ≤ a
      · exact ⟨_, Finset.mem_insert_self _ _, (PlanarBand.mem_closedSet_iff _ _).mpr
          ⟨hxL, le_min hxR (WithTop.coe_le_coe.mpr hxa), hbot_mem hbp.1, htop_mem htp.1⟩⟩
      · by_cases hxb : p 0 ≤ b
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
              (WithBot.coe_le_coe.mpr (le_of_not_ge hxa)), le_min hxR (WithTop.coe_le_coe.mpr hxb),
              hbot_mem hbp.2.1, htop_mem htp.1⟩⟩
        · exact ⟨_, Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
              (WithBot.coe_le_coe.mpr (le_of_not_ge hxb)), hxR, hbot_mem hbp.2.1, htop_mem htp.2.1⟩⟩
    · by_cases hxb : p 0 ≤ b
      · exact ⟨_, Finset.mem_insert_self _ _, (PlanarBand.mem_closedSet_iff _ _).mpr
          ⟨hxL, le_min hxR (WithTop.coe_le_coe.mpr hxb), hbot_mem hbp.1, htop_mem htp.1⟩⟩
      · by_cases hxa : p 0 ≤ a
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
              (WithBot.coe_le_coe.mpr (le_of_not_ge hxb)), le_min hxR (WithTop.coe_le_coe.mpr hxa),
              hbot_mem hbp.1, htop_mem htp.2.1⟩⟩
        · exact ⟨_, Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            (PlanarBand.mem_closedSet_iff _ _).mpr ⟨max_le hxL
              (WithBot.coe_le_coe.mpr (le_of_not_ge hxa)), hxR, hbot_mem hbp.2.1, htop_mem htp.2.1⟩⟩

private lemma botSplit_isSome (o₁ o₂ : Option AffineLine2D) :
    (o₁.isSome ∨ o₂.isSome) →
      (botSplit o₁ o₂).2.1.isSome ∧ (botSplit o₁ o₂).2.2.isSome := by
  classical
  cases o₁ <;> cases o₂ <;> simp [botSplit]
  split_ifs <;> simp

private lemma topSplit_isSome (o₁ o₂ : Option AffineLine2D) :
    (o₁.isSome ∨ o₂.isSome) →
      (topSplit o₁ o₂).2.1.isSome ∧ (topSplit o₁ o₂).2.2.isSome := by
  classical
  cases o₁ <;> cases o₂ <;> simp [topSplit]
  split_ifs <;> simp

/-- Every open band produced by `interBands B₁ B₂` is contained in `B₁.openSet ∩ B₂.openSet`. -/
theorem openSet_subset_inter_of_mem_interBands (B₁ B₂ : PlanarBand) :
    ∀ B ∈ interBands B₁ B₂, B.openSet ⊆ B₁.openSet ∩ B₂.openSet := by
  classical
  intro B hB p hp
  rw [PlanarBand.mem_openSet_iff] at hp
  rw [interBands_eq_merge] at hB
  have hbp := botSplit_prop B₁.bot B₂.bot
  have htp := topSplit_prop B₁.top B₂.top
  have hbpS := botSplit_isSome B₁.bot B₂.bot
  have htpS := topSplit_isSome B₁.top B₂.top
  have mkB : ∀ (oB oT : Option AffineLine2D),
      (∀ L ∈ B₁.bot, ∀ L' ∈ oB, L.eval (p 0) ≤ L'.eval (p 0)) →
      (∀ L ∈ B₂.bot, ∀ L' ∈ oB, L.eval (p 0) ≤ L'.eval (p 0)) →
      (B₁.bot.isSome ∨ B₂.bot.isSome → oB.isSome) →
      (∀ L ∈ B₁.top, ∀ L' ∈ oT, L'.eval (p 0) ≤ L.eval (p 0)) →
      (∀ L ∈ B₂.top, ∀ L' ∈ oT, L'.eval (p 0) ≤ L.eval (p 0)) →
      (B₁.top.isSome ∨ B₂.top.isSome → oT.isSome) →
      max B₁.xLeft B₂.xLeft ≤ B.xLeft → B.xRight ≤ min B₁.xRight B₂.xRight →
      B.bot = oB → B.top = oT → p ∈ B₁.openSet ∩ B₂.openSet := by
    intro oB oT hb1 hb2 hbo ht1 ht2 hto hxL hxR heqB heqT
    subst heqB; subst heqT
    have hx1 : B₁.xLeft < (p 0 : WithBot ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) hxL) hp.1
    have hx2 : B₂.xLeft < (p 0 : WithBot ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) hxL) hp.1
    have hr1 : (p 0 : WithTop ℝ) < B₁.xRight :=
      lt_of_lt_of_le hp.2.1 (le_trans hxR (min_le_left _ _))
    have hr2 : (p 0 : WithTop ℝ) < B₂.xRight :=
      lt_of_lt_of_le hp.2.1 (le_trans hxR (min_le_right _ _))
    have getB : ∀ {o : Option AffineLine2D}, (o = B₁.bot ∨ o = B₂.bot) →
        ∀ L ∈ o, ∃ L' ∈ B.bot, True := by
      intro o ho L hL
      have hs : B.bot.isSome := hbo (by
        rcases ho with rfl | rfl
        · left; exact Option.isSome_iff_exists.mpr ⟨L, hL⟩
        · right; exact Option.isSome_iff_exists.mpr ⟨L, hL⟩)
      obtain ⟨L', hL'⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨L', hL', trivial⟩
    have getT : ∀ {o : Option AffineLine2D}, (o = B₁.top ∨ o = B₂.top) →
        ∀ L ∈ o, ∃ L' ∈ B.top, True := by
      intro o ho L hL
      have hs : B.top.isSome := hto (by
        rcases ho with rfl | rfl
        · left; exact Option.isSome_iff_exists.mpr ⟨L, hL⟩
        · right; exact Option.isSome_iff_exists.mpr ⟨L, hL⟩)
      obtain ⟨L', hL'⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨L', hL', trivial⟩
    refine ⟨(PlanarBand.mem_openSet_iff _ _).mpr ⟨hx1, hr1, fun L hL ↦ ?_, fun L hL ↦ ?_⟩,
      (PlanarBand.mem_openSet_iff _ _).mpr ⟨hx2, hr2, fun L hL ↦ ?_, fun L hL ↦ ?_⟩⟩
    · obtain ⟨L', hL', _⟩ := getB (Or.inl rfl) L hL
      exact lt_of_le_of_lt (hb1 L hL L' hL') (hp.2.2.1 L' hL')
    · obtain ⟨L', hL', _⟩ := getT (Or.inl rfl) L hL
      exact lt_of_lt_of_le (hp.2.2.2 L' hL') (ht1 L hL L' hL')
    · obtain ⟨L', hL', _⟩ := getB (Or.inr rfl) L hL
      exact lt_of_le_of_lt (hb2 L hL L' hL') (hp.2.2.1 L' hL')
    · obtain ⟨L', hL', _⟩ := getT (Or.inr rfl) L hL
      exact lt_of_lt_of_le (hp.2.2.2 L' hL') (ht2 L hL L' hL')
  rcases hbp0 : (botSplit B₁.bot B₂.bot).1 with _ | a <;>
    rcases htp0 : (topSplit B₁.top B₂.top).1 with _ | b <;>
    simp only [mergeSplits, hbp0, htp0] at hB
  · rw [Finset.mem_singleton] at hB; subst hB
    exact mkB _ _ ((hbp.2.2.1 hbp0).2 (p 0)).1 ((hbp.2.2.1 hbp0).2 (p 0)).2
      (fun h ↦ (hbpS h).1) ((htp.2.2.1 htp0).2 (p 0)).1 ((htp.2.2.1 htp0).2 (p 0)).2
      (fun h ↦ (htpS h).1) le_rfl le_rfl rfl rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · have hpb : p 0 ≤ b := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
      have htx := (htp.2.2.2 b htp0).1 (p 0) hpb
      exact mkB _ _ ((hbp.2.2.1 hbp0).2 (p 0)).1 ((hbp.2.2.1 hbp0).2 (p 0)).2
        (fun h ↦ (hbpS h).1) htx.1 htx.2 (fun h ↦ (htpS h).1) le_rfl (min_le_left _ _) rfl rfl
    · have hbp' : b ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
      have htx := (htp.2.2.2 b htp0).2 (p 0) hbp'
      exact mkB _ _ ((hbp.2.2.1 hbp0).2 (p 0)).1 ((hbp.2.2.1 hbp0).2 (p 0)).2
        (fun h ↦ (hbpS h).1) htx.1 htx.2 (fun h ↦ (htpS h).2) (le_max_left _ _) le_rfl rfl rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · have hpa : p 0 ≤ a := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
      have hbx := (hbp.2.2.2 a hbp0).1 (p 0) hpa
      exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).1)
        ((htp.2.2.1 htp0).2 (p 0)).1 ((htp.2.2.1 htp0).2 (p 0)).2
        (fun h ↦ (htpS h).1) le_rfl (min_le_left _ _) rfl rfl
    · have hap : a ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
      have hbx := (hbp.2.2.2 a hbp0).2 (p 0) hap
      exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).2)
        ((htp.2.2.1 htp0).2 (p 0)).1 ((htp.2.2.1 htp0).2 (p 0)).2
        (fun h ↦ (htpS h).1) (le_max_left _ _) le_rfl rfl rfl
  · split_ifs at hB with heq hlt
    · subst heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · have hpa : p 0 ≤ a := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
        have hbx := (hbp.2.2.2 a hbp0).1 (p 0) hpa
        have htx := (htp.2.2.2 a htp0).1 (p 0) hpa
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).1) htx.1 htx.2
          (fun h ↦ (htpS h).1) le_rfl (min_le_left _ _) rfl rfl
      · have hap : a ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
        have hbx := (hbp.2.2.2 a hbp0).2 (p 0) hap
        have htx := (htp.2.2.2 a htp0).2 (p 0) hap
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).2) htx.1 htx.2
          (fun h ↦ (htpS h).2) (le_max_left _ _) le_rfl rfl rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · have hpa : p 0 ≤ a := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
        have hbx := (hbp.2.2.2 a hbp0).1 (p 0) hpa
        have htx := (htp.2.2.2 b htp0).1 (p 0) (hpa.trans hlt.le)
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).1) htx.1 htx.2
          (fun h ↦ (htpS h).1) le_rfl (min_le_left _ _) rfl rfl
      · have hap : a ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
        have hpb : p 0 ≤ b := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
        have hbx := (hbp.2.2.2 a hbp0).2 (p 0) hap
        have htx := (htp.2.2.2 b htp0).1 (p 0) hpb
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).2) htx.1 htx.2
          (fun h ↦ (htpS h).1) (le_max_left _ _) (min_le_left _ _) rfl rfl
      · have hbp' : b ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
        have hbx := (hbp.2.2.2 a hbp0).2 (p 0) (hlt.le.trans hbp')
        have htx := (htp.2.2.2 b htp0).2 (p 0) hbp'
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).2) htx.1 htx.2
          (fun h ↦ (htpS h).2) (le_max_left _ _) le_rfl rfl rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · have hpb : p 0 ≤ b := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
        have hba : b ≤ a := le_of_not_gt hlt
        have hbx := (hbp.2.2.2 a hbp0).1 (p 0) (hpb.trans hba)
        have htx := (htp.2.2.2 b htp0).1 (p 0) hpb
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).1) htx.1 htx.2
          (fun h ↦ (htpS h).1) le_rfl (min_le_left _ _) rfl rfl
      · have hbp' : b ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
        have hpa : p 0 ≤ a := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hp.2.1 (min_le_right _ _)) |>.le
        have hbx := (hbp.2.2.2 a hbp0).1 (p 0) hpa
        have htx := (htp.2.2.2 b htp0).2 (p 0) hbp'
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).1) htx.1 htx.2
          (fun h ↦ (htpS h).2) (le_max_left _ _) (min_le_left _ _) rfl rfl
      · have hap : a ≤ p 0 := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) hp.1) |>.le
        have hba : b ≤ a := le_of_not_gt hlt
        have hbx := (hbp.2.2.2 a hbp0).2 (p 0) hap
        have htx := (htp.2.2.2 b htp0).2 (p 0) (hba.trans hap)
        exact mkB _ _ hbx.1 hbx.2 (fun h ↦ (hbpS h).2) htx.1 htx.2
          (fun h ↦ (htpS h).2) (le_max_left _ _) le_rfl rfl rfl

private lemma isOpen_planarBand_openSet (B : PlanarBand) : IsOpen B.openSet := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj 1).continuous
  have hxL : IsOpen {p : EuclideanSpace ℝ (Fin 2) | B.xLeft < (p 0 : WithBot ℝ)} := by
    cases hx : B.xLeft with
    | bot => simp [WithBot.bot_lt_coe]
    | coe l => simpa [WithBot.coe_lt_coe] using isOpen_lt continuous_const h0
  have hxR : IsOpen {p : EuclideanSpace ℝ (Fin 2) | (p 0 : WithTop ℝ) < B.xRight} := by
    cases hx : B.xRight with
    | top => simp [WithTop.coe_lt_top]
    | coe r => simpa [WithTop.coe_lt_coe] using isOpen_lt h0 continuous_const
  have hb : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ L ∈ B.bot, L.eval (p 0) < p 1} := by
    cases hbo : B.bot with
    | none => simp
    | some L =>
      simpa [AffineLine2D.eval_apply] using
        isOpen_lt ((continuous_const.mul h0).add continuous_const) h1
  have ht : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ L ∈ B.top, p 1 < L.eval (p 0)} := by
    cases hto : B.top with
    | none => simp
    | some L =>
      simpa [AffineLine2D.eval_apply] using
        isOpen_lt h1 ((continuous_const.mul h0).add continuous_const)
  rw [PlanarBand.openSet_def]
  exact hxL.inter (hxR.inter (hb.inter ht))

private lemma isClosed_planarBand_closedSet (B : PlanarBand) : IsClosed B.closedSet := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj 1).continuous
  have hxL : IsClosed {p : EuclideanSpace ℝ (Fin 2) | B.xLeft ≤ (p 0 : WithBot ℝ)} := by
    cases hx : B.xLeft with
    | bot => simp
    | coe l => simpa [WithBot.coe_le_coe] using isClosed_le continuous_const h0
  have hxR : IsClosed {p : EuclideanSpace ℝ (Fin 2) | (p 0 : WithTop ℝ) ≤ B.xRight} := by
    cases hx : B.xRight with
    | top => simp
    | coe r => simpa [WithTop.coe_le_coe] using isClosed_le h0 continuous_const
  have hb : IsClosed {p : EuclideanSpace ℝ (Fin 2) | ∀ L ∈ B.bot, L.eval (p 0) ≤ p 1} := by
    cases hbo : B.bot with
    | none => simp
    | some L =>
      simpa [AffineLine2D.eval_apply] using
        isClosed_le ((continuous_const.mul h0).add continuous_const) h1
  have ht : IsClosed {p : EuclideanSpace ℝ (Fin 2) | ∀ L ∈ B.top, p 1 ≤ L.eval (p 0)} := by
    cases hto : B.top with
    | none => simp
    | some L =>
      simpa [AffineLine2D.eval_apply] using
        isClosed_le h1 ((continuous_const.mul h0).add continuous_const)
  rw [PlanarBand.closedSet_def]
  exact hxL.inter (hxR.inter (hb.inter ht))

private lemma exists_mem_ball_avoiding (q : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (badX : Finset ℝ) (badL : Finset AffineLine2D) :
    ∃ w ∈ Metric.ball q r, w 0 ∉ badX ∧ ∀ L ∈ badL, L.eval (w 0) ≠ w 1 := by
  let fx : ℕ → ℝ := fun k ↦ q 0 + r / (4 * ((k : ℝ) + 1))
  have hfx_inj : Function.Injective fx := fun a b hab ↦ by
    have h1 : r / (4 * ((a : ℝ) + 1)) = r / (4 * ((b : ℝ) + 1)) := by dsimp [fx] at hab; linarith
    have h2 : (4 * ((a : ℝ) + 1))⁻¹ = (4 * ((b : ℝ) + 1))⁻¹ :=
      mul_left_cancel₀ hr.ne' (by simpa [div_eq_mul_inv] using h1)
    have h3 : (4 : ℝ) * ((a : ℝ) + 1) = 4 * ((b : ℝ) + 1) := inv_injective h2
    exact Nat.cast_injective (show (a : ℝ) = b by linarith)
  have hcx : badX.card < ((Finset.range (badX.card + 1)).image fx).card := by
    rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_range]; omega
  obtain ⟨x, hx_im, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcx
  obtain ⟨kx, _, rfl⟩ := Finset.mem_image.mp hx_im
  let fy : ℕ → ℝ := fun k ↦ q 1 + r / (4 * ((k : ℝ) + 1))
  have hfy_inj : Function.Injective fy := fun a b hab ↦ by
    have h1 : r / (4 * ((a : ℝ) + 1)) = r / (4 * ((b : ℝ) + 1)) := by dsimp [fy] at hab; linarith
    have h2 : (4 * ((a : ℝ) + 1))⁻¹ = (4 * ((b : ℝ) + 1))⁻¹ :=
      mul_left_cancel₀ hr.ne' (by simpa [div_eq_mul_inv] using h1)
    have h3 : (4 : ℝ) * ((a : ℝ) + 1) = 4 * ((b : ℝ) + 1) := inv_injective h2
    exact Nat.cast_injective (show (a : ℝ) = b by linarith)
  let badY : Finset ℝ := badL.image fun L ↦ L.eval (fx kx)
  have hcy : badY.card < ((Finset.range (badY.card + 1)).image fy).card := by
    rw [Finset.card_image_of_injective _ hfy_inj, Finset.card_range]; omega
  obtain ⟨y, hy_im, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcy
  obtain ⟨ky, _, rfl⟩ := Finset.mem_image.mp hy_im
  refine ⟨!₂[fx kx, fy ky], ?_, ?_, fun L hL heq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hdx : |fx kx - q 0| ≤ r / 4 := by
      have hp : 0 < r / (4 * ((kx : ℝ) + 1)) := by positivity
      have hle : r / (4 * ((kx : ℝ) + 1)) ≤ r / 4 :=
        div_le_div_of_nonneg_left hr.le (by positivity)
          (by linarith [show (0 : ℝ) ≤ kx from by positivity])
      simpa [fx, abs_of_pos hp] using hle
    have hdy : |fy ky - q 1| ≤ r / 4 := by
      have hp : 0 < r / (4 * ((ky : ℝ) + 1)) := by positivity
      have hle : r / (4 * ((ky : ℝ) + 1)) ≤ r / 4 :=
        div_le_div_of_nonneg_left hr.le (by positivity)
          (by linarith [show (0 : ℝ) ≤ ky from by positivity])
      simpa [fy, abs_of_pos hp] using hle
    have hx_sq : (fx kx - q 0) ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (fx kx - q 0)]) hdx
    have hy_sq : (fy ky - q 1) ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (fy ky - q 1)]) hdy
    refine (Real.sqrt_lt' hr).mpr ?_
    rw [Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  · simpa using hx_not
  · apply hy_not
    exact Finset.mem_image.mpr ⟨L, hL, by simpa using heq⟩

private lemma openSet_mem_of_closedSet_avoiding {B : PlanarBand} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ B.closedSet) (hxL : B.xLeft ≠ (w 0 : WithBot ℝ))
    (hxR : B.xRight ≠ (w 0 : WithTop ℝ))
    (hb : ∀ L ∈ B.bot, L.eval (w 0) ≠ w 1) (ht : ∀ L ∈ B.top, L.eval (w 0) ≠ w 1) :
    w ∈ B.openSet := by
  rw [PlanarBand.mem_closedSet_iff] at hw
  rw [PlanarBand.mem_openSet_iff]
  exact ⟨lt_of_le_of_ne hw.1 hxL, lt_of_le_of_ne hw.2.1 hxR.symm,
    fun L hL ↦ lt_of_le_of_ne (hw.2.2.1 L hL) (hb L hL),
    fun L hL ↦ lt_of_le_of_ne (hw.2.2.2 L hL) (Ne.symm (ht L hL))⟩

/-- **Nonempty-open filtering lemma**: if `B₁` has nonempty open interior and `C₂` is a finite
closed-band cover of `ℝ²`, then every point `p ∈ B₁.closedSet` belongs to `B.closedSet` for some
refinement band `B ∈ interBands B₁ B₂` (`B₂ ∈ C₂`) having nonempty open interior. -/
theorem exists_mem_interBands_openSet_nonempty {B₁ : PlanarBand}
    (hB₁ : B₁.openSet.Nonempty) {C₂ : Finset PlanarBand}
    (hC₂ : ∀ p : EuclideanSpace ℝ (Fin 2), ∃ B₂ ∈ C₂, p ∈ B₂.closedSet)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B₁.closedSet) :
    ∃ B₂ ∈ C₂, ∃ B ∈ interBands B₁ B₂,
      B.openSet.Nonempty ∧ B.openSet ⊆ B₁.openSet ∩ B₂.openSet ∧ p ∈ B.closedSet := by
  classical
  obtain ⟨z, hz⟩ := hB₁
  let allB : Finset PlanarBand := C₂.biUnion fun B₂ ↦ interBands B₁ B₂
  let badX : Finset ℝ :=
    allB.biUnion fun B ↦
      (match B.xLeft with | ⊥ => ∅ | (a : ℝ) => {a}) ∪
      (match B.xRight with | ⊤ => ∅ | (b : ℝ) => {b})
  let badL : Finset AffineLine2D :=
    allB.biUnion fun B ↦ B.bot.toFinset ∪ B.top.toFinset
  have hstep : ∀ n : ℕ, ∃ pair : Σ B₂ : C₂, {B // B ∈ interBands B₁ B₂.val},
      pair.2.val.openSet.Nonempty ∧ pair.2.val.openSet ⊆ B₁.openSet ∩ pair.1.val.openSet ∧
      ∃ w ∈ pair.2.val.closedSet, dist w p < 1 / ((n : ℝ) + 1) := by
    intro n
    let t : ℝ := min 1 (1 / (2 * ((n : ℝ) + 1) * (‖z - p‖ + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • p + t • z
    have hq_open : q ∈ B₁.openSet := PlanarBand.mem_openSet_lineMap_of_mem_closedSet hp hz ht0 ht1
    obtain ⟨r₀, hr₀_pos, hball₀⟩ :=
      Metric.isOpen_iff.mp (isOpen_planarBand_openSet B₁) q hq_open
    let r : ℝ := min r₀ (1 / (2 * ((n : ℝ) + 1)))
    have hr_pos : 0 < r := lt_min hr₀_pos (by positivity)
    obtain ⟨w, hw_ball, hwx, hwl⟩ := exists_mem_ball_avoiding q hr_pos badX badL
    have hw_open₁ : w ∈ B₁.openSet := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hw_ball)
    have hw_closed₁ : w ∈ B₁.closedSet := B₁.openSet_subset_closedSet hw_open₁
    obtain ⟨B₂, hB₂C, hw_closed₂⟩ := hC₂ w
    obtain ⟨B, hB_mem, hw_closed⟩ := Set.mem_iUnion₂.mp
      (inter_closedSet_subset_biUnion_interBands B₁ B₂ ⟨hw_closed₁, hw_closed₂⟩)
    have hB_all : B ∈ allB := Finset.mem_biUnion.mpr ⟨B₂, hB₂C, hB_mem⟩
    have hxL : B.xLeft ≠ (w 0 : WithBot ℝ) := by
      cases hxl : B.xLeft with
      | bot => exact WithBot.bot_ne_coe
      | coe a =>
        intro heq
        have ha : a = w 0 := WithBot.coe_inj.mp heq
        apply hwx
        refine Finset.mem_biUnion.mpr ⟨B, hB_all, Finset.mem_union_left _ ?_⟩
        simp [hxl, ha]
    have hxR : B.xRight ≠ (w 0 : WithTop ℝ) := by
      cases hxr : B.xRight with
      | top => exact WithTop.top_ne_coe
      | coe b =>
        intro heq
        have hb : b = w 0 := WithTop.coe_inj.mp heq
        apply hwx
        refine Finset.mem_biUnion.mpr ⟨B, hB_all, Finset.mem_union_right _ ?_⟩
        simp [hxr, hb]
    have hbot : ∀ L ∈ B.bot, L.eval (w 0) ≠ w 1 := fun L hL ↦ hwl L
      (Finset.mem_biUnion.mpr ⟨B, hB_all, Finset.mem_union_left _ (Option.mem_toFinset.mpr hL)⟩)
    have htop : ∀ L ∈ B.top, L.eval (w 0) ≠ w 1 := fun L hL ↦ hwl L
      (Finset.mem_biUnion.mpr ⟨B, hB_all, Finset.mem_union_right _ (Option.mem_toFinset.mpr hL)⟩)
    have hw_open : w ∈ B.openSet := openSet_mem_of_closedSet_avoiding hw_closed hxL hxR hbot htop
    have hdist_qp : dist q p < 1 / (2 * ((n : ℝ) + 1)) := by
      rw [dist_eq_norm]
      have hqp : q - p = t • (z - p) := by
        ext i; simp only [q, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hqp, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have ht_le : t ≤ 1 / (2 * ((n : ℝ) + 1) * (‖z - p‖ + 1)) := min_le_right _ _
      calc t * ‖z - p‖
          ≤ (1 / (2 * ((n : ℝ) + 1) * (‖z - p‖ + 1))) * ‖z - p‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (1 / (2 * ((n : ℝ) + 1) * (‖z - p‖ + 1))) * (‖z - p‖ + 1) := by
            gcongr; linarith
        _ = 1 / (2 * ((n : ℝ) + 1)) := by
            have hnz : ‖z - p‖ + 1 ≠ 0 := by positivity
            field_simp
    have hdist_wq : dist w q < 1 / (2 * ((n : ℝ) + 1)) :=
      lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
    have hdist_wp : dist w p < 1 / ((n : ℝ) + 1) := calc
      dist w p ≤ dist w q + dist q p := dist_triangle w q p
      _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add hdist_wq hdist_qp
      _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    exact ⟨⟨⟨B₂, hB₂C⟩, ⟨B, hB_mem⟩⟩, ⟨w, hw_open⟩,
      openSet_subset_inter_of_mem_interBands B₁ B₂ B hB_mem, w, hw_closed, hdist_wp⟩
  let f : ℕ → Σ B₂ : C₂, {B // B ∈ interBands B₁ B₂.val} := fun n ↦ (hstep n).choose
  obtain ⟨pair₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hspec₀ : ∀ n : ℕ, f n = pair₀ →
      pair₀.2.val.openSet.Nonempty ∧ pair₀.2.val.openSet ⊆ B₁.openSet ∩ pair₀.1.val.openSet ∧
      ∃ w ∈ pair₀.2.val.closedSet, dist w p < 1 / ((n : ℝ) + 1) := by
    intro n hn
    have h := (hstep n).choose_spec
    change (f n).2.val.openSet.Nonempty ∧ (f n).2.val.openSet ⊆ B₁.openSet ∩ (f n).1.val.openSet ∧
      ∃ w ∈ (f n).2.val.closedSet, dist w p < 1 / ((n : ℝ) + 1) at h
    rwa [hn] at h
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  obtain ⟨hne₀, hsub₀, _⟩ := hspec₀ n₀ hn₀
  have hp_clos : p ∈ closure pair₀.2.val.closedSet := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hlt_inf : ¬ ({n : ℕ | f n = pair₀} ⊆ (Finset.range N : Set ℕ)) := fun hsub ↦
      Set.infinite_coe_iff.mp hinf ((Finset.finite_toSet _).subset hsub)
    rw [Set.not_subset] at hlt_inf
    obtain ⟨n, hfn, hn_not⟩ := hlt_inf
    have hNn : N ≤ n := by simpa [Finset.mem_range] using hn_not
    obtain ⟨_, _, w, hw_mem, hdist⟩ := hspec₀ n hfn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
    exact ⟨w, hw_mem, lt_trans (lt_of_lt_of_le (by simpa [dist_comm] using hdist) hdiv) hN⟩
  rw [(isClosed_planarBand_closedSet pair₀.2.val).closure_eq] at hp_clos
  exact ⟨pair₀.1.val, pair₀.1.property, pair₀.2.val, pair₀.2.property, hne₀, hsub₀, hp_clos⟩

end InterBands

end Convex

end
