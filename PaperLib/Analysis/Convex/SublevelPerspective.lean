/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Sublevel-Set Conjugate Perspective Duality

This module establishes the perspective representation for the support function of a convex
sublevel set (Hiriart-Urruty–Lemaréchal Example E.2.5.3):

1. **Perspective objective (`Convex.sublevelPerspective`)**: models `β ↦ β * (f⋆(β⁻¹ • y) + α)` on
   `0 < β` (extended by `⊤` on `β ≤ 0`) via `TauCeti.erealPerspective`, with global epigraph
   convexity, extended-real convex-combination inequality, and max-at-endpoints bounds.
2. **Sublevel support duality**: for globally convex `f : F → ℝ` on an inner product space `F`
   satisfying Slater's condition `∃ w₀, f w₀ < α`,
   `(ι_{f ≤ α})⋆ z = ⨅ β > 0, β * (f⋆(β⁻¹ • z) + α)` whenever `z ≠ 0` or `f` is bounded below
   (plus the shifted `{w | f (b - w) ≤ α}` form). A counterexample on `ℝ` (`f w = w`, `α = 1`,
   `z = 0`) proves sharpness at `z = 0`.
3. **Two-dimensional Euclidean witness**:
   `Convex.exists_sublevel_perspective_fin_two_witness` instantiates the perspective formula and
   endpoint convexity on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Convex.sublevelPerspective`, `Convex.sublevelPerspective_def`,
  `Convex.sublevelPerspective_of_pos`, `Convex.sublevelPerspective_of_nonpos`,
  `Convex.sublevelPerspective_ne_bot`, `Convex.convex_epigraph_sublevelPerspective`,
  `Convex.sublevelPerspective_combo_le`, `Convex.sublevelPerspective_le_max`,
  `Convex.mul_fenchelConjugate_add_le_max`
* `Convex.fenchelConjugate_innerₗ_comp_sub_left`,
  `Convex.fenchelConjugate_erealIndicator_sublevel`,
  `Convex.fenchelConjugate_erealIndicator_sublevel_of_ne_zero`,
  `Convex.fenchelConjugate_erealIndicator_sublevel_of_bddBelow`,
  `Convex.fenchelConjugate_erealIndicator_sub_sublevel`,
  `Convex.fenchelConjugate_erealIndicator_sub_sublevel_of_ne_zero`,
  `Convex.fenchelConjugate_erealIndicator_sub_sublevel_of_bddBelow`,
  `Convex.not_fenchelConjugate_erealIndicator_sublevel_at_zero_of_id`
* `Convex.exists_sublevel_perspective_fin_two_witness`

## References

* Zhenan Fan, Huang Fang, Michael P. Friedlander, *Cardinality-constrained structured
  data-fitting problems*, arXiv:2107.11373 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Convex

/-! ### Perspective objective for sublevel conjugate duality -/

section SublevelPerspective

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Extended-real perspective objective `β ↦ β * (f⋆(β⁻¹ • y) + α)` on `0 < β`, extended by `⊤`
for `β ≤ 0` via `TauCeti.erealPerspective`. -/
def sublevelPerspective (f : F → ℝ) (α : ℝ) (y : F) (β : ℝ) : EReal :=
  TauCeti.erealPerspective
    (fun u ↦ TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) u + (α : EReal))
    (y, β)

/-- Defining formula of `Convex.sublevelPerspective`. -/
theorem sublevelPerspective_def (f : F → ℝ) (α : ℝ) (y : F) (β : ℝ) :
    sublevelPerspective f α y β =
      TauCeti.erealPerspective
        (fun u ↦ TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) u + (α : EReal))
        (y, β) := (rfl)

/-- For `0 < β`, `sublevelPerspective f α y β` equals `β * (f⋆(β⁻¹ • y) + α)`. -/
@[simp, grind =]
theorem sublevelPerspective_of_pos (f : F → ℝ) (α : ℝ) (y : F) {β : ℝ} (hβ : 0 < β) :
    sublevelPerspective f α y β = ((β : ℝ) : EReal) *
      (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal)) := by
  rw [sublevelPerspective_def, TauCeti.erealPerspective_of_pos _ hβ]

/-- For `β ≤ 0`, `sublevelPerspective f α y β` evaluates to `⊤`. -/
@[simp, grind =]
theorem sublevelPerspective_of_nonpos (f : F → ℝ) (α : ℝ) (y : F) {β : ℝ} (hβ : β ≤ 0) :
    sublevelPerspective f α y β = ⊤ := by
  rw [sublevelPerspective_def, TauCeti.erealPerspective_of_nonpos _ hβ]

/-- For any `f : F → ℝ`, `sublevelPerspective f α y β` never takes `⊥`. -/
theorem sublevelPerspective_ne_bot (f : F → ℝ) (α : ℝ) (y : F) (β : ℝ) :
    sublevelPerspective f α y β ≠ ⊥ := by
  by_cases hβ : 0 < β
  · rw [sublevelPerspective_of_pos f α y hβ]
    have hconj := TauCeti.fenchelConjugate_ne_bot (innerₗ F)
      (f := fun w ↦ (f w : EReal)) (EReal.coe_ne_top (f 0)) (β⁻¹ • y)
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot β),
      .inr (EReal.add_ne_bot_iff.2 ⟨hconj, EReal.coe_ne_bot α⟩),
      .inl (EReal.coe_ne_top β), .inl (EReal.coe_nonneg.2 hβ.le)⟩
  · rw [sublevelPerspective_of_nonpos f α y (not_lt.1 hβ)]; exact top_ne_bot

/-- The real epigraph `{p : ℝ × ℝ | sublevelPerspective f α y p.1 ≤ p.2}` is convex in `ℝ × ℝ`. -/
theorem convex_epigraph_sublevelPerspective (f : F → ℝ) (α : ℝ) (y : F) :
    Convex ℝ {p : ℝ × ℝ | sublevelPerspective f α y p.1 ≤ p.2} := by
  let g : F → EReal :=
    fun u ↦ TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) u + (α : EReal)
  have hg_conv : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2} := by
    have hfc := TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) (fun w : F ↦ (f w : EReal))
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, g] at hp₁ hp₂ ⊢
    have hle {u : F} {r : ℝ} (h : g u ≤ (r : EReal)) : TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) u ≤ ((r - α : ℝ) : EReal) :=
      EReal.coe_sub r α ▸ (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot α))
        (.inl (EReal.coe_ne_top α))).2 h
    have hcomb := hfc (x := (p₁.1, p₁.2 - α)) (y := (p₂.1, p₂.2 - α))
      (hle hp₁) (hle hp₂) ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb ⊢
    have hsub : ((a * (p₁.2 - α) + b * (p₂.2 - α) : ℝ) : EReal) =
        ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) - (α : EReal) := by
      rw [← EReal.coe_sub]; congr 1
      have hα : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
      linarith
    exact EReal.add_le_of_le_sub (hsub ▸ hcomb)
  have hpersp := TauCeti.convex_epigraph_erealPerspective hg_conv
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hcomb := hpersp (x := ((y, p₁.1), p₁.2)) (y := ((y, p₂.1), p₂.2)) hp₁ hp₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb ⊢
  simpa [sublevelPerspective_def, g, show a • y + b • y = y by rw [← add_smul, hab, one_smul]]
    using hcomb

/-- Extended-real convexity inequality for `sublevelPerspective f α y`. -/
theorem sublevelPerspective_combo_le (f : F → ℝ) (α : ℝ) (y : F) {β₁ β₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sublevelPerspective f α y (a * β₁ + b * β₂) ≤
      (a : EReal) * sublevelPerspective f α y β₁ +
        (b : EReal) * sublevelPerspective f α y β₂ := by
  rcases eq_or_lt_of_le ha with ha0 | ha_pos; · simp [← ha0, show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with hb0 | hb_pos; · simp [← hb0, show a = 1 by linarith]
  set v₁ := sublevelPerspective f α y β₁; set v₂ := sublevelPerspective f α y β₂
  have hv₁_bot := sublevelPerspective_ne_bot f α y β₁
  have hv₂_bot := sublevelPerspective_ne_bot f α y β₂
  rcases eq_or_ne v₁ ⊤ with hv₁_top | hv₁_top
  · rw [EReal.coe_mul_add_coe_mul_eq_top ha_pos hb_pos hv₁_bot hv₂_bot (.inl hv₁_top)]; exact le_top
  rcases eq_or_ne v₂ ⊤ with hv₂_top | hv₂_top
  · rw [EReal.coe_mul_add_coe_mul_eq_top ha_pos hb_pos hv₁_bot hv₂_bot (.inr hv₂_top)]; exact le_top
  have h1 : (β₁, v₁.toReal) ∈ {p : ℝ × ℝ | sublevelPerspective f α y p.1 ≤ p.2} :=
    EReal.le_coe_toReal hv₁_top
  have h2 : (β₂, v₂.toReal) ∈ {p : ℝ × ℝ | sublevelPerspective f α y p.1 ≤ p.2} :=
    EReal.le_coe_toReal hv₂_top
  have hconv := convex_epigraph_sublevelPerspective f α y h1 h2 ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hconv
  refine hconv.trans_eq ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    EReal.coe_toReal hv₁_top hv₁_bot, EReal.coe_toReal hv₂_top hv₂_bot]

/-- Maximum-at-endpoints bound for `sublevelPerspective` on `[β₁, β₂]`. -/
theorem sublevelPerspective_le_max (f : F → ℝ) (α : ℝ) (y : F) {β₁ β β₂ : ℝ}
    (h₁ : β₁ ≤ β) (h₂ : β ≤ β₂) :
    sublevelPerspective f α y β ≤
      max (sublevelPerspective f α y β₁) (sublevelPerspective f α y β₂) := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with heq | hlt
  · rw [le_antisymm (h₂.trans heq.symm.le) h₁]; exact le_max_left _ _
  have hden : 0 < β₂ - β₁ := sub_pos.2 hlt
  set a : ℝ := (β₂ - β) / (β₂ - β₁); set b : ℝ := (β - β₁) / (β₂ - β₁)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 h₂) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 h₁) hden.le
  have hab : a + b = 1 := by
    simp only [a, b, ← add_div]; rw [show β₂ - β + (β - β₁) = β₂ - β₁ by ring, div_self hden.ne']
  have hβ : a * β₁ + b * β₂ = β := by simp only [a, b]; field_simp [hden.ne']; ring
  have hcombo := hβ ▸ sublevelPerspective_combo_le f α y (β₁ := β₁) (β₂ := β₂) ha hb hab
  set M := max (sublevelPerspective f α y β₁) (sublevelPerspective f α y β₂)
  have hM_bot : M ≠ ⊥ := ne_bot_of_le_ne_bot (sublevelPerspective_ne_bot f α y β₁) (le_max_left _ _)
  have hle : (a : EReal) * sublevelPerspective f α y β₁ +
      (b : EReal) * sublevelPerspective f α y β₂ ≤ (a : EReal) * M + (b : EReal) * M :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (EReal.coe_nonneg.2 hb))
  refine hcombo.trans (hle.trans_eq ?_)
  cases hM : M with
  | bot => exact absurd hM hM_bot
  | coe r => simp only [← EReal.coe_mul, ← EReal.coe_add]; congr 1; rw [← add_mul, hab, one_mul]
  | top =>
    rcases eq_or_lt_of_le ha with ha0 | ha_pos; · simp [← ha0, show b = 1 by linarith]
    rcases eq_or_lt_of_le hb with hb0 | hb_pos; · simp [← hb0, show a = 1 by linarith]
    exact EReal.coe_mul_add_coe_mul_eq_top ha_pos hb_pos top_ne_bot top_ne_bot (.inl rfl)

/-- Maximum-at-endpoints bound in explicit perspective form for `0 < β₁ ≤ β ≤ β₂`:
`β * (f⋆(β⁻¹ • y) + α)` is bounded by the maximum of its values at `β₁` and `β₂`. -/
theorem mul_fenchelConjugate_add_le_max (f : F → ℝ) (α : ℝ) (y : F) {β₁ β β₂ : ℝ}
    (hβ₁ : 0 < β₁) (h₁ : β₁ ≤ β) (h₂ : β ≤ β₂) :
    ((β : ℝ) : EReal) *
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) + (α : EReal)) ≤
      max (((β₁ : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
          (fun w ↦ (f w : EReal)) (β₁⁻¹ • y) + (α : EReal)))
        (((β₂ : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
          (fun w ↦ (f w : EReal)) (β₂⁻¹ • y) + (α : EReal))) := by
  have hβ : 0 < β := lt_of_lt_of_le hβ₁ h₁
  rw [← sublevelPerspective_of_pos f α y hβ, ← sublevelPerspective_of_pos f α y hβ₁,
    ← sublevelPerspective_of_pos f α y (lt_of_lt_of_le hβ h₂)]
  exact sublevelPerspective_le_max f α y h₁ h₂

end SublevelPerspective

/-! ### Support function of a convex sublevel set via the perspective infimum -/

section SublevelSupportDuality

/-- Translation-reflection identity for the Legendre–Fenchel conjugate on an inner product space:
the conjugate of `w ↦ g (b - w)` at `z` equals `g⋆ (-z) + ⟪b, z⟫_ℝ`. -/
theorem fenchelConjugate_innerₗ_comp_sub_left {F : Type*}
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (g : F → EReal) (b z : F) :
    TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ g (b - w)) z =
      TauCeti.fenchelConjugate (innerₗ F) g (-z) + (⟪b, z⟫_ℝ : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  have hsub : (⨆ u : F, ((innerₗ F u (-z) : ℝ) : EReal) - g u) + (⟪b, z⟫_ℝ : EReal) =
      ⨆ u : F, (((innerₗ F u (-z) : ℝ) : EReal) - g u) + (⟪b, z⟫_ℝ : EReal) := by
    refine le_antisymm ?_ (iSup_le fun u ↦ add_le_add (le_iSup (fun u : F ↦
      ((innerₗ F u (-z) : ℝ) : EReal) - g u) u) le_rfl)
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).mp (iSup_le fun u ↦
      (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).mpr (le_iSup (fun u : F ↦
        (((innerₗ F u (-z) : ℝ) : EReal) - g u) + (⟪b, z⟫_ℝ : EReal)) u))
  rw [hsub, ← (Equiv.subLeft b).iSup_comp]
  refine iSup_congr fun u ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, innerₗ_apply_apply, inner_sub_left,
    inner_neg_right]
  have hsplit (r s : ℝ) (a : EReal) :
      ((r + s : ℝ) : EReal) - a = ((r : EReal) - a) + (s : EReal) := by
    induction a with | bot => simp | coe _ => norm_cast; ring | top => simp
  rw [show ⟪b, z⟫_ℝ - ⟪u, z⟫_ℝ = -⟪u, z⟫_ℝ + ⟪b, z⟫_ℝ by ring, hsplit]

private lemma linear_coord_nonneg_of_lt_Iio_prod {β γ c : ℝ}
    (h : ∀ p ∈ Iio (0 : ℝ) ×ˢ Iio (0 : ℝ), p.1 * β + p.2 * γ < c) : 0 ≤ β := by
  by_contra! hβ_neg
  have hneg_pos : 0 < -β := neg_pos.2 hβ_neg
  let t : ℝ := -1 - (|c| + |γ| + 1) / (-β)
  have ht_neg : t < 0 := by
    have hdiv : 0 ≤ (|c| + |γ| + 1) / (-β) := div_nonneg (by positivity) hneg_pos.le
    dsimp only [t]; linarith
  have hlt := h (t, -1) ⟨ht_neg, by norm_num⟩; dsimp only at hlt
  have hcalc : t * β = -β + (|c| + |γ| + 1) := by dsimp only [t]; field_simp [hβ_neg.ne]; ring
  linarith [le_abs_self c, le_abs_self γ]

private lemma fenchelConjugate_erealIndicator_sublevel_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : F → ℝ) (α : ℝ) (z : F) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f w ≤ α}) z ≤
      ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) +
          (α : EReal)) := by
  refine le_iInf fun ⟨b, hb⟩ ↦ TauCeti.fenchelConjugate_le (innerₗ F) fun w ↦ ?_
  by_cases hw : w ∈ {w : F | f w ≤ α}
  · rw [TauCeti.erealIndicator_of_mem hw, sub_zero]
    rcases eq_or_ne
        (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) (b⁻¹ • z)) ⊤ with
        htop | hne_top
    · rw [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos hb]; exact le_top
    · have hf_ne_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ F)
        (f := fun u ↦ (f u : EReal)) (EReal.coe_ne_top (f 0)) (b⁻¹ • z)
      have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ F)
        (EReal.coe_ne_top (f w)) hne_top
      simp only [innerₗ_apply_apply, real_inner_smul_right, EReal.toReal_coe] at hfy ⊢
      have hfw : f w ≤ α := hw
      have h1 : b⁻¹ * ⟪w, z⟫_ℝ ≤ (TauCeti.fenchelConjugate (innerₗ F)
          (fun u ↦ (f u : EReal)) (b⁻¹ • z)).toReal + α := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h2
      rw [← EReal.coe_toReal hne_top hf_ne_bot, ← EReal.coe_add, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      exact h2
  · rw [TauCeti.erealIndicator_of_notMem hw, EReal.sub_top]; exact bot_le

private lemma fenchelConjugate_erealIndicator_sublevel_ge {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : ℝ} (hslater : ∃ w₀ : F, f w₀ < α) (z : F)
    (hz_or_bdd : z ≠ 0 ∨ BddBelow (Set.range f)) :
    ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) +
          (α : EReal)) ≤
      TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f w ≤ α}) z := by
  let S : Set F := {w : F | f w ≤ α}
  let m := TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator S) z
  let obj : {β : ℝ // 0 < β} → EReal := fun β ↦ ((β : ℝ) : EReal) *
    (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) + (α : EReal))
  change ⨅ β, obj β ≤ m
  rcases eq_or_ne m ⊤ with hm_top | hm_top
  · rw [hm_top]; exact le_top
  obtain ⟨w₀, hw₀⟩ := hslater
  have hm_bot : m ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ F) (x := w₀)
    (by rw [TauCeti.erealIndicator_of_mem (show w₀ ∈ S from hw₀.le)]; exact EReal.zero_ne_top) z
  set μ : ℝ := m.toReal
  have hm_coe : (μ : EReal) = m := EReal.coe_toReal hm_top hm_bot
  have hinner_le : ∀ w : F, f w ≤ α → ⟪w, z⟫_ℝ ≤ μ := fun w hw ↦ by
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ F) (TauCeti.erealIndicator S) w z
    change (innerₗ F w z : EReal) - TauCeti.erealIndicator S w ≤ m at hsub
    rwa [TauCeti.erealIndicator_of_mem hw, sub_zero, ← hm_coe, innerₗ_apply_apply,
      EReal.coe_le_coe_iff] at hsub
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ w : F, f w - α ≤ p.1 ∧ μ - ⟪w, z⟫_ℝ ≤ p.2}
  let U : Set (ℝ × ℝ) := Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)
  have hC_conv : Convex ℝ C := by
    rintro p₁ ⟨w₁, hw₁₁, hw₁₂⟩ p₂ ⟨w₂, hw₂₁, hw₂₂⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, ?_, ?_⟩
    · have hf_ineq := hf.2 (Set.mem_univ w₁) (Set.mem_univ w₂) ha hb hab
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf_ineq ⊢
      have h1 := mul_le_mul_of_nonneg_left hw₁₁ ha; have h2 := mul_le_mul_of_nonneg_left hw₂₁ hb
      have hα : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, inner_add_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left hw₁₂ ha; have h2 := mul_le_mul_of_nonneg_left hw₂₂ hb
      have hμ : μ = a * μ + b * μ := by rw [← add_mul, hab, one_mul]
      linarith
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨w, hwx, hwy⟩
    simp only [mem_Iio] at hx hy; linarith [hinner_le w (by linarith)]
  obtain ⟨Φ, c, hU_lt, hC_ge⟩ := geometric_hahn_banach_open
    ((convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ))) (isOpen_Iio.prod isOpen_Iio) hC_conv hdisj
  set β : ℝ := Φ (1, 0); set γ : ℝ := Φ (0, 1)
  have hΦ_apply (x y : ℝ) : Φ (x, y) = x * β + y * γ := by
    conv_lhs => rw [show (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hβ_nonneg : 0 ≤ β := linear_coord_nonneg_of_lt_Iio_prod (β := β) (γ := γ) fun p hp ↦ by
    simpa [hΦ_apply] using hU_lt p hp
  have hγ_nonneg : 0 ≤ γ := linear_coord_nonneg_of_lt_Iio_prod (β := γ) (γ := β) fun p hp ↦ by
    have hlt := hU_lt (p.2, p.1) ⟨hp.2, hp.1⟩; rw [hΦ_apply] at hlt; linarith
  have hc_nonneg : 0 ≤ c := by
    by_contra! hc_neg
    have hden_pos : 0 < 2 * (β + γ + 1) := by linarith
    set t : ℝ := c / (2 * (β + γ + 1))
    have hlt := hU_lt (t, t) ⟨div_neg_of_neg_of_pos hc_neg hden_pos,
      div_neg_of_neg_of_pos hc_neg hden_pos⟩
    rw [hΦ_apply] at hlt
    have hprod : 2 * (β + γ + 1) * (t * β + t * γ) = c * (β + γ) := by
      simp only [t]; field_simp [hden_pos.ne']
    have hmul := mul_lt_mul_of_pos_left hlt hden_pos; rw [hprod] at hmul; nlinarith
  have hineq (w : F) : 0 ≤ β * (f w - α) + γ * (μ - ⟪w, z⟫_ℝ) := by
    have h1 := hc_nonneg.trans (hC_ge (f w - α, μ - ⟪w, z⟫_ℝ) ⟨w, le_rfl, le_rfl⟩)
    rw [hΦ_apply] at h1; linarith
  have hΦ_ne : β ≠ 0 ∨ γ ≠ 0 := by
    by_contra! hzero
    have hlt := hU_lt (-1, -1) ⟨by norm_num, by norm_num⟩
    have hge := hC_ge (f w₀ - α, μ - ⟪w₀, z⟫_ℝ) ⟨w₀, le_rfl, le_rfl⟩
    rw [hΦ_apply, hzero.1, hzero.2] at hlt hge; linarith
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · exfalso
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg
        (hΦ_ne.resolve_right (by simpa using hγ0.symm)).symm
      have h0 := hineq w₀; rw [← hγ0, zero_mul, add_zero] at h0
      linarith [mul_neg_of_pos_of_neg hβ_pos (sub_neg.2 hw₀)]
    · exact hγ_pos
  set β₀ : ℝ := β / γ
  have hβ₀_nonneg : 0 ≤ β₀ := div_nonneg hβ_nonneg hγ_nonneg
  have hineq₀ (w : F) : 0 ≤ β₀ * (f w - α) + (μ - ⟪w, z⟫_ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hineq w) (inv_pos.2 hγ_pos).le; rw [mul_zero] at h1
    exact h1.trans_eq (by simp only [β₀, div_eq_inv_mul]; field_simp [hγ_pos.ne'])
  rcases eq_or_lt_of_le hβ₀_nonneg with hβ₀_zero | hβ₀_pos
  · have hinner_univ (w : F) : ⟪w, z⟫_ℝ ≤ μ := by
      have hw := hineq₀ w; rw [← hβ₀_zero, zero_mul, zero_add] at hw; linarith
    have hz0 : z = 0 := by
      by_contra hz
      have hznorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz)
      have hw := hinner_univ (((μ + 1) / ‖z‖ ^ 2) • z)
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hznorm.ne'] at hw
      linarith
    obtain ⟨C₀, hC₀⟩ := hz_or_bdd.resolve_left (not_not.2 hz0)
    have hf0_le : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) 0 ≤
        ((-C₀ : ℝ) : EReal) := TauCeti.fenchelConjugate_le (innerₗ F) fun w ↦ by
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]; linarith [hC₀ ⟨w, rfl⟩]
    have hf0_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hf0_le
    have hf0_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ F)
      (f := fun w ↦ (f w : EReal)) (EReal.coe_ne_top (f 0)) 0
    set r₀ : ℝ := (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) 0).toReal
    have hr₀_coe : (r₀ : EReal) = TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) 0 :=
      EReal.coe_toReal hf0_top hf0_bot
    suffices hle0 : (⨅ β, obj β) ≤ (0 : EReal) from
      hle0.trans (hm_coe ▸ EReal.coe_nonneg.2 (by simpa using hinner_univ 0))
    by_contra! hpos
    have hval (b : {β : ℝ // 0 < β}) : obj b = (((b : ℝ) * (r₀ + α) : ℝ) : EReal) := by
      dsimp only [obj]; rw [hz0, smul_zero, ← hr₀_coe, ← EReal.coe_add, ← EReal.coe_mul]
    have htop : (⨅ β, obj β) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) ((iInf_le obj ⟨1, zero_lt_one⟩).trans_eq (hval _))
    set q : ℝ := (⨅ β, obj β).toReal
    have hq_coe : (q : EReal) = ⨅ β, obj β := EReal.coe_toReal htop (ne_bot_of_gt hpos)
    have hq_pos : 0 < q := EReal.coe_pos.1 (hq_coe.symm ▸ hpos)
    set M : ℝ := |r₀ + α| + 1; have hM_pos : 0 < M := by positivity
    set δ : ℝ := q / (2 * M); have hδ_pos : 0 < δ := div_pos hq_pos (by positivity)
    have hδ_le := (iInf_le obj ⟨δ, hδ_pos⟩).trans_eq (hval _)
    rw [← hq_coe, EReal.coe_le_coe_iff] at hδ_le
    have hbound : δ * (r₀ + α) ≤ δ * M :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (r₀ + α)]) hδ_pos.le
    have hprod : δ * M = q / 2 := by simp only [δ]; field_simp [hM_pos.ne']
    linarith
  · have hfstar_le : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β₀⁻¹ • z) ≤
        ((β₀⁻¹ * μ - α : ℝ) : EReal) := TauCeti.fenchelConjugate_le (innerₗ F) fun w ↦ by
      rw [innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1 := mul_le_mul_of_nonneg_left (hineq₀ w) (inv_pos.2 hβ₀_pos).le; rw [mul_zero] at h1
      have h2 : β₀⁻¹ * (β₀ * (f w - α) + (μ - ⟪w, z⟫_ℝ)) =
          f w - α + β₀⁻¹ * μ - β₀⁻¹ * ⟪w, z⟫_ℝ := by field_simp [hβ₀_pos.ne']; ring
      linarith
    have hmul_le : obj ⟨β₀, hβ₀_pos⟩ ≤ m := by
      rw [← hm_coe]
      have hadd := add_le_add hfstar_le (le_refl (α : EReal)); rw [← EReal.coe_add] at hadd
      refine (mul_le_mul_of_nonneg_left hadd (EReal.coe_nonneg.2 hβ₀_pos.le)).trans_eq ?_
      rw [← EReal.coe_mul]; congr 1; field_simp [hβ₀_pos.ne']; ring
    exact (iInf_le obj ⟨β₀, hβ₀_pos⟩).trans hmul_le

/-- **Perspective representation of the support function of a convex sublevel set**
(Hiriart-Urruty–Lemaréchal Example E.2.5.3). For a globally convex `f : F → ℝ` satisfying Slater's
condition `∃ w₀, f w₀ < α` on a real inner product space `F`, `(ι_{f ≤ α})⋆ z` equals
`⨅ β > 0, β * (f⋆(β⁻¹ • z) + α)` whenever `z ≠ 0` or `f` is bounded below on `F`. -/
theorem fenchelConjugate_erealIndicator_sublevel {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : ℝ} (hslater : ∃ w₀ : F, f w₀ < α) (z : F)
    (hz_or_bdd : z ≠ 0 ∨ BddBelow (Set.range f)) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f w ≤ α}) z =
      ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) +
          (α : EReal)) :=
  le_antisymm (fenchelConjugate_erealIndicator_sublevel_le f α z)
    (fenchelConjugate_erealIndicator_sublevel_ge hf hslater z hz_or_bdd)

/-- Nonzero-direction specialization of `fenchelConjugate_erealIndicator_sublevel`. -/
theorem fenchelConjugate_erealIndicator_sublevel_of_ne_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : ℝ} (hslater : ∃ w₀ : F, f w₀ < α) {z : F} (hz : z ≠ 0) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f w ≤ α}) z =
      ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) + (α : EReal)) :=
  fenchelConjugate_erealIndicator_sublevel hf hslater z (.inl hz)

/-- Bounded-below specialization of `fenchelConjugate_erealIndicator_sublevel`, valid for all `z`.
-/
theorem fenchelConjugate_erealIndicator_sublevel_of_bddBelow {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f)) {α : ℝ}
    (hslater : ∃ w₀ : F, f w₀ < α) (z : F) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f w ≤ α}) z =
      ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) + (α : EReal)) :=
  fenchelConjugate_erealIndicator_sublevel hf hslater z (.inr hbdd)

/-- Sign-shifted perspective representation for `{w : F | f (b - w) ≤ α}` under Slater's
condition `∃ u₀, f u₀ < α`, whenever `z ≠ 0` or `f` is bounded below. -/
theorem fenchelConjugate_erealIndicator_sub_sublevel {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : ℝ} (hslater : ∃ u₀ : F, f u₀ < α) (b z : F)
    (hz_or_bdd : z ≠ 0 ∨ BddBelow (Set.range f)) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f (b - w) ≤ α}) z =
      (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • (-z)) + (α : EReal))) + (⟪b, z⟫_ℝ : EReal) := by
  have hind : TauCeti.erealIndicator {w : F | f (b - w) ≤ α} =
      fun w ↦ TauCeti.erealIndicator {u : F | f u ≤ α} (b - w) := by
    ext w; simp [TauCeti.erealIndicator_def]
  rw [hind, fenchelConjugate_innerₗ_comp_sub_left,
    fenchelConjugate_erealIndicator_sublevel hf hslater (-z)
      (hz_or_bdd.imp (fun h ↦ neg_ne_zero.2 h) id)]

/-- Nonzero-direction specialization of `fenchelConjugate_erealIndicator_sub_sublevel`. -/
theorem fenchelConjugate_erealIndicator_sub_sublevel_of_ne_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : ℝ} (hslater : ∃ u₀ : F, f u₀ < α) (b : F) {z : F}
    (hz : z ≠ 0) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f (b - w) ≤ α}) z =
      (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • (-z)) + (α : EReal))) + (⟪b, z⟫_ℝ : EReal) :=
  fenchelConjugate_erealIndicator_sub_sublevel hf hslater b z (.inl hz)

/-- Bounded-below specialization of `fenchelConjugate_erealIndicator_sub_sublevel`. -/
theorem fenchelConjugate_erealIndicator_sub_sublevel_of_bddBelow {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f)) {α : ℝ}
    (hslater : ∃ u₀ : F, f u₀ < α) (b z : F) :
    TauCeti.fenchelConjugate (innerₗ F) (TauCeti.erealIndicator {w : F | f (b - w) ≤ α}) z =
      (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ F)
        (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • (-z)) + (α : EReal))) + (⟪b, z⟫_ℝ : EReal) :=
  fenchelConjugate_erealIndicator_sub_sublevel hf hslater b z (.inr hbdd)

/-- **Sharpness counterexample at `z = 0` for unbounded-below functions**: for `f w = w` on `ℝ`
and `α = 1`, the sublevel support value at `0` is `0`, while the strict-positive perspective
infimum is `⊤`. -/
theorem not_fenchelConjugate_erealIndicator_sublevel_at_zero_of_id :
    ConvexOn ℝ Set.univ (fun w : ℝ ↦ w) ∧ Continuous (fun w : ℝ ↦ w) ∧ (∃ w₀ : ℝ, w₀ < 1) ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator {w : ℝ | w ≤ 1}) 0 = 0 ∧
      (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
        (TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (w : EReal)) ((β : ℝ)⁻¹ • (0 : ℝ)) +
          ((1 : ℝ) : EReal))) = ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator {w : ℝ | w ≤ 1}) 0 ≠
        ⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
          (TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (w : EReal)) ((β : ℝ)⁻¹ • (0 : ℝ)) +
            ((1 : ℝ) : EReal)) := by
  have hconv : ConvexOn ℝ Set.univ (fun w : ℝ ↦ w) :=
    (LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ
  have hlhs : TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator {w : ℝ | w ≤ 1}) 0 =
      0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun w ↦ ?_) ?_
    · by_cases hw : w ≤ 1
      · simp [TauCeti.erealIndicator_of_mem (show w ∈ {w : ℝ | w ≤ 1} from hw)]
      · simp [TauCeti.erealIndicator_of_notMem (show w ∉ {w : ℝ | w ≤ 1} from hw)]
    · simpa [TauCeti.erealIndicator_of_mem (show (0 : ℝ) ∈ {w : ℝ | w ≤ 1} by norm_num)] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator {w : ℝ | w ≤ 1}) 0 0
  have hconj0 : TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (w : EReal)) 0 = ⊤ :=
    top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ by
      simpa [← EReal.coe_neg] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun w ↦ (w : EReal)) (-r) 0)
  have hrhs : (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) * (TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun w ↦ (w : EReal)) ((β : ℝ)⁻¹ • (0 : ℝ)) + ((1 : ℝ) : EReal))) = ⊤ :=
    top_le_iff.1 (le_iInf fun ⟨_, hb⟩ ↦ by
      rw [smul_zero, hconj0, EReal.top_add_coe, EReal.coe_mul_top_of_pos hb])
  refine ⟨hconv, continuous_id, ⟨0, zero_lt_one⟩, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; exact EReal.zero_ne_top

end SublevelSupportDuality

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section FinTwoWitness

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` witness** exhibiting sublevel-perspective conjugate
duality (`f(w) = ‖w‖ ^ 2 / 2`, `α = 1 / 2`, `z = (3, 4)`) and the max-at-endpoints bound on
`1 ≤ 2 ≤ 5`. -/
theorem exists_sublevel_perspective_fin_two_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f ∧ Continuous f ∧ BddBelow (Set.range f) ∧ f 0 < (2⁻¹ : ℝ) ∧
        z ≠ 0 ∧
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (TauCeti.erealIndicator {w | f w ≤ (2⁻¹ : ℝ)}) z = (5 : EReal) ∧
        (⨅ β : {β : ℝ // 0 < β}, ((β : ℝ) : EReal) *
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun w ↦ (f w : EReal)) ((β : ℝ)⁻¹ • z) + ((2⁻¹ : ℝ) : EReal))) = (5 : EReal) ∧
        sublevelPerspective f (2⁻¹ : ℝ) z 2 ≤
          max (sublevelPerspective f (2⁻¹ : ℝ) z 1) (sublevelPerspective f (2⁻¹ : ℝ) z 5) := by
  let E := EuclideanSpace ℝ (Fin 2); let f : E → ℝ := fun w ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [f, smul_eq_mul]
    have h1 := (norm_add_le (a • x) (b • y)).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * ‖x‖ + b * ‖y‖) ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, one_mul] at hid; nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]⟩
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩
  let z : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 4]
  have hz_norm : ‖z‖ = 5 := by
    have hsq : ‖z‖ = √((3 : ℝ) ^ 2 + 4 ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [z, Fin.sum_univ_two]
    rw [hsq, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hind_val : TauCeti.fenchelConjugate (innerₗ E)
      (TauCeti.erealIndicator {w | f w ≤ (2⁻¹ : ℝ)}) z = (5 : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun w ↦ ?_) ?_
    · by_cases hw : w ∈ {w : E | f w ≤ (2⁻¹ : ℝ)}
      · rw [TauCeti.erealIndicator_of_mem hw, sub_zero, innerₗ_apply_apply]
        change (⟪w, z⟫_ℝ : EReal) ≤ ((5 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]
        have hwnorm_sq : ‖w‖ ^ 2 ≤ 1 := by have h1 : (2⁻¹ : ℝ) * ‖w‖ ^ 2 ≤ 2⁻¹ := hw; linarith
        have hwnorm : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
        exact (real_inner_le_norm w z).trans (by nlinarith [hz_norm])
      · rw [TauCeti.erealIndicator_of_notMem hw, EReal.sub_top]; exact bot_le
    · have hw5 := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (TauCeti.erealIndicator {w : E | f w ≤ (2⁻¹ : ℝ)}) ((5⁻¹ : ℝ) • z) z
      have hmem : (5⁻¹ : ℝ) • z ∈ {w : E | f w ≤ (2⁻¹ : ℝ)} := by
        simp only [Set.mem_ofPred_eq, f, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5⁻¹), hz_norm]; norm_num
      rwa [TauCeti.erealIndicator_of_mem hmem, sub_zero, innerₗ_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hz_norm, show (5⁻¹ * 5 ^ 2 : ℝ) = 5 by norm_num] at hw5
  exact ⟨f, z, hf_conv, continuous_const.mul (continuous_norm.pow 2), hf_bdd,
    by simp [f], norm_ne_zero_iff.1 (by rw [hz_norm]; norm_num), hind_val,
    (fenchelConjugate_erealIndicator_sublevel hf_conv ⟨0, by simp [f]⟩ z
      (.inr hf_bdd)).symm.trans hind_val,
    sublevelPerspective_le_max f (2⁻¹ : ℝ) z (β₁ := 1) (β := 2) (β₂ := 5)
      (by norm_num) (by norm_num)⟩

end FinTwoWitness

end Convex

end
