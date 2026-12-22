/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.ConvergenceFrame
public import PaperLib.Order.Frame.Point
public import PaperLib.Topology.UniformSpace.LimitModification

import Mathlib.Topology.MetricSpace.Basic

/-!
# Point Spaces of Convergence Frames and the Powerset Adjunction

This module develops the points functor `pt` on convergence frames (`Order.ConvergenceFrame.Point`,
`Order.ConvergenceFrame.circFilter`, `Order.ConvergenceFrame.ptLimit`,
`Order.ConvergenceFrame.ptMap`), the powerset convergence frame functor `P`
(`Order.ConvergenceFrame.preimageFrameHom`, `Order.ConvergenceFrame.powersetFrame`), the adjunction
`P ⊣ pt` between Kent convergence spaces and the dual category of convergence frames
(`Order.ConvergenceFrame.powersetHomEquivContinuous`), the unit convergence isomorphism
`pt (P X) ≅ X` (`Order.ConvergenceFrame.ptPowersetEquiv`,
`Order.ConvergenceFrame.isInitial_ptPowersetEquiv`), and a separation witness on
`TopologicalSpace.Opens ℝ`.

## Main definitions

- `Order.ConvergenceFrame.Point`: points of a convergence frame `C`, consisting of locale points
  `φ : Locale.PT L` satisfying the centeredness condition
  `φ (C.lim (Order.ProperPFilter.ofFrameHom φ))`.
- `Order.ConvergenceFrame.circFilter`: dual proper filter `F^∘` on `L` associated to a proper
  filter `F` on `Point C`.
- `Order.ConvergenceFrame.ptLimit`: Kent convergence limit operator on `Point C`.
- `Order.ConvergenceFrame.ptMap`: contravariant action of a continuous frame homomorphism on
  points.
- `Order.ConvergenceFrame.preimageFrameHom`, `Order.ConvergenceFrame.powersetFrame`: preimage
  frame homomorphism and the powerset convergence frame functor `P` on preconvergence spaces.
- `Order.ConvergenceFrame.powersetHomEquivContinuous`: natural bijection between continuous frame
  homomorphisms `C → P(X)` and continuous maps `X → pt(C)`.
- `Order.ConvergenceFrame.ptPowersetEquiv`: canonical bijection `pt (P X) ≃ X` for a Kent
  convergence space `(X, L_X)`.

## Main results

- `Order.ConvergenceFrame.isKentSpace_ptLimit`: `(Point C, C.ptLimit)` is always a Kent
  convergence space.
- `Order.ConvergenceFrame.isContinuous_ptMap`, `Order.ConvergenceFrame.ptMap_id`,
  `Order.ConvergenceFrame.ptMap_comp`: functoriality and convergence continuity of `ptMap`.
- `Order.ConvergenceFrame.isDoubleStarRegular_powersetFrame`,
  `Order.ConvergenceFrame.isCentered_powersetFrame_iff`,
  `Order.ConvergenceFrame.isClosed_powersetFrame_iff`,
  `Order.ConvergenceFrame.isContinuous_powersetFrame_iff`: structural properties of
  `powersetFrame`.
- `Order.ConvergenceFrame.isInitial_ptPowersetEquiv`,
  `Order.ConvergenceFrame.isInitial_ptPowersetEquiv_symm`: `ptPowersetEquiv` is an initial
  convergence isomorphism `pt (P X) ≅ X` in Kent convergence spaces.
- `Order.ConvergenceFrame.exists_localePoint_notMem_point_opens_real`: separation witness showing
  that `Locale.localePointOfSpacePoint ℝ 0` need not lie in `Point`.

## References

- Jean Goubault-Larrecq and Frédéric Mynard, *Convergence without points*, arXiv:1807.03226 (2018).
- D. C. Kent, *Convergence functions and their related topologies*, Fundamenta Mathematicae
  **54** (1964), 125–133, `doi:10.4064/fm-54-2-125-133`.
* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Order.ConvergenceFrame

section Points

variable {L : Type u} [Order.Frame L]

/-- A point of a convergence frame `C` is a locale point `φ : Locale.PT L` satisfying the
centeredness condition `φ (C.lim (Order.ProperPFilter.ofFrameHom φ))`. -/
@[expose] def Point (C : ConvergenceFrame L) : Type u :=
  {φ : Locale.PT L // φ (C.lim (Order.ProperPFilter.ofFrameHom φ))}

/-- Two points of `C` coincide iff their underlying frame homomorphisms agree on all `l : L`. -/
@[ext] lemma Point.ext {C : ConvergenceFrame L} {φ₁ φ₂ : Point C}
    (h : ∀ l : L, φ₁.val l ↔ φ₂.val l) : φ₁ = φ₂ :=
  Subtype.ext (FrameHom.ext fun l ↦ propext (h l))

/-- Dual filter `F^∘ = {l : L | {φ : Point C | φ.1 l} ∈ F}` on `L` associated to a proper filter
`F` on `Point C`. -/
@[expose] def circFilter (C : ConvergenceFrame L) (F : Filter (Point C)) (hF : F.NeBot) :
    Order.ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {l : Lᵒᵈ | {φ : Point C | φ.val (OrderDual.ofDual l)} ∈ F}
          lower' := fun _ _ h hx ↦ Filter.mem_of_superset hx fun φ hφ ↦
            (OrderHomClass.mono φ.val h : _ → _) hφ
          nonempty' := ⟨OrderDual.toDual ⊤, by
            have huniv : {φ : Point C | φ.val ⊤} = Set.univ := by
              ext φ
              simp [TopHomClass.map_top]
            change {φ : Point C | φ.val ⊤} ∈ F
            rw [huniv]
            exact Filter.univ_mem⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              have hinter : {φ : Point C | φ.val (OrderDual.ofDual a ⊓ OrderDual.ofDual b)} =
                  {φ : Point C | φ.val (OrderDual.ofDual a)} ∩
                    {φ : Point C | φ.val (OrderDual.ofDual b)} := by
                ext φ
                change φ.val (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ↔
                  φ.val (OrderDual.ofDual a) ∧ φ.val (OrderDual.ofDual b)
                rw [InfHomClass.map_inf]
                rfl
              change {φ : Point C | φ.val (OrderDual.ofDual a ⊓ OrderDual.ofDual b)} ∈ F
              rw [hinter]
              exact Filter.inter_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    have hempty : {φ : Point C | φ.val ⊥} = ∅ := by
      ext φ
      change φ.val ⊥ ↔ False
      rw [BotHomClass.map_bot]
      rfl
    change {φ : Point C | φ.val ⊥} ∈ F at h
    rw [hempty] at h
    exact hF.ne (Filter.empty_mem_iff_bot.mp h)

/-- Membership characterization for `ConvergenceFrame.circFilter`. -/
@[simp, grind =] lemma mem_circFilter_iff (C : ConvergenceFrame L) (F : Filter (Point C))
    (hF : F.NeBot) (l : L) : l ∈ C.circFilter F hF ↔ {φ : Point C | φ.val l} ∈ F := Iff.rfl

/-- `circFilter` of a principal ultrafilter `pure φ` equals `Order.ProperPFilter.ofFrameHom φ.1`. -/
lemma circFilter_pure (C : ConvergenceFrame L) (φ : Point C) :
    C.circFilter (pure φ) Filter.pure_neBot = Order.ProperPFilter.ofFrameHom φ.val := by
  ext l
  simp [mem_circFilter_iff, Order.ProperPFilter.mem_ofFrameHom_iff]

/-- Filter limit operator on `Point C`: `φ ∈ C.ptLimit F` iff `φ.1 (C.lim (C.circFilter F hF))`
for every properness proof `hF : F.NeBot`. -/
@[expose] def ptLimit (C : ConvergenceFrame L) (F : Filter (Point C)) : Set (Point C) :=
  {φ : Point C | ∀ hF : F.NeBot, φ.val (C.lim (C.circFilter F hF))}

/-- Definitional unfolding of `ConvergenceFrame.ptLimit`. -/
lemma ptLimit_def (C : ConvergenceFrame L) (F : Filter (Point C)) :
    C.ptLimit F = {φ : Point C | ∀ hF : F.NeBot, φ.val (C.lim (C.circFilter F hF))} := rfl

/-- Membership characterization for `ConvergenceFrame.ptLimit`. -/
lemma mem_ptLimit_iff (C : ConvergenceFrame L) (F : Filter (Point C)) (φ : Point C) :
    φ ∈ C.ptLimit F ↔ ∀ hF : F.NeBot, φ.val (C.lim (C.circFilter F hF)) := Iff.rfl

/-- Membership characterization for `ConvergenceFrame.ptLimit` when `F.NeBot` is known. -/
lemma mem_ptLimit_iff_of_neBot (C : ConvergenceFrame L) {F : Filter (Point C)}
    (hF : F.NeBot) {φ : Point C} :
    φ ∈ C.ptLimit F ↔ φ.val (C.lim (C.circFilter F hF)) := ⟨fun h ↦ h hF, fun h _ ↦ h⟩

/-- The points convergence operator `C.ptLimit` is always a Kent convergence space. -/
theorem isKentSpace_ptLimit (C : ConvergenceFrame L) :
    FilterConvergence.IsKentSpace C.ptLimit := by
  rw [FilterConvergence.isKentSpace_iff, FilterConvergence.isPreconvergence_iff,
    FilterConvergence.isCentered_iff]
  refine ⟨fun F G hFG φ hφ hF ↦ ?_, fun φ _ ↦ ?_⟩
  · have hG : G.NeBot := hF.mono hFG
    have hcirc : C.circFilter G hG ≤ C.circFilter F hF := fun _ hl ↦ hFG hl
    exact OrderHomClass.mono φ.val (C.lim_mono hcirc) (hφ hG)
  · rw [circFilter_pure]
    exact φ.property

end Points

section PtMap

variable {L₁ : Type u} {L₂ : Type v} {L₃ : Type w}
variable [Order.Frame L₁] [Order.Frame L₂] [Order.Frame L₃]

/-- Contravariant action `ptMap φ : Point C₂ → Point C₁` of a continuous frame homomorphism
`φ : ContinuousHom C₁ C₂`. -/
@[expose] def ptMap {C₁ : ConvergenceFrame L₁} {C₂ : ConvergenceFrame L₂}
    (φ : ContinuousHom C₁ C₂) (ψ : Point C₂) : Point C₁ :=
  ⟨ψ.val.comp φ.toFrameHom, by
    have hcont := φ.continuous (Order.ProperPFilter.ofFrameHom ψ.val)
    rw [Order.ProperPFilter.ofFrameHom_comp ψ.val φ.toFrameHom, FrameHom.comp_apply]
    exact OrderHomClass.mono ψ.val hcont ψ.property⟩

/-- Evaluation formula for `ptMap`. -/
@[simp] lemma ptMap_apply_coe {C₁ : ConvergenceFrame L₁} {C₂ : ConvergenceFrame L₂}
    (φ : ContinuousHom C₁ C₂) (ψ : Point C₂) (l : L₁) : (ptMap φ ψ).val l = ψ.val (φ l) := rfl

/-- `ptMap φ` is convergence-continuous from `C₂.ptLimit` to `C₁.ptLimit`. -/
theorem isContinuous_ptMap {C₁ : ConvergenceFrame L₁} {C₂ : ConvergenceFrame L₂}
    (φ : ContinuousHom C₁ C₂) :
    FilterConvergence.IsContinuous C₂.ptLimit C₁.ptLimit (ptMap φ) := by
  rw [FilterConvergence.isContinuous_iff]
  intro F ψ hψ hmap
  have hF : F.NeBot := hmap.of_map
  have hcirc : (C₂.circFilter F hF).comap φ.toFrameHom =
      C₁.circFilter (Filter.map (ptMap φ) F) hmap := by
    ext l
    simp only [Order.ProperPFilter.mem_comap_iff, mem_circFilter_iff, Filter.mem_map]
    rfl
  have hcont := φ.continuous (C₂.circFilter F hF)
  rw [hcirc] at hcont
  exact OrderHomClass.mono ψ.val hcont (hψ hF)

/-- `ptMap` sends `ContinuousHom.id` to `id`. -/
lemma ptMap_id (C : ConvergenceFrame L₁) : ptMap (ContinuousHom.id C) = id := by
  funext ψ; ext l; rfl

/-- `ptMap` is contravariantly functorial on `ContinuousHom.comp`. -/
lemma ptMap_comp {C₁ : ConvergenceFrame L₁} {C₂ : ConvergenceFrame L₂} {C₃ : ConvergenceFrame L₃}
    (ψ : ContinuousHom C₂ C₃) (φ : ContinuousHom C₁ C₂) :
    ptMap (ψ.comp φ) = ptMap φ ∘ ptMap ψ := by
  funext ξ; ext l; rfl

end PtMap

section PowersetAndAdjunction

/-- Preimage along `f : X → Y` as a frame homomorphism `FrameHom (Set Y) (Set X)`. -/
@[expose] def preimageFrameHom {X : Type u} {Y : Type v} (f : X → Y) :
    FrameHom (Set Y) (Set X) where
  toFun s := f ⁻¹' s
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by ext x; simp

/-- Evaluation of `preimageFrameHom`. -/
@[simp] lemma preimageFrameHom_apply {X : Type u} {Y : Type v} (f : X → Y) (s : Set Y) :
    preimageFrameHom f s = f ⁻¹' s := rfl

/-- `preimageFrameHom id` is the identity frame homomorphism. -/
@[simp] lemma preimageFrameHom_id (X : Type u) :
    preimageFrameHom (id : X → X) = FrameHom.id (Set X) := rfl

/-- `preimageFrameHom` reverses function composition. -/
@[simp] lemma preimageFrameHom_comp {X : Type u} {Y : Type v} {Z : Type w}
    (g : Y → Z) (f : X → Y) :
    preimageFrameHom (g ∘ f) = (preimageFrameHom f).comp (preimageFrameHom g) := rfl

/-- Powerset convergence frame `P(X, L_X)` on `Set X` induced by a preconvergence `L_X`. -/
@[expose] def powersetFrame {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) : ConvergenceFrame (Set X) where
  lim F := L_X F.toFilter
  monotone_lim _ _ hFG := hL (Order.ProperPFilter.toFilter_le_iff.mp hFG)

/-- Evaluation formula for `(powersetFrame hL).lim`. -/
@[simp, grind =] lemma powersetFrame_lim {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) (F : Order.ProperPFilter (Set X)) :
    (powersetFrame hL).lim F = L_X F.toFilter := rfl

/-- Every powerset convergence frame `powersetFrame hL` is `**`-regular. -/
lemma isDoubleStarRegular_powersetFrame {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) : (powersetFrame hL).IsDoubleStarRegular :=
  isDoubleStarRegular_of_completeBooleanAlgebra (powersetFrame hL)

/-- `powersetFrame hL` is centered iff `L_X` is centered. -/
lemma isCentered_powersetFrame_iff {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) :
    (powersetFrame hL).IsCentered ↔ FilterConvergence.IsCentered L_X := by
  rw [isCentered_iff, FilterConvergence.isCentered_iff]
  refine ⟨fun h x ↦ ?_, fun h A x hxA ↦ ?_⟩
  · have hx : x ∈ (powersetFrame hL).adhElem ({x} : Set X) := h {x} (Set.mem_singleton x)
    rw [adhElem_eq_adhFilter _ (Set.singleton_nonempty x).ne_empty, adhFilter_eq_iSup_le] at hx
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨G, hpri, hxG⟩
    have hsing : ({x} : Set X) ∈ G := Order.ProperPFilter.principal_le_iff.mp hpri
    have hle : pure x ≤ G.toFilter := fun s hs ↦ by
      obtain ⟨y, hyx, hys⟩ := Set.ne_empty_iff_nonempty.mp (G.ne_bot_of_mem (G.inf_mem hsing hs))
      rw [Filter.mem_pure]
      exact (Set.mem_singleton_iff.mp hyx) ▸ hys
    exact hL hle hxG
  · rw [adhElem_def, adhSet_def]
    let P := Order.ProperPFilter.ofFilter (pure x)
    have hmesh : P.MeshSet {B : Set X | A ⊆ B} := fun s hs B hAB ↦ by
      rw [Order.ProperPFilter.mem_ofFilter_iff, Filter.mem_pure] at hs
      exact Set.ne_empty_iff_nonempty.mpr ⟨x, hs, hAB hxA⟩
    have hlim : x ∈ (powersetFrame hL).lim P := by
      rw [powersetFrame_lim, Order.ProperPFilter.toFilter_ofFilter]
      exact h x
    exact Set.mem_iUnion₂.mpr ⟨P, hmesh, hlim⟩

/-- A subset `A : Set X` is closed in `powersetFrame hL` iff `L_X F ⊆ A` for every `NeBot` filter
`F` containing `A`. -/
lemma isClosed_powersetFrame_iff {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) (A : Set X) :
    (powersetFrame hL).IsClosed A ↔ ∀ F : Filter X, F.NeBot → A ∈ F → L_X F ⊆ A := by
  rw [isClosed_iff]
  refine ⟨fun h F hF hAF ↦ ?_, fun h F hAF ↦ ?_⟩
  · simpa using h (Order.ProperPFilter.ofFilter F) (by simpa using hAF)
  · exact h F.toFilter F.toFilter_neBot (Order.ProperPFilter.mem_toFilter_iff.mpr hAF)

/-- For a preconvergence `L_X` and a Kent space `L_Y`, continuity of `preimageFrameHom f` from
`powersetFrame hY.1` to `powersetFrame hX` matches `FilterConvergence.IsContinuous L_X L_Y f`. -/
theorem isContinuous_powersetFrame_iff {X : Type u} {Y : Type v} {L_X : Filter X → Set X}
    {L_Y : Filter Y → Set Y} (hX : FilterConvergence.IsPreconvergence L_X)
    (hY : FilterConvergence.IsKentSpace L_Y) (f : X → Y) :
    (powersetFrame hY.1).IsContinuous (powersetFrame hX) (preimageFrameHom f) ↔
      FilterConvergence.IsContinuous L_X L_Y f := by
  rw [isContinuous_iff, FilterConvergence.isContinuous_iff]
  refine ⟨fun h F x hx ↦ ?_, fun h F x hx ↦ ?_⟩
  · by_cases hF : F.NeBot
    · have hcomap : (Order.ProperPFilter.ofFilter F).comap (preimageFrameHom f) =
          @Order.ProperPFilter.ofFilter Y (Filter.map f F) (hF.map f) := by ext s; rfl
      have hsub := h (Order.ProperPFilter.ofFilter F)
      rw [powersetFrame_lim, powersetFrame_lim, Order.ProperPFilter.toFilter_ofFilter,
        preimageFrameHom_apply, hcomap, Order.ProperPFilter.toFilter_ofFilter] at hsub
      exact hsub hx
    · rw [Filter.not_neBot.mp hF, Filter.map_bot, hY.apply_bot]
      trivial
  · have hcomap : (F.comap (preimageFrameHom f)).toFilter = Filter.map f F.toFilter := by
      ext s; rfl
    rw [powersetFrame_lim, preimageFrameHom_apply, hcomap]
    exact h hx

private lemma prop_sSup_image_iff {α : Type*} {P : α → Prop} {S : Set α} :
    sSup (P '' S) ↔ ∃ a ∈ S, P a := by
  simp only [sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]

private lemma set_mem_sSup_iff {α : Type*} {x : α} {S : Set (Set α)} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s := by
  rw [Set.sSup_eq_sUnion, Set.mem_sUnion]

/-- `P ⊣ pt` adjunction between Kent convergence spaces and convergence frames: for any Kent
space `(X, L_X)` and convergence frame `(L, C)`, continuous frame homomorphisms `C → P(X)`
correspond bijectively to continuous maps `X → pt(C)`. -/
@[expose] def powersetHomEquivContinuous {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Frame L]
    (C : ConvergenceFrame L) :
    ContinuousHom C (powersetFrame hX.1) ≃
      {f : X → Point C // FilterConvergence.IsContinuous L_X C.ptLimit f} where
  toFun φ :=
    ⟨fun x ↦
      let ψ : Locale.PT L :=
        { toFun l := x ∈ φ l
          map_inf' a b := propext (by simp [InfHomClass.map_inf])
          map_top' := propext (by simp [TopHomClass.map_top])
          map_sSup' S := propext (by
            simp only [sSupHomClass.map_sSup, set_mem_sSup_iff, Set.mem_image,
              exists_exists_and_eq_and, prop_sSup_image_iff]) }
      ⟨ψ, by
        let P := Order.ProperPFilter.ofFilter (pure x)
        have hcomap : P.comap φ.toFrameHom = Order.ProperPFilter.ofFrameHom ψ := by ext l; rfl
        rw [← hcomap]
        exact φ.continuous P (hX.isCentered x)⟩, fun F x hx hmap ↦ by
      let P := @Order.ProperPFilter.ofFilter X F hmap.of_map
      have hcomap : P.comap φ.toFrameHom = C.circFilter (Filter.map _ F) hmap := by ext l; rfl
      have hcont := φ.continuous P
      rw [powersetFrame_lim, Order.ProperPFilter.toFilter_ofFilter, hcomap] at hcont
      exact hcont hx⟩
  invFun f :=
    let ψ : FrameHom L (Set X) :=
      { toFun l := {x : X | (f.val x).val l}
        map_inf' a b := by ext x; simp [InfHomClass.map_inf]
        map_top' := by ext x; simp [TopHomClass.map_top]
        map_sSup' S := by
          ext x
          simp only [sSupHomClass.map_sSup, set_mem_sSup_iff, Set.mem_image,
            exists_exists_and_eq_and, Set.mem_ofPred_eq, prop_sSup_image_iff] }
    ⟨ψ, fun G x hx ↦ by
      have hmap : (Filter.map f.val G.toFilter).NeBot := G.toFilter_neBot.map f.val
      have hcirc : G.comap ψ = C.circFilter (Filter.map f.val G.toFilter) hmap := by ext l; rfl
      have hcont := f.property hx hmap
      rw [← hcirc] at hcont
      exact hcont⟩
  left_inv φ := by ext l x; rfl
  right_inv f := Subtype.ext <| funext fun x ↦ Point.ext fun l ↦ Iff.rfl

/-- Forward evaluation of `powersetHomEquivContinuous`. -/
@[simp] lemma powersetHomEquivContinuous_apply {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Frame L]
    (C : ConvergenceFrame L) (φ : ContinuousHom C (powersetFrame hX.1)) (x : X) (l : L) :
    ((powersetHomEquivContinuous hX C φ).val x).val l ↔ x ∈ φ l := Iff.rfl

/-- Inverse evaluation of `powersetHomEquivContinuous`. -/
@[simp] lemma powersetHomEquivContinuous_symm_apply {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Frame L]
    (C : ConvergenceFrame L)
    (f : {f : X → Point C // FilterConvergence.IsContinuous L_X C.ptLimit f}) (l : L) :
    ((powersetHomEquivContinuous hX C).symm f) l = {x : X | (f.val x).val l} := rfl

/-- Every locale point of `Set X` holds at some singleton `{x}`. -/
lemma exists_singleton_of_frameHom {X : Type u} (φ : Locale.PT (Set X)) : ∃ x : X, φ {x} := by
  have huniv : (Set.univ : Set X) = ⨆ x : X, ({x} : Set X) := by ext y; simp
  have htop : φ (⨆ x : X, ({x} : Set X)) := by
    rw [← huniv]
    change φ ⊤
    rw [TopHomClass.map_top]
    trivial
  rw [map_iSup, iSup_Prop_eq] at htop
  exact htop

/-- At most one singleton `{x}` can satisfy a locale point `φ : Locale.PT (Set X)`. -/
lemma singleton_unique_of_frameHom {X : Type u} (φ : Locale.PT (Set X))
    {x y : X} (hx : φ {x}) (hy : φ {y}) : x = y := by
  by_contra hne
  have hdisj : ({x} : Set X) ⊓ ({y} : Set X) = ⊥ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl rfl
    exact hne rfl
  have hbot : φ ⊥ := by rw [← hdisj, InfHomClass.map_inf]; exact ⟨hx, hy⟩
  rw [BotHomClass.map_bot] at hbot
  exact hbot

/-- Canonical bijection `pt (P X) ≃ X` for any Kent convergence space `(X, L_X)`. -/
@[expose] noncomputable def ptPowersetEquiv {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) : Point (powersetFrame hX.1) ≃ X where
  toFun φ := Classical.choose (exists_singleton_of_frameHom φ.val)
  invFun x :=
    let ψ : Locale.PT (Set X) :=
      { toFun A := x ∈ A
        map_inf' _ _ := rfl
        map_top' := rfl
        map_sSup' S := propext (by simp only [set_mem_sSup_iff, prop_sSup_image_iff]) }
    ⟨ψ, by
      have hfilter : (Order.ProperPFilter.ofFrameHom ψ).toFilter = pure x := by ext A; rfl
      change x ∈ (powersetFrame hX.1).lim (Order.ProperPFilter.ofFrameHom ψ)
      rw [powersetFrame_lim, hfilter]
      exact hX.isCentered x⟩
  left_inv φ := by
    refine Point.ext fun A ↦ ?_
    have hex := exists_singleton_of_frameHom φ.val
    let x₀ := Classical.choose hex
    have hx₀ : φ.val {x₀} := Classical.choose_spec hex
    refine ⟨fun hx₀A ↦ ?_, fun hφA ↦ ?_⟩
    · exact OrderHomClass.mono φ.val (Set.singleton_subset_iff.mpr hx₀A) hx₀
    · have hA : A = ⨆ a ∈ A, ({a} : Set X) := by ext y; simp
      rw [hA, map_iSup, iSup_Prop_eq] at hφA
      rcases hφA with ⟨a, ha⟩
      rw [map_iSup, iSup_Prop_eq] at ha
      change x₀ ∈ A
      exact singleton_unique_of_frameHom φ.val ha.2 hx₀ ▸ ha.1
  right_inv x :=
    singleton_unique_of_frameHom _
      (Classical.choose_spec (exists_singleton_of_frameHom _)) (Set.mem_singleton x)

/-- Membership in a point `φ : Point (powersetFrame hX.1)` reduces to membership of
`ptPowersetEquiv hX φ`. -/
lemma mem_iff_ptPowersetEquiv {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) (φ : Point (powersetFrame hX.1)) (A : Set X) :
    φ.val A ↔ ptPowersetEquiv hX φ ∈ A := by
  have hsymm : (ptPowersetEquiv hX).symm (ptPowersetEquiv hX φ) = φ :=
    (ptPowersetEquiv hX).left_inv φ
  conv_lhs => rw [← hsymm]
  rfl

/-- Evaluation of `(ptPowersetEquiv hX).symm`. -/
@[simp] lemma ptPowersetEquiv_symm_apply_coe {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) (x : X) (A : Set X) :
    ((ptPowersetEquiv hX).symm x).val A ↔ x ∈ A := Iff.rfl

/-- `ptPowersetEquiv hX` is initial (hence a convergence isomorphism `pt (P X) ≅ X` in `Kent`). -/
theorem isInitial_ptPowersetEquiv {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    FilterConvergence.IsInitial (powersetFrame hX.1).ptLimit L_X (ptPowersetEquiv hX) := by
  rw [FilterConvergence.isInitial_iff]
  intro F φ
  by_cases hF : F.NeBot
  · have hcirc : ((powersetFrame hX.1).circFilter F hF).toFilter =
        Filter.map (ptPowersetEquiv hX) F := by
      ext A
      simp only [Order.ProperPFilter.mem_toFilter_iff, mem_circFilter_iff, Filter.mem_map]
      have hset : {ψ : Point (powersetFrame hX.1) | ψ.val A} = ptPowersetEquiv hX ⁻¹' A := by
        ext ψ; exact mem_iff_ptPowersetEquiv hX ψ A
      rw [hset]
    rw [mem_ptLimit_iff_of_neBot (powersetFrame hX.1) hF, mem_iff_ptPowersetEquiv hX,
      powersetFrame_lim, hcirc]
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    refine iff_of_true (fun hne ↦ absurd rfl hne.ne) ?_
    rw [Filter.map_bot, hX.apply_bot]
    trivial

/-- The inverse `(ptPowersetEquiv hX).symm` is also initial in `Kent`. -/
lemma isInitial_ptPowersetEquiv_symm {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    FilterConvergence.IsInitial L_X (powersetFrame hX.1).ptLimit (ptPowersetEquiv hX).symm := by
  rw [FilterConvergence.isInitial_iff]
  intro F x
  have hinit := FilterConvergence.isInitial_iff.mp (isInitial_ptPowersetEquiv hX)
    (F := Filter.map (ptPowersetEquiv hX).symm F) (x := (ptPowersetEquiv hX).symm x)
  rw [Filter.map_map, Equiv.self_comp_symm, Filter.map_id, Equiv.apply_symm_apply] at hinit
  exact hinit.symm

end PowersetAndAdjunction

section SeparationWitness

/-- Separation witness on `TopologicalSpace.Opens ℝ`: `maximalTopFrame (Opens ℝ)` is centered,
yet the locale point `Locale.localePointOfSpacePoint ℝ 0` does not lie in `Point`. -/
theorem exists_localePoint_notMem_point_opens_real :
    ∃ C : ConvergenceFrame (TopologicalSpace.Opens ℝ),
      C.IsCentered ∧ ¬ ∃ p : C.Point, p.val = Locale.localePointOfSpacePoint ℝ (0 : ℝ) := by
  let C := maximalTopFrame (TopologicalSpace.Opens ℝ)
  refine ⟨C, isCentered_maximalTopFrame (TopologicalSpace.Opens ℝ), fun ⟨p, hp⟩ ↦ ?_⟩
  let φ₀ := Locale.localePointOfSpacePoint ℝ (0 : ℝ)
  have hφ₀ : φ₀ (C.lim (Order.ProperPFilter.ofFrameHom φ₀)) := by
    have h := p.property
    rwa [hp] at h
  -- Step 1: Construct an open ray `(0, ∞)` meshing with the neighborhood filter of `0`.
  let U₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩
  have hU₀ : U₀ ≠ ⊥ := fun h ↦ by
    have h1 : (1 : ℝ) ∈ U₀ := by norm_num [U₀]
    rw [h] at h1
    exact h1
  let F₀ := Order.ProperPFilter.ofFrameHom φ₀
  let P₀ := Order.ProperPFilter.principal U₀ hU₀
  have hmesh : F₀.Mesh P₀ := by
    intro V hV W hW hbot
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen 0 hV
    have hball_pt : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hpt : ε / 2 ∈ V ⊓ W :=
      ⟨hball hball_pt, Order.ProperPFilter.mem_principal.mp hW (half_pos hε)⟩
    rw [hbot] at hpt
    exact hpt
  -- Step 2: Since `F₀` meshes with `P₀` without containing `U₀`, `F₀` is not maximal.
  have hnotmax : ¬ F₀.IsMaximal := fun hmax ↦ by
    have heq : F₀ = Order.ProperPFilter.supOfMesh hmesh :=
      hmax _ (Order.ProperPFilter.le_supOfMesh_left hmesh)
    have hmem : U₀ ∈ Order.ProperPFilter.supOfMesh hmesh :=
      Order.ProperPFilter.le_supOfMesh_right hmesh (Order.ProperPFilter.mem_principal.mpr le_rfl)
    rw [← heq, Order.ProperPFilter.mem_ofFrameHom_iff] at hmem
    exact (lt_irrefl (0 : ℝ)) hmem
  have hlim_bot : C.lim F₀ = ⊥ := by classical exact ite_eq_right hnotmax
  rw [hlim_bot, BotHomClass.map_bot] at hφ₀
  exact hφ₀

end SeparationWitness

end Order.ConvergenceFrame

end
