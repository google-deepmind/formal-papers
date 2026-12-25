module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Planar Schoenflies Extensions and Disk Crosscut Isotopy

This module develops boundary-prescribed two-dimensional Schoenflies extensions and disk-crosscut
isotopy relative to the boundary in `ℂ`:

1. **Closed-cover gluing and boundary-prescribed 2D Schoenflies on the closed disk**:
   - `TauCeti.homeomorphUnionOfClosed`, `TauCeti.coe_homeomorphUnionOfClosed_left`, and
     `TauCeti.coe_homeomorphUnionOfClosed_right`: gluing two homeomorphisms along closed subsets.
   - `TauCeti.exists_homeomorph_complex_filledHull_of_boundary` and
     `TauCeti.exists_homeomorph_closedBall_filledHull_of_boundary`: any boundary homeomorphism
     `ψ : Metric.sphere (0 : ℂ) 1 ≃ₜ C` onto a planar Jordan curve `C ⊆ ℂ` extends to a global
     self-homeomorphism of `ℂ` and to a closed-disk homeomorphism
     `Metric.closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull C`.
   - `TauCeti.exists_homeomorph_filledHull_of_boundary`: any boundary homeomorphism `C₁ ≃ₜ C₂`
     between planar Jordan curves extends to `filledHull C₁ ≃ₜ filledHull C₂`.
   - `TauCeti.unitSquareHomeomorphClosedBall`, `TauCeti.unitSquareBoundary`, and
     `TauCeti.exists_homeomorph_unitSquare_filledHull_of_fourArcs`: canonical radial
     identification of the unit square `I × I` with `Metric.closedBall (0 : ℂ) 1` and
     boundary-prescribed Schoenflies extension for four-arc topological quadrilaterals.

2. **Disk crosscut splitting and ambient isotopy relative to the boundary**:
   - `TauCeti.IsThetaTriad.filledHull_inter_filledHull_of_crosscut`,
     `TauCeti.exists_jordan_arcs_of_ne`, `TauCeti.exists_sphere_arcs_of_ne`,
     `TauCeti.exists_closedBall_crosscut_splitting`,
     `TauCeti.exists_homeomorph_closedBall_crosscut_rel_boundary`, and
     `TauCeti.exists_ambientIsotopy_closedBall_crosscut_rel_boundary`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace TauCeti

/-! ### 1. Closed-Cover Gluing and Boundary-Prescribed 2D Schoenflies -/

section ClosedGluing

/-- Glue two homeomorphisms `e₁ : A₁ ≃ₜ B₁` and `e₂ : A₂ ≃ₜ B₂` between closed subsets that agree
on `A₁ ∩ A₂` and carry `A₁ \ A₂` into `B₁ \ B₂` and `A₂ \ A₁` into `B₂ \ B₁`. -/
noncomputable def homeomorphUnionOfClosed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hmem₁ : ∀ x (h₁ : x ∈ A₁), (e₁ ⟨x, h₁⟩ : Y) ∈ B₂ → x ∈ A₂)
    (hmem₂ : ∀ x (h₂ : x ∈ A₂), (e₂ ⟨x, h₂⟩ : Y) ∈ B₁ → x ∈ A₁) :
    ↥(A₁ ∪ A₂) ≃ₜ ↥(B₁ ∪ B₂) := by
  classical
  let toF : ↥(A₁ ∪ A₂) → ↥(B₁ ∪ B₂) := fun x ↦
    if h₁ : x.val ∈ A₁ then ⟨e₁ ⟨x.val, h₁⟩, Or.inl (e₁ ⟨x.val, h₁⟩).property⟩
    else ⟨e₂ ⟨x.val, x.property.resolve_left h₁⟩, Or.inr
        (e₂ ⟨x.val, x.property.resolve_left h₁⟩).property⟩
  let invF : ↥(B₁ ∪ B₂) → ↥(A₁ ∪ A₂) := fun y ↦
    if h₁ : y.val ∈ B₁ then ⟨e₁.symm ⟨y.val, h₁⟩, Or.inl (e₁.symm ⟨y.val, h₁⟩).property⟩
    else ⟨e₂.symm ⟨y.val, y.property.resolve_left h₁⟩, Or.inr
        (e₂.symm ⟨y.val, y.property.resolve_left h₁⟩).property⟩
  have hagree_inv : ∀ y (h₁ : y ∈ B₁) (h₂ : y ∈ B₂),
      (e₁.symm ⟨y, h₁⟩ : X) = (e₂.symm ⟨y, h₂⟩ : X) := by
    intro y h₁ h₂
    set x := e₁.symm ⟨y, h₁⟩
    have hxB₂ : (e₁ x : Y) ∈ B₂ := by
      have : e₁ x = ⟨y, h₁⟩ := e₁.apply_symm_apply ⟨y, h₁⟩
      rw [congrArg Subtype.val this]
      exact h₂
    have hxA₂ : (x : X) ∈ A₂ := hmem₁ x.val x.property hxB₂
    have he₂ : e₂ ⟨x.val, hxA₂⟩ = ⟨y, h₂⟩ := Subtype.ext <| by
      rw [← hagree x.val x.property hxA₂]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, h₁⟩)
    exact congrArg Subtype.val (e₂.eq_symm_apply.mpr he₂)
  have htoF_cont : Continuous toF := by
    let S₁ : Set ↥(A₁ ∪ A₂) := Subtype.val ⁻¹' A₁
    let S₂ : Set ↥(A₁ ∪ A₂) := Subtype.val ⁻¹' A₂
    have hS₁ : IsClosed S₁ := hA₁.preimage continuous_subtypeVal
    have hS₂ : IsClosed S₂ := hA₂.preimage continuous_subtypeVal
    have hcov : S₁ ∪ S₂ = univ := by
      ext ⟨x, hx⟩; simpa [S₁, S₂] using hx
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · have hcont₁ : Continuous (fun x : ↥S₁ ↦
          (⟨e₁ ⟨x.val.val, x.property⟩, Or.inl
              (e₁ ⟨x.val.val, x.property⟩).property⟩ : ↥(B₁ ∪ B₂))) :=
        Continuous.subtype_mk
          (continuous_subtypeVal.comp (e₁.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))) _
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont₁.congr fun x ↦ Subtype.ext ?_
      change (e₁ ⟨x.val.val, x.property⟩ : Y) = (toF x.val : Y)
      dsimp only [toF]
      split_ifs with h₁
      · rfl
      · exact (h₁ x.property).elim
    · have hcont₂ : Continuous (fun x : ↥S₂ ↦
          (⟨e₂ ⟨x.val.val, x.property⟩, Or.inr
              (e₂ ⟨x.val.val, x.property⟩).property⟩ : ↥(B₁ ∪ B₂))) :=
        Continuous.subtype_mk
          (continuous_subtypeVal.comp (e₂.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))) _
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont₂.congr fun x ↦ Subtype.ext ?_
      change (e₂ ⟨x.val.val, x.property⟩ : Y) = (toF x.val : Y)
      dsimp only [toF]
      split_ifs with h₁
      · exact (hagree x.val.val h₁ x.property).symm
      · rfl
  have hinvF_cont : Continuous invF := by
    let T₁ : Set ↥(B₁ ∪ B₂) := Subtype.val ⁻¹' B₁
    let T₂ : Set ↥(B₁ ∪ B₂) := Subtype.val ⁻¹' B₂
    have hT₁ : IsClosed T₁ := hB₁.preimage continuous_subtypeVal
    have hT₂ : IsClosed T₂ := hB₂.preimage continuous_subtypeVal
    have hcov : T₁ ∪ T₂ = univ := by
      ext ⟨y, hy⟩; simpa [T₁, T₂] using hy
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hT₁ hT₂
    · have hcont₁ : Continuous (fun y : ↥T₁ ↦
          (⟨e₁.symm ⟨y.val.val, y.property⟩, Or.inl
              (e₁.symm ⟨y.val.val, y.property⟩).property⟩ : ↥(A₁ ∪ A₂))) :=
        Continuous.subtype_mk
          (continuous_subtypeVal.comp (e₁.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))) _
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont₁.congr fun y ↦ Subtype.ext ?_
      change (e₁.symm ⟨y.val.val, y.property⟩ : X) = (invF y.val : X)
      dsimp only [invF]
      split_ifs with h₁
      · rfl
      · exact (h₁ y.property).elim
    · have hcont₂ : Continuous (fun y : ↥T₂ ↦
          (⟨e₂.symm ⟨y.val.val, y.property⟩, Or.inr
              (e₂.symm ⟨y.val.val, y.property⟩).property⟩ : ↥(A₁ ∪ A₂))) :=
        Continuous.subtype_mk
          (continuous_subtypeVal.comp (e₂.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))) _
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont₂.congr fun y ↦ Subtype.ext ?_
      change (e₂.symm ⟨y.val.val, y.property⟩ : X) = (invF y.val : X)
      dsimp only [invF]
      split_ifs with h₁
      · exact (hagree_inv y.val.val h₁ y.property).symm
      · rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        by_cases h₁ : x ∈ A₁
        · have hto : toF ⟨x, hx⟩ = ⟨e₁ ⟨x, h₁⟩, Or.inl (e₁ ⟨x, h₁⟩).property⟩ := by
            simp [toF, h₁]
          have hmem : (e₁ ⟨x, h₁⟩ : Y) ∈ B₁ := (e₁ ⟨x, h₁⟩).property
          have hinv : invF ⟨e₁ ⟨x, h₁⟩, Or.inl hmem⟩ =
              ⟨e₁.symm (e₁ ⟨x, h₁⟩), Or.inl (e₁.symm (e₁ ⟨x, h₁⟩)).property⟩ := by
            simp [invF, hmem]
          change (invF (toF ⟨x, hx⟩) : X) = x
          rw [hto, hinv]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, h₁⟩)
        · have h₂ : x ∈ A₂ := hx.resolve_left h₁
          have hto : toF ⟨x, hx⟩ = ⟨e₂ ⟨x, h₂⟩, Or.inr (e₂ ⟨x, h₂⟩).property⟩ := by
            simp [toF, h₁]
          have hnot : (e₂ ⟨x, h₂⟩ : Y) ∉ B₁ := fun hB ↦ h₁ (hmem₂ x h₂ hB)
          have hinv : invF ⟨e₂ ⟨x, h₂⟩, Or.inr (e₂ ⟨x, h₂⟩).property⟩ =
              ⟨e₂.symm (e₂ ⟨x, h₂⟩), Or.inr (e₂.symm (e₂ ⟨x, h₂⟩)).property⟩ := by
            simp [invF, hnot]
          change (invF (toF ⟨x, hx⟩) : X) = x
          rw [hto, hinv]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, h₂⟩)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        by_cases h₁ : y ∈ B₁
        · have hinv : invF ⟨y, hy⟩ = ⟨e₁.symm ⟨y, h₁⟩, Or.inl (e₁.symm ⟨y, h₁⟩).property⟩ := by
            simp [invF, h₁]
          have hmem : (e₁.symm ⟨y, h₁⟩ : X) ∈ A₁ := (e₁.symm ⟨y, h₁⟩).property
          have hto : toF ⟨e₁.symm ⟨y, h₁⟩, Or.inl hmem⟩ =
              ⟨e₁ (e₁.symm ⟨y, h₁⟩), Or.inl (e₁ (e₁.symm ⟨y, h₁⟩)).property⟩ := by
            simp [toF, hmem]
          change (toF (invF ⟨y, hy⟩) : Y) = y
          rw [hinv, hto]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, h₁⟩)
        · have h₂ : y ∈ B₂ := hy.resolve_left h₁
          have hinv : invF ⟨y, hy⟩ = ⟨e₂.symm ⟨y, h₂⟩, Or.inr (e₂.symm ⟨y, h₂⟩).property⟩ := by
            simp [invF, h₁]
          have hnot : (e₂.symm ⟨y, h₂⟩ : X) ∉ A₁ := by
            intro hxA₁
            have heq := hagree (e₂.symm ⟨y, h₂⟩).val hxA₁ (e₂.symm ⟨y, h₂⟩).property
            have hy_eq : (e₂ (e₂.symm ⟨y, h₂⟩) : Y) = y :=
              congrArg Subtype.val (e₂.apply_symm_apply ⟨y, h₂⟩)
            have hyB₁ : y ∈ B₁ := by
              rw [← hy_eq, ← heq]
              exact (e₁ ⟨(e₂.symm ⟨y, h₂⟩).val, hxA₁⟩).property
            exact h₁ hyB₁
          have hto : toF ⟨e₂.symm ⟨y, h₂⟩, Or.inr (e₂.symm ⟨y, h₂⟩).property⟩ =
              ⟨e₂ (e₂.symm ⟨y, h₂⟩), Or.inr (e₂ (e₂.symm ⟨y, h₂⟩)).property⟩ := by
            simp [toF, hnot]
          change (toF (invF ⟨y, hy⟩) : Y) = y
          rw [hinv, hto]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, h₂⟩)
      continuous_toFun := htoF_cont
      continuous_invFun := hinvF_cont }

/-- Evaluation of `TauCeti.homeomorphUnionOfClosed` on the left closed piece `A₁`. -/
theorem coe_homeomorphUnionOfClosed_left {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hmem₁ : ∀ x (h₁ : x ∈ A₁), (e₁ ⟨x, h₁⟩ : Y) ∈ B₂ → x ∈ A₂)
    (hmem₂ : ∀ x (h₂ : x ∈ A₂), (e₂ ⟨x, h₂⟩ : Y) ∈ B₁ → x ∈ A₁)
    {x : ↥(A₁ ∪ A₂)} (h₁ : x.val ∈ A₁) :
    (homeomorphUnionOfClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ hagree hmem₁ hmem₂ x : Y) =
      e₁ ⟨x.val, h₁⟩ := by
  classical
  simp [homeomorphUnionOfClosed, h₁]

/-- Evaluation of `TauCeti.homeomorphUnionOfClosed` on the right closed piece `A₂`. -/
theorem coe_homeomorphUnionOfClosed_right {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hmem₁ : ∀ x (h₁ : x ∈ A₁), (e₁ ⟨x, h₁⟩ : Y) ∈ B₂ → x ∈ A₂)
    (hmem₂ : ∀ x (h₂ : x ∈ A₂), (e₂ ⟨x, h₂⟩ : Y) ∈ B₁ → x ∈ A₁)
    {x : ↥(A₁ ∪ A₂)} (h₂ : x.val ∈ A₂) :
    (homeomorphUnionOfClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ hagree hmem₁ hmem₂ x : Y) =
      e₂ ⟨x.val, h₂⟩ := by
  classical
  by_cases h₁ : x.val ∈ A₁
  · have hstep :
        (homeomorphUnionOfClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ hagree hmem₁ hmem₂ x : Y) =
          e₁ ⟨x.val, h₁⟩ := by
      simp [homeomorphUnionOfClosed, h₁]
    exact hstep.trans (hagree x.val h₁ h₂)
  · simp [homeomorphUnionOfClosed, h₁]

end ClosedGluing

section BoundarySchoenflies

/-- **Boundary-prescribed ambient Schoenflies theorem.** Given a planar Jordan curve `C ⊆ ℂ` and
any homeomorphism `ψ : Metric.sphere (0 : ℂ) 1 ≃ₜ C`, there exists a global self-homeomorphism
`E : ℂ ≃ₜ ℂ` extending `ψ` on `Metric.sphere 0 1` and mapping `ball 0 1` onto `filledHull C \ C`
and `closedBall 0 1` onto `filledHull C`. -/
theorem exists_homeomorph_complex_filledHull_of_boundary {C : Set ℂ} (hC : IsJordanCurve C)
    (ψ : sphere (0 : ℂ) 1 ≃ₜ C) :
    ∃ E : ℂ ≃ₜ ℂ,
      (∀ u : sphere (0 : ℂ) 1, E u = ψ u) ∧
      E '' sphere 0 1 = C ∧
      E '' ball 0 1 = filledHull C \ C ∧
      E '' closedBall 0 1 = filledHull C := by
  obtain ⟨E₀, hS, hB, hD⟩ := hC.exists_homeomorph_image_sphere
  let Φ₀ : sphere (0 : ℂ) 1 ≃ₜ C := (E₀.image (sphere (0 : ℂ) 1)).trans (Homeomorph.setCongr hS)
  let τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := ψ.trans Φ₀.symm
  let E : ℂ ≃ₜ ℂ := τ.sphereCone.trans E₀
  have hE_sphere : ∀ u : sphere (0 : ℂ) 1, E u = ψ u := by
    intro u
    change E₀ (τ.sphereCone u) = ψ u
    rw [τ.sphereCone_apply_coe]
    have hΦ : Φ₀ (τ u) = ψ u := Φ₀.apply_symm_apply (ψ u)
    exact congrArg Subtype.val hΦ
  have hcone_S : (τ.sphereCone : ℂ → ℂ) '' sphere 0 1 = sphere 0 1 := by
    ext z
    simp only [mem_image, mem_sphere_zero_iff_norm]
    refine ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
      fun hz ↦ ⟨τ.sphereCone.symm z, by simpa using hz, τ.sphereCone.apply_symm_apply z⟩⟩
  have hcone_B : (τ.sphereCone : ℂ → ℂ) '' ball 0 1 = ball 0 1 := by
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    refine ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
      fun hz ↦ ⟨τ.sphereCone.symm z, by simpa using hz, τ.sphereCone.apply_symm_apply z⟩⟩
  have hcone_D : (τ.sphereCone : ℂ → ℂ) '' closedBall 0 1 = closedBall 0 1 :=
    (τ.bijOn_sphereCone_closedBall 1).image_eq
  refine ⟨E, hE_sphere, ?_, ?_, ?_⟩
  · change (E₀ ∘ τ.sphereCone) '' sphere 0 1 = C
    rw [image_comp, hcone_S, hS]
  · change (E₀ ∘ τ.sphereCone) '' ball 0 1 = filledHull C \ C
    rw [image_comp, hcone_B, hB]
  · change (E₀ ∘ τ.sphereCone) '' closedBall 0 1 = filledHull C
    rw [image_comp, hcone_D, hD]

/-- **Boundary-prescribed 2D Schoenflies theorem on the closed disk.** Given a planar Jordan curve
`C ⊆ ℂ` and a boundary homeomorphism `ψ : Metric.sphere (0 : ℂ) 1 ≃ₜ C`, there exists a
homeomorphism `e : Metric.closedBall (0 : ℂ) 1 ≃ₜ filledHull C` extending `ψ` on `sphere 0 1` and
carrying `ball 0 1` onto `filledHull C \ C`. -/
theorem exists_homeomorph_closedBall_filledHull_of_boundary {C : Set ℂ} (hC : IsJordanCurve C)
    (ψ : sphere (0 : ℂ) 1 ≃ₜ C) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ filledHull C,
      (∀ u : sphere (0 : ℂ) 1,
        (e ⟨u, sphere_subset_closedBall u.property⟩ : ℂ) = ψ u) ∧
      (∀ z : closedBall (0 : ℂ) 1,
        (z : ℂ) ∈ ball (0 : ℂ) 1 ↔ (e z : ℂ) ∈ filledHull C \ C) := by
  obtain ⟨E, hEu, -, hEB, hED⟩ := exists_homeomorph_complex_filledHull_of_boundary hC ψ
  let e : closedBall (0 : ℂ) 1 ≃ₜ filledHull C :=
    (E.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr hED)
  refine ⟨e, fun u ↦ hEu u, fun z ↦ ?_⟩
  change (z : ℂ) ∈ ball (0 : ℂ) 1 ↔ E z ∈ filledHull C \ C
  rw [← hEB, E.injective.mem_set_image]

/-- **Boundary-prescribed Schoenflies extension between two Jordan regions.** Any homeomorphism
`ψ : C₁ ≃ₜ C₂` between planar Jordan curves extends to a homeomorphism
`e : filledHull C₁ ≃ₜ filledHull C₂` mapping `filledHull C₁ \ C₁` onto `filledHull C₂ \ C₂`. -/
theorem exists_homeomorph_filledHull_of_boundary {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (ψ : C₁ ≃ₜ C₂) :
    ∃ e : filledHull C₁ ≃ₜ filledHull C₂,
      (∀ x : C₁, (e ⟨x, subset_filledHull x.property⟩ : ℂ) = ψ x) ∧
      (∀ z : filledHull C₁,
        (z : ℂ) ∈ filledHull C₁ \ C₁ ↔ (e z : ℂ) ∈ filledHull C₂ \ C₂) := by
  obtain ⟨E₁, hE₁S, hE₁B, hE₁D⟩ := hC₁.exists_homeomorph_image_sphere
  let e₁ : closedBall (0 : ℂ) 1 ≃ₜ filledHull C₁ :=
    (E₁.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr hE₁D)
  let φ₁ : sphere (0 : ℂ) 1 ≃ₜ C₁ :=
    (E₁.image (sphere (0 : ℂ) 1)).trans (Homeomorph.setCongr hE₁S)
  obtain ⟨e₂, he₂S, he₂B⟩ := exists_homeomorph_closedBall_filledHull_of_boundary hC₂ (φ₁.trans ψ)
  refine ⟨e₁.symm.trans e₂, fun x ↦ ?_, fun z ↦ ?_⟩
  · have hsymm : e₁.symm ⟨x, subset_filledHull x.property⟩ =
        ⟨(φ₁.symm x : ℂ), sphere_subset_closedBall (φ₁.symm x).property⟩ := by
      apply e₁.injective
      rw [e₁.apply_symm_apply]
      exact Subtype.ext (congrArg Subtype.val (φ₁.apply_symm_apply x)).symm
    change (e₂ (e₁.symm ⟨x, subset_filledHull x.property⟩) : ℂ) = ψ x
    rw [hsymm, he₂S]
    simp
  · change (z : ℂ) ∈ filledHull C₁ \ C₁ ↔ (e₂ (e₁.symm z) : ℂ) ∈ filledHull C₂ \ C₂
    rw [← he₂B]
    have he₁_val : E₁ (e₁.symm z : ℂ) = (z : ℂ) :=
      congrArg Subtype.val (e₁.apply_symm_apply z)
    rw [← hE₁B, ← he₁_val, E₁.injective.mem_set_image]

/-! ### Unit square homeomorphism with the closed unit disk -/

private noncomputable def prodRealSphereEquivComplexSphere :
    sphere (0 : ℝ × ℝ) 1 ≃ₜ sphere (0 : ℂ) 1 := by
  let toC : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let toR : ℂ → ℝ × ℝ := fun z ↦ (z.re, z.im)
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have htoR_cont : Continuous toR := Complex.continuous_re.prodMk Complex.continuous_im
  have htoC_ne : ∀ p : sphere (0 : ℝ × ℝ) 1, toC p ≠ 0 := by
    intro p hp
    have h1 : ‖(p : ℝ × ℝ)‖ = 1 := norm_eq_of_mem_sphere p
    have hre : p.val.1 = 0 := by simpa [toC] using congrArg Complex.re hp
    have him : p.val.2 = 0 := by simpa [toC] using congrArg Complex.im hp
    have : (p : ℝ × ℝ) = 0 := Prod.ext hre him
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  have htoR_ne : ∀ z : sphere (0 : ℂ) 1, toR z ≠ 0 := by
    intro z hz
    have h1 : ‖(z : ℂ)‖ = 1 := norm_eq_of_mem_sphere z
    have hre : (z : ℂ).re = 0 := congrArg Prod.fst hz
    have him : (z : ℂ).im = 0 := congrArg Prod.snd hz
    have : (z : ℂ) = 0 := Complex.ext hre him
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  exact
    { toFun := fun p ↦ ⟨‖toC p‖⁻¹ • toC p,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (htoC_ne p))⟩
      invFun := fun z ↦ ⟨‖toR z‖⁻¹ • toR z,
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (htoR_ne z))⟩
      left_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        have hp1 : ‖(p : ℝ × ℝ)‖ = 1 := norm_eq_of_mem_sphere p
        have hcpos : 0 < ‖toC p‖ := norm_pos_iff.mpr (htoC_ne p)
        have htoR_smul : toR (‖toC p‖⁻¹ • toC p) = ‖toC p‖⁻¹ • (p : ℝ × ℝ) := by
          ext <;> simp [toR, toC]
        rw [htoR_smul, norm_smul, norm_inv, Real.norm_of_nonneg hcpos.le, hp1, mul_one,
          inv_inv, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
      right_inv := fun z ↦ Subtype.ext <| by
        dsimp only
        have hz1 : ‖(z : ℂ)‖ = 1 := norm_eq_of_mem_sphere z
        have hrpos : 0 < ‖toR z‖ := norm_pos_iff.mpr (htoR_ne z)
        have htoC_smul : toC (‖toR z‖⁻¹ • toR z) = ‖toR z‖⁻¹ • (z : ℂ) := by
          apply Complex.ext <;> simp [toR, toC]
        rw [htoC_smul, norm_smul, norm_inv, Real.norm_of_nonneg hrpos.le, hz1, mul_one,
          inv_inv, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      continuous_toFun := Continuous.subtype_mk
        (((htoC_cont.comp continuous_subtypeVal).norm.inv₀ fun p ↦
          norm_ne_zero_iff.mpr (htoC_ne p)).smul (htoC_cont.comp continuous_subtypeVal)) _
      continuous_invFun := Continuous.subtype_mk
        (((htoR_cont.comp continuous_subtypeVal).norm.inv₀ fun z ↦
          norm_ne_zero_iff.mpr (htoR_ne z)).smul (htoR_cont.comp continuous_subtypeVal)) _ }

private noncomputable def unitSquareHomeoProdClosedBall : (I × I) ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨(2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩,
      abs_le.mpr ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩⟩⟩
  invFun q :=
    (⟨(q.val.1 + 1) / 2, by
      have hq := mem_closedBall_zero_iff.mp q.property
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hq
      have h1 := abs_le.mp hq.1
      exact ⟨by linarith, by linarith⟩⟩,
     ⟨(q.val.2 + 1) / 2, by
      have hq := mem_closedBall_zero_iff.mp q.property
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hq
      have h2 := abs_le.mp hq.2
      exact ⟨by linarith, by linarith⟩⟩)
  left_inv p := Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring))
  right_inv q := Subtype.ext (Prod.ext (by ring) (by ring))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).sub
      continuous_const).prodMk
      ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk
        (((continuous_fst.comp continuous_subtypeVal).add continuous_const).div_const 2) _
    · exact Continuous.subtype_mk
        (((continuous_snd.comp continuous_subtypeVal).add continuous_const).div_const 2) _

/-- Canonical radial homeomorphism between the unit square `I × I` and the closed unit disk
`Metric.closedBall (0 : ℂ) 1`, carrying the square boundary onto `Metric.sphere 0 1`. -/
noncomputable def unitSquareHomeomorphClosedBall : (I × I) ≃ₜ closedBall (0 : ℂ) 1 :=
  unitSquareHomeoProdClosedBall.trans <|
    (prodRealSphereEquivComplexSphere.sphereCone.image (closedBall (0 : ℝ × ℝ) 1)).trans <|
      Homeomorph.setCongr (prodRealSphereEquivComplexSphere.bijOn_sphereCone_closedBall 1).image_eq

/-- The norm of `unitSquareHomeomorphClosedBall p` equals `max |2 p.1 - 1| |2 p.2 - 1|`. -/
@[simp]
theorem norm_unitSquareHomeomorphClosedBall (p : I × I) :
    ‖(unitSquareHomeomorphClosedBall p : ℂ)‖ =
      max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| := by
  change ‖prodRealSphereEquivComplexSphere.sphereCone (unitSquareHomeoProdClosedBall p : ℝ × ℝ)‖ = _
  rw [prodRealSphereEquivComplexSphere.norm_sphereCone_apply]
  simp [unitSquareHomeoProdClosedBall, Prod.norm_def]

/-- The boundary of the unit square `I × I`. -/
def unitSquareBoundary : Set (I × I) :=
  {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- Explicit unfolding of `TauCeti.unitSquareBoundary`. -/
theorem unitSquareBoundary_def :
    unitSquareBoundary = {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by rfl

/-- Membership characterization for `TauCeti.unitSquareBoundary`. -/
@[simp]
theorem mem_unitSquareBoundary_iff {p : I × I} :
    p ∈ unitSquareBoundary ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := Iff.rfl

/-- `unitSquareHomeomorphClosedBall` sends `p` to `Metric.sphere 0 1` iff
`p ∈ unitSquareBoundary`. -/
theorem unitSquareHomeomorphClosedBall_mem_sphere_iff (p : I × I) :
    (unitSquareHomeomorphClosedBall p : ℂ) ∈ sphere (0 : ℂ) 1 ↔ p ∈ unitSquareBoundary := by
  rw [mem_sphere_zero_iff_norm, norm_unitSquareHomeomorphClosedBall, mem_unitSquareBoundary_iff]
  have h1 : |2 * (p.1 : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p.1.property.1], by linarith [p.1.property.2]⟩
  have h2 : |2 * (p.2 : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩
  have hiff (u : I) : |2 * (u : ℝ) - 1| = 1 ↔ u = 0 ∨ u = 1 := by
    rw [abs_eq zero_le_one]
    constructor
    · rintro (h | h)
      · exact Or.inr (Subtype.ext (show (u : ℝ) = 1 by linarith))
      · exact Or.inl (Subtype.ext (show (u : ℝ) = 0 by linarith))
    · rintro (rfl | rfl)
      · right; norm_num
      · left; norm_num
  constructor
  · intro h
    rcases max_choice |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| with hm | hm
    · rw [hm, hiff] at h; exact h.elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hm, hiff] at h; exact h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
  · rintro (h | h | h | h)
    · rw [max_eq_left (((hiff p.1).mpr (Or.inl h)).symm ▸ h2), (hiff p.1).mpr (Or.inl h)]
    · rw [max_eq_left (((hiff p.1).mpr (Or.inr h)).symm ▸ h2), (hiff p.1).mpr (Or.inr h)]
    · rw [max_eq_right (((hiff p.2).mpr (Or.inl h)).symm ▸ h1), (hiff p.2).mpr (Or.inl h)]
    · rw [max_eq_right (((hiff p.2).mpr (Or.inr h)).symm ▸ h1), (hiff p.2).mpr (Or.inr h)]

/-- `unitSquareHomeomorphClosedBall` sends `p` to `Metric.ball 0 1` iff `p ∈ Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem unitSquareHomeomorphClosedBall_mem_ball_iff (p : I × I) :
    (unitSquareHomeomorphClosedBall p : ℂ) ∈ ball (0 : ℂ) 1 ↔
      p ∈ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := by
  have hle : ‖(unitSquareHomeomorphClosedBall p : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (unitSquareHomeomorphClosedBall p).property
  have hsph : ‖(unitSquareHomeomorphClosedBall p : ℂ)‖ = 1 ↔ p ∈ unitSquareBoundary := by
    rw [← mem_sphere_zero_iff_norm, unitSquareHomeomorphClosedBall_mem_sphere_iff]
  rw [mem_ball_zero_iff, lt_iff_le_and_ne, and_iff_right hle, ne_eq, hsph,
    mem_unitSquareBoundary_iff]
  simp only [mem_prod, mem_Ioo, not_or]
  constructor
  · rintro ⟨h10, h11, h20, h21⟩
    exact ⟨⟨lt_of_le_of_ne p.1.property.1 (Ne.symm h10), lt_of_le_of_ne p.1.property.2 h11⟩,
      ⟨lt_of_le_of_ne p.2.property.1 (Ne.symm h20), lt_of_le_of_ne p.2.property.2 h21⟩⟩
  · rintro ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
    exact ⟨h10.ne', h11.ne, h20.ne', h21.ne⟩

/-- **Boundary-prescribed Schoenflies theorem on a topological quadrilateral.** Four injective arcs
`γB : Path a b`, `γT : Path c d`, `γL : Path a c`, and `γR : Path b d` in `ℂ` meeting solely at
their shared corners bound a Jordan curve `K` whose filled hull admits a homeomorphism from `I × I`
matching all four boundary arcs. -/
theorem exists_homeomorph_unitSquare_filledHull_of_fourArcs {a b c d : ℂ}
    {γB : Path a b} {γT : Path c d} {γL : Path a c} {γR : Path b d}
    (hB : Injective γB) (hT : Injective γT) (hL : Injective γL) (hR : Injective γR)
    (hBT : Disjoint (range γB) (range γT)) (hLR : Disjoint (range γL) (range γR))
    (hBL : range γB ∩ range γL = {a}) (hBR : range γB ∩ range γR = {b})
    (hTL : range γT ∩ range γL = {c}) (hTR : range γT ∩ range γR = {d}) :
    let K := range γB ∪ range γT ∪ range γL ∪ range γR
    IsJordanCurve K ∧
      ∃ e : (I × I) ≃ₜ filledHull K,
        (∀ s : I, (e (s, 0) : ℂ) = γB s) ∧
        (∀ s : I, (e (s, 1) : ℂ) = γT s) ∧
        (∀ t : I, (e (0, t) : ℂ) = γL t) ∧
        (∀ t : I, (e (1, t) : ℂ) = γR t) := by
  intro K
  let SB : Set (I × I) := univ ×ˢ {(0 : I)}
  let ST : Set (I × I) := univ ×ˢ {(1 : I)}
  let SL : Set (I × I) := {(0 : I)} ×ˢ univ
  let SR : Set (I × I) := {(1 : I)} ×ˢ univ
  have hSB : IsClosed SB := isClosed_univ.prod isClosed_singleton
  have hST : IsClosed ST := isClosed_univ.prod isClosed_singleton
  have hSL : IsClosed SL := isClosed_singleton.prod isClosed_univ
  have hSR : IsClosed SR := isClosed_singleton.prod isClosed_univ
  have hB_cl : IsClosed (range γB) := (isCompact_range γB.continuous).isClosed
  have hT_cl : IsClosed (range γT) := (isCompact_range γT.continuous).isClosed
  have hL_cl : IsClosed (range γL) := (isCompact_range γL.continuous).isClosed
  have hR_cl : IsClosed (range γR) := (isCompact_range γR.continuous).isClosed
  let eSB : ↥SB ≃ₜ I :=
    { toFun := fun p ↦ p.val.1
      invFun := fun s ↦ ⟨(s, 0), trivial, rfl⟩
      left_inv := fun ⟨⟨s, t⟩, _, ht⟩ ↦ Subtype.ext (Prod.ext rfl ht.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _ }
  let eST : ↥ST ≃ₜ I :=
    { toFun := fun p ↦ p.val.1
      invFun := fun s ↦ ⟨(s, 1), trivial, rfl⟩
      left_inv := fun ⟨⟨s, t⟩, _, ht⟩ ↦ Subtype.ext (Prod.ext rfl ht.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _ }
  let eSL : ↥SL ≃ₜ I :=
    { toFun := fun p ↦ p.val.2
      invFun := fun t ↦ ⟨(0, t), rfl, trivial⟩
      left_inv := fun ⟨⟨s, t⟩, hs, _⟩ ↦ Subtype.ext (Prod.ext hs.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _ }
  let eSR : ↥SR ≃ₜ I :=
    { toFun := fun p ↦ p.val.2
      invFun := fun t ↦ ⟨(1, t), rfl, trivial⟩
      left_inv := fun ⟨⟨s, t⟩, hs, _⟩ ↦ Subtype.ext (Prod.ext hs.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _ }
  let fB : ↥SB ≃ₜ range γB := eSB.trans (γB.rangeHomeomorph hB)
  let fT : ↥ST ≃ₜ range γT := eST.trans (γT.rangeHomeomorph hT)
  let fL : ↥SL ≃ₜ range γL := eSL.trans (γL.rangeHomeomorph hL)
  let fR : ↥SR ≃ₜ range γR := eSR.trans (γR.rangeHomeomorph hR)
  let fBT : ↥(SB ∪ ST) ≃ₜ ↥(range γB ∪ range γT) :=
    homeomorphUnionOfClosed hSB hST hB_cl hT_cl fB fT
      (fun p h1 h2 ↦ (zero_ne_one (h1.2.symm.trans h2.2)).elim)
      (fun p h1 h2 ↦ (disjoint_left.mp hBT (fB ⟨p, h1⟩).property h2).elim)
      (fun p h2 h1 ↦ (disjoint_right.mp hBT (fT ⟨p, h2⟩).property h1).elim)
  let fLR : ↥(SL ∪ SR) ≃ₜ ↥(range γL ∪ range γR) :=
    homeomorphUnionOfClosed hSL hSR hL_cl hR_cl fL fR
      (fun p h1 h2 ↦ (zero_ne_one (h1.1.symm.trans h2.1)).elim)
      (fun p h1 h2 ↦ (disjoint_left.mp hLR (fL ⟨p, h1⟩).property h2).elim)
      (fun p h2 h1 ↦ (disjoint_right.mp hLR (fR ⟨p, h2⟩).property h1).elim)
  have hfBT_B (s : I) :
      (fBT ⟨(s, 0), Or.inl ⟨trivial, rfl⟩⟩ : ℂ) = γB s := by
    have hs : ((s, (0 : I)) : I × I) ∈ SB := ⟨trivial, rfl⟩
    rw [coe_homeomorphUnionOfClosed_left (h₁ := hs)]
    exact Path.coe_rangeHomeomorph_apply γB hB s
  have hfBT_T (s : I) :
      (fBT ⟨(s, 1), Or.inr ⟨trivial, rfl⟩⟩ : ℂ) = γT s := by
    have hs : ((s, (1 : I)) : I × I) ∈ ST := ⟨trivial, rfl⟩
    rw [coe_homeomorphUnionOfClosed_right (h₂ := hs)]
    exact Path.coe_rangeHomeomorph_apply γT hT s
  have hfLR_L (t : I) :
      (fLR ⟨(0, t), Or.inl ⟨rfl, trivial⟩⟩ : ℂ) = γL t := by
    have ht : (((0 : I), t) : I × I) ∈ SL := ⟨rfl, trivial⟩
    rw [coe_homeomorphUnionOfClosed_left (h₁ := ht)]
    exact Path.coe_rangeHomeomorph_apply γL hL t
  have hfLR_R (t : I) :
      (fLR ⟨(1, t), Or.inr ⟨rfl, trivial⟩⟩ : ℂ) = γR t := by
    have ht : (((1 : I), t) : I × I) ∈ SR := ⟨rfl, trivial⟩
    rw [coe_homeomorphUnionOfClosed_right (h₂ := ht)]
    exact Path.coe_rangeHomeomorph_apply γR hR t
  have hagree : ∀ p (h1 : p ∈ SB ∪ ST) (h2 : p ∈ SL ∪ SR),
      (fBT ⟨p, h1⟩ : ℂ) = fLR ⟨p, h2⟩ := by
    intro ⟨s, t⟩ h1 h2
    have ht : t = 0 ∨ t = 1 := h1.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    have hs : s = 0 ∨ s = 1 := h2.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    rcases ht with rfl | rfl <;> rcases hs with rfl | rfl
    · rw [hfBT_B, hfLR_L, γB.source, γL.source]
    · rw [hfBT_B, hfLR_R, γB.target, γR.source]
    · rw [hfBT_T, hfLR_L, γT.source, γL.target]
    · rw [hfBT_T, hfLR_R, γT.target, γR.target]
  have hmem₁ : ∀ p (h1 : p ∈ SB ∪ ST),
      (fBT ⟨p, h1⟩ : ℂ) ∈ range γL ∪ range γR → p ∈ SL ∪ SR := by
    intro ⟨s, t⟩ h1 h2
    have ht : t = 0 ∨ t = 1 := h1.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    rcases ht with rfl | rfl
    · rw [hfBT_B] at h2
      rcases h2 with hLm | hRm
      · have hs : γB s = a := mem_singleton_iff.mp (hBL ▸ ⟨mem_range_self s, hLm⟩)
        exact Or.inl ⟨hB (hs.trans γB.source.symm), trivial⟩
      · have hs : γB s = b := mem_singleton_iff.mp (hBR ▸ ⟨mem_range_self s, hRm⟩)
        exact Or.inr ⟨hB (hs.trans γB.target.symm), trivial⟩
    · rw [hfBT_T] at h2
      rcases h2 with hLm | hRm
      · have hs : γT s = c := mem_singleton_iff.mp (hTL ▸ ⟨mem_range_self s, hLm⟩)
        exact Or.inl ⟨hT (hs.trans γT.source.symm), trivial⟩
      · have hs : γT s = d := mem_singleton_iff.mp (hTR ▸ ⟨mem_range_self s, hRm⟩)
        exact Or.inr ⟨hT (hs.trans γT.target.symm), trivial⟩
  have hmem₂ : ∀ p (h2 : p ∈ SL ∪ SR),
      (fLR ⟨p, h2⟩ : ℂ) ∈ range γB ∪ range γT → p ∈ SB ∪ ST := by
    intro ⟨s, t⟩ h2 h1
    have hs : s = 0 ∨ s = 1 := h2.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    rcases hs with rfl | rfl
    · rw [hfLR_L] at h1
      rcases h1 with hBm | hTm
      · have ht : γL t = a := mem_singleton_iff.mp (hBL ▸ ⟨hBm, mem_range_self t⟩)
        exact Or.inl ⟨trivial, hL (ht.trans γL.source.symm)⟩
      · have ht : γL t = c := mem_singleton_iff.mp (hTL ▸ ⟨hTm, mem_range_self t⟩)
        exact Or.inr ⟨trivial, hL (ht.trans γL.target.symm)⟩
    · rw [hfLR_R] at h1
      rcases h1 with hBm | hTm
      · have ht : γR t = b := mem_singleton_iff.mp (hBR ▸ ⟨hBm, mem_range_self t⟩)
        exact Or.inl ⟨trivial, hR (ht.trans γR.source.symm)⟩
      · have ht : γR t = d := mem_singleton_iff.mp (hTR ▸ ⟨hTm, mem_range_self t⟩)
        exact Or.inr ⟨trivial, hR (ht.trans γR.target.symm)⟩
  let fAll : ↥((SB ∪ ST) ∪ (SL ∪ SR)) ≃ₜ ↥((range γB ∪ range γT) ∪ (range γL ∪ range γR)) :=
    homeomorphUnionOfClosed (hSB.union hST) (hSL.union hSR) (hB_cl.union hT_cl)
      (hL_cl.union hR_cl) fBT fLR hagree hmem₁ hmem₂
  have hbd_eq : unitSquareBoundary = (SB ∪ ST) ∪ (SL ∪ SR) := by
    ext ⟨s, t⟩
    simp only [mem_unitSquareBoundary_iff, mem_union, SB, ST, SL, SR, mem_prod, mem_univ,
      mem_singleton_iff, true_and, and_true]
    tauto
  have hK_eq : (range γB ∪ range γT) ∪ (range γL ∪ range γR) = K := by
    dsimp only [K]; ext z; simp only [mem_union]; tauto
  let ψSq : ↥unitSquareBoundary ≃ₜ ↥K :=
    (Homeomorph.setCongr hbd_eq).trans (fAll.trans (Homeomorph.setCongr hK_eq))
  let sqSph : sphere (0 : ℂ) 1 ≃ₜ ↥unitSquareBoundary :=
    { toFun := fun u ↦
        ⟨unitSquareHomeomorphClosedBall.symm ⟨u, sphere_subset_closedBall u.property⟩, by
          rw [← unitSquareHomeomorphClosedBall_mem_sphere_iff]
          simp⟩
      invFun := fun p ↦
        ⟨unitSquareHomeomorphClosedBall p.val,
          (unitSquareHomeomorphClosedBall_mem_sphere_iff p.val).mpr p.property⟩
      left_inv := fun u ↦ Subtype.ext <| by simp
      right_inv := fun p ↦ Subtype.ext <| by simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact unitSquareHomeomorphClosedBall.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp
          (unitSquareHomeomorphClosedBall.continuous.comp continuous_subtypeVal) }
  have hJK : IsJordanCurve K :=
    isJordanCurve_iff.mpr ⟨(sqSph.trans ψSq).symm.trans (sphereCircleHomeomorph 0 one_pos)⟩
  obtain ⟨eD, heDS, -⟩ := exists_homeomorph_closedBall_filledHull_of_boundary hJK (sqSph.trans ψSq)
  let e : (I × I) ≃ₜ filledHull K := unitSquareHomeomorphClosedBall.trans eD
  have he_bd : ∀ (p : I × I) (hp : p ∈ unitSquareBoundary), (e p : ℂ) = ψSq ⟨p, hp⟩ := by
    intro p hp
    let u : sphere (0 : ℂ) 1 := sqSph.symm ⟨p, hp⟩
    have hu : (⟨u, sphere_subset_closedBall u.property⟩ : closedBall (0 : ℂ) 1) =
        unitSquareHomeomorphClosedBall p := Subtype.ext rfl
    change (eD (unitSquareHomeomorphClosedBall p) : ℂ) = ψSq ⟨p, hp⟩
    rw [← hu, heDS u]
    change (ψSq (sqSph (sqSph.symm ⟨p, hp⟩)) : ℂ) = ψSq ⟨p, hp⟩
    rw [sqSph.apply_symm_apply]
  refine ⟨hJK, e, fun s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [he_bd (s, 0) (Or.inr (Or.inr (Or.inl rfl)))]
    have h1 : (s, (0 : I)) ∈ SB ∪ ST := Or.inl ⟨trivial, rfl⟩
    change (fAll ⟨(s, 0), Or.inl h1⟩ : ℂ) = γB s
    rw [coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ h1, hfBT_B]
  · rw [he_bd (s, 1) (Or.inr (Or.inr (Or.inr rfl)))]
    have h1 : (s, (1 : I)) ∈ SB ∪ ST := Or.inr ⟨trivial, rfl⟩
    change (fAll ⟨(s, 1), Or.inl h1⟩ : ℂ) = γT s
    rw [coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ h1, hfBT_T]
  · rw [he_bd (0, t) (Or.inl rfl)]
    have h2 : ((0 : I), t) ∈ SL ∪ SR := Or.inl ⟨rfl, trivial⟩
    change (fAll ⟨(0, t), Or.inr h2⟩ : ℂ) = γL t
    rw [coe_homeomorphUnionOfClosed_right _ _ _ _ _ _ _ _ _ h2, hfLR_L]
  · rw [he_bd (1, t) (Or.inr (Or.inl rfl))]
    have h2 : ((1 : I), t) ∈ SL ∪ SR := Or.inr ⟨rfl, trivial⟩
    change (fAll ⟨(1, t), Or.inr h2⟩ : ℂ) = γR t
    rw [coe_homeomorphUnionOfClosed_right _ _ _ _ _ _ _ _ _ h2, hfLR_R]

end BoundarySchoenflies

/-! ### 2. Disk Crosscut Splitting and Ambient Isotopy rel Boundary -/

section DiskCrosscut

/-- For an interior crosscut `γ` of a planar theta triad `IsThetaTriad α₁ γ α₂`, the two closed
Jordan regions `filledHull (range α₁ ∪ range γ)` and `filledHull (range α₂ ∪ range γ)` intersect
precisely along `range γ`. -/
theorem IsThetaTriad.filledHull_inter_filledHull_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    filledHull (range α₁ ∪ range γ) ∩ filledHull (range α₂ ∪ range γ) = range γ := by
  set C₁ := range α₁ ∪ range γ
  set C₂ := range α₂ ∪ range γ
  refine Subset.antisymm (fun z ⟨hz₁, hz₂⟩ ↦ ?_)
    (subset_inter (subset_union_right.trans subset_filledHull)
      (subset_union_right.trans subset_filledHull))
  have hcut := h.inside_sdiff_range_eq_union_of_crosscut hcross
  have hdisj := h.disjoint_inside_of_crosscut hcross
  have hnot₁ : z ∉ filledHull C₁ \ C₁ := by
    intro hmem₁
    have hmemC : z ∈ (filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ :=
      hcut ▸ Or.inl hmem₁
    have hnotC₂ : z ∉ C₂ := fun h2 ↦ h2.elim (fun ha₂ ↦ hmemC.1.2 (Or.inr ha₂)) hmemC.2
    exact disjoint_left.mp hdisj hmem₁ ⟨hz₂, hnotC₂⟩
  have hnot₂ : z ∉ filledHull C₂ \ C₂ := by
    intro hmem₂
    have hmemC : z ∈ (filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ :=
      hcut ▸ Or.inr hmem₂
    have hnotC₁ : z ∉ C₁ := fun h1 ↦ h1.elim (fun ha₁ ↦ hmemC.1.2 (Or.inl ha₁)) hmemC.2
    exact disjoint_right.mp hdisj hmem₂ ⟨hz₁, hnotC₁⟩
  have hzC₁ : z ∈ C₁ := by_contra fun h1 ↦ hnot₁ ⟨hz₁, h1⟩
  have hzC₂ : z ∈ C₂ := by_contra fun h2 ↦ hnot₂ ⟨hz₂, h2⟩
  exact h.union_inter_union_eq_range ▸ ⟨hzC₁, hzC₂⟩

/-- Two distinct points `p, q` on any Jordan curve `J` cut `J` into two injective paths
`α₁, α₂ : Path p q` meeting solely at `{p, q}`. -/
theorem exists_jordan_arcs_of_ne {X : Type*} [TopologicalSpace X] {J : Set X} (hJ : IsJordanCurve J)
    {p q : X} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q) :
    ∃ α₁ α₂ : Path p q,
      Injective α₁ ∧ Injective α₂ ∧
      range α₁ ∪ range α₂ = J ∧
      range α₁ ∩ range α₂ = {p, q} := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hJ
  set z : Circle := e ⟨p, hp⟩
  set w : Circle := e ⟨q, hq⟩
  have hzw : z ≠ w := fun hh ↦ hpq (congrArg Subtype.val (e.injective hh))
  let α₁ : Path p q :=
    ((Circle.path z w).map (continuous_jordanParam e)).cast
      (jordanParam_apply_apply e hp).symm (jordanParam_apply_apply e hq).symm
  let α₂ : Path p q :=
    ((Circle.path w z).symm.map (continuous_jordanParam e)).cast
      (jordanParam_apply_apply e hp).symm (jordanParam_apply_apply e hq).symm
  have hα₁ : Injective α₁ := (jordanParam_injective e).comp (Circle.path_injective_of_ne hzw)
  have hα₂ : Injective α₂ := (jordanParam_injective e).comp
    (Path.injective_symm_iff.mpr (Circle.path_injective_of_ne hzw.symm))
  have hr₁ : range α₁ = jordanParam e '' range (Circle.path z w) := by
    change range (jordanParam e ∘ Circle.path z w) = _; exact range_comp _ _
  have hr₂ : range α₂ = jordanParam e '' range (Circle.path w z) := by
    change range (jordanParam e ∘ (Circle.path w z).symm) = _
    rw [range_comp, Path.symm_range]
  refine ⟨α₁, α₂, hα₁, hα₂, ?_, ?_⟩
  · rw [hr₁, hr₂, ← image_union, Circle.range_path_union_range_path hzw, image_univ,
      range_jordanParam]
  · rw [hr₁, hr₂, ← image_inter (jordanParam_injective e), Circle.range_path_inter_range_path hzw,
      image_pair, jordanParam_apply_apply e hp, jordanParam_apply_apply e hq]

/-- Two distinct points on `Metric.sphere (0 : ℂ) 1` cut the unit circle into two injective boundary
arcs `α₁, α₂ : Path p q` meeting solely at `{p, q}`. -/
theorem exists_sphere_arcs_of_ne {p q : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hq : q ∈ sphere (0 : ℂ) 1)
    (hpq : p ≠ q) :
    ∃ α₁ α₂ : Path p q,
      Injective α₁ ∧ Injective α₂ ∧
      range α₁ ∪ range α₂ = sphere (0 : ℂ) 1 ∧
      range α₁ ∩ range α₂ = {p, q} :=
  exists_jordan_arcs_of_ne (isJordanCurve_sphere 0 one_pos) hp hq hpq

private lemma inter_sphere_arc_crosscut {p q : ℂ} (δ γ : Path p q)
    (hδ : range δ ⊆ sphere (0 : ℂ) 1) (hγint : γ '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1) :
    range δ ∩ range γ = {p, q} := by
  refine Subset.antisymm ?_ (by
    rintro z (rfl | rfl)
    · exact ⟨δ.source_mem_range, γ.source_mem_range⟩
    · exact ⟨δ.target_mem_range, γ.target_mem_range⟩)
  rintro z ⟨hzδ, ⟨t, rfl⟩⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
  · exact Or.inl γ.source
  · exact Or.inr γ.target
  · have h1 : ‖γ t‖ = 1 := mem_sphere_zero_iff_norm.mp (hδ hzδ)
    have hlt : ‖γ t‖ < 1 := mem_ball_zero_iff.mp (hγint ⟨t, ht, rfl⟩)
    linarith

/-- **Disk crosscut splitting theorem.** A simple crosscut `α : Path p q` of `closedBall (0 : ℂ) 1`
with endpoints `p, q ∈ sphere (0 : ℂ) 1` and interior in `ball (0 : ℂ) 1` splits `closedBall 0 1`
into two closed Jordan regions `D₁ = filledHull C₁` and `D₂ = filledHull C₂` meeting along
`range α` with `D₁ ∪ D₂ = closedBall 0 1`, each homeomorphic to `closedBall 0 1` matching the
boundary arcs. -/
theorem exists_closedBall_crosscut_splitting {p q : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hq : q ∈ sphere (0 : ℂ) 1) (α : Path p q) (hα : Injective α)
    (hαint : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1) :
    ∃ (α₁ α₂ : Path p q),
      IsThetaTriad α₁ α α₂ ∧
      range α₁ ∪ range α₂ = sphere (0 : ℂ) 1 ∧
      filledHull (range α₁ ∪ range α) ∪ filledHull (range α₂ ∪ range α) = closedBall (0 : ℂ) 1 ∧
      filledHull (range α₁ ∪ range α) ∩ filledHull (range α₂ ∪ range α) = range α ∧
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ filledHull (range α₁ ∪ range α)) ∧
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ filledHull (range α₂ ∪ range α)) := by
  have hpq : p ≠ q := Path.source_ne_target_of_injective hα
  obtain ⟨α₁, α₂, hα₁, hα₂, hunion, hinter⟩ := exists_sphere_arcs_of_ne hp hq hpq
  have htriad : IsThetaTriad α₁ α α₂ :=
    isThetaTriad_iff.mpr ⟨hα₁, hα, hα₂,
      inter_sphere_arc_crosscut α₁ α (hunion ▸ subset_union_left) hαint,
      inter_comm _ _ ▸ inter_sphere_arc_crosscut α₂ α (hunion ▸ subset_union_right) hαint, hinter⟩
  have hcross : α '' Ioo (0 : I) 1 ⊆
      filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hunion, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]
    exact hαint
  have hfill_union : filledHull (range α₁ ∪ range α) ∪ filledHull (range α₂ ∪ range α) =
      closedBall (0 : ℂ) 1 := by
    rw [← htriad.filledHull_eq_union_of_crosscut hcross, hunion, filledHull_sphere 0 zero_le_one]
  have hfill_inter := htriad.filledHull_inter_filledHull_of_crosscut hcross
  have hJC₁ : IsJordanCurve (range α₁ ∪ range α) := htriad.isJordanCurve_union_left
  have hJC₂ : IsJordanCurve (range α₂ ∪ range α) := htriad.symm₂₃.isJordanCurve_union_mid
  obtain ⟨E₁, -, -, hE₁D⟩ := hJC₁.exists_homeomorph_image_sphere
  obtain ⟨E₂, -, -, hE₂D⟩ := hJC₂.exists_homeomorph_image_sphere
  exact ⟨α₁, α₂, htriad, hunion, hfill_union, hfill_inter,
    ⟨(E₁.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr hE₁D)⟩,
    ⟨(E₂.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr hE₂D)⟩⟩

private theorem exists_homeomorph_crosscut_rel_boundary_aux {p q : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1) (hq : q ∈ sphere (0 : ℂ) 1)
    (α β : Path p q) (hα : Injective α) (hβ : Injective β)
    (hαint : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1)
    (hβint : β '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1) :
    ∃ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 → h u = u) ∧
      (∀ t : I, ∀ ht : α t ∈ closedBall (0 : ℂ) 1, (h ⟨α t, ht⟩ : ℂ) = β t) := by
  have hpq : p ≠ q := Path.source_ne_target_of_injective hα
  obtain ⟨α₁, α₂, hα₁, hα₂, hunion, hinter⟩ := exists_sphere_arcs_of_ne hp hq hpq
  have hα₁α : range α₁ ∩ range α = {p, q} :=
    inter_sphere_arc_crosscut α₁ α (hunion ▸ subset_union_left) hαint
  have hα₂α : range α₂ ∩ range α = {p, q} :=
    inter_sphere_arc_crosscut α₂ α (hunion ▸ subset_union_right) hαint
  have hα₁β : range α₁ ∩ range β = {p, q} :=
    inter_sphere_arc_crosscut α₁ β (hunion ▸ subset_union_left) hβint
  have hα₂β : range α₂ ∩ range β = {p, q} :=
    inter_sphere_arc_crosscut α₂ β (hunion ▸ subset_union_right) hβint
  have hTα : IsThetaTriad α₁ α α₂ :=
    isThetaTriad_iff.mpr ⟨hα₁, hα, hα₂, hα₁α, inter_comm _ _ ▸ hα₂α, hinter⟩
  have hTβ : IsThetaTriad α₁ β α₂ :=
    isThetaTriad_iff.mpr ⟨hα₁, hβ, hα₂, hα₁β, inter_comm _ _ ▸ hα₂β, hinter⟩
  have hcrossα : α '' Ioo (0 : I) 1 ⊆
      filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hunion, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]; exact hαint
  have hcrossβ : β '' Ioo (0 : I) 1 ⊆
      filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hunion, filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]; exact hβint
  let eαβ : range α ≃ₜ range β := (α.rangeHomeomorph hα).symm.trans (β.rangeHomeomorph hβ)
  have heαβ_apply (t : I) : (eαβ ⟨α t, mem_range_self t⟩ : ℂ) = β t := by
    have h0 : (α.rangeHomeomorph hα).symm ⟨α t, mem_range_self t⟩ = t := by
      rw [← Path.rangeHomeomorph_apply α hα t]
      exact (α.rangeHomeomorph hα).symm_apply_apply t
    change (β.rangeHomeomorph hβ ((α.rangeHomeomorph hα).symm ⟨α t, mem_range_self t⟩) : ℂ) = β t
    rw [h0]
    exact Path.coe_rangeHomeomorph_apply β hβ t
  have mkSide (δ : Path p q) (hδα : range δ ∩ range α = {p, q})
      (hδβ : range δ ∩ range β = {p, q})
      (hJα : IsJordanCurve (range δ ∪ range α)) (hJβ : IsJordanCurve (range δ ∪ range β)) :
      ∃ e : filledHull (range δ ∪ range α) ≃ₜ filledHull (range δ ∪ range β),
        (∀ z (hz : z ∈ range δ), (e ⟨z, subset_filledHull (Or.inl hz)⟩ : ℂ) = z) ∧
        (∀ t : I, (e ⟨α t, subset_filledHull (Or.inr (mem_range_self t))⟩ : ℂ) = β t) ∧
        (∀ z : filledHull (range δ ∪ range α),
          (z : ℂ) ∈ filledHull (range δ ∪ range α) \ (range δ ∪ range α) ↔
            (e z : ℂ) ∈ filledHull (range δ ∪ range β) \ (range δ ∪ range β)) := by
    have hδ_cl : IsClosed (range δ) := (isCompact_range δ.continuous).isClosed
    have hα_cl : IsClosed (range α) := (isCompact_range α.continuous).isClosed
    have hβ_cl : IsClosed (range β) := (isCompact_range β.continuous).isClosed
    let ψ : ↥(range δ ∪ range α) ≃ₜ ↥(range δ ∪ range β) :=
      homeomorphUnionOfClosed hδ_cl hα_cl hδ_cl hβ_cl (Homeomorph.refl (range δ)) eαβ
        (fun x hxδ hxα ↦ by
          have hmem : x ∈ ({p, q} : Set ℂ) := hδα ▸ ⟨hxδ, hxα⟩
          rcases hmem with rfl | rfl
          · have h0 := heαβ_apply 0
            simp only [α.source, β.source] at h0
            exact h0.symm
          · have h1 := heαβ_apply 1
            simp only [α.target, β.target] at h1
            exact h1.symm)
        (fun x hxδ hxβ ↦ by
          have hmem : x ∈ ({p, q} : Set ℂ) := hδβ ▸ ⟨hxδ, hxβ⟩
          rcases hmem with rfl | rfl
          · exact α.source_mem_range
          · exact α.target_mem_range)
        (fun x hxα hxδ ↦ by
          obtain ⟨t, rfl⟩ := hxα
          rw [heαβ_apply t] at hxδ
          have hmem : β t ∈ ({p, q} : Set ℂ) := hδβ ▸ ⟨hxδ, mem_range_self t⟩
          rcases hmem with ht | ht
          · have h0 : t = 0 := hβ (ht.trans β.source.symm)
            rw [h0, α.source]; exact δ.source_mem_range
          · have h1 : t = 1 := hβ (ht.trans β.target.symm)
            rw [h1, α.target]; exact δ.target_mem_range)
    obtain ⟨e, he_bd, he_in⟩ := exists_homeomorph_filledHull_of_boundary hJα hJβ ψ
    refine ⟨e, fun z hz ↦ ?_, fun t ↦ ?_, he_in⟩
    · have := he_bd ⟨z, Or.inl hz⟩
      rw [this, coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ hz]; rfl
    · have := he_bd ⟨α t, Or.inr (mem_range_self t)⟩
      rw [this, coe_homeomorphUnionOfClosed_right _ _ _ _ _ _ _ _ _ (mem_range_self t), heαβ_apply]
  let D₁α : Set ℂ := filledHull (range α₁ ∪ range α)
  let D₂α : Set ℂ := filledHull (range α₂ ∪ range α)
  let D₁β : Set ℂ := filledHull (range α₁ ∪ range β)
  let D₂β : Set ℂ := filledHull (range α₂ ∪ range β)
  obtain ⟨e₁, he₁_sph, he₁_α, he₁_in⟩ :=
    mkSide α₁ hα₁α hα₁β hTα.isJordanCurve_union_left hTβ.isJordanCurve_union_left
  obtain ⟨e₂, he₂_sph, he₂_α, he₂_in⟩ :=
    mkSide α₂ hα₂α hα₂β hTα.symm₂₃.isJordanCurve_union_mid hTβ.symm₂₃.isJordanCurve_union_mid
  have hUα : D₁α ∪ D₂α = closedBall (0 : ℂ) 1 := by
    change filledHull (range α₁ ∪ range α) ∪ filledHull (range α₂ ∪ range α) = _
    rw [← hTα.filledHull_eq_union_of_crosscut hcrossα, hunion, filledHull_sphere 0 zero_le_one]
  have hUβ : D₁β ∪ D₂β = closedBall (0 : ℂ) 1 := by
    change filledHull (range α₁ ∪ range β) ∪ filledHull (range α₂ ∪ range β) = _
    rw [← hTβ.filledHull_eq_union_of_crosscut hcrossβ, hunion, filledHull_sphere 0 zero_le_one]
  have hIα : D₁α ∩ D₂α = range α := hTα.filledHull_inter_filledHull_of_crosscut hcrossα
  have hIβ : D₁β ∩ D₂β = range β := hTβ.filledHull_inter_filledHull_of_crosscut hcrossβ
  have hD₁α_cl : IsClosed D₁α := hTα.isJordanCurve_union_left.isClosed.isClosed_filledHull
  have hD₂α_cl : IsClosed D₂α := hTα.symm₂₃.isJordanCurve_union_mid.isClosed.isClosed_filledHull
  have hD₁β_cl : IsClosed D₁β := hTβ.isJordanCurve_union_left.isClosed.isClosed_filledHull
  have hD₂β_cl : IsClosed D₂β := hTβ.symm₂₃.isJordanCurve_union_mid.isClosed.isClosed_filledHull
  let hGlued : ↥(D₁α ∪ D₂α) ≃ₜ ↥(D₁β ∪ D₂β) :=
    homeomorphUnionOfClosed hD₁α_cl hD₂α_cl hD₁β_cl hD₂β_cl e₁ e₂
      (fun x hx₁ hx₂ ↦ by
        obtain ⟨t, rfl⟩ : x ∈ range α := hIα ▸ ⟨hx₁, hx₂⟩
        rw [he₁_α t, he₂_α t])
      (fun x hx₁ hx₂β ↦ by
        have hmemβ : (e₁ ⟨x, hx₁⟩ : ℂ) ∈ range β := hIβ.subset ⟨(e₁ ⟨x, hx₁⟩).property, hx₂β⟩
        have hnotIn : (e₁ ⟨x, hx₁⟩ : ℂ) ∉ D₁β \ (range α₁ ∪ range β) :=
          fun h ↦ h.2 (Or.inr hmemβ)
        have hxC₁ : x ∈ range α₁ ∪ range α :=
          by_contra fun h ↦ hnotIn ((he₁_in ⟨x, hx₁⟩).mp ⟨hx₁, h⟩)
        rcases hxC₁ with hxα₁ | hxα
        · rw [he₁_sph x hxα₁] at hmemβ
          have : x ∈ ({p, q} : Set ℂ) := hα₁β ▸ ⟨hxα₁, hmemβ⟩
          rcases this with rfl | rfl
          · exact subset_filledHull (Or.inr α.source_mem_range)
          · exact subset_filledHull (Or.inr α.target_mem_range)
        · exact subset_filledHull (Or.inr hxα))
      (fun x hx₂ hx₁β ↦ by
        have hmemβ : (e₂ ⟨x, hx₂⟩ : ℂ) ∈ range β := hIβ.subset ⟨hx₁β, (e₂ ⟨x, hx₂⟩).property⟩
        have hnotIn : (e₂ ⟨x, hx₂⟩ : ℂ) ∉ D₂β \ (range α₂ ∪ range β) :=
          fun h ↦ h.2 (Or.inr hmemβ)
        have hxC₂ : x ∈ range α₂ ∪ range α :=
          by_contra fun h ↦ hnotIn ((he₂_in ⟨x, hx₂⟩).mp ⟨hx₂, h⟩)
        rcases hxC₂ with hxα₂ | hxα
        · rw [he₂_sph x hxα₂] at hmemβ
          have : x ∈ ({p, q} : Set ℂ) := hα₂β ▸ ⟨hxα₂, hmemβ⟩
          rcases this with rfl | rfl
          · exact subset_filledHull (Or.inr α.source_mem_range)
          · exact subset_filledHull (Or.inr α.target_mem_range)
        · exact subset_filledHull (Or.inr hxα))
  let h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (Homeomorph.setCongr hUα.symm).trans (hGlued.trans (Homeomorph.setCongr hUβ))
  refine ⟨h, fun u hu ↦ Subtype.ext ?_, fun t ht ↦ ?_⟩
  · have hu' : (u : ℂ) ∈ range α₁ ∪ range α₂ := hunion.symm ▸ hu
    rcases hu' with h1 | h2
    · have hu1 : u.val ∈ D₁α := subset_filledHull (Or.inl h1)
      change (hGlued ⟨u.val, Or.inl hu1⟩ : ℂ) = u.val
      rw [coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ hu1, he₁_sph u.val h1]
    · have hu2 : u.val ∈ D₂α := subset_filledHull (Or.inl h2)
      change (hGlued ⟨u.val, Or.inr hu2⟩ : ℂ) = u.val
      rw [coe_homeomorphUnionOfClosed_right _ _ _ _ _ _ _ _ _ hu2, he₂_sph u.val h2]
  · have hα1 : α t ∈ D₁α := subset_filledHull (Or.inr (mem_range_self t))
    change (hGlued ⟨α t, Or.inl hα1⟩ : ℂ) = β t
    rw [coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ hα1, he₁_α t]

/-- **Disk crosscut homeomorphism relative to the boundary.** Given two simple arcs
`α, β : I → ℂ` embedded in `closedBall (0 : ℂ) 1` with the same endpoints
`α 0 = β 0 ∈ sphere 0 1` and `α 1 = β 1 ∈ sphere 0 1` and interiors in `ball 0 1`, there exists
a self-homeomorphism `h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1` fixing `sphere 0 1`
pointwise such that `(h ⟨α t, _⟩ : ℂ) = β t` for all `t : I`. -/
theorem exists_homeomorph_closedBall_crosscut_rel_boundary {α β : I → ℂ}
    (hαc : Continuous α) (hαi : Injective α) (hβc : Continuous β) (hβi : Injective β)
    (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hp : α 0 ∈ sphere (0 : ℂ) 1) (hq : α 1 ∈ sphere (0 : ℂ) 1)
    (hαint : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1)
    (hβint : β '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1) :
    ∃ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 → h u = u) ∧
      (∀ t : I, ∀ ht : α t ∈ closedBall (0 : ℂ) 1, (h ⟨α t, ht⟩ : ℂ) = β t) := by
  let Pα : Path (α 0) (α 1) := ⟨⟨α, hαc⟩, rfl, rfl⟩
  let Pβ : Path (α 0) (α 1) := ⟨⟨β, hβc⟩, h0.symm, h1.symm⟩
  exact exists_homeomorph_crosscut_rel_boundary_aux hp hq Pα Pβ hαi hβi hαint hβint

/-- **Disk crosscut ambient isotopy relative to the boundary.** Under the hypotheses of
`exists_homeomorph_closedBall_crosscut_rel_boundary`, Alexander's trick produces an ambient isotopy
`Φ : TauCeti.AmbientIsotopy (closedBall (0 : ℂ) 1)` fixing `sphere (0 : ℂ) 1` pointwise throughout
and carrying `α` onto `β` at time `1`. -/
theorem exists_ambientIsotopy_closedBall_crosscut_rel_boundary {α β : I → ℂ}
    (hαc : Continuous α) (hαi : Injective α) (hβc : Continuous β) (hβi : Injective β)
    (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hp : α 0 ∈ sphere (0 : ℂ) 1) (hq : α 1 ∈ sphere (0 : ℂ) 1)
    (hαint : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1)
    (hβint : β '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : ℂ) 1),
      (∀ s : I, ∀ u : closedBall (0 : ℂ) 1,
        (u : ℂ) ∈ sphere (0 : ℂ) 1 → Φ.toContinuousMap (s, u) = u) ∧
      (∀ t : I, ∀ ht : α t ∈ closedBall (0 : ℂ) 1, (Φ.finalHomeomorph ⟨α t, ht⟩ : ℂ) = β t) := by
  obtain ⟨h, hfix, hαβ⟩ :=
    exists_homeomorph_closedBall_crosscut_rel_boundary hαc hαi hβc hβi h0 h1 hp hq hαint hβint
  have hfix' : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → h u = u :=
    fun u hu ↦ hfix u (mem_sphere_zero_iff_norm.mpr hu)
  refine ⟨h.alexanderIsotopyClosedBall hfix', fun s u hu ↦
    h.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfix' s u (mem_sphere_zero_iff_norm.mp hu),
    fun t ht ↦ ?_⟩
  rw [AmbientIsotopy.finalHomeomorph_apply, h.alexanderIsotopyClosedBall_final hfix']
  exact hαβ t ht

end DiskCrosscut

end TauCeti
