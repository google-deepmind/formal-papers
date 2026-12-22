/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.SlideTilting
public import PaperLib.RepresentationTheory.BrauerConfiguration.GabrielIso

/-!
# Path-Algebra Lift into the Leaf-Slide Tilting Endomorphism Ring

For a Brauer tree `Γ` over a field `K` and a Kauer leaf-slide datum `hd : IsLeafSlideAngle Γ h₀`
with modified Brauer tree `Γ' := leafSlideConfig Γ h₀ hd` and two-term tilting complex
`T := leafSlideTiltingObj K Γ h₀ hd`, this module constructs the path-algebra lift
`leafSlidePathToEndOpAlgHom : pathAlgebra K Γ'.FullQuiverVertex →ₐ[K] (End T)ᵐᵒᵖ`:
1. `leafSlideEndOpOf`: explicit presentation of elements of `(End T)ᵐᵒᵖ` from two-term cochain maps
   `(f₁, f₀)` together with congruence, multiplication, linearity, and null-homotopy criteria.
2. `orbitCorner` and `specialCycleCorner`: proof-irrelevant corner wrappers in `Γ.BrauerAlgebra K`.
3. `leafSlideEndOpIdem` and `leafSlideEndOpAngle`: complete orthogonal polygon idempotents and
   5-case ribbon-angle arrow images in `(End T)ᵐᵒᵖ`, lifted via `liftAlgHomOfArrows`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.PathAlgebra TauCeti.Quiver
open scoped ModuleCat.Algebra

section TwoTermEndOpCalculus

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

/-- Element of `(End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ` represented by a two-term cochain map
`(f₁, f₀)` with `leafSlideDiff ≫ f₀ = f₁ ≫ leafSlideDiff`. -/
noncomputable def leafSlideEndOpOf
    (f₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd) :
    (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  MulOpposite.op (End.of
    (TauCeti.HomotopyCategory.Bounded.twoTermHom
      (leafSlideDiff K Γ h₀ hd) (leafSlideDiff K Γ h₀ hd) f₁ f₀ hf))

theorem leafSlideEndOpOf_congr
    {f₁ g₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀))}
    {f₀ g₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀}
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd)
    (hg : leafSlideDiff K Γ h₀ hd ≫ g₀ = g₁ ≫ leafSlideDiff K Γ h₀ hd)
    (h₁ : f₁ = g₁) (h₀_eq : f₀ = g₀) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf = leafSlideEndOpOf K Γ h₀ hd g₁ g₀ hg := by
  subst h₁
  subst h₀_eq
  rfl

@[simp]
theorem leafSlideEndOpOf_zero :
    leafSlideEndOpOf K Γ h₀ hd 0 0 (by rw [comp_zero, zero_comp]) = 0 := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_zero
    (leafSlideDiff K Γ h₀ hd) (leafSlideDiff K Γ h₀ hd)

@[simp]
theorem leafSlideEndOpOf_one :
    leafSlideEndOpOf K Γ h₀ hd (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) = 1 := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_id (leafSlideDiff K Γ h₀ hd)

theorem leafSlideEndOpOf_add
    (f₁ g₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ g₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd)
    (hg : leafSlideDiff K Γ h₀ hd ≫ g₀ = g₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf + leafSlideEndOpOf K Γ h₀ hd g₁ g₀ hg =
      leafSlideEndOpOf K Γ h₀ hd (f₁ + g₁) (f₀ + g₀)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, hf, hg]) := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_add _ _ f₁ f₀ hf g₁ g₀ hg

theorem leafSlideEndOpOf_sub
    (f₁ g₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ g₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd)
    (hg : leafSlideDiff K Γ h₀ hd ≫ g₀ = g₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf - leafSlideEndOpOf K Γ h₀ hd g₁ g₀ hg =
      leafSlideEndOpOf K Γ h₀ hd (f₁ - g₁) (f₀ - g₀)
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, hf, hg]) := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_sub _ _ f₁ f₀ hf g₁ g₀ hg

theorem leafSlideEndOpOf_smul (c : K)
    (f₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd) :
    c • leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf =
      leafSlideEndOpOf K Γ h₀ hd (c • f₁) (c • f₀)
        (by rw [Linear.comp_smul, Linear.smul_comp, hf]) := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_smul _ _ c f₁ f₀ hf

theorem leafSlideEndOpOf_mul
    (f₁ g₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ g₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd)
    (hg : leafSlideDiff K Γ h₀ hd ≫ g₀ = g₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf * leafSlideEndOpOf K Γ h₀ hd g₁ g₀ hg =
      leafSlideEndOpOf K Γ h₀ hd (f₁ ≫ g₁) (f₀ ≫ g₀)
        (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) := by
  apply MulOpposite.unop_injective
  apply End.ext
  unfold leafSlideEndOpOf
  rw [MulOpposite.unop_mul, End.mul_asHom]
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_comp _ _ _ f₁ f₀ hf g₁ g₀ hg

theorem leafSlideEndOpOf_eq_iff
    (f₁ g₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ g₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd)
    (hg : leafSlideDiff K Γ h₀ hd ≫ g₀ = g₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf = leafSlideEndOpOf K Γ h₀ hd g₁ g₀ hg ↔
      ∃ h : leafSlideTermZeroObj K Γ h₀ ⟶ projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)),
        f₁ = leafSlideDiff K Γ h₀ hd ≫ h + g₁ ∧ f₀ = h ≫ leafSlideDiff K Γ h₀ hd + g₀ := by
  unfold leafSlideEndOpOf
  rw [MulOpposite.op_inj, End.ext_iff]
  exact TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_iff _ _ f₁ f₀ hf g₁ g₀ hg

theorem leafSlideEndOpOf_eq_zero_iff
    (f₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (f₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
    (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf = 0 ↔
      ∃ h : leafSlideTermZeroObj K Γ h₀ ⟶ projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)),
        f₁ = leafSlideDiff K Γ h₀ hd ≫ h ∧ f₀ = h ≫ leafSlideDiff K Γ h₀ hd := by
  rw [← leafSlideEndOpOf_zero K Γ h₀ hd, leafSlideEndOpOf_eq_iff]
  simp only [add_zero]

theorem exists_leafSlideEndOpOf
    (φ : (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ) :
    ∃ (f₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
        projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
      (f₀ : leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀)
      (hf : leafSlideDiff K Γ h₀ hd ≫ f₀ = f₁ ≫ leafSlideDiff K Γ h₀ hd),
      φ = leafSlideEndOpOf K Γ h₀ hd f₁ f₀ hf := by
  obtain ⟨f₁, f₀, hf, hφ⟩ :=
    TauCeti.HomotopyCategory.Bounded.exists_twoTermHom (φ.unop.asHom)
  refine ⟨f₁, f₀, hf, ?_⟩
  apply MulOpposite.unop_injective
  apply End.ext
  exact hφ

end TwoTermEndOpCalculus

section AngleClassification

theorem IsLeafSlideAngle.σ_partner_σ {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    Γ.σ (Γ.partner (Γ.σ h₀)) = Γ.partner (Γ.σ h₀) := by
  have hp := Γ.σ_pow_valency_apply (Γ.partner (Γ.σ h₀))
  rwa [hd.valency_partner_σ_eq_one, pow_one] at hp

section BrauerTreeProps

variable {H : Type u} [Fintype H] {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}

theorem IsLeafSlideAngle.polygonOf_σ_σ_ne_polygonOf_σ (hd : IsLeafSlideAngle Γ h₀) :
    Γ.polygonOf (Γ.σ (Γ.σ h₀)) ≠ Γ.polygonOf (Γ.σ h₀) := by
  intro hp
  have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf (Γ.σ h₀))
  by_cases hEq : Γ.σ (Γ.σ h₀) = Γ.σ h₀
  · exact hd.σ_ne_self (Γ.σ.injective hEq)
  · have hpart := hedge.eq_partner_of_ne hp hEq
    have hs := congrArg Γ.s hpart
    rw [Γ.s_σ, Γ.s_σ] at hs
    exact hd.s_partner_σ_ne_s hs.symm

theorem IsLeafSlideAngle.partner_σ_ne_h₀ (hd : IsLeafSlideAngle Γ h₀) :
    Γ.partner (Γ.σ h₀) ≠ h₀ :=
  fun hEq ↦ hd.s_partner_σ_ne_s (congrArg Γ.s hEq)

theorem IsLeafSlideAngle.partner_σ_ne_σ (_hd : IsLeafSlideAngle Γ h₀) :
    Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ :=
  fun hEq ↦ ((Γ.isBrauerTree_iff).mp inferInstance).2.1 (Γ.σ h₀) (congrArg Γ.s hEq)

theorem IsLeafSlideAngle.partner_σ_ne_symm_partner (hd : IsLeafSlideAngle Γ h₀) :
    Γ.partner (Γ.σ h₀) ≠ Γ.σ.symm (Γ.partner h₀) := by
  intro hEq
  have hs := congrArg Γ.s hEq
  rw [Γ.s_σ_symm] at hs
  exact hd.s_partner_ne_s_partner_σ hs.symm

theorem IsLeafSlideAngle.polygonOf_eq_polygonOf_σ_iff (_hd : IsLeafSlideAngle Γ h₀) {x : H} :
    Γ.polygonOf x = Γ.polygonOf (Γ.σ h₀) ↔ x = Γ.σ h₀ ∨ x = Γ.partner (Γ.σ h₀) := by
  constructor
  · intro hp
    by_cases hEq : x = Γ.σ h₀
    · exact Or.inl hEq
    · have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf (Γ.σ h₀))
      exact Or.inr (hedge.eq_partner_of_ne hp hEq)
  · rintro (rfl | rfl)
    · rfl
    · exact Γ.polygonOf_partner (Γ.σ h₀)

theorem IsLeafSlideAngle.polygonOf_ne_polygonOf_σ_of_ne (hd : IsLeafSlideAngle Γ h₀) {x : H}
    (hx₁ : x ≠ Γ.σ h₀) (hxp₁ : x ≠ Γ.partner (Γ.σ h₀)) :
    Γ.polygonOf x ≠ Γ.polygonOf (Γ.σ h₀) := by
  intro hp
  rcases hd.polygonOf_eq_polygonOf_σ_iff.mp hp with h | h
  · exact hx₁ h
  · exact hxp₁ h

theorem IsLeafSlideAngle.polygonOf_σ_ne_polygonOf_σ_of_ne (hd : IsLeafSlideAngle Γ h₀) {x : H}
    (hx₀ : x ≠ h₀) (hxp₁ : x ≠ Γ.partner (Γ.σ h₀)) :
    Γ.polygonOf (Γ.σ x) ≠ Γ.polygonOf (Γ.σ h₀) := by
  intro hp
  rcases hd.polygonOf_eq_polygonOf_σ_iff.mp hp with h | h
  · exact hx₀ (Γ.σ.injective h)
  · have hs : Γ.s x = Γ.s (Γ.partner (Γ.σ h₀)) := by
      rw [← h, Γ.s_σ]
    exact hxp₁ (hd.eq_partner_σ_of_s_eq hs)

end BrauerTreeProps

theorem IsLeafSlideAngle.leafSlidePerm_partner_σ {H : Type u} [Fintype H] [DecidableEq H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    leafSlidePerm Γ h₀ (Γ.partner (Γ.σ h₀)) = Γ.partner (Γ.σ h₀) := by
  rw [leafSlidePerm_apply_of_ne Γ h₀ hd.partner_σ_ne_h₀ hd.partner_σ_ne_σ
    hd.partner_σ_ne_symm_partner, hd.σ_partner_σ]

theorem IsLeafSlideAngle.polygonOf_leafSlidePerm_eq_polygonOf_σ_iff
    {H : Type u} [Fintype H] [DecidableEq H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}
    (hd : IsLeafSlideAngle Γ h₀) {x : H} :
    Γ.polygonOf (leafSlidePerm Γ h₀ x) = Γ.polygonOf (Γ.σ h₀) ↔
      x = Γ.σ.symm (Γ.partner h₀) ∨ x = Γ.partner (Γ.σ h₀) := by
  rw [hd.polygonOf_eq_polygonOf_σ_iff]
  constructor
  · rintro (h | h)
    · rw [← leafSlidePerm_apply_symm_partner hd] at h
      exact Or.inl ((leafSlidePerm Γ h₀).injective h)
    · rw [← hd.leafSlidePerm_partner_σ] at h
      exact Or.inr ((leafSlidePerm Γ h₀).injective h)
  · rintro (rfl | rfl)
    · exact Or.inl (leafSlidePerm_apply_symm_partner hd)
    · exact Or.inr hd.leafSlidePerm_partner_σ

end AngleClassification

section OrbitAndCycleCorners

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

theorem fromFullPathAlgHom_fullOrbit_mem_projCorner (y : H) (m : ℕ) :
    let _ : Γ.IsNondegenerate := hd.isNondegenerate
    Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y m)) ∈
      Γ.projCorner K (Γ.polygonOf ((Γ.σ ^ m) y)) (Γ.polygonOf y) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  rw [Γ.mem_projCorner_iff K]
  have hl : vertexIdempotent K (Γ.fullVertex ((Γ.σ ^ m) y)) *
      ofPath (Γ.fullOrbitTotalPath y m) = ofPath (Γ.fullOrbitTotalPath y m) := by
    rw [fullOrbitTotalPath_def, vertexIdempotent_mul_ofPath]
  have hr : ofPath (Γ.fullOrbitTotalPath y m) *
      vertexIdempotent K (Γ.fullVertex y) = ofPath (Γ.fullOrbitTotalPath y m) := by
    rw [fullOrbitTotalPath_def, ofPath_mul_vertexIdempotent]
  refine ⟨?_, ?_⟩
  · have hmap := congrArg (Γ.fromFullPathAlgHom K) hl
    rwa [map_mul, Γ.fromFullPathAlgHom_vertexIdempotent K, fullVertex_polygon] at hmap
  · have hmap := congrArg (Γ.fromFullPathAlgHom K) hr
    rwa [map_mul, Γ.fromFullPathAlgHom_vertexIdempotent K, fullVertex_polygon] at hmap

/-- Bundled corner element `Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y m))` in
`e_X Λ_Γ(K) e_Y` for any polygons `X = [σ^m y]` and `Y = [y]`. -/
noncomputable def orbitCorner (X Y : Γ.Polygon) (y : H) (m : ℕ)
    (hX : X = Γ.polygonOf ((Γ.σ ^ m) y)) (hY : Y = Γ.polygonOf y) :
    Γ.projCorner K X Y :=
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  ⟨Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y m)), by
    rw [hX, hY]
    exact fromFullPathAlgHom_fullOrbit_mem_projCorner K Γ h₀ hd y m⟩

/-- Bundled special cycle `C_X ∈ e_X Λ_Γ(K) e_X`. -/
noncomputable def specialCycleCorner (X : Γ.Polygon) : Γ.projCorner K X X :=
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  ⟨Γ.polygonSpecialCycle K X, by
    rw [← BasisIndex.toAlgebra_specialCycle, Γ.mem_projCorner_iff K]
    classical
    refine ⟨?_, ?_⟩
    · rw [Γ.vertexIdem_mul_toAlgebra K, BasisIndex.targetPolygon_specialCycle, ite_eq_left rfl]
    · rw [Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_specialCycle, ite_eq_left rfl]⟩

@[simp]
theorem orbitCorner_coe (X Y : Γ.Polygon) (y : H) (m : ℕ)
    (hX : X = Γ.polygonOf ((Γ.σ ^ m) y)) (hY : Y = Γ.polygonOf y) :
    (orbitCorner K Γ h₀ hd X Y y m hX hY).val =
      (let _ : Γ.IsNondegenerate := hd.isNondegenerate
       Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y m))) := by
  unfold orbitCorner
  rfl

@[simp]
theorem specialCycleCorner_coe (X : Γ.Polygon) :
    (specialCycleCorner K Γ h₀ hd X).val =
      (let _ : Γ.IsNondegenerate := hd.isNondegenerate
       Γ.polygonSpecialCycle K X) := by
  unfold specialCycleCorner
  rfl

theorem orbitCorner_one_val (X Y : Γ.Polygon) (y : H)
    (hX : X = Γ.polygonOf ((Γ.σ ^ 1) y)) (hY : Y = Γ.polygonOf y) :
    (orbitCorner K Γ h₀ hd X Y y 1 hX hY).val =
      (let _ : Γ.IsNondegenerate := hd.isNondegenerate
       Γ.fromFullArrowImage K (Γ.fullArrowOfAngle y)) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  change Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y 1)) = _
  rw [Γ.ofPath_fullOrbitTotalPath_one K y, Γ.fromFullPathAlgHom_ofArrow K]

theorem orbitCorner_two_h₀_val (X Y : Γ.Polygon)
    (hX : X = Γ.polygonOf ((Γ.σ ^ 2) h₀)) (hY : Y = Γ.polygonOf h₀) :
    (orbitCorner K Γ h₀ hd X Y h₀ 2 hX hY).val =
      Γ.arrowElem K (Γ.σ h₀) ((Γ.s_σ h₀).symm ▸ hd.not_isTruncated_s) *
        Γ.arrowElem K h₀ hd.not_isTruncated_s := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  change Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath h₀ 2)) = _
  rw [Γ.ofPath_fullOrbitTotalPath_succ K h₀ 1, pow_one,
    Γ.ofPath_fullOrbitTotalPath_one K h₀, map_mul,
    Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated K (Γ.σ h₀)
      ((Γ.s_σ h₀).symm ▸ hd.not_isTruncated_s),
    Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated K h₀ hd.not_isTruncated_s]

theorem orbitCorner_eq_specialCycleCorner (x : H)
    (hX : Γ.polygonOf x = Γ.polygonOf ((Γ.σ ^ Γ.specialCycleLength x) x)) :
    orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf x) x (Γ.specialCycleLength x) hX rfl =
      specialCycleCorner K Γ h₀ hd (Γ.polygonOf x) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  apply Subtype.ext
  change Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath x (Γ.specialCycleLength x))) =
    Γ.polygonSpecialCycle K (Γ.polygonOf x)
  rw [← fullSpecialCycleTotalPath_def, ← fullSpecialCycleElem_def,
    Γ.fromFullPathAlgHom_fullSpecialCycleElem K x]

theorem projCornerHom_orbitCorner_comp {X Y Z : Γ.Polygon} (y : H) (a b : ℕ)
    (hZ : Z = Γ.polygonOf ((Γ.σ ^ b) ((Γ.σ ^ a) y)))
    (hX₁ : X = Γ.polygonOf ((Γ.σ ^ a) y))
    (hX₂ : X = Γ.polygonOf ((Γ.σ ^ a) y))
    (hY : Y = Γ.polygonOf y)
    (hZ' : Z = Γ.polygonOf ((Γ.σ ^ (a + b)) y)) :
    projCornerHom K Γ Z X (orbitCorner K Γ h₀ hd Z X ((Γ.σ ^ a) y) b hZ hX₁) ≫
      projCornerHom K Γ X Y (orbitCorner K Γ h₀ hd X Y y a hX₂ hY) =
      projCornerHom K Γ Z Y (orbitCorner K Γ h₀ hd Z Y y (a + b) hZ' hY) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  rw [projCornerHom_comp]
  refine congrArg (projCornerHom K Γ Z Y) (Subtype.ext ?_)
  change Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath ((Γ.σ ^ a) y) b)) *
    Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y a)) =
    Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath y (a + b)))
  rw [← map_mul, ← Γ.ofPath_fullOrbitTotalPath_add K y a b]

theorem pivotHom_comp_orbitCorner_symm_partner :
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ _ _
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
          (Γ.σ.symm (Γ.partner h₀)) 1
          (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl) = 0 := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let qp := Γ.σ.symm (Γ.partner h₀)
  rw [leafSlidePivotHom_def, projCornerHom_comp,
    ← projCornerHom_zero K Γ (Γ.polygonOf (Γ.σ h₀)) (Γ.polygonOf qp)]
  refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
  change Γ.arrowElem K h₀ hd.not_isTruncated_s *
    (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf qp) qp 1 _ rfl).val = 0
  rw [orbitCorner_one_val]
  by_cases ht : Γ.IsTruncated (Γ.s qp)
  · rw [Γ.fromFullArrowImage_of_isTruncated K _ ht]
    exact Γ.arrowElem_mul_polygonSpecialCycle K h₀ hd.not_isTruncated_s (Γ.polygonOf qp)
  · rw [Γ.fromFullArrowImage_of_not_isTruncated K (Γ.fullArrowOfAngle qp) ht]
    refine Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K ht hd.not_isTruncated_s ?_
    dsimp only [qp]
    rw [Equiv.apply_symm_apply]
    intro hEq
    exact ((Γ.isBrauerTree_iff).mp inferInstance).2.1 h₀ (congrArg Γ.s hEq.symm)

theorem pivotHom_comp_specialCycleCorner :
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)) = 0 := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  unfold specialCycleCorner
  rw [leafSlidePivotHom_def, projCornerHom_comp, ← projCornerHom_zero K Γ _ _]
  refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
  exact Γ.arrowElem_mul_polygonSpecialCycle K h₀ hd.not_isTruncated_s (Γ.polygonOf h₀)

/-- Polygon idempotent in `(End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ` indexed by `X : Γ.Polygon`. -/
noncomputable def leafSlideEndOpIdemPolygon (X : Γ.Polygon) :
    (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ := by
  classical
  exact if hX : X = Γ.polygonOf (Γ.σ h₀) then
    leafSlideEndOpOf K Γ h₀ hd (𝟙 _) (fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀)
      (by rw [Category.id_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, leafSlideDiff_def])
  else
    leafSlideEndOpOf K Γ h₀ hd 0 (πLeafSlideRest K Γ h₀ X hX ≫ ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp])

theorem leafSlideEndOpIdemPolygon_of_eq :
    leafSlideEndOpIdemPolygon K Γ h₀ hd (Γ.polygonOf (Γ.σ h₀)) =
      leafSlideEndOpOf K Γ h₀ hd (𝟙 _) (fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀)
        (by rw [Category.id_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW,
          leafSlideDiff_def]) := by
  classical
  unfold leafSlideEndOpIdemPolygon
  exact dite_eq_left rfl

theorem leafSlideEndOpIdemPolygon_of_ne {X : Γ.Polygon} (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlideEndOpIdemPolygon K Γ h₀ hd X =
      leafSlideEndOpOf K Γ h₀ hd 0 (πLeafSlideRest K Γ h₀ X hX ≫ ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  classical
  unfold leafSlideEndOpIdemPolygon
  exact dite_eq_right hX

/-- Canonical special-cycle endomorphism in `(End T)ᵐᵒᵖ` associated to a polygon `X : Γ.Polygon`. -/
noncomputable def leafSlideEndOpSpecialCycle (X : Γ.Polygon) :
    (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ := by
  classical
  exact if hX : X = Γ.polygonOf (Γ.σ h₀) then
    leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)) ≫
        inlLeafSlideW K Γ h₀)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        pivotHom_comp_specialCycleCorner, zero_comp])
  else
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ X hX ≫
        projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd X) ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp])

theorem leafSlideEndOpSpecialCycle_of_eq :
    leafSlideEndOpSpecialCycle K Γ h₀ hd (Γ.polygonOf (Γ.σ h₀)) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)) ≫
          inlLeafSlideW K Γ h₀)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          pivotHom_comp_specialCycleCorner, zero_comp]) := by
  classical
  unfold leafSlideEndOpSpecialCycle
  exact dite_eq_left rfl

theorem leafSlideEndOpSpecialCycle_of_ne {X : Γ.Polygon} (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlideEndOpSpecialCycle K Γ h₀ hd X =
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ X hX ≫
          projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd X) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  classical
  unfold leafSlideEndOpSpecialCycle
  exact dite_eq_right hX

private theorem leafSlideDiff_comp_sum_rest
    (s : Finset {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}) :
    leafSlideDiff K Γ h₀ hd ≫
      (∑ x ∈ s, πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property) =
      (0 : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
        projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀))) ≫
        leafSlideDiff K Γ h₀ hd := by
  rw [zero_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]

end OrbitAndCycleCorners

section VertexIdempotentsAndArrows

variable (K : Type w) [Field K] {H : Type u} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

/-- Vertex idempotent in `(End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ` indexed by
`u : (leafSlideConfig Γ h₀ hd).FullQuiverVertex`. -/
noncomputable def leafSlideEndOpIdem
    (u : (leafSlideConfig Γ h₀ hd).FullQuiverVertex) :
    (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd u.polygon)

theorem leafSlideEndOpIdem_def (u : (leafSlideConfig Γ h₀ hd).FullQuiverVertex) :
    leafSlideEndOpIdem K Γ h₀ hd u =
      leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd u.polygon) := by
  unfold leafSlideEndOpIdem
  rfl

theorem completeOrthogonalIdempotents_leafSlideEndOpIdem
    [Fintype (leafSlideConfig Γ h₀ hd).FullQuiverVertex] :
    CompleteOrthogonalIdempotents (leafSlideEndOpIdem K Γ h₀ hd) := by
  classical
  let _ : Fintype Γ.Polygon := Fintype.ofFinite Γ.Polygon
  let _ : Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} := Fintype.ofFinite _
  refine ⟨⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [IsIdempotentElem]
    unfold leafSlideEndOpIdem
    by_cases hX : leafSlidePolygonEquiv hd u.polygon = Γ.polygonOf (Γ.σ h₀)
    · rw [hX, leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_mul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (Category.id_comp _) ?_
      rw [Category.assoc, ← Category.assoc (inlLeafSlideW K Γ h₀),
        inlLeafSlideW_fstLeafSlideW, Category.id_comp]
    · rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX, leafSlideEndOpOf_mul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
      rw [Category.assoc, ← Category.assoc (ιLeafSlideRest K Γ h₀ _ hX),
        ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp]
  · unfold leafSlideEndOpIdem
    have hne : leafSlidePolygonEquiv hd u.polygon ≠ leafSlidePolygonEquiv hd v.polygon :=
      fun heq ↦ huv (FullQuiverVertex.ext ((leafSlidePolygonEquiv hd).injective heq))
    let X := leafSlidePolygonEquiv hd u.polygon
    let Y := leafSlidePolygonEquiv hd v.polygon
    change leafSlideEndOpIdemPolygon K Γ h₀ hd X * leafSlideEndOpIdemPolygon K Γ h₀ hd Y = 0
    rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
    by_cases hX : X = Γ.polygonOf (Γ.σ h₀)
    · have hY : Y ≠ Γ.polygonOf (Γ.σ h₀) := fun hY' ↦ hne (hX.trans hY'.symm)
      rw [hX, leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hY,
        leafSlideEndOpOf_mul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ comp_zero ?_
      rw [Category.assoc, ← Category.assoc (inlLeafSlideW K Γ h₀),
        inlLeafSlideW_πLeafSlideRest, zero_comp, comp_zero]
    · by_cases hY : Y = Γ.polygonOf (Γ.σ h₀)
      · rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX, hY, leafSlideEndOpIdemPolygon_of_eq,
          leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
        rw [Category.assoc, ← Category.assoc (ιLeafSlideRest K Γ h₀ X hX),
            ιLeafSlideRest_fstLeafSlideW, zero_comp, comp_zero]
      · rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX,
          leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hY, leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
        rw [Category.assoc, ← Category.assoc (ιLeafSlideRest K Γ h₀ X hX),
          ιLeafSlideRest_πLeafSlideRest_of_ne K Γ h₀ hX hY hne, zero_comp, comp_zero]
  · have hbij : ∑ u : (leafSlideConfig Γ h₀ hd).FullQuiverVertex,
        leafSlideEndOpIdem K Γ h₀ hd u =
        ∑ X : Γ.Polygon, leafSlideEndOpIdemPolygon K Γ h₀ hd X := by
      let eqv := (FullQuiverVertex.equivPolygon (leafSlideConfig Γ h₀ hd)).trans
        (leafSlidePolygonEquiv hd)
      exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    rw [hbij, ← Finset.add_sum_erase Finset.univ
      (fun X ↦ leafSlideEndOpIdemPolygon K Γ h₀ hd X)
      (Finset.mem_univ (Γ.polygonOf (Γ.σ h₀)))]
    have hsub : ∑ X ∈ Finset.univ.erase (Γ.polygonOf (Γ.σ h₀)),
        leafSlideEndOpIdemPolygon K Γ h₀ hd X =
        ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
          leafSlideEndOpOf K Γ h₀ hd 0
            (πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property)
            (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun X hX ↦ ⟨⟨X, (Finset.mem_erase.mp hX).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ (leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd x.property).symm)
    have hsum_lift : ∀ (s : Finset {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}),
        ∑ x ∈ s, leafSlideEndOpOf K Γ h₀ hd 0
          (πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property)
          (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) =
        leafSlideEndOpOf K Γ h₀ hd 0
          (∑ x ∈ s, πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property)
          (leafSlideDiff_comp_sum_rest K Γ h₀ hd s) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ← leafSlideEndOpOf_zero K Γ h₀ hd]
        exact leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl Finset.sum_empty.symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, leafSlideEndOpOf_add]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (zero_add 0) ?_
        exact (Finset.sum_insert
          (f := fun x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} ↦
            πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property)
                ha).symm
    rw [hsub, hsum_lift Finset.univ, leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_add,
      ← leafSlideEndOpOf_one K Γ h₀ hd]
    exact leafSlideEndOpOf_congr K Γ h₀ hd _ _ (add_zero _) (leafSlideTermZeroObj_total K Γ h₀)

/-- Degree-`0` component `M₀ ⟶ M₀` assigned to an angle `f : H` of `leafSlideConfig Γ h₀ hd`. -/
noncomputable def leafSlideAngleZeroHom (f : H) :
    leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀ :=
  if hf₁ : f = Γ.σ h₀ then
    πLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm ≫
      inlLeafSlideW K Γ h₀
  else if hfp₁ : f = Γ.partner (Γ.σ h₀) then
    fstLeafSlideW K Γ h₀ ≫
      projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)) ≫
      inlLeafSlideW K Γ h₀
  else if _hfq : f = Γ.σ.symm (Γ.partner h₀) then
    fstLeafSlideW K Γ h₀ ≫
      projCornerHom K Γ _ _
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
          (Γ.σ.symm (Γ.partner h₀)) 1
          (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl) ≫
      ιLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
        hd.polygonOf_symm_partner_ne_polygonOf_σ
  else if hf₀ : f = h₀ then
    πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) hd.polygonOf_σ_σ_ne_polygonOf_σ ≫
      projCornerHom K Γ _ _
        (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf h₀) h₀ 2
          (by rw [pow_two, Equiv.Perm.mul_apply]) rfl) ≫
      ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm
  else
    πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ f))
        (hd.polygonOf_σ_ne_polygonOf_σ_of_ne hf₀ hfp₁) ≫
      projCornerHom K Γ _ _
        (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ f)) (Γ.polygonOf f) f 1
          (by rw [pow_one]) rfl) ≫
      ιLeafSlideRest K Γ h₀ (Γ.polygonOf f) (hd.polygonOf_ne_polygonOf_σ_of_ne hf₁ hfp₁)

theorem leafSlideAngleZeroHom_σ :
    leafSlideAngleZeroHom K Γ h₀ hd (Γ.σ h₀) =
      πLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm ≫
        inlLeafSlideW K Γ h₀ := by
  unfold leafSlideAngleZeroHom
  exact dite_eq_left rfl

theorem leafSlideAngleZeroHom_partner_σ :
    leafSlideAngleZeroHom K Γ h₀ hd (Γ.partner (Γ.σ h₀)) =
      fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)) ≫
        inlLeafSlideW K Γ h₀ := by
  unfold leafSlideAngleZeroHom
  rw [dite_eq_right hd.partner_σ_ne_σ, dite_eq_left rfl]

theorem leafSlideAngleZeroHom_symm_partner :
    leafSlideAngleZeroHom K Γ h₀ hd (Γ.σ.symm (Γ.partner h₀)) =
      fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ _ _
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
            (Γ.σ.symm (Γ.partner h₀)) 1
            (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl) ≫
        ιLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
          hd.polygonOf_symm_partner_ne_polygonOf_σ := by
  unfold leafSlideAngleZeroHom
  rw [dite_eq_right hd.symm_partner_ne_σ, dite_eq_right hd.partner_σ_ne_symm_partner.symm,
    dite_eq_left rfl]

theorem leafSlideAngleZeroHom_h₀ :
    leafSlideAngleZeroHom K Γ h₀ hd h₀ =
      πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) hd.polygonOf_σ_σ_ne_polygonOf_σ ≫
        projCornerHom K Γ _ _
          (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf h₀) h₀ 2
            (by rw [pow_two, Equiv.Perm.mul_apply]) rfl) ≫
        ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm := by
  unfold leafSlideAngleZeroHom
  rw [dite_eq_right hd.σ_ne_self.symm, dite_eq_right hd.partner_σ_ne_h₀.symm,
    dite_eq_right hd.symm_partner_ne_h₀.symm, dite_eq_left rfl]

theorem leafSlideAngleZeroHom_other {f : H}
    (hf₁ : f ≠ Γ.σ h₀) (hfp₁ : f ≠ Γ.partner (Γ.σ h₀))
    (hfq : f ≠ Γ.σ.symm (Γ.partner h₀)) (hf₀ : f ≠ h₀) :
    leafSlideAngleZeroHom K Γ h₀ hd f =
      πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ f))
          (hd.polygonOf_σ_ne_polygonOf_σ_of_ne hf₀ hfp₁) ≫
        projCornerHom K Γ _ _
          (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ f)) (Γ.polygonOf f) f 1
            (by rw [pow_one]) rfl) ≫
        ιLeafSlideRest K Γ h₀ (Γ.polygonOf f) (hd.polygonOf_ne_polygonOf_σ_of_ne hf₁ hfp₁) := by
  unfold leafSlideAngleZeroHom
  rw [dite_eq_right hf₁, dite_eq_right hfp₁, dite_eq_right hfq, dite_eq_right hf₀]

theorem leafSlideDiff_comp_leafSlideAngleZeroHom (f : H) :
    leafSlideDiff K Γ h₀ hd ≫ leafSlideAngleZeroHom K Γ h₀ hd f = 0 := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  by_cases hf₁ : f = Γ.σ h₀
  · subst f
    rw [leafSlideAngleZeroHom_σ, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
  · by_cases hfp₁ : f = Γ.partner (Γ.σ h₀)
    · subst f
      rw [leafSlideAngleZeroHom_partner_σ, ← Category.assoc, leafSlideDiff_fstLeafSlideW,
        ← Category.assoc, pivotHom_comp_specialCycleCorner, zero_comp]
    · by_cases hfq : f = Γ.σ.symm (Γ.partner h₀)
      · subst f
        rw [leafSlideAngleZeroHom_symm_partner, ← Category.assoc, leafSlideDiff_fstLeafSlideW,
          ← Category.assoc, pivotHom_comp_orbitCorner_symm_partner, zero_comp]
      · by_cases hf₀ : f = h₀
        · subst f
          rw [leafSlideAngleZeroHom_h₀, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
        · rw [leafSlideAngleZeroHom_other K Γ h₀ hd hf₁ hfp₁ hfq hf₀, ← Category.assoc,
            leafSlideDiff_πLeafSlideRest, zero_comp]

/-- Arrow image in `(End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ` for an arrow `α : u ⟶ v` of
`(leafSlideConfig Γ h₀ hd).FullQuiverVertex`. -/
noncomputable def leafSlideEndOpAngle
    {u v : (leafSlideConfig Γ h₀ hd).FullQuiverVertex} (α : u ⟶ v) :
    (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  leafSlideEndOpOf K Γ h₀ hd 0 (leafSlideAngleZeroHom K Γ h₀ hd α.angle)
    (by rw [zero_comp, leafSlideDiff_comp_leafSlideAngleZeroHom])

theorem leafSlideEndOpAngle_def
    {u v : (leafSlideConfig Γ h₀ hd).FullQuiverVertex} (α : u ⟶ v) :
    leafSlideEndOpAngle K Γ h₀ hd α =
      leafSlideEndOpOf K Γ h₀ hd 0 (leafSlideAngleZeroHom K Γ h₀ hd α.angle)
        (by rw [zero_comp, leafSlideDiff_comp_leafSlideAngleZeroHom]) := by
  unfold leafSlideEndOpAngle
  rfl

theorem leafSlideEndOpIdem_mul_leafSlideEndOpAngle
    {u v : (leafSlideConfig Γ h₀ hd).FullQuiverVertex} (α : u ⟶ v) :
    leafSlideEndOpIdem K Γ h₀ hd v * leafSlideEndOpAngle K Γ h₀ hd α =
      leafSlideEndOpAngle K Γ h₀ hd α := by
  rcases α with ⟨f, hsrc, htgt⟩
  have hv : leafSlidePolygonEquiv hd v.polygon =
      Γ.polygonOf (leafSlidePerm Γ h₀ f) := by
    have ht := congrArg FullQuiverVertex.polygon htgt
    rw [fullVertex_polygon, leafSlideConfig_σ] at ht
    rw [← ht, leafSlidePolygonEquiv_polygonOf]
  unfold leafSlideEndOpIdem leafSlideEndOpAngle
  dsimp only
  rw [hv]
  by_cases hf₁ : f = Γ.σ h₀
  · subst f
    have hp : Γ.polygonOf (leafSlidePerm Γ h₀ (Γ.σ h₀)) = Γ.polygonOf h₀ := by
      rw [leafSlidePerm_apply_σ, Γ.polygonOf_partner]
    rw [hp, leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hd.polygonOf_σ_ne_polygonOf.symm,
      leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    rw [leafSlideAngleZeroHom_σ, Category.assoc,
      ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
      Category.id_comp]
  · by_cases hfp₁ : f = Γ.partner (Γ.σ h₀)
    · subst f
      have hp : Γ.polygonOf (leafSlidePerm Γ h₀ (Γ.partner (Γ.σ h₀))) =
          Γ.polygonOf (Γ.σ h₀) := by
        rw [hd.leafSlidePerm_partner_σ, Γ.polygonOf_partner]
      rw [hp, leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_mul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (Category.id_comp 0) ?_
      rw [leafSlideAngleZeroHom_partner_σ, Category.assoc,
        ← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp]
    · by_cases hfq : f = Γ.σ.symm (Γ.partner h₀)
      · subst f
        rw [leafSlidePerm_apply_symm_partner hd, leafSlideEndOpIdemPolygon_of_eq,
          leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (Category.id_comp 0) ?_
        rw [leafSlideAngleZeroHom_symm_partner, Category.assoc,
          ← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp]
      · by_cases hf₀ : f = h₀
        · subst f
          rw [leafSlidePerm_apply_h₀ hd,
            leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hd.polygonOf_σ_σ_ne_polygonOf_σ,
            leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
          rw [leafSlideAngleZeroHom_h₀, Category.assoc,
            ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
            Category.id_comp]
        · rw [leafSlidePerm_apply_of_ne Γ h₀ hf₀ hf₁ hfq,
            leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd
              (hd.polygonOf_σ_ne_polygonOf_σ_of_ne hf₀ hfp₁),
            leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
          rw [leafSlideAngleZeroHom_other K Γ h₀ hd hf₁ hfp₁ hfq hf₀, Category.assoc,
            ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
            Category.id_comp]

theorem leafSlideEndOpAngle_mul_leafSlideEndOpIdem
    {u v : (leafSlideConfig Γ h₀ hd).FullQuiverVertex} (α : u ⟶ v) :
    leafSlideEndOpAngle K Γ h₀ hd α * leafSlideEndOpIdem K Γ h₀ hd u =
      leafSlideEndOpAngle K Γ h₀ hd α := by
  rcases α with ⟨f, hsrc, htgt⟩
  have hu : leafSlidePolygonEquiv hd u.polygon = Γ.polygonOf f := by
    have hs := congrArg FullQuiverVertex.polygon hsrc
    rw [fullVertex_polygon] at hs
    rw [← hs, leafSlidePolygonEquiv_polygonOf]
  unfold leafSlideEndOpIdem leafSlideEndOpAngle
  dsimp only
  rw [hu]
  by_cases hf₁ : f = Γ.σ h₀
  · subst f
    rw [leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    rw [leafSlideAngleZeroHom_σ, Category.assoc,
      ← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp]
  · by_cases hfp₁ : f = Γ.partner (Γ.σ h₀)
    · subst f
      rw [Γ.polygonOf_partner (Γ.σ h₀), leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_mul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
      rw [leafSlideAngleZeroHom_partner_σ, Category.assoc, Category.assoc,
        ← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp]
    · by_cases hfq : f = Γ.σ.symm (Γ.partner h₀)
      · subst f
        rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hd.polygonOf_symm_partner_ne_polygonOf_σ,
          leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ comp_zero ?_
        rw [leafSlideAngleZeroHom_symm_partner, Category.assoc, Category.assoc,
          ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
          Category.id_comp]
      · by_cases hf₀ : f = h₀
        · subst f
          rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hd.polygonOf_σ_ne_polygonOf.symm,
            leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ comp_zero ?_
          rw [leafSlideAngleZeroHom_h₀, Category.assoc, Category.assoc,
            ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
            Category.id_comp]
        · rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd
              (hd.polygonOf_ne_polygonOf_σ_of_ne hf₁ hfp₁),
            leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ comp_zero ?_
          rw [leafSlideAngleZeroHom_other K Γ h₀ hd hf₁ hfp₁ hfq hf₀, Category.assoc,
            Category.assoc, ← Category.assoc (ιLeafSlideRest K Γ h₀ _ _),
            ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp]

/-- Unital `K`-algebra homomorphism `k Q̃_{Γ'} →ₐ[K] (End T)ᵐᵒᵖ` lifted from
`leafSlideEndOpIdem` and `leafSlideEndOpAngle`. -/
noncomputable def leafSlidePathToEndOpAlgHom :
    pathAlgebra K (leafSlideConfig Γ h₀ hd).FullQuiverVertex →ₐ[K]
      (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  let _ : Fintype (leafSlideConfig Γ h₀ hd).FullQuiverVertex := Fintype.ofFinite _
  liftAlgHomOfArrows K (leafSlideEndOpIdem K Γ h₀ hd)
    (completeOrthogonalIdempotents_leafSlideEndOpIdem K Γ h₀ hd)
    (leafSlideEndOpAngle K Γ h₀ hd)
    (leafSlideEndOpIdem_mul_leafSlideEndOpAngle K Γ h₀ hd)
    (leafSlideEndOpAngle_mul_leafSlideEndOpIdem K Γ h₀ hd)

@[simp]
theorem leafSlidePathToEndOpAlgHom_vertexIdempotent
    (u : (leafSlideConfig Γ h₀ hd).FullQuiverVertex) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd (vertexIdempotent K u) =
      leafSlideEndOpIdem K Γ h₀ hd u := by
  let _ : Fintype (leafSlideConfig Γ h₀ hd).FullQuiverVertex := Fintype.ofFinite _
  unfold leafSlidePathToEndOpAlgHom
  exact liftAlgHomOfArrows_vertexIdempotent K _ _ _ _ _ u

theorem leafSlidePathToEndOpAlgHom_ofArrow
    {u v : (leafSlideConfig Γ h₀ hd).FullQuiverVertex} (α : u ⟶ v) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd (ofArrow α) =
      leafSlideEndOpAngle K Γ h₀ hd α := by
  let _ : Fintype (leafSlideConfig Γ h₀ hd).FullQuiverVertex := Fintype.ofFinite _
  unfold leafSlidePathToEndOpAlgHom
  rw [ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath]

end VertexIdempotentsAndArrows

end PaperLib.BrauerTreeDerived
