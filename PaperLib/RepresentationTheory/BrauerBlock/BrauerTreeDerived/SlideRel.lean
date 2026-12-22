/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.SlideHom

/-!
# Special-Cycle and Monomial Relation Vanishing for the Leaf-Slide Homomorphism

For a Brauer tree `Γ` over a field `K` and a Kauer leaf-slide angle `hd : IsLeafSlideAngle Γ h₀`
with modified Brauer tree `Γ' := leafSlideConfig Γ h₀ hd` and two-term tilting complex
`T := leafSlideTiltingObj K Γ h₀ hd`, this module proves that `leafSlidePathToEndOpAlgHom` maps
every unpruned special cycle `fullSpecialCycleElem K x` to `leafSlideEndOpSpecialCycle` of
`Γ.polygonOf x`, annihilates `fullBC1Set` and `fullBC2Set`, and descends to the `K`-algebra
homomorphism `leafSlideToEndOpAlgHom : Γ'.FullBrauerAlgebra K →ₐ[K] (End T)ᵐᵒᵖ`.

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

section CornerPowerHelpers

theorem corner_pow_mem (K : Type w) [Field K] {H : Type u} [Finite H] (Γ : BrauerConfiguration H)
    {X : Γ.Polygon} (a : Γ.projCorner K X X) :
    ∀ (m : ℕ), 1 ≤ m → a.val ^ m ∈ Γ.projCorner K X X
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    rw [pow_one]
    exact a.property
  | n + 2, _ => by
    rw [pow_succ]
    exact Γ.mul_mem_projCorner K (corner_pow_mem K Γ a (n + 1) (by omega)) a.property

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

theorem pivot_comp_corner_pow_eq_zero
    (a : Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
    (ha : leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) a = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀)
        ⟨a.val ^ m, corner_pow_mem K Γ a m hm⟩ = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  cases d with
  | zero =>
    have ha1 : (⟨a.val ^ 1, corner_pow_mem K Γ a 1 hm⟩ : Γ.projCorner K _ _) = a :=
      Subtype.ext (pow_one a.val)
    rw [ha1, ha]
  | succ d =>
    have hpow : (⟨a.val ^ (d + 2), corner_pow_mem K Γ a (d + 2) hm⟩ : Γ.projCorner K _ _) =
        ⟨a.val * a.val ^ (d + 1),
          Γ.mul_mem_projCorner K a.property (corner_pow_mem K Γ a (d + 1) (by omega))⟩ :=
      Subtype.ext (pow_succ' a.val (d + 1))
    rw [hpow,
      ← projCornerHom_comp K Γ _ _ _ a ⟨a.val ^ (d + 1), corner_pow_mem K Γ a (d + 1) (by omega)⟩,
      ← Category.assoc, ha, zero_comp]

theorem endOp_W_pow (a : Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
    (ha : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ _ _ a = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ a ≫ inlLeafSlideW K Γ h₀)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        ha, zero_comp])) ^ m =
    leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ _ _ ⟨a.val ^ m, corner_pow_mem K Γ a m hm⟩ ≫
        inlLeafSlideW K Γ h₀)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        pivot_comp_corner_pow_eq_zero K Γ h₀ hd a ha m hm, zero_comp]) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero =>
    revert hm
    rw [Nat.zero_add]
    intro hm
    rw [pow_one]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    have h1 : a = ⟨a.val ^ 1, corner_pow_mem K Γ a 1 hm⟩ :=
      Subtype.ext (pow_one a.val).symm
    rw [← h1]
  | succ d ih =>
    rw [pow_succ, ih (by omega), leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    simp only [Category.assoc]
    rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp,
      ← Category.assoc
        (projCornerHom K Γ _ _ ⟨a.val ^ (d + 1), corner_pow_mem K Γ a (d + 1) (by omega)⟩),
      projCornerHom_comp]
    have hsucc : (⟨a.val ^ (d + 1) * a.val,
        Γ.mul_mem_projCorner K (corner_pow_mem K Γ a (d + 1) (by omega)) a.property⟩ :
        Γ.projCorner K _ _) = ⟨a.val ^ (d + 2), corner_pow_mem K Γ a (d + 2) (by omega)⟩ :=
      Subtype.ext (pow_succ a.val (d + 1)).symm
    rw [hsucc]

theorem endOp_rest_pow {X : Γ.Polygon} (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (a : Γ.projCorner K X X) (m : ℕ) (hm : 1 ≤ m) :
    (leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ X hX ≫ projCornerHom K Γ _ _ a ≫ ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp])) ^ m =
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ X hX ≫
        projCornerHom K Γ _ _ ⟨a.val ^ m, corner_pow_mem K Γ a m hm⟩ ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero =>
    revert hm
    rw [Nat.zero_add]
    intro hm
    rw [pow_one]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    have h1 : a = ⟨a.val ^ 1, corner_pow_mem K Γ a 1 hm⟩ :=
      Subtype.ext (pow_one a.val).symm
    rw [← h1]
  | succ d ih =>
    rw [pow_succ, ih (by omega), leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ X hX), ιLeafSlideRest_πLeafSlideRest_self,
      Category.id_comp,
      ← Category.assoc
        (projCornerHom K Γ _ _ ⟨a.val ^ (d + 1), corner_pow_mem K Γ a (d + 1) (by omega)⟩),
      projCornerHom_comp]
    have hsucc : (⟨a.val ^ (d + 1) * a.val,
        Γ.mul_mem_projCorner K (corner_pow_mem K Γ a (d + 1) (by omega)) a.property⟩ :
        Γ.projCorner K X X) = ⟨a.val ^ (d + 2), corner_pow_mem K Γ a (d + 2) (by omega)⟩ :=
      Subtype.ext (pow_succ a.val (d + 1)).symm
    rw [hsucc]

theorem pivotHom_comp_orbitCorner_to_hp0 (x : H) (hsx : Γ.s x = Γ.s (Γ.partner h₀))
    {Y : Γ.Polygon} (hY : Y = Γ.polygonOf x) :
    let r := Γ.stepExponent x (Γ.partner h₀) hsx
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) Y
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) Y x r
          (by rw [Γ.σ_pow_stepExponent_apply x (Γ.partner h₀) hsx, Γ.polygonOf_partner]) hY) =
      0 := by
  intro r
  have hr_pos : 1 ≤ r := Γ.one_le_stepExponent x (Γ.partner h₀) hsx
  have hr_end : (Γ.σ ^ r) x = Γ.partner h₀ := Γ.σ_pow_stepExponent_apply x (Γ.partner h₀) hsx
  have hqp : (Γ.σ ^ (r - 1)) x = Γ.σ.symm (Γ.partner h₀) := by
    apply Γ.σ.injective
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hr_pos, hr_end]
  rcases eq_or_lt_of_le hr_pos with hr1 | _hr_gt
  · have hx_qp : x = Γ.σ.symm (Γ.partner h₀) := by
      simpa only [← hr1, Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] using hqp
    have hr1' : r = 1 := hr1.symm
    have hY' : Y = Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)) := hY.trans (congrArg Γ.polygonOf hx_qp)
    subst hY'
    have horb_eq : orbitCorner K Γ h₀ hd (Γ.polygonOf h₀)
        (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) x r
        (by rw [hr_end, Γ.polygonOf_partner]) hY =
        orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
          (Γ.σ.symm (Γ.partner h₀)) 1
          (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl := by
      apply Subtype.ext
      rw [orbitCorner_coe, orbitCorner_coe, hx_qp, hr1']
    rw [horb_eq]
    exact pivotHom_comp_orbitCorner_symm_partner K Γ h₀ hd
  · have hr_split : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
    have hfactor : projCornerHom K Γ (Γ.polygonOf h₀) Y
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) Y x r
          (by rw [hr_end, Γ.polygonOf_partner]) hY) =
        projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
            (Γ.σ.symm (Γ.partner h₀)) 1
            (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl) ≫
        projCornerHom K Γ (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) Y
          (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) Y x (r - 1)
            (congrArg Γ.polygonOf hqp.symm) hY) := by
      let _ : Γ.IsNondegenerate := hd.isNondegenerate
      rw [projCornerHom_comp]
      refine congrArg (projCornerHom K Γ _ Y) (Subtype.ext ?_)
      change (orbitCorner K Γ h₀ hd _ Y x r _ hY).val =
        (orbitCorner K Γ h₀ hd _ _ (Γ.σ.symm (Γ.partner h₀)) 1 _ rfl).val *
          (orbitCorner K Γ h₀ hd _ Y x (r - 1) _ hY).val
      rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
      dsimp only
      rw [← hqp, ← map_mul, ← Γ.ofPath_fullOrbitTotalPath_add K x (r - 1) 1, ← hr_split]
    rw [hfactor, ← Category.assoc, pivotHom_comp_orbitCorner_symm_partner, zero_comp]

end CornerPowerHelpers

section SpecialCyclesAndRelations

private theorem restWrap_congr (K : Type w) [Field K] {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) (h₀ : H) {X₁ X₂ Y₁ Y₂ : Γ.Polygon}
    (hX₁ : X₁ ≠ Γ.polygonOf (Γ.σ h₀)) (hX₂ : X₂ ≠ Γ.polygonOf (Γ.σ h₀))
    (hY₁ : Y₁ ≠ Γ.polygonOf (Γ.σ h₀)) (hY₂ : Y₂ ≠ Γ.polygonOf (Γ.σ h₀))
    (c₁ : Γ.projCorner K X₁ Y₁) (c₂ : Γ.projCorner K X₂ Y₂)
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hc : c₁.val = c₂.val) :
    πLeafSlideRest K Γ h₀ X₁ hX₁ ≫ projCornerHom K Γ X₁ Y₁ c₁ ≫ ιLeafSlideRest K Γ h₀ Y₁ hY₁ =
      πLeafSlideRest K Γ h₀ X₂ hX₂ ≫ projCornerHom K Γ X₂ Y₂ c₂ ≫ ιLeafSlideRest K Γ h₀ Y₂ hY₂ := by
  subst hX
  subst hY
  have hc' : c₁ = c₂ := Subtype.ext hc
  rw [hc']

private theorem fstWrap_congr (K : Type w) [Field K] {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) (h₀ : H) {Y₁ Y₂ : Γ.Polygon}
    (hY₁ : Y₁ ≠ Γ.polygonOf (Γ.σ h₀)) (hY₂ : Y₂ ≠ Γ.polygonOf (Γ.σ h₀))
    (c₁ : Γ.projCorner K (Γ.polygonOf h₀) Y₁) (c₂ : Γ.projCorner K (Γ.polygonOf h₀) Y₂)
    (hY : Y₁ = Y₂) (hc : c₁.val = c₂.val) :
    fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) Y₁ c₁ ≫
        ιLeafSlideRest K Γ h₀ Y₁ hY₁ =
      fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) Y₂ c₂ ≫
        ιLeafSlideRest K Γ h₀ Y₂ hY₂ := by
  subst hY
  have hc' : c₁ = c₂ := Subtype.ext hc
  rw [hc']

variable (K : Type w) [Field K] {H : Type u} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

private theorem pow_eq_of_avoid {y : H} {m : ℕ}
    (havoid : ∀ j < m,
      ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ h₀ ∧
      ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.partner (Γ.σ h₀) ∧
      ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ.symm (Γ.partner h₀) ∧
      ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ h₀) :
    ((leafSlideConfig Γ h₀ hd).σ ^ m) y = (Γ.σ ^ m) y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk := ih (fun j hj ↦ havoid j (by omega))
    obtain ⟨w₁, _, wq, w₀⟩ := havoid k (by omega)
    rw [hk] at w₁ wq w₀
    rw [pow_succ' _ k, Equiv.Perm.mul_apply, hk, leafSlideConfig_σ,
      leafSlidePerm_apply_of_ne Γ h₀ w₀ w₁ wq, ← Equiv.Perm.mul_apply, ← pow_succ']

/-- Evaluation of `leafSlidePathToEndOpAlgHom` on a `Γ'`-orbit segment `C̃_{Γ'}(y, m)` whose steps
avoid `{σ h₀, partner (σ h₀), σ⁻¹(partner h₀), h₀}`. -/
theorem leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid (y : H) :
    ∀ (m : ℕ) (_hm : 1 ≤ m)
      (_havoid : ∀ j < m,
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ h₀ ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.partner (Γ.σ h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ.symm (Γ.partner h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ h₀)
      {Z Y : Γ.Polygon} (hZ : Z = Γ.polygonOf ((Γ.σ ^ m) y)) (hY : Y = Γ.polygonOf y)
      (hZU : Z ≠ Γ.polygonOf (Γ.σ h₀)) (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀)),
      leafSlidePathToEndOpAlgHom K Γ h₀ hd
        (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath y m)) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ Z hZU ≫
          projCornerHom K Γ Z Y (orbitCorner K Γ h₀ hd Z Y y m hZ hY) ≫
          ιLeafSlideRest K Γ h₀ Y hYU)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp])
  | 0, hm, _, _, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, havoid, Z, Y, hZ, hY, hZU, hYU => by
    obtain ⟨hf₁, hfp₁, hfq, hf₀⟩ := havoid 0 Nat.zero_lt_one
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hf₁ hfp₁ hfq hf₀
    rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_one K y,
      leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_other K Γ h₀ hd hf₁ hfp₁ hfq hf₀]
    have hZ' : Z = Γ.polygonOf (Γ.σ y) := by rwa [pow_one] at hZ
    subst hZ'
    subst hY
    rfl
  | m + 2, _, havoid, Z, Y, hZ, hY, hZU, hYU => by
    have havoid_init : ∀ j < m + 1,
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ h₀ ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.partner (Γ.σ h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ Γ.σ.symm (Γ.partner h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) y ≠ h₀ :=
      fun j hj ↦ havoid j (by omega)
    have hpow_m1 := pow_eq_of_avoid Γ h₀ hd havoid_init
    obtain ⟨hlast₁, hlastp₁, hlastq, hlast₀⟩ := havoid (m + 1) (by omega)
    rw [hpow_m1] at hlast₁ hlastp₁ hlastq hlast₀
    let X := Γ.polygonOf ((Γ.σ ^ (m + 1)) y)
    have hXU : X ≠ Γ.polygonOf (Γ.σ h₀) := hd.polygonOf_ne_polygonOf_σ_of_ne hlast₁ hlastp₁
    have ih_eq := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid y (m + 1) (by omega) havoid_init
      rfl hY hXU hYU
    rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_succ K y (m + 1), map_mul, ih_eq,
      hpow_m1, leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    rw [fullArrowOfAngle_angle,
      leafSlideAngleZeroHom_other K Γ h₀ hd hlast₁ hlastp₁ hlastq hlast₀]
    have hZ_eq : Z = Γ.polygonOf (Γ.σ ((Γ.σ ^ (m + 1)) y)) := by
      rw [hZ, pow_succ' Γ.σ (m + 1), Equiv.Perm.mul_apply]
    subst hZ_eq
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ X hXU), ιLeafSlideRest_πLeafSlideRest_self,
      Category.id_comp,
      ← Category.assoc (projCornerHom K Γ _ X _),
      projCornerHom_orbitCorner_comp K Γ h₀ hd y (m + 1) 1 (by rw [pow_one]) rfl rfl hY hZ]

theorem leafSlidePathToEndOpAlgHom_fullOrbit_h₀
    (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ Γ.valency (Γ.s h₀) - 1)
    {Z : Γ.Polygon} (hZ : Z = Γ.polygonOf ((Γ.σ ^ (m + 1)) h₀))
    (hZU : Z ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd
      (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath h₀ m)) =
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ Z hZU ≫
        projCornerHom K Γ Z (Γ.polygonOf h₀)
          (orbitCorner K Γ h₀ hd Z (Γ.polygonOf h₀) h₀ (m + 1) hZ rfl) ≫
        ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  have h2 := hd.two_le_valency
  have hm₂' : m + 1 ≤ Γ.valency (Γ.s h₀) := by omega
  rcases eq_or_lt_of_le hm₁ with rfl | hgt
  · rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_one K h₀,
      leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_h₀]
    have hZ' : Z = Γ.polygonOf (Γ.σ (Γ.σ h₀)) := by
      rwa [pow_two, Equiv.Perm.mul_apply] at hZ
    subst hZ'
    rfl
  · obtain ⟨r, rfl⟩ : ∃ r, m = 1 + r := ⟨m - 1, by omega⟩
    have hr_pos : 1 ≤ r := by omega
    rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_add K h₀ 1 r, map_mul]
    have hbase : leafSlidePathToEndOpAlgHom K Γ h₀ hd
        (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath h₀ 1)) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) hd.polygonOf_σ_σ_ne_polygonOf_σ ≫
          projCornerHom K Γ _ _
            (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf h₀) h₀ 2
              (by rw [pow_two, Equiv.Perm.mul_apply]) rfl) ≫
          ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
      rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_one K h₀,
        leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
      rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_h₀]
    have hpow1 : ((leafSlideConfig Γ h₀ hd).σ ^ 1) h₀ = (Γ.σ ^ 2) h₀ := by
      rw [pow_one, leafSlideConfig_σ, pow_two, Equiv.Perm.mul_apply]
      exact leafSlidePerm_apply_h₀ hd
    rw [hpow1]
    have havoid : ∀ j < r,
        ((leafSlideConfig Γ h₀ hd).σ ^ j) ((Γ.σ ^ 2) h₀) ≠ Γ.σ h₀ ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) ((Γ.σ ^ 2) h₀) ≠ Γ.partner (Γ.σ h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) ((Γ.σ ^ 2) h₀) ≠ Γ.σ.symm (Γ.partner h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) ((Γ.σ ^ 2) h₀) ≠ h₀ := by
      intro j hj
      have heq_j : ((leafSlideConfig Γ h₀ hd).σ ^ j) ((Γ.σ ^ 2) h₀) = (Γ.σ ^ (j + 2)) h₀ := by
        rw [← hpow1, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm j 1, leafSlideConfig_σ,
          leafSlidePerm_pow_h₀ hd (1 + j) (by omega) (by omega), show 1 + j + 1 = j + 2 by omega]
      rw [heq_j]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        rw [← pow_one Γ.σ] at h
        have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency h₀ (j + 2) 1).mp h
        have he := hmod.eq_of_lt_of_lt (by omega) (by omega)
        omega
      · intro h
        have hs := congrArg Γ.s h
        rw [Γ.s_σ_pow] at hs
        exact hd.s_partner_σ_ne_s hs.symm
      · intro h
        have hs := congrArg Γ.s h
        rw [Γ.s_σ_pow, Γ.s_σ_symm] at hs
        exact hd.s_partner_ne_s hs.symm
      · intro h
        have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ (j + 2)).mp h
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hidx : 2 + r = 1 + r + 1 := by omega
    have htail := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd ((Γ.σ ^ 2) h₀) r hr_pos
      havoid (Z := Z) (Y := Γ.polygonOf (Γ.σ (Γ.σ h₀)))
      (by rw [hZ, ← Equiv.Perm.mul_apply, ← pow_add, show r + 2 = 1 + r + 1 by omega])
      (by rw [pow_two, Equiv.Perm.mul_apply])
      hZU hd.polygonOf_σ_σ_ne_polygonOf_σ
    rw [htail, hbase, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) _),
      ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
      ← Category.assoc (projCornerHom K Γ Z _ _),
      projCornerHom_orbitCorner_comp K Γ h₀ hd h₀ 2 r
        (by rw [hZ, ← Equiv.Perm.mul_apply, ← pow_add, show r + 2 = 1 + r + 1 by omega])
        (by rw [pow_two, Equiv.Perm.mul_apply])
        (by rw [pow_two, Equiv.Perm.mul_apply])
        rfl
        (by rw [hZ, hidx])]
    have horb : orbitCorner K Γ h₀ hd Z (Γ.polygonOf h₀) h₀ (2 + r)
        (by rw [hZ, hidx]) rfl =
        orbitCorner K Γ h₀ hd Z (Γ.polygonOf h₀) h₀ (1 + r + 1) hZ rfl := by
      apply Subtype.ext
      rw [orbitCorner_coe, orbitCorner_coe, hidx]
    rw [horb]

theorem leafSlidePathToEndOpAlgHom_fullOrbit_to_qp (x : H)
    (hsx : Γ.s x = Γ.s (Γ.partner h₀))
    {Y : Γ.Polygon} (hY : Y = Γ.polygonOf x) (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀)) :
    let r := Γ.stepExponent x (Γ.partner h₀) hsx
    leafSlidePathToEndOpAlgHom K Γ h₀ hd
      (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath x r)) =
    leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ (Γ.polygonOf h₀) Y
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) Y x r
            (by rw [Γ.σ_pow_stepExponent_apply x (Γ.partner h₀) hsx, Γ.polygonOf_partner]) hY) ≫
        ιLeafSlideRest K Γ h₀ Y hYU)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        pivotHom_comp_orbitCorner_to_hp0 K Γ h₀ hd x hsx hY, zero_comp]) := by
  intro r
  have hr_pos : 1 ≤ r := Γ.one_le_stepExponent x (Γ.partner h₀) hsx
  have hr_le : r ≤ Γ.valency (Γ.s x) := Γ.stepExponent_le_valency x (Γ.partner h₀) hsx
  have hr_end : (Γ.σ ^ r) x = Γ.partner h₀ := Γ.σ_pow_stepExponent_apply x (Γ.partner h₀) hsx
  have hqp : (Γ.σ ^ (r - 1)) x = Γ.σ.symm (Γ.partner h₀) := by
    apply Γ.σ.injective
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hr_pos, hr_end]
  rcases eq_or_lt_of_le hr_pos with hr1 | hr_gt
  · have hx_qp : x = Γ.σ.symm (Γ.partner h₀) := by
      simpa only [← hr1, Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] using hqp
    have hr1' : r = 1 := hr1.symm
    have hY' : Y = Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)) := hY.trans (congrArg Γ.polygonOf hx_qp)
    subst hY'
    have hlhs : (leafSlideConfig Γ h₀ hd).fullOrbitTotalPath x r =
        (leafSlideConfig Γ h₀ hd).fullOrbitTotalPath (Γ.σ.symm (Γ.partner h₀)) 1 := by
      rw [hx_qp, hr1']
    rw [hlhs, (leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_one K _,
      leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_symm_partner]
    have horb : orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
        (Γ.σ.symm (Γ.partner h₀)) 1
        (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl =
        orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) x r
        (by rw [hr_end, Γ.polygonOf_partner]) hY := by
      apply Subtype.ext
      rw [orbitCorner_coe, orbitCorner_coe, hx_qp, hr1']
    rw [horb]
  · let k := r - 1
    have hk_pos : 1 ≤ k := by omega
    have hr_split : r = k + 1 := by omega
    have havoid : ∀ j < k,
        ((leafSlideConfig Γ h₀ hd).σ ^ j) x ≠ Γ.σ h₀ ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) x ≠ Γ.partner (Γ.σ h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) x ≠ Γ.σ.symm (Γ.partner h₀) ∧
        ((leafSlideConfig Γ h₀ hd).σ ^ j) x ≠ h₀ := by
      intro j hj
      have hj_eq : ((leafSlideConfig Γ h₀ hd).σ ^ j) x = (Γ.σ ^ j) x := by
        induction j with
        | zero => rfl
        | succ i ihi =>
          have hi := ihi (by omega)
          rw [pow_succ' _ i, Equiv.Perm.mul_apply, hi, leafSlideConfig_σ]
          have hsi : Γ.s ((Γ.σ ^ i) x) = Γ.s (Γ.partner h₀) :=
            (Γ.s_σ_pow i x).trans hsx
          have hi₀ : (Γ.σ ^ i) x ≠ h₀ :=
            fun h ↦ hd.s_partner_ne_s (hsi.symm.trans (congrArg Γ.s h))
          have hi₁ : (Γ.σ ^ i) x ≠ Γ.σ h₀ :=
            fun h ↦ hd.s_partner_ne_s (hsi.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
          have hiq : (Γ.σ ^ i) x ≠ Γ.σ.symm (Γ.partner h₀) := by
            intro h
            rw [← hqp] at h
            have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency x i k).mp h
            have he := hmod.eq_of_lt_of_lt (by omega) (by omega)
            omega
          rw [leafSlidePerm_apply_of_ne Γ h₀ hi₀ hi₁ hiq, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [hj_eq]
      have hsj : Γ.s ((Γ.σ ^ j) x) = Γ.s (Γ.partner h₀) := (Γ.s_σ_pow j x).trans hsx
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fun h ↦ hd.s_partner_ne_s (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
      · exact fun h ↦ hd.s_partner_ne_s_partner_σ (hsj.symm.trans (congrArg Γ.s h))
      · intro h
        rw [← hqp] at h
        have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency x j k).mp h
        have he := hmod.eq_of_lt_of_lt (by omega) (by omega)
        omega
      · exact fun h ↦ hd.s_partner_ne_s (hsj.symm.trans (congrArg Γ.s h))
    have hpow_k : ((leafSlideConfig Γ h₀ hd).σ ^ k) x = Γ.σ.symm (Γ.partner h₀) :=
      (pow_eq_of_avoid Γ h₀ hd havoid).trans hqp
    have hinit := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd x k hk_pos havoid
      (Z := Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) (Y := Y)
      (congrArg Γ.polygonOf hqp.symm) hY hd.polygonOf_symm_partner_ne_polygonOf_σ hYU
    conv_lhs => rw [hr_split]
    rw [(leafSlideConfig Γ h₀ hd).ofPath_fullOrbitTotalPath_succ K x k, map_mul, hinit,
      hpow_k, leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_symm_partner]
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
      Category.id_comp, ← Category.assoc (projCornerHom K Γ (Γ.polygonOf h₀) _ _),
      projCornerHom_comp]
    have horb_mul : (⟨(orbitCorner K Γ h₀ hd (Γ.polygonOf h₀)
        (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) (Γ.σ.symm (Γ.partner h₀)) 1
        (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl).val *
        (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) Y x k
          (congrArg Γ.polygonOf hqp.symm) hY).val,
        Γ.mul_mem_projCorner K
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀)
            (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) (Γ.σ.symm (Γ.partner h₀)) 1 _ rfl).property
          (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) Y x k _ hY).property⟩ :
        Γ.projCorner K (Γ.polygonOf h₀) Y) =
        orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) Y x r
          (by rw [hr_end, Γ.polygonOf_partner]) hY := by
      let _ : Γ.IsNondegenerate := hd.isNondegenerate
      apply Subtype.ext
      change (orbitCorner K Γ h₀ hd _ _ (Γ.σ.symm (Γ.partner h₀)) 1 _ rfl).val *
        (orbitCorner K Γ h₀ hd _ Y x k _ hY).val =
        (orbitCorner K Γ h₀ hd _ Y x r _ hY).val
      rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
      dsimp only
      rw [← hqp, ← map_mul, ← Γ.ofPath_fullOrbitTotalPath_add K x k 1, ← hr_split]
    rw [horb_mul]

omit [DecidableEq H] in
theorem pivotHom_comp_orbitCorner_hp0_turn :
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀)
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) (Γ.partner h₀)
          (Γ.valency (Γ.s (Γ.partner h₀)))
          (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner])
          (Γ.polygonOf_partner h₀).symm) = 0 := by
  have h := pivotHom_comp_orbitCorner_to_hp0 K Γ h₀ hd (Γ.partner h₀) rfl
    (Y := Γ.polygonOf h₀) (Γ.polygonOf_partner h₀).symm
  dsimp only at h
  have hse : Γ.stepExponent (Γ.partner h₀) (Γ.partner h₀) rfl =
      Γ.valency (Γ.s (Γ.partner h₀)) := Γ.stepExponent_self (Γ.partner h₀)
  have heq : orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) (Γ.partner h₀)
      (Γ.stepExponent (Γ.partner h₀) (Γ.partner h₀) rfl)
      (by rw [Γ.σ_pow_stepExponent_apply, Γ.polygonOf_partner])
      (Γ.polygonOf_partner h₀).symm =
      orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) (Γ.partner h₀)
        (Γ.valency (Γ.s (Γ.partner h₀)))
        (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner])
        (Γ.polygonOf_partner h₀).symm := by
    apply Subtype.ext
    rw [orbitCorner_coe, orbitCorner_coe, hse]
  rwa [heq] at h

theorem leafSlidePathToEndOpAlgHom_fullOrbit_σ_turn :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd
      (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath (Γ.σ h₀)
        (Γ.valency (Γ.s (Γ.partner h₀)) + 1))) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀)
            (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) (Γ.partner h₀)
              (Γ.valency (Γ.s (Γ.partner h₀)))
              (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner])
              (Γ.polygonOf_partner h₀).symm) ≫
          inlLeafSlideW K Γ h₀)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          pivotHom_comp_orbitCorner_hp0_turn K Γ h₀ hd, zero_comp]) := by
  let Γ' := leafSlideConfig Γ h₀ hd
  let kp := Γ.valency (Γ.s (Γ.partner h₀))
  let hp0 := Γ.partner h₀
  rw [Nat.add_comm kp 1, Γ'.ofPath_fullOrbitTotalPath_add K (Γ.σ h₀) 1 kp, map_mul]
  have hstep1 : (Γ'.σ ^ 1) (Γ.σ h₀) = hp0 := by
    rw [pow_one, leafSlideConfig_σ, leafSlidePerm_apply_σ]
  rw [hstep1, Γ'.ofPath_fullOrbitTotalPath_one K (Γ.σ h₀),
    leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
  have hto_qp := leafSlidePathToEndOpAlgHom_fullOrbit_to_qp K Γ h₀ hd hp0 rfl
    (Y := Γ.polygonOf h₀) (Γ.polygonOf_partner h₀).symm hd.polygonOf_σ_ne_polygonOf.symm
  dsimp only at hto_qp
  have hse : Γ.stepExponent hp0 hp0 rfl = kp := Γ.stepExponent_self hp0
  conv_lhs => rw [← hse]
  rw [hto_qp, leafSlideEndOpOf_mul]
  refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
  rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_σ]
  simp only [Category.assoc]
  rw [← Category.assoc (ιLeafSlideRest K Γ h₀ _ _), ιLeafSlideRest_πLeafSlideRest_self,
    Category.id_comp]
  have horb_aW : orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) hp0
      (Γ.stepExponent hp0 hp0 rfl)
      (by rw [Γ.σ_pow_stepExponent_apply, Γ.polygonOf_partner])
      (Γ.polygonOf_partner h₀).symm =
      orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) hp0 kp
        (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner])
        (Γ.polygonOf_partner h₀).symm := by
    apply Subtype.ext
    rw [orbitCorner_coe, orbitCorner_coe, hse]
  rw [horb_aW]

theorem leafSlidePathToEndOpAlgHom_fullOrbit_p_turn (x : H)
    (hxU : Γ.polygonOf x ≠ Γ.polygonOf (Γ.σ h₀))
    (hsp : Γ.s x = Γ.s (Γ.partner h₀)) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd
      (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath x
        (Γ.valency (Γ.s (Γ.partner h₀)) + 1))) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ (Γ.polygonOf x) hxU ≫
          projCornerHom K Γ (Γ.polygonOf x) (Γ.polygonOf x)
            (orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf x) x
              (Γ.valency (Γ.s (Γ.partner h₀)))
              (by rw [← hsp, Γ.σ_pow_valency_apply x]) rfl) ≫
          ιLeafSlideRest K Γ h₀ (Γ.polygonOf x) hxU)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  let kp := Γ.valency (Γ.s (Γ.partner h₀))
  let hp0 := Γ.partner h₀
  let r := Γ.stepExponent x hp0 hsp
  have hr_pos : 1 ≤ r := Γ.one_le_stepExponent x hp0 hsp
  have hr_le : r ≤ kp := by
    have hle := Γ.stepExponent_le_valency x hp0 hsp
    rwa [hsp] at hle
  have hr_end : (Γ.σ ^ r) x = hp0 := Γ.σ_pow_stepExponent_apply x hp0 hsp
  have hkp_val : kp = Γ.valency (Γ.s x) := congrArg Γ.valency hsp.symm
  let aX := orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf x) x kp
    (by rw [hkp_val, Γ.σ_pow_valency_apply x]) rfl
  change leafSlidePathToEndOpAlgHom K Γ h₀ hd (ofPath (Γ'.fullOrbitTotalPath x (kp + 1))) =
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ (Γ.polygonOf x) hxU ≫
        projCornerHom K Γ _ _ aX ≫ ιLeafSlideRest K Γ h₀ (Γ.polygonOf x) hxU) _
  have hto_qp := leafSlidePathToEndOpAlgHom_fullOrbit_to_qp K Γ h₀ hd x hsp
    (Y := Γ.polygonOf x) rfl hxU
  have hqp : (Γ.σ ^ (r - 1)) x = Γ.σ.symm hp0 := by
    apply Γ.σ.injective
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hr_pos, hr_end]
  have havoid_r1 : ∀ j < r - 1,
      (Γ'.σ ^ j) x ≠ Γ.σ h₀ ∧
      (Γ'.σ ^ j) x ≠ Γ.partner (Γ.σ h₀) ∧
      (Γ'.σ ^ j) x ≠ Γ.σ.symm hp0 ∧
      (Γ'.σ ^ j) x ≠ h₀ := by
    intro j hj
    have hj_eq : (Γ'.σ ^ j) x = (Γ.σ ^ j) x := by
      induction j with
      | zero => rfl
      | succ i ihi =>
        have hi := ihi (by omega)
        have hsi : Γ.s ((Γ.σ ^ i) x) = Γ.s hp0 := (Γ.s_σ_pow i x).trans hsp
        have hi0 : (Γ.σ ^ i) x ≠ h₀ := fun h ↦ hd.s_partner_ne_s (hsi.symm.trans (congrArg Γ.s h))
        have hi1 : (Γ.σ ^ i) x ≠ Γ.σ h₀ :=
          fun h ↦ hd.s_partner_ne_s (hsi.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
        have hiq : (Γ.σ ^ i) x ≠ Γ.σ.symm hp0 := fun h ↦ by
          rw [← hqp] at h
          have he := ((Γ.σ_pow_eq_pow_iff_modeq_valency x i (r - 1)).mp h).eq_of_lt_of_lt
            (by omega) (by omega)
          omega
        rw [pow_succ' _ i, Equiv.Perm.mul_apply, hi, leafSlideConfig_σ,
          leafSlidePerm_apply_of_ne Γ h₀ hi0 hi1 hiq, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [hj_eq]
    have hsj : Γ.s ((Γ.σ ^ j) x) = Γ.s hp0 := (Γ.s_σ_pow j x).trans hsp
    refine ⟨fun h ↦ hd.s_partner_ne_s (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀))),
      fun h ↦ hd.s_partner_ne_s_partner_σ (hsj.symm.trans (congrArg Γ.s h)), ?_,
      fun h ↦ hd.s_partner_ne_s (hsj.symm.trans (congrArg Γ.s h))⟩
    intro h
    rw [← hqp] at h
    have he := ((Γ.σ_pow_eq_pow_iff_modeq_valency x j (r - 1)).mp h).eq_of_lt_of_lt
      (by omega) (by omega)
    omega
  have hpow_r' : (Γ'.σ ^ r) x = Γ.σ h₀ := by
    have hprev := pow_eq_of_avoid Γ h₀ hd havoid_r1
    conv_lhs => rw [(Nat.sub_add_cancel hr_pos).symm]
    rw [pow_succ' _ (r - 1), Equiv.Perm.mul_apply, hprev, hqp, leafSlideConfig_σ,
      leafSlidePerm_apply_symm_partner hd]
  rcases eq_or_lt_of_le hr_le with hr_eq_kp | hr_lt_kp
  · have hx_hp0 : x = hp0 := by
      have hfix : (Γ.σ ^ kp) x = x := by
        rw [hkp_val]
        exact Γ.σ_pow_valency_apply x
      rw [← hr_eq_kp, hr_end] at hfix
      exact hfix.symm
    rw [← hr_eq_kp, Γ'.ofPath_fullOrbitTotalPath_succ K x r, hpow_r', map_mul, hto_qp,
      leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_σ]
    simp only [Category.assoc]
    rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW, Category.id_comp]
    have hpX : Γ.polygonOf h₀ = Γ.polygonOf x := hx_hp0 ▸ (Γ.polygonOf_partner h₀).symm
    refine restWrap_congr K Γ h₀ _ hxU hxU hxU _ aX hpX rfl ?_
    dsimp only [aX, r] at hr_eq_kp ⊢
    rw [orbitCorner_coe, orbitCorner_coe, hr_eq_kp]
  · let rem := kp - r
    have hrem_pos : 1 ≤ rem := by omega
    have hsplit : kp + 1 = (r + 1) + rem := by omega
    have hkp_hp0 : kp = Γ.valency (Γ.s hp0) := rfl
    rw [hsplit, Γ'.ofPath_fullOrbitTotalPath_add K x (r + 1) rem, map_mul,
      Γ'.ofPath_fullOrbitTotalPath_succ K x r, hpow_r', map_mul, hto_qp,
      leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
    have hpow_r1' : (Γ'.σ ^ (r + 1)) x = hp0 := by
      rw [pow_succ' _ r, Equiv.Perm.mul_apply, hpow_r', leafSlideConfig_σ, leafSlidePerm_apply_σ]
    rw [hpow_r1']
    have hqp0 : (Γ.σ ^ (kp - 1)) hp0 = Γ.σ.symm hp0 := by
      apply Γ.σ.injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (Γ.valency_pos _), Γ.σ_pow_valency_apply]
    have havoid_rem : ∀ j < rem, (Γ'.σ ^ j) hp0 ≠ Γ.σ h₀ ∧ (Γ'.σ ^ j) hp0 ≠ Γ.partner (Γ.σ h₀) ∧
        (Γ'.σ ^ j) hp0 ≠ Γ.σ.symm hp0 ∧ (Γ'.σ ^ j) hp0 ≠ h₀ := by
      intro j hj
      have hj_eq : (Γ'.σ ^ j) hp0 = (Γ.σ ^ j) hp0 := by
        induction j with
        | zero => rfl
        | succ i ihi =>
          have hi := ihi (by omega)
          have hsi : Γ.s ((Γ.σ ^ i) hp0) = Γ.s hp0 := Γ.s_σ_pow i hp0
          have hi0 : (Γ.σ ^ i) hp0 ≠ h₀ :=
            fun h ↦ hd.s_partner_ne_s (hsi.symm.trans (congrArg Γ.s h))
          have hi1 : (Γ.σ ^ i) hp0 ≠ Γ.σ h₀ :=
            fun h ↦ hd.s_partner_ne_s (hsi.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
          have hiq : (Γ.σ ^ i) hp0 ≠ Γ.σ.symm hp0 := fun h ↦ by
            rw [← hqp0] at h
            have he := ((Γ.σ_pow_eq_pow_iff_modeq_valency hp0 i (kp - 1)).mp h).eq_of_lt_of_lt
              (by omega) (by omega)
            omega
          rw [pow_succ' _ i, Equiv.Perm.mul_apply, hi, leafSlideConfig_σ,
            leafSlidePerm_apply_of_ne Γ h₀ hi0 hi1 hiq, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [hj_eq]
      have hsj : Γ.s ((Γ.σ ^ j) hp0) = Γ.s hp0 := Γ.s_σ_pow j hp0
      refine ⟨fun h ↦ hd.s_partner_ne_s (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀))),
        fun h ↦ hd.s_partner_ne_s_partner_σ (hsj.symm.trans (congrArg Γ.s h)), ?_,
        fun h ↦ hd.s_partner_ne_s (hsj.symm.trans (congrArg Γ.s h))⟩
      intro h
      rw [← hqp0] at h
      have he := ((Γ.σ_pow_eq_pow_iff_modeq_valency hp0 j (kp - 1)).mp h).eq_of_lt_of_lt
        (by omega) (by omega)
      omega
    have hrem_end : (Γ.σ ^ rem) hp0 = x := by
      rw [← hr_end, ← Equiv.Perm.mul_apply, ← pow_add,
        show rem + r = Γ.valency (Γ.s x) by omega]
      exact Γ.σ_pow_valency_apply x
    have htail := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd hp0 rem
      hrem_pos havoid_rem (Z := Γ.polygonOf x) (Y := Γ.polygonOf h₀)
      (congrArg Γ.polygonOf hrem_end.symm) (Γ.polygonOf_partner h₀).symm
      hxU hd.polygonOf_σ_ne_polygonOf.symm
    rw [htail, leafSlideEndOpOf_mul, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (by simp only [zero_comp]) ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_σ]
    simp only [Category.assoc]
    rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW,
      Category.id_comp,
      ← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) _),
      ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
      ← Category.assoc (projCornerHom K Γ (Γ.polygonOf x) (Γ.polygonOf h₀) _),
      projCornerHom_comp]
    have hprod_aX : (⟨(orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf h₀) hp0 rem
        (congrArg Γ.polygonOf hrem_end.symm) (Γ.polygonOf_partner h₀).symm).val *
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf x) x r
          (by rw [hr_end, Γ.polygonOf_partner]) rfl).val,
        Γ.mul_mem_projCorner K
          (orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf h₀) hp0 rem _ _).property
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf x) x r _ rfl).property⟩ :
        Γ.projCorner K (Γ.polygonOf x) (Γ.polygonOf x)) = aX := by
      apply Subtype.ext
      change (orbitCorner K Γ h₀ hd _ _ hp0 rem _ _).val *
        (orbitCorner K Γ h₀ hd _ _ x r _ rfl).val = aX.val
      dsimp only [aX]
      rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
      dsimp only
      have hsum_kp : r + rem = kp := by omega
      rw [← hr_end, ← map_mul, ← Γ.ofPath_fullOrbitTotalPath_add K x r rem, hsum_kp]
    rw [hprod_aX]

/-- `leafSlidePathToEndOpAlgHom` maps every unpruned special cycle `C̃_{Γ', x}` to
`leafSlideEndOpSpecialCycle K Γ h₀ hd (Γ.polygonOf x)`, depending only on the polygon of `x`. -/
theorem leafSlidePathToEndOpAlgHom_fullSpecialCycleElem (x : H) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd
      ((leafSlideConfig Γ h₀ hd).fullSpecialCycleElem K x) =
      leafSlideEndOpSpecialCycle K Γ h₀ hd (Γ.polygonOf x) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  by_cases hxp₁ : x = Γ.partner (Γ.σ h₀)
  · subst x
    have ht' := isTruncated_leafSlideConfig_partner_σ hd
    rw [Γ'.fullSpecialCycleElem_of_isTruncated K ht', leafSlidePathToEndOpAlgHom_ofArrow,
      Γ.polygonOf_partner (Γ.σ h₀), leafSlideEndOpAngle_def,
      leafSlideEndOpSpecialCycle_of_eq]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [fullArrowOfAngle_angle, leafSlideAngleZeroHom_partner_σ]
  · by_cases hx₁ : x = Γ.σ h₀
    · subst x
      rw [leafSlideEndOpSpecialCycle_of_eq, Γ'.fullSpecialCycleElem_eq_pow K (Γ.σ h₀), map_pow]
      have hval' : Γ'.valency (Γ'.s (Γ.σ h₀)) = Γ.valency (Γ.s (Γ.partner h₀)) + 1 :=
        valency_leafSlideConfig_s_σ hd
      have hm' : Γ'.m (Γ'.s (Γ.σ h₀)) = Γ.m (Γ.s (Γ.partner h₀)) := by
        rw [leafSlideConfig_m_s, leafSlideToVertex_σ]
      rw [Γ'.fullSpecialPath_self (Γ.σ h₀), hval', hm',
        leafSlidePathToEndOpAlgHom_fullOrbit_σ_turn K Γ h₀ hd,
        endOp_W_pow K Γ h₀ hd _ (pivotHom_comp_orbitCorner_hp0_turn K Γ h₀ hd)
          (Γ.m (Γ.s (Γ.partner h₀))) (Γ.one_le_m _)]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
      let aW := orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) (Γ.partner h₀)
        (Γ.valency (Γ.s (Γ.partner h₀)))
        (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner]) (Γ.polygonOf_partner h₀).symm
      have hpow_cyc : (⟨aW.val ^ Γ.m (Γ.s (Γ.partner h₀)),
          corner_pow_mem K Γ aW (Γ.m (Γ.s (Γ.partner h₀))) (Γ.one_le_m _)⟩ :
          Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀)) =
          specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀) := by
        apply Subtype.ext
        change aW.val ^ Γ.m (Γ.s (Γ.partner h₀)) =
            (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val
        dsimp only [aW]
        rw [orbitCorner_coe, specialCycleCorner_coe]
        dsimp only
        rw [← map_pow, ← Γ.fullSpecialPath_self (Γ.partner h₀),
          ← Γ.fullSpecialCycleElem_eq_pow K (Γ.partner h₀),
          Γ.fromFullPathAlgHom_fullSpecialCycleElem K (Γ.partner h₀), Γ.polygonOf_partner]
      rw [hpow_cyc]
    · have hxU : Γ.polygonOf x ≠ Γ.polygonOf (Γ.σ h₀) :=
        hd.polygonOf_ne_polygonOf_σ_of_ne hx₁ hxp₁
      rw [leafSlideEndOpSpecialCycle_of_ne K Γ h₀ hd hxU]
      by_cases hsv : Γ.s x = Γ.s h₀
      · have hs' : Γ'.s x = Γ'.s h₀ := by
          rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ hx₁,
            leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm, hsv]
        have hlen' : Γ'.specialCycleLength x = Γ.valency (Γ.s h₀) - 1 := by
          rw [Γ'.specialCycleLength_apply, hs', valency_leafSlideConfig_s_h₀ hd,
            leafSlideConfig_m_s, leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm,
            hd.m_s_eq_one, one_mul]
        rw [fullSpecialCycleElem_def, fullSpecialCycleTotalPath_def, hlen']
        by_cases hx₀ : x = h₀
        · subst x
          have h2 := hd.two_le_valency
          have hh₀ := leafSlidePathToEndOpAlgHom_fullOrbit_h₀ K Γ h₀ hd
            (Γ.valency (Γ.s h₀) - 1) (by omega) le_rfl (Z := Γ.polygonOf h₀)
            (by rw [Nat.sub_add_cancel (by omega), Γ.σ_pow_valency_apply]) hxU
          rw [hh₀]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
          have horb_cyc : orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf h₀) h₀
              (Γ.valency (Γ.s h₀) - 1 + 1)
              (by rw [Nat.sub_add_cancel (by omega), Γ.σ_pow_valency_apply]) rfl =
              specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀) := by
            apply Subtype.ext
            rw [orbitCorner_coe, specialCycleCorner_coe]
            dsimp only
            have hk_eq : Γ.valency (Γ.s h₀) - 1 + 1 = Γ.specialCycleLength h₀ := by
              rw [Γ.specialCycleLength_apply, hd.m_s_eq_one, one_mul]
              omega
            rw [hk_eq, ← fullSpecialCycleTotalPath_def, ← fullSpecialCycleElem_def,
              Γ.fromFullPathAlgHom_fullSpecialCycleElem K]
          rw [horb_cyc]
        · let r := Γ'.stepExponent x h₀ hs'
          have hr_pos : 1 ≤ r := Γ'.one_le_stepExponent x h₀ hs'
          have hr_le : r ≤ Γ.valency (Γ.s h₀) - 1 := by
            have hle := Γ'.stepExponent_le_valency x h₀ hs'
            rwa [hs', valency_leafSlideConfig_s_h₀ hd] at hle
          have hr_end : (Γ'.σ ^ r) x = h₀ := Γ'.σ_pow_stepExponent_apply x h₀ hs'
          have hr_lt : r < Γ.valency (Γ.s h₀) - 1 := by
            rcases eq_or_lt_of_le hr_le with hEq | hlt
            · exfalso
              have hfix : (Γ'.σ ^ (Γ.valency (Γ.s h₀) - 1)) x = x := by
                have hp := Γ'.σ_pow_valency_apply x
                rwa [hs', valency_leafSlideConfig_s_h₀ hd] at hp
              rw [hEq] at hr_end
              exact hx₀ (hfix.symm.trans hr_end)
            · exact hlt
          let rem := Γ.valency (Γ.s h₀) - 1 - r
          have hrem_pos : 1 ≤ rem := by omega
          have hsplit : Γ.valency (Γ.s h₀) - 1 = r + rem := by omega
          rw [hsplit, Γ'.ofPath_fullOrbitTotalPath_add K x r rem, hr_end, map_mul]
          have havoid_x : ∀ j < r,
              (Γ'.σ ^ j) x ≠ Γ.σ h₀ ∧
              (Γ'.σ ^ j) x ≠ Γ.partner (Γ.σ h₀) ∧
              (Γ'.σ ^ j) x ≠ Γ.σ.symm (Γ.partner h₀) ∧
              (Γ'.σ ^ j) x ≠ h₀ := by
            intro j hj
            have hsj : Γ'.s ((Γ'.σ ^ j) x) = Γ'.s h₀ := (Γ'.s_σ_pow j x).trans hs'
            have hlv : leafSlideToVertex Γ h₀ ((Γ'.σ ^ j) x) = Γ.s h₀ := by
              have h := (s_leafSlideConfig_eq_iff hd ((Γ'.σ ^ j) x) h₀).mp hsj
              rwa [leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm] at h
            have hne1 : (Γ'.σ ^ j) x ≠ Γ.σ h₀ := by
              intro h
              rw [h, leafSlideToVertex_σ] at hlv
              exact hd.s_partner_ne_s hlv
            have hsj_Γ : Γ.s ((Γ'.σ ^ j) x) = Γ.s h₀ := by
              rwa [leafSlideToVertex_of_ne Γ h₀ hne1] at hlv
            refine ⟨hne1, ?_, ?_, ?_⟩
            · exact fun h ↦ hd.s_partner_σ_ne_s ((congrArg Γ.s h).symm.trans hsj_Γ)
            · intro h
              have hs := congrArg Γ.s h
              rw [Γ.s_σ_symm] at hs
              exact hd.s_partner_ne_s (hs.symm.trans hsj_Γ)
            · intro h
              rcases Nat.eq_zero_or_pos j with rfl | hj_pos
              · exact hx₀ h
              · have hval'_s : Γ'.valency (Γ'.s x) = Γ.valency (Γ.s h₀) - 1 := by
                  rw [hs', valency_leafSlideConfig_s_h₀ hd]
                have hse := (Γ'.stepExponent_eq_iff hs').mpr
                  ⟨hj_pos, by omega, h⟩
                dsimp only [r] at hj
                omega
          have hpow_r_h₀ : (Γ.σ ^ r) x = h₀ :=
            (pow_eq_of_avoid Γ h₀ hd havoid_x).symm.trans hr_end
          have hval_sx : Γ.valency (Γ.s x) = Γ.valency (Γ.s h₀) := congrArg Γ.valency hsv
          have hpow_rem_x : (Γ.σ ^ (rem + 1)) h₀ = x := by
            rw [← hpow_r_h₀, ← Equiv.Perm.mul_apply, ← pow_add,
              show rem + 1 + r = Γ.valency (Γ.s x) by omega]
            exact Γ.σ_pow_valency_apply x
          have hpart1 := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd x r hr_pos
            havoid_x (Z := Γ.polygonOf h₀) (Y := Γ.polygonOf x)
            (congrArg Γ.polygonOf hpow_r_h₀.symm) rfl hd.polygonOf_σ_ne_polygonOf.symm hxU
          have hpart2 := leafSlidePathToEndOpAlgHom_fullOrbit_h₀ K Γ h₀ hd rem hrem_pos
            (by omega) (Z := Γ.polygonOf x) (congrArg Γ.polygonOf hpow_rem_x.symm) hxU
          rw [hpart2, hpart1, leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
          simp only [Category.assoc]
          rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) _),
            ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
            ← Category.assoc (projCornerHom K Γ (Γ.polygonOf x) (Γ.polygonOf h₀) _),
            projCornerHom_comp]
          have hprod_cyc : (⟨(orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf h₀) h₀ (rem + 1)
              (congrArg Γ.polygonOf hpow_rem_x.symm) rfl).val *
              (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf x) x r
                (congrArg Γ.polygonOf hpow_r_h₀.symm) rfl).val,
              Γ.mul_mem_projCorner K
                (orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf h₀) h₀ (rem + 1) _ rfl).property
                (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf x) x r _ rfl).property⟩ :
              Γ.projCorner K (Γ.polygonOf x) (Γ.polygonOf x)) =
              specialCycleCorner K Γ h₀ hd (Γ.polygonOf x) := by
            apply Subtype.ext
            change (orbitCorner K Γ h₀ hd _ _ h₀ (rem + 1) _ rfl).val *
              (orbitCorner K Γ h₀ hd _ _ x r _ rfl).val =
              (specialCycleCorner K Γ h₀ hd (Γ.polygonOf x)).val
            rw [orbitCorner_coe, orbitCorner_coe, specialCycleCorner_coe]
            dsimp only
            have hsum_len : r + (rem + 1) = Γ.specialCycleLength x := by
              rw [Γ.specialCycleLength_apply, hsv, hd.m_s_eq_one, one_mul]
              omega
            have hconcat : (ofPath (Γ.fullOrbitTotalPath h₀ (rem + 1)) :
                pathAlgebra K Γ.FullQuiverVertex) * ofPath (Γ.fullOrbitTotalPath x r) =
                ofPath (Γ.fullOrbitTotalPath x (r + (rem + 1))) := by
              rw [← hpow_r_h₀, ← Γ.ofPath_fullOrbitTotalPath_add K x r (rem + 1)]
            rw [← map_mul, hconcat, hsum_len, ← fullSpecialCycleTotalPath_def,
              ← fullSpecialCycleElem_def, Γ.fromFullPathAlgHom_fullSpecialCycleElem K]
          rw [hprod_cyc]
      · by_cases hsp : Γ.s x = Γ.s (Γ.partner h₀)
        · have hs' : Γ'.s x = Γ'.s (Γ.σ h₀) := by
            rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ hx₁,
              leafSlideToVertex_σ, hsp]
          have hval' : Γ'.valency (Γ'.s x) = Γ.valency (Γ.s (Γ.partner h₀)) + 1 := by
            rw [hs', valency_leafSlideConfig_s_σ hd]
          have hm' : Γ'.m (Γ'.s x) = Γ.m (Γ.s x) := by
            rw [leafSlideConfig_m_s, leafSlideToVertex_of_ne Γ h₀ hx₁]
          rw [Γ'.fullSpecialCycleElem_eq_pow K x, map_pow, Γ'.fullSpecialPath_self x, hval', hm',
            leafSlidePathToEndOpAlgHom_fullOrbit_p_turn K Γ h₀ hd x hxU hsp,
            endOp_rest_pow K Γ h₀ hd hxU _ (Γ.m (Γ.s x)) (Γ.one_le_m _)]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
          let aX := orbitCorner K Γ h₀ hd (Γ.polygonOf x) (Γ.polygonOf x) x
            (Γ.valency (Γ.s (Γ.partner h₀)))
            (by rw [← hsp, Γ.σ_pow_valency_apply x]) rfl
          have hpow_cyc : (⟨aX.val ^ Γ.m (Γ.s x),
              corner_pow_mem K Γ aX (Γ.m (Γ.s x)) (Γ.one_le_m _)⟩ :
              Γ.projCorner K (Γ.polygonOf x) (Γ.polygonOf x)) =
              specialCycleCorner K Γ h₀ hd (Γ.polygonOf x) := by
            apply Subtype.ext
            change aX.val ^ Γ.m (Γ.s x) = (specialCycleCorner K Γ h₀ hd (Γ.polygonOf x)).val
            dsimp only [aX]
            rw [orbitCorner_coe, specialCycleCorner_coe]
            dsimp only
            have hkp_sx : Γ.valency (Γ.s (Γ.partner h₀)) = Γ.valency (Γ.s x) :=
              congrArg Γ.valency hsp.symm
            rw [hkp_sx, ← map_pow, ← Γ.fullSpecialPath_self x,
              ← Γ.fullSpecialCycleElem_eq_pow K x,
              Γ.fromFullPathAlgHom_fullSpecialCycleElem K x]
          rw [hpow_cyc]
        · have hlen' : Γ'.specialCycleLength x = Γ.specialCycleLength x := by
            rw [Γ'.specialCycleLength_apply, Γ.specialCycleLength_apply,
              valency_leafSlideConfig_s_of_ne_vp hd hsv hsp, leafSlideConfig_m_s,
              leafSlideToVertex_of_ne Γ h₀ hx₁]
          rw [fullSpecialCycleElem_def, fullSpecialCycleTotalPath_def, hlen']
          have havoid_out : ∀ j < Γ.specialCycleLength x,
              (Γ'.σ ^ j) x ≠ Γ.σ h₀ ∧
              (Γ'.σ ^ j) x ≠ Γ.partner (Γ.σ h₀) ∧
              (Γ'.σ ^ j) x ≠ Γ.σ.symm (Γ.partner h₀) ∧
              (Γ'.σ ^ j) x ≠ h₀ := by
            intro j _
            rw [leafSlideConfig_σ, leafSlidePerm_pow_of_ne_vp hsv hsp j]
            have hsj : Γ.s ((Γ.σ ^ j) x) = Γ.s x := Γ.s_σ_pow j x
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact fun h ↦ hsv (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
            · intro h
              exact hxp₁ (hd.eq_partner_σ_of_s_eq (hsj.symm.trans (congrArg Γ.s h)))
            · exact fun h ↦ hsp (hsj.symm.trans
                ((congrArg Γ.s h).trans (Γ.s_σ_symm (Γ.partner h₀))))
            · exact fun h ↦ hsv (hsj.symm.trans (congrArg Γ.s h))
          have hout := leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd x
            (Γ.specialCycleLength x) (Γ.specialCycleLength_pos x) havoid_out
            (Z := Γ.polygonOf x) (Y := Γ.polygonOf x)
            (by rw [Γ.σ_pow_specialCycleLength_apply]) rfl hxU hxU
          rw [hout]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
          rw [orbitCorner_eq_specialCycleCorner]

theorem leafSlidePathToEndOpAlgHom_eq_zero_of_mem_fullBC1Set
    {r : pathAlgebra K (leafSlideConfig Γ h₀ hd).FullQuiverVertex}
    (hr : r ∈ (leafSlideConfig Γ h₀ hd).fullBC1Set K) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd r = 0 := by
  obtain ⟨h, f, hp, rfl⟩ := ((leafSlideConfig Γ h₀ hd).mem_fullBC1Set_iff K).mp hr
  have hpΓ : Γ.polygonOf h = Γ.polygonOf f := (polygonOf_leafSlideConfig_eq_iff hd h f).mp hp
  rw [map_sub, leafSlidePathToEndOpAlgHom_fullSpecialCycleElem,
    leafSlidePathToEndOpAlgHom_fullSpecialCycleElem, hpΓ, sub_self]

theorem leafSlidePathToEndOpAlgHom_eq_zero_of_mem_fullBC2Set
    {r : pathAlgebra K (leafSlideConfig Γ h₀ hd).FullQuiverVertex}
    (hr : r ∈ (leafSlideConfig Γ h₀ hd).fullBC2Set K) :
    leafSlidePathToEndOpAlgHom K Γ h₀ hd r = 0 := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  obtain ⟨u, m, v, α, β, hnot, rfl⟩ := (Γ'.mem_fullBC2Set_iff K).mp hr
  rw [← ofPath_mul_ofPath_of_comp, ← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath, map_mul,
    leafSlidePathToEndOpAlgHom_ofArrow, leafSlidePathToEndOpAlgHom_ofArrow]
  rw [Γ'.isSubpathOfFullSpecialCycle_iff] at hnot
  have hm_eq : Γ.polygonOf (leafSlidePerm Γ h₀ α.angle) = Γ.polygonOf β.angle := by
    have ht := congrArg FullQuiverVertex.polygon α.target_eq
    have hs := congrArg FullQuiverVertex.polygon β.source_eq
    rw [fullVertex_polygon, leafSlideConfig_σ] at ht
    rw [fullVertex_polygon] at hs
    exact (polygonOf_leafSlideConfig_eq_iff hd _ _).mp (ht.trans hs.symm)
  rw [leafSlideEndOpAngle_def, leafSlideEndOpAngle_def, leafSlideEndOpOf_mul]
  by_cases hmU : Γ.polygonOf β.angle = Γ.polygonOf (Γ.σ h₀)
  · have ha_cases := (hd.polygonOf_leafSlidePerm_eq_polygonOf_σ_iff).mp (hm_eq.trans hmU)
    have hb_cases := (hd.polygonOf_eq_polygonOf_σ_iff).mp hmU
    rcases ha_cases with ha_qp | ha_p1
    · rcases hb_cases with hb_1 | hb_p1
      · exfalso
        apply hnot
        refine ⟨?_, ?_⟩
        · rw [hb_1, leafSlideConfig_σ, ha_qp, leafSlidePerm_apply_symm_partner hd]
        · have hs' : Γ'.s α.angle = Γ'.s (Γ.σ h₀) := by
            rw [ha_qp, s_leafSlideConfig_eq_iff,
              leafSlideToVertex_of_ne Γ h₀ hd.symm_partner_ne_σ, leafSlideToVertex_σ, Γ.s_σ_symm]
          rw [hs']
          exact not_isTruncated_leafSlideConfig_s_σ hd
      · rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
        rw [ha_qp, hb_p1, leafSlideAngleZeroHom_partner_σ, leafSlideAngleZeroHom_symm_partner]
        simp only [Category.assoc]
        rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW,
          Category.id_comp, ← Category.assoc (projCornerHom K Γ _ _ _), projCornerHom_comp]
        let cqp := orbitCorner K Γ h₀ hd (Γ.polygonOf h₀)
          (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀))) (Γ.σ.symm (Γ.partner h₀)) 1
          (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) rfl
        have hzero : projCornerHom K Γ (Γ.polygonOf h₀)
            (Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)))
            ⟨(specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val * cqp.val,
              Γ.mul_mem_projCorner K (specialCycleCorner K Γ h₀ hd _).property cqp.property⟩ =
                  0 := by
          rw [← projCornerHom_zero K Γ _ _]
          refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
          change (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val * cqp.val = 0
          dsimp only [cqp]
          rw [specialCycleCorner_coe, orbitCorner_one_val]
          dsimp only
          by_cases ht : Γ.IsTruncated (Γ.s (Γ.σ.symm (Γ.partner h₀)))
          · rw [Γ.fromFullArrowImage_of_isTruncated K _ ht]
            exact Γ.polygonSpecialCycle_mul_polygonSpecialCycle K _ _
          · rw [Γ.fromFullArrowImage_of_not_isTruncated K _ ht]
            exact Γ.polygonSpecialCycle_mul_arrowElem K _ _ ht
        rw [hzero, zero_comp, comp_zero]
    · rcases hb_cases with hb_1 | hb_p1
      · rw [leafSlideEndOpOf_eq_zero_iff]
        have hnt₁ : ¬ Γ.IsTruncated (Γ.s (Γ.σ h₀)) := by
          rw [Γ.s_σ]
          exact hd.not_isTruncated_s
        let kv := Γ.valency (Γ.s h₀)
        have hkv : 2 ≤ kv := hd.two_le_valency
        have horb_end : (Γ.σ ^ (kv - 1)) (Γ.σ h₀) = h₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, show kv - 1 + 1 = kv by omega]
          exact Γ.σ_pow_valency_apply h₀
        let cH : Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ h₀)) :=
          ⟨Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1), by
            have hmem := (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ h₀))
              (Γ.σ h₀) (kv - 1) (congrArg Γ.polygonOf horb_end.symm) rfl).property
            rw [orbitCorner_coe] at hmem
            dsimp only at hmem
            rwa [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K (Γ.σ h₀) hnt₁]
              at hmem⟩
        refine ⟨πLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm ≫
          projCornerHom K Γ _ _ cH, ?_, ?_⟩
        · rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
        · rw [ha_p1, hb_1, leafSlideAngleZeroHom_σ, leafSlideAngleZeroHom_partner_σ,
            leafSlideDiff_def, leafSlidePivotHom_def]
          simp only [Category.assoc]
          rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW,
            Category.id_comp, ← Category.assoc (projCornerHom K Γ _ _ cH), projCornerHom_comp]
          have hcyc_eq : specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀) =
              ⟨cH.val * Γ.arrowElem K h₀ hd.not_isTruncated_s,
                Γ.mul_mem_projCorner K cH.property (arrowElem_h₀_mem_projCorner K Γ h₀ hd)⟩ := by
            apply Subtype.ext
            rw [specialCycleCorner_coe]
            change Γ.polygonSpecialCycle K (Γ.polygonOf h₀) =
              Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1) * Γ.arrowElem K h₀ hd.not_isTruncated_s
            rw [← Γ.orbitElem_one K h₀ hd.not_isTruncated_s]
            have hadd := Γ.orbitElem_add K h₀ hd.not_isTruncated_s 1 (kv - 1)
            simp only [pow_one] at hadd
            have hlen_h₀ : 1 + (kv - 1) = Γ.specialCycleLength h₀ := by
              rw [Γ.specialCycleLength_apply, hd.m_s_eq_one, one_mul]
              omega
            rw [← hadd, hlen_h₀, Γ.orbitElem_specialCycleLength K h₀ hd.not_isTruncated_s,
              Γ.specialCycleClass_eq_polygonSpecialCycle K h₀ hd.not_isTruncated_s]
          rw [hcyc_eq]
      · rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
        rw [ha_p1, hb_p1, leafSlideAngleZeroHom_partner_σ]
        simp only [Category.assoc]
        rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW,
          Category.id_comp,
          ← Category.assoc (projCornerHom K Γ _ _ (specialCycleCorner K Γ h₀ hd _)),
          projCornerHom_comp]
        have hzero : projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀)
            ⟨(specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val *
              (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val,
              Γ.mul_mem_projCorner K (specialCycleCorner K Γ h₀ hd _).property
                (specialCycleCorner K Γ h₀ hd _).property⟩ = 0 := by
          rw [← projCornerHom_zero K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀)]
          refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
          change (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val *
            (specialCycleCorner K Γ h₀ hd (Γ.polygonOf h₀)).val = 0
          rw [specialCycleCorner_coe]
          exact Γ.polygonSpecialCycle_mul_polygonSpecialCycle K _ _
        rw [hzero, zero_comp, comp_zero]
  · have ha_not_qp : α.angle ≠ Γ.σ.symm (Γ.partner h₀) := fun h ↦ hmU
      (hm_eq.symm.trans ((hd.polygonOf_leafSlidePerm_eq_polygonOf_σ_iff).mpr (Or.inl h)))
    have ha_not_p1 : α.angle ≠ Γ.partner (Γ.σ h₀) := fun h ↦ hmU
      (hm_eq.symm.trans ((hd.polygonOf_leafSlidePerm_eq_polygonOf_σ_iff).mpr (Or.inr h)))
    have hb_not_1 : β.angle ≠ Γ.σ h₀ := fun h ↦ hmU (h ▸ rfl)
    have hb_not_p1 : β.angle ≠ Γ.partner (Γ.σ h₀) :=
      fun h ↦ hmU (h ▸ Γ.polygonOf_partner (Γ.σ h₀))
    by_cases ha_1 : α.angle = Γ.σ h₀
    · have hmW : Γ.polygonOf β.angle = Γ.polygonOf h₀ := by
        rw [← hm_eq, ha_1, leafSlidePerm_apply_σ, Γ.polygonOf_partner]
      by_cases hb_0 : β.angle = h₀
      · rw [leafSlideEndOpOf_eq_zero_iff]
        have hnt₁ : ¬ Γ.IsTruncated (Γ.s (Γ.σ h₀)) := by
          rw [Γ.s_σ]
          exact hd.not_isTruncated_s
        let cH₁ : Γ.projCorner K (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf (Γ.σ h₀)) :=
          ⟨Γ.arrowElem K (Γ.σ h₀) hnt₁, by
            have hm1 := (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀)))
              (Γ.polygonOf (Γ.σ h₀)) (Γ.σ h₀) 1 (by rw [pow_one]) rfl).property
            rw [orbitCorner_coe] at hm1
            dsimp only at hm1
            rwa [Γ.ofPath_fullOrbitTotalPath_one K,
              Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated K _ hnt₁] at hm1⟩
        refine ⟨πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀)))
          hd.polygonOf_σ_σ_ne_polygonOf_σ ≫ projCornerHom K Γ _ _ cH₁, ?_, ?_⟩
        · rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
        · rw [ha_1, hb_0, leafSlideAngleZeroHom_h₀, leafSlideAngleZeroHom_σ,
            leafSlideDiff_def, leafSlidePivotHom_def]
          simp only [Category.assoc]
          rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) _),
            ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
            ← Category.assoc (projCornerHom K Γ _ _ cH₁), projCornerHom_comp]
          have horb2 : orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf h₀) h₀ 2
              (by rw [pow_two, Equiv.Perm.mul_apply]) rfl =
              ⟨cH₁.val * Γ.arrowElem K h₀ hd.not_isTruncated_s,
                Γ.mul_mem_projCorner K cH₁.property (arrowElem_h₀_mem_projCorner K Γ h₀ hd)⟩ := by
            apply Subtype.ext
            exact orbitCorner_two_h₀_val K Γ h₀ hd _ _ _ rfl
          rw [horb2]
      · exfalso
        have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf h₀)
        have hb_hp0 : β.angle = Γ.partner h₀ := hedge.eq_partner_of_ne hmW hb_0
        apply hnot
        refine ⟨?_, ?_⟩
        · rw [hb_hp0, ha_1, leafSlideConfig_σ, leafSlidePerm_apply_σ]
        · rw [ha_1]
          exact not_isTruncated_leafSlideConfig_s_σ hd
    · rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp ?_
      let M := Γ.polygonOf β.angle
      have hnt₁ : ¬ Γ.IsTruncated (Γ.s (Γ.σ h₀)) := by
        rw [Γ.s_σ]
        exact hd.not_isTruncated_s
      let valOf : H → Γ.BrauerAlgebra K := fun z ↦
        if z = h₀ then
          Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath h₀ 2))
        else
          Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath z 1))
      have hval_h₀ : valOf h₀ =
          Γ.arrowElem K (Γ.σ h₀) hnt₁ * Γ.arrowElem K h₀ hd.not_isTruncated_s := by
        dsimp only [valOf]
        rw [ite_eq_left rfl,
          ← orbitCorner_coe K Γ h₀ hd (Γ.polygonOf ((Γ.σ ^ 2) h₀)) (Γ.polygonOf h₀) h₀ 2 rfl rfl]
        exact orbitCorner_two_h₀_val K Γ h₀ hd _ _ rfl rfl
      have hval_ne_trunc : ∀ {z : H}, z ≠ h₀ → Γ.IsTruncated (Γ.s z) →
          valOf z = Γ.polygonSpecialCycle K (Γ.polygonOf z) := by
        intro z hz htz
        dsimp only [valOf]
        rw [ite_eq_right hz, Γ.ofPath_fullOrbitTotalPath_one K z,
          Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated K z htz]
      have hval_ne_not_trunc : ∀ {z : H}, z ≠ h₀ → (htz : ¬ Γ.IsTruncated (Γ.s z)) →
          valOf z = Γ.arrowElem K z htz := by
        intro z hz htz
        dsimp only [valOf]
        rw [ite_eq_right hz, Γ.ofPath_fullOrbitTotalPath_one K z,
          Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated K z htz]
      have hprod_zero : valOf β.angle * valOf α.angle = 0 := by
        by_cases ha0 : α.angle = h₀
        · rw [ha0, hval_h₀]
          by_cases hb0 : β.angle = h₀
          · rw [hb0]
            by_cases hkv2 : Γ.valency (Γ.s h₀) = 2
            · have hc2 : valOf h₀ = Γ.polygonSpecialCycle K (Γ.polygonOf h₀) := by
                dsimp only [valOf]
                rw [ite_eq_left rfl]
                have hlen : Γ.specialCycleLength h₀ = 2 := by
                  rw [Γ.specialCycleLength_apply, hd.m_s_eq_one, one_mul, hkv2]
                rw [← hlen, ← fullSpecialCycleTotalPath_def, ← fullSpecialCycleElem_def,
                  Γ.fromFullPathAlgHom_fullSpecialCycleElem K]
              rw [← hval_h₀, hc2, Γ.polygonSpecialCycle_mul_polygonSpecialCycle K]
            · rw [hval_h₀]
              have hne_σ2 : h₀ ≠ Γ.σ (Γ.σ h₀) := by
                intro hEq
                have hp2 : (Γ.σ ^ 2) h₀ = h₀ := by
                  rw [pow_two, Equiv.Perm.mul_apply]
                  exact hEq.symm
                have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ 2).mp hp2
                have hle := Nat.le_of_dvd (by omega) hdvd
                have hge := hd.two_le_valency
                omega
              have hmid0 : Γ.arrowElem K h₀ hd.not_isTruncated_s *
                  Γ.arrowElem K (Γ.σ h₀) hnt₁ = 0 :=
                Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K hnt₁ hd.not_isTruncated_s hne_σ2
              calc (Γ.arrowElem K (Γ.σ h₀) hnt₁ * Γ.arrowElem K h₀ hd.not_isTruncated_s) *
                    (Γ.arrowElem K (Γ.σ h₀) hnt₁ * Γ.arrowElem K h₀ hd.not_isTruncated_s)
                  = Γ.arrowElem K (Γ.σ h₀) hnt₁ *
                      (Γ.arrowElem K h₀ hd.not_isTruncated_s * Γ.arrowElem K (Γ.σ h₀) hnt₁) *
                      Γ.arrowElem K h₀ hd.not_isTruncated_s := by simp only [mul_assoc]
                _ = 0 := by rw [hmid0, mul_zero, zero_mul]
          · by_cases htb : Γ.IsTruncated (Γ.s β.angle)
            · rw [hval_ne_trunc hb0 htb, ← mul_assoc,
                Γ.polygonSpecialCycle_mul_arrowElem K _ _ hnt₁, zero_mul]
            · rw [hval_ne_not_trunc hb0 htb, ← mul_assoc]
              have hne_b : β.angle ≠ Γ.σ (Γ.σ h₀) := by
                intro hEq
                apply hnot
                refine ⟨?_, ?_⟩
                · rw [hEq, ha0, leafSlideConfig_σ, leafSlidePerm_apply_h₀ hd]
                · rw [ha0, isTruncated_leafSlideConfig_s_h₀_iff hd]
                  intro hkv2
                  have hp2 : Γ.σ (Γ.σ h₀) = h₀ := by
                    have hp := Γ.σ_pow_valency_apply h₀
                    rwa [hkv2, pow_two, Equiv.Perm.mul_apply] at hp
                  exact hb0 (hEq.trans hp2)
              rw [Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K hnt₁ htb hne_b, zero_mul]
        · by_cases hta : Γ.IsTruncated (Γ.s α.angle)
          · rw [hval_ne_trunc ha0 hta]
            by_cases hb0 : β.angle = h₀
            · rw [hb0, hval_h₀, mul_assoc, Γ.arrowElem_mul_polygonSpecialCycle K, mul_zero]
            · by_cases htb : Γ.IsTruncated (Γ.s β.angle)
              · rw [hval_ne_trunc hb0 htb, Γ.polygonSpecialCycle_mul_polygonSpecialCycle K]
              · rw [hval_ne_not_trunc hb0 htb, Γ.arrowElem_mul_polygonSpecialCycle K]
          · rw [hval_ne_not_trunc ha0 hta]
            by_cases hb0 : β.angle = h₀
            · rw [hb0, hval_h₀, mul_assoc]
              have hne_a : h₀ ≠ Γ.σ α.angle := by
                intro hEq
                apply hnot
                refine ⟨?_, ?_⟩
                · rw [hb0, leafSlideConfig_σ,
                    leafSlidePerm_apply_of_ne Γ h₀ ha0 ha_1 ha_not_qp, hEq.symm]
                · have hs' : Γ'.s α.angle = Γ'.s h₀ := by
                    rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ ha_1,
                      leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm, ← Γ.s_σ α.angle, ← hEq]
                  rw [hs', isTruncated_leafSlideConfig_s_h₀_iff hd]
                  intro hkv2
                  have hp2 : Γ.σ (Γ.σ h₀) = h₀ := by
                    have hp := Γ.σ_pow_valency_apply h₀
                    rwa [hkv2, pow_two, Equiv.Perm.mul_apply] at hp
                  exact ha_1 (Γ.σ.injective (hEq.symm.trans hp2.symm))
              rw [Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K hta hd.not_isTruncated_s hne_a,
                mul_zero]
            · by_cases htb : Γ.IsTruncated (Γ.s β.angle)
              · rw [hval_ne_trunc hb0 htb, Γ.polygonSpecialCycle_mul_arrowElem K]
              · rw [hval_ne_not_trunc hb0 htb]
                have hne_ab : β.angle ≠ Γ.σ α.angle := by
                  intro hEq
                  apply hnot
                  refine ⟨?_, ?_⟩
                  · rw [hEq, leafSlideConfig_σ,
                      leafSlidePerm_apply_of_ne Γ h₀ ha0 ha_1 ha_not_qp]
                  · intro ht'_a
                    by_cases hsv : Γ.s α.angle = Γ.s h₀
                    · have hs' : Γ'.s α.angle = Γ'.s h₀ := by
                        rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ ha_1,
                          leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm, hsv]
                      rw [hs', isTruncated_leafSlideConfig_s_h₀_iff hd] at ht'_a
                      let j := Γ.stepExponent h₀ α.angle hsv.symm
                      have hj1 : 1 ≤ j := Γ.one_le_stepExponent h₀ α.angle hsv.symm
                      have hj2 : j ≤ Γ.valency (Γ.s h₀) :=
                        Γ.stepExponent_le_valency h₀ α.angle hsv.symm
                      have hj_eq : (Γ.σ ^ j) h₀ = α.angle :=
                        Γ.σ_pow_stepExponent_apply h₀ α.angle hsv.symm
                      rw [ht'_a] at hj2
                      rcases (show j = 1 ∨ j = 2 by omega) with hj | hj
                      · rw [hj, pow_one] at hj_eq
                        exact ha_1 hj_eq.symm
                      · rw [hj] at hj_eq
                        have hp2 : (Γ.σ ^ 2) h₀ = h₀ := by
                          have hp := Γ.σ_pow_valency_apply h₀
                          rwa [ht'_a] at hp
                        exact ha0 (hj_eq.symm.trans hp2)
                    · by_cases hsp : Γ.s α.angle = Γ.s (Γ.partner h₀)
                      · have hs' : Γ'.s α.angle = Γ'.s (Γ.σ h₀) := by
                          rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ ha_1,
                            leafSlideToVertex_σ, hsp]
                        rw [hs'] at ht'_a
                        exact not_isTruncated_leafSlideConfig_s_σ hd ht'_a
                      · rw [isTruncated_iff, valency_leafSlideConfig_s_of_ne_vp hd hsv hsp,
                          leafSlideConfig_m_s, leafSlideToVertex_of_ne Γ h₀ ha_1,
                          ← isTruncated_iff] at ht'_a
                        exact hta ht'_a
                exact Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K hta htb hne_ab
      have hα_form : ∃ (cα : Γ.projCorner K M (Γ.polygonOf α.angle)),
          cα.val = valOf α.angle ∧
          leafSlideAngleZeroHom K Γ h₀ hd α.angle =
            πLeafSlideRest K Γ h₀ M hmU ≫ projCornerHom K Γ M (Γ.polygonOf α.angle) cα ≫
              ιLeafSlideRest K Γ h₀ (Γ.polygonOf α.angle)
                (hd.polygonOf_ne_polygonOf_σ_of_ne ha_1 ha_not_p1) := by
        by_cases ha0 : α.angle = h₀
        · have hM2 : M = Γ.polygonOf (Γ.σ (Γ.σ h₀)) := by
            dsimp only [M]
            rw [← hm_eq, ha0, leafSlidePerm_apply_h₀ hd]
          refine ⟨orbitCorner K Γ h₀ hd M (Γ.polygonOf α.angle) h₀ 2
            (by rw [hM2, pow_two, Equiv.Perm.mul_apply]) (congrArg Γ.polygonOf ha0), ?_, ?_⟩
          · dsimp only [valOf]
            rw [ite_eq_left ha0, orbitCorner_coe]
          · rw [congrArg (leafSlideAngleZeroHom K Γ h₀ hd) ha0, leafSlideAngleZeroHom_h₀]
            refine restWrap_congr K Γ h₀ _ hmU _ _ _ _ hM2.symm (congrArg Γ.polygonOf ha0.symm) ?_
            rw [orbitCorner_coe, orbitCorner_coe]
        · have hM1 : M = Γ.polygonOf (Γ.σ α.angle) := by
            dsimp only [M]
            rw [← hm_eq, leafSlidePerm_apply_of_ne Γ h₀ ha0 ha_1 ha_not_qp]
          refine ⟨orbitCorner K Γ h₀ hd M (Γ.polygonOf α.angle) α.angle 1
            (by rw [hM1, pow_one]) rfl, ?_, ?_⟩
          · dsimp only [valOf]
            rw [ite_eq_right ha0, orbitCorner_coe]
          · rw [leafSlideAngleZeroHom_other K Γ h₀ hd ha_1 ha_not_p1 ha_not_qp ha0]
            refine restWrap_congr K Γ h₀ _ hmU _ _ _ _ hM1.symm rfl ?_
            rw [orbitCorner_coe, orbitCorner_coe]
      obtain ⟨cα, hcα, hα_eq⟩ := hα_form
      rw [hα_eq]
      by_cases hbq : β.angle = Γ.σ.symm (Γ.partner h₀)
      · have hb0 : β.angle ≠ h₀ := hbq ▸ hd.symm_partner_ne_h₀
        have hM_qp : M = Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)) := congrArg Γ.polygonOf hbq
        let cβ := orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) M (Γ.σ.symm (Γ.partner h₀)) 1
          (by rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]) hM_qp
        have hcβ_val : cβ.val = valOf β.angle := by
          dsimp only [cβ, valOf]
          rw [orbitCorner_coe, ite_eq_right hb0, hbq]
        have hβ_eq : leafSlideAngleZeroHom K Γ h₀ hd β.angle =
            fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ cβ ≫ ιLeafSlideRest K Γ h₀ M hmU := by
          rw [congrArg (leafSlideAngleZeroHom K Γ h₀ hd) hbq, leafSlideAngleZeroHom_symm_partner]
          refine fstWrap_congr K Γ h₀ _ hmU _ cβ hM_qp.symm ?_
          dsimp only [cβ]
          rw [orbitCorner_coe, orbitCorner_coe]
        rw [hβ_eq]
        simp only [Category.assoc]
        rw [← Category.assoc (ιLeafSlideRest K Γ h₀ M hmU), ιLeafSlideRest_πLeafSlideRest_self,
          Category.id_comp, ← Category.assoc (projCornerHom K Γ _ _ cβ), projCornerHom_comp]
        have hzero : projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf α.angle)
            ⟨cβ.val * cα.val, Γ.mul_mem_projCorner K cβ.property cα.property⟩ = 0 := by
          rw [← projCornerHom_zero K Γ _ _]
          refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
          change cβ.val * cα.val = 0
          rw [hcβ_val, hcα]
          exact hprod_zero
        rw [hzero, zero_comp, comp_zero]
      · have hβ_rest : ∃ (Z : Γ.Polygon) (hZU : Z ≠ Γ.polygonOf (Γ.σ h₀))
            (cβ : Γ.projCorner K Z M), cβ.val = valOf β.angle ∧
            leafSlideAngleZeroHom K Γ h₀ hd β.angle =
              πLeafSlideRest K Γ h₀ Z hZU ≫ projCornerHom K Γ Z M cβ ≫
                ιLeafSlideRest K Γ h₀ M hmU := by
          by_cases hb0 : β.angle = h₀
          · have hM_h₀ : M = Γ.polygonOf h₀ := congrArg Γ.polygonOf hb0
            refine ⟨Γ.polygonOf (Γ.σ (Γ.σ h₀)), hd.polygonOf_σ_σ_ne_polygonOf_σ,
              orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) M h₀ 2
                (by rw [pow_two, Equiv.Perm.mul_apply]) hM_h₀, ?_, ?_⟩
            · dsimp only [valOf]
              rw [orbitCorner_coe, ite_eq_left hb0]
            · rw [congrArg (leafSlideAngleZeroHom K Γ h₀ hd) hb0, leafSlideAngleZeroHom_h₀]
              refine restWrap_congr K Γ h₀ _ _ _ hmU _ _ rfl hM_h₀.symm ?_
              rw [orbitCorner_coe, orbitCorner_coe]
          · refine ⟨Γ.polygonOf (Γ.σ β.angle),
              hd.polygonOf_σ_ne_polygonOf_σ_of_ne hb0 hb_not_p1,
              orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ β.angle)) M β.angle 1
                (by rw [pow_one]) rfl, ?_,
              leafSlideAngleZeroHom_other K Γ h₀ hd hb_not_1 hb_not_p1 hbq hb0⟩
            dsimp only [valOf]
            rw [orbitCorner_coe, ite_eq_right hb0]
        obtain ⟨Z, hZU, cβ, hcβ_val, hβ_eq⟩ := hβ_rest
        rw [hβ_eq]
        simp only [Category.assoc]
        rw [← Category.assoc (ιLeafSlideRest K Γ h₀ M hmU),
          ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
          ← Category.assoc (projCornerHom K Γ Z M cβ), projCornerHom_comp]
        have hzero : projCornerHom K Γ Z (Γ.polygonOf α.angle)
            ⟨cβ.val * cα.val, Γ.mul_mem_projCorner K cβ.property cα.property⟩ = 0 := by
          rw [← projCornerHom_zero K Γ _ _]
          refine congrArg (projCornerHom K Γ _ _) (Subtype.ext ?_)
          change cβ.val * cα.val = 0
          rw [hcβ_val, hcα]
          exact hprod_zero
        rw [hzero, zero_comp, comp_zero]

theorem fullBrauerIdeal_le_ker_leafSlidePathToEndOpAlgHom :
    (leafSlideConfig Γ h₀ hd).fullBrauerIdeal K ≤
      RingHom.ker (leafSlidePathToEndOpAlgHom K Γ h₀ hd).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine ((leafSlideConfig Γ h₀ hd).forall_mem_fullBrauerIdeal_apply_eq_zero_iff K
    (leafSlidePathToEndOpAlgHom K Γ h₀ hd)).mpr ?_ x hx
  rintro r (hr1 | hr2)
  · exact leafSlidePathToEndOpAlgHom_eq_zero_of_mem_fullBC1Set K Γ h₀ hd hr1
  · exact leafSlidePathToEndOpAlgHom_eq_zero_of_mem_fullBC2Set K Γ h₀ hd hr2

/-- Canonical `K`-algebra homomorphism
`Λ̃_{Γ'}(K) →ₐ[K] (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ` descended from
`leafSlidePathToEndOpAlgHom`. -/
noncomputable def leafSlideToEndOpAlgHom :
    (leafSlideConfig Γ h₀ hd).FullBrauerAlgebra K →ₐ[K]
      (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ ((leafSlideConfig Γ h₀ hd).fullBrauerIdeal K)
    (leafSlidePathToEndOpAlgHom K Γ h₀ hd)
    (fun _ hx ↦ fullBrauerIdeal_le_ker_leafSlidePathToEndOpAlgHom K Γ h₀ hd hx)

@[simp]
theorem leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra
    (x : pathAlgebra K (leafSlideConfig Γ h₀ hd).FullQuiverVertex) :
    leafSlideToEndOpAlgHom K Γ h₀ hd ((leafSlideConfig Γ h₀ hd).mkQFullBrauerAlgebra K x) =
      leafSlidePathToEndOpAlgHom K Γ h₀ hd x := by
  unfold leafSlideToEndOpAlgHom
  rfl

@[simp]
theorem leafSlideToEndOpAlgHom_fullVertexIdem
    (U : (leafSlideConfig Γ h₀ hd).Polygon) :
    leafSlideToEndOpAlgHom K Γ h₀ hd ((leafSlideConfig Γ h₀ hd).fullVertexIdem K U) =
      leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd U) := by
  rw [fullVertexIdem_def, leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra,
    leafSlidePathToEndOpAlgHom_vertexIdempotent, leafSlideEndOpIdem_def]

@[simp]
theorem leafSlideToEndOpAlgHom_fullArrowElem (f : H) :
    leafSlideToEndOpAlgHom K Γ h₀ hd ((leafSlideConfig Γ h₀ hd).fullArrowElem K f) =
      leafSlideEndOpOf K Γ h₀ hd 0 (leafSlideAngleZeroHom K Γ h₀ hd f)
        (by rw [zero_comp, leafSlideDiff_comp_leafSlideAngleZeroHom]) := by
  rw [fullArrowElem_def, leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra,
    leafSlidePathToEndOpAlgHom_ofArrow, leafSlideEndOpAngle_def]
  refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
  rw [fullArrowOfAngle_angle]

end SpecialCyclesAndRelations

end PaperLib.BrauerTreeDerived
