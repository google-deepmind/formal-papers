/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.SlideInj
public import PaperLib.RingTheory.DerivedMorita.Rickard

/-!
# Surjectivity, Endomorphism Algebra Isomorphism, and Derived Morita Equivalence for Leaf-Slide

For a Brauer tree `Γ` over a field `K` and a Kauer leaf-slide angle `hd : IsLeafSlideAngle Γ h₀`
with modified Brauer tree `Γ' := leafSlideConfig Γ h₀ hd` and two-term tilting complex
`T := leafSlideTiltingObj K Γ h₀ hd`, this module proves that
`leafSlideToEndOpAlgHom : Γ'.FullBrauerAlgebra K →ₐ[K] (End T)ᵐᵒᵖ` is surjective, packages the
`K`-algebra isomorphism `leafSlideEndOpAlgEquiv`, and deduces via Rickard–Keller tilting theory
that `Γ.FullBrauerAlgebra K` and `Γ'.FullBrauerAlgebra K` are `K`-linearly derived Morita
equivalent (`isDerivedMoritaEquivalent_leafSlideConfig`).

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.PathAlgebra TauCeti.Quiver
open scoped ModuleCat.Algebra

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

section Surjectivity

variable (K : Type w) [Field K] {H : Type u} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

omit [DecidableEq H] in
private theorem restOrbit_congr {Y₁ Y₂ X₁ X₂ : Γ.Polygon}
    (hY_eq : Y₁ = Y₂) (hX_eq : X₁ = X₂)
    (hY₁ : Y₁ ≠ Γ.polygonOf (Γ.σ h₀)) (hY₂ : Y₂ ≠ Γ.polygonOf (Γ.σ h₀))
    (hX₁ : X₁ ≠ Γ.polygonOf (Γ.σ h₀)) (hX₂ : X₂ ≠ Γ.polygonOf (Γ.σ h₀))
    (f : H) (m : ℕ) (ht₁ : Y₁ = Γ.polygonOf ((Γ.σ ^ m) f))
    (ht₂ : Y₂ = Γ.polygonOf ((Γ.σ ^ m) f))
    (hs₁ : X₁ = Γ.polygonOf f) (hs₂ : X₂ = Γ.polygonOf f) :
    πLeafSlideRest K Γ h₀ Y₁ hY₁ ≫
      projCornerHom K Γ Y₁ X₁ (orbitCorner K Γ h₀ hd Y₁ X₁ f m ht₁ hs₁) ≫
      ιLeafSlideRest K Γ h₀ X₁ hX₁ =
    πLeafSlideRest K Γ h₀ Y₂ hY₂ ≫
      projCornerHom K Γ Y₂ X₂ (orbitCorner K Γ h₀ hd Y₂ X₂ f m ht₂ hs₂) ≫
      ιLeafSlideRest K Γ h₀ X₂ hX₂ := by
  subst hY_eq
  subst hX_eq
  rfl

private theorem mem_range_orbit_rest_rest :
    ∀ (m : ℕ), 1 ≤ m → ∀ (f : H)
      (hY : Γ.polygonOf ((Γ.σ ^ m) f) ≠ Γ.polygonOf (Γ.σ h₀))
      (hX : Γ.polygonOf f ≠ Γ.polygonOf (Γ.σ h₀)),
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ _ hY ≫
          projCornerHom K Γ _ _
            (orbitCorner K Γ h₀ hd _ _ f m rfl rfl) ≫
          ιLeafSlideRest K Γ h₀ _ hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) ∈
        (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm f hY hX
    let _ : Γ.IsNondegenerate := hd.isNondegenerate
    let Γ' := leafSlideConfig Γ h₀ hd
    rcases eq_or_lt_of_le hm with rfl | hm_gt1
    · have hf₁ : f ≠ Γ.σ h₀ := fun h ↦ hX (congrArg Γ.polygonOf h)
      have hfp₁ : f ≠ Γ.partner (Γ.σ h₀) := fun h ↦
        hX ((congrArg Γ.polygonOf h).trans (Γ.polygonOf_partner (Γ.σ h₀)))
      have hf₀ : f ≠ h₀ := fun h ↦ hY (by rw [pow_one, h])
      by_cases hfq : f = Γ.σ.symm (Γ.partner h₀)
      · subst f
        have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem
          ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K (Γ.σ h₀)))
          ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self
            (Γ'.fullArrowElem K (Γ.σ.symm (Γ.partner h₀))))
        convert hmem using 1
        rw [leafSlideToEndOpAlgHom_fullArrowElem, leafSlideToEndOpAlgHom_fullArrowElem,
          leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
        rw [leafSlideAngleZeroHom_σ, leafSlideAngleZeroHom_symm_partner]
        simp only [Category.assoc]
        rw [← Category.assoc (inlLeafSlideW K Γ h₀), inlLeafSlideW_fstLeafSlideW,
          Category.id_comp]
        have hpW : Γ.polygonOf ((Γ.σ ^ 1) (Γ.σ.symm (Γ.partner h₀))) = Γ.polygonOf h₀ := by
          rw [pow_one, Equiv.apply_symm_apply, Γ.polygonOf_partner]
        exact restOrbit_congr K Γ h₀ hd hpW rfl hY _ hX _ _ 1 rfl _ rfl rfl
      · have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K f)
        convert hmem using 1
        rw [leafSlideToEndOpAlgHom_fullArrowElem]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
        rw [leafSlideAngleZeroHom_other K Γ h₀ hd hf₁ hfp₁ hfq hf₀]
        have hp1 : Γ.polygonOf ((Γ.σ ^ 1) f) = Γ.polygonOf (Γ.σ f) := by rw [pow_one]
        exact restOrbit_congr K Γ h₀ hd hp1 rfl hY _ hX _ f 1 rfl _ rfl rfl
    · let g := (Γ.σ ^ (m - 1)) f
      have hg_succ : (Γ.σ ^ 1) g = (Γ.σ ^ m) f := by
        dsimp only [g]
        rw [pow_one, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      by_cases hgU : Γ.polygonOf g = Γ.polygonOf (Γ.σ h₀)
      · have hg_eq : g = Γ.σ h₀ := by
          rcases hd.polygonOf_eq_polygonOf_σ_iff.mp hgU with h | h
          · exact h
          · exfalso
            have hfix : (Γ.σ ^ 1) g = Γ.partner (Γ.σ h₀) := by
              rw [pow_one, h, hd.σ_partner_σ]
            exact hY (by rw [← hg_succ, hfix, Γ.polygonOf_partner])
        rcases eq_or_lt_of_le (show 2 ≤ m by omega) with rfl | hm_gt2
        · have hf₀ : f = h₀ := by
            change (Γ.σ ^ 1) f = Γ.σ h₀ at hg_eq
            rw [pow_one] at hg_eq
            exact Γ.σ.injective hg_eq
          subst f
          have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K h₀)
          convert hmem using 1
          rw [leafSlideToEndOpAlgHom_fullArrowElem]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
          rw [leafSlideAngleZeroHom_h₀]
          have hp2 : Γ.polygonOf ((Γ.σ ^ 2) h₀) = Γ.polygonOf (Γ.σ (Γ.σ h₀)) := by
            rw [pow_two, Equiv.Perm.mul_apply]
          exact restOrbit_congr K Γ h₀ hd hp2 rfl hY _ hX _ h₀ 2 rfl _ rfl rfl
        · let k := m - 2
          have hk_pos : 1 ≤ k := by omega
          have hk_lt : k < m := by omega
          have hk_end : (Γ.σ ^ k) f = h₀ := by
            apply Γ.σ.injective
            rw [← Equiv.Perm.mul_apply, ← pow_succ',
              show k + 1 = m - 1 by omega]
            exact hg_eq
          have hkU : Γ.polygonOf ((Γ.σ ^ k) f) ≠ Γ.polygonOf (Γ.σ h₀) := by
            rw [hk_end]
            exact hd.polygonOf_σ_ne_polygonOf.symm
          have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem
            ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K h₀))
            (ih k hk_lt hk_pos f hkU hX)
          convert hmem using 1
          rw [leafSlideToEndOpAlgHom_fullArrowElem, leafSlideEndOpOf_mul]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
          rw [leafSlideAngleZeroHom_h₀]
          have hsplit : m = k + 2 := by omega
          have hp_end : Γ.polygonOf ((Γ.σ ^ m) f) = Γ.polygonOf (Γ.σ (Γ.σ h₀)) := by
            rw [hsplit, Nat.add_comm k 2, pow_add, Equiv.Perm.mul_apply, hk_end, pow_two,
              Equiv.Perm.mul_apply]
          have hp_k : Γ.polygonOf ((Γ.σ ^ k) f) = Γ.polygonOf h₀ := congrArg Γ.polygonOf hk_end
          rw [restOrbit_congr K Γ h₀ hd hp_k rfl hkU hd.polygonOf_σ_ne_polygonOf.symm hX hX
            f k rfl hp_k.symm rfl rfl]
          rw [restOrbit_congr K Γ h₀ hd hp_end rfl hY hd.polygonOf_σ_σ_ne_polygonOf_σ hX hX
            f m rfl hp_end.symm rfl rfl]
          simp only [Category.assoc]
          rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) _),
            ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
            ← Category.assoc (projCornerHom K Γ _ (Γ.polygonOf h₀) _), projCornerHom_comp]
          refine congrArg (fun c ↦
            πLeafSlideRest K Γ h₀ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) _ ≫
              projCornerHom K Γ (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf f) c ≫
                ιLeafSlideRest K Γ h₀ (Γ.polygonOf f) hX) (Subtype.ext ?_)
          change (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf f)
              f m hp_end.symm rfl).val =
            (orbitCorner K Γ h₀ hd (Γ.polygonOf (Γ.σ (Γ.σ h₀))) (Γ.polygonOf h₀)
              h₀ 2 _ rfl).val *
            (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf f) f k hp_k.symm rfl).val
          rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
          dsimp only
          rw [← map_mul]
          refine congrArg (Γ.fromFullPathAlgHom K) ?_
          have hadd := Γ.ofPath_fullOrbitTotalPath_add K f k 2
          rw [hk_end, ← hsplit] at hadd
          exact hadd
      · let _ : Γ.IsNondegenerate := hd.isNondegenerate
        have h1 := ih 1 hm_gt1 le_rfl g (by rwa [hg_succ]) hgU
        have hm1 := ih (m - 1) (by omega) (by omega) f hgU hX
        have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem h1 hm1
        convert hmem using 1
        rw [leafSlideEndOpOf_mul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
        have hp_g : Γ.polygonOf ((Γ.σ ^ 1) g) = Γ.polygonOf ((Γ.σ ^ m) f) :=
          congrArg Γ.polygonOf hg_succ
        rw [restOrbit_congr K Γ h₀ hd hp_g rfl (by rwa [hg_succ]) hY hgU hgU g 1 rfl hp_g.symm
          rfl rfl]
        simp only [Category.assoc]
        rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf g) hgU),
          ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
          ← Category.assoc (projCornerHom K Γ _ (Γ.polygonOf g) _), projCornerHom_comp]
        refine congrArg (fun c ↦
          πLeafSlideRest K Γ h₀ (Γ.polygonOf ((Γ.σ ^ m) f)) hY ≫
            projCornerHom K Γ (Γ.polygonOf ((Γ.σ ^ m) f)) (Γ.polygonOf f) c ≫
              ιLeafSlideRest K Γ h₀ (Γ.polygonOf f) hX) (Subtype.ext ?_)
        change (orbitCorner K Γ h₀ hd (Γ.polygonOf ((Γ.σ ^ m) f)) (Γ.polygonOf f)
            f m rfl rfl).val =
          (orbitCorner K Γ h₀ hd (Γ.polygonOf ((Γ.σ ^ m) f)) (Γ.polygonOf g)
            g 1 hp_g.symm rfl).val *
          (orbitCorner K Γ h₀ hd (Γ.polygonOf ((Γ.σ ^ (m - 1)) f)) (Γ.polygonOf f)
            f (m - 1) rfl rfl).val
        rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
        dsimp only [g]
        rw [← map_mul]
        refine congrArg (Γ.fromFullPathAlgHom K) ?_
        have hadd := Γ.ofPath_fullOrbitTotalPath_add K f (m - 1) 1
        rw [Nat.sub_add_cancel (by omega)] at hadd
        exact hadd

private theorem mem_range_rest_rest {Y X : Γ.Polygon}
    (hY : Y ≠ Γ.polygonOf (Γ.σ h₀)) (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (a : Γ.projCorner K Y X) :
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y X a ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  let S := Finset.univ.filter (fun b : Γ.BasisIndex ↦
    b.sourcePolygon = X ∧ b.targetPolygon = Y)
  have ha_sum : a = ∑ b : S, Γ.coordLinear K b.val a.val •
      ⟨b.val.toAlgebra K, toAlgebra_mem_projCorner K Γ Y X b.val
        (Finset.mem_filter.mp b.property).2.1 (Finset.mem_filter.mp b.property).2.2⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact ((Finset.sum_coe_sort S (fun b ↦ Γ.coordLinear K b a.val • b.toAlgebra K)).trans
      (sum_filter_corner K Γ Y X a.property)).symm
  rw [ha_sum, ← endOp_rest_sum K Γ h₀ hd Finset.univ hY hX]
  refine (leafSlideToEndOpAlgHom K Γ h₀ hd).range.sum_mem fun b _ ↦ ?_
  have hsmul_eq : leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ Y hY ≫
        projCornerHom K Γ Y X (Γ.coordLinear K b.val a.val •
          ⟨b.val.toAlgebra K, toAlgebra_mem_projCorner K Γ Y X b.val
            (Finset.mem_filter.mp b.property).2.1 (Finset.mem_filter.mp b.property).2.2⟩) ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) =
      Γ.coordLinear K b.val a.val • leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ Y hY ≫
          projCornerHom K Γ Y X ⟨b.val.toAlgebra K, toAlgebra_mem_projCorner K Γ Y X b.val
            (Finset.mem_filter.mp b.property).2.1 (Finset.mem_filter.mp b.property).2.2⟩ ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
    rw [leafSlideEndOpOf_smul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (smul_zero _).symm ?_
    rw [projCornerHom_smul, Linear.smul_comp, Linear.comp_smul]
  rw [hsmul_eq]
  refine Subalgebra.smul_mem (leafSlideToEndOpAlgHom K Γ h₀ hd).range ?_ _
  obtain ⟨b_val, hb_S⟩ := b
  dsimp only
  obtain ⟨_, hsrc, htgt⟩ := Finset.mem_filter.mp hb_S
  cases b_val with
  | idem V =>
    rw [BasisIndex.sourcePolygon_idem] at hsrc
    rw [BasisIndex.targetPolygon_idem] at htgt
    subst hsrc
    subst htgt
    have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self
      (Γ'.fullVertexIdem K ((leafSlidePolygonEquiv hd).symm V))
    convert hmem using 1
    rw [leafSlideToEndOpAlgHom_fullVertexIdem, Equiv.apply_symm_apply,
      leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hY]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    have hc : (⟨(BasisIndex.idem V).toAlgebra K,
        toAlgebra_mem_projCorner K Γ V V (.idem V)
          (Finset.mem_filter.mp hb_S).2.1 (Finset.mem_filter.mp hb_S).2.2⟩ :
          Γ.projCorner K V V) =
        ⟨Γ.vertexIdem K V, Γ.vertexIdem_mem_projCorner K V⟩ :=
      Subtype.ext (BasisIndex.toAlgebra_idem K V)
    rw [hc, projCornerHom_vertexIdem, Category.id_comp]
  | properOrbit f m hm_pos hm_lt =>
    rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
    rw [BasisIndex.targetPolygon_properOrbit] at htgt
    subst hsrc
    subst htgt
    have hmem := mem_range_orbit_rest_rest K Γ h₀ hd m hm_pos f hY hX
    convert hmem using 1
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    refine congrArg (fun c ↦ πLeafSlideRest K Γ h₀ _ hY ≫ projCornerHom K Γ _ _ c ≫
      ιLeafSlideRest K Γ h₀ _ hX) (Subtype.ext ?_)
    change (BasisIndex.properOrbit f m hm_pos hm_lt).toAlgebra K =
      (orbitCorner K Γ h₀ hd _ _ f m rfl rfl).val
    rw [orbitCorner_coe]
    dsimp only
    have htf := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
    rw [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K f htf m,
      BasisIndex.toAlgebra_properOrbit K f m hm_pos hm_lt (ht := htf)]
  | specialCycle V =>
    rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
    rw [BasisIndex.targetPolygon_specialCycle] at htgt
    subst hsrc
    subst htgt
    obtain ⟨x₀, rfl⟩ := Γ.exists_polygonOf_eq V
    have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self
      (Γ'.mkQFullBrauerAlgebra K (Γ'.fullSpecialCycleElem K x₀))
    convert hmem using 1
    rw [leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra,
      leafSlidePathToEndOpAlgHom_fullSpecialCycleElem,
      leafSlideEndOpSpecialCycle_of_ne K Γ h₀ hd hY]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    refine congrArg (fun c ↦ πLeafSlideRest K Γ h₀ _ hY ≫ projCornerHom K Γ _ _ c ≫
      ιLeafSlideRest K Γ h₀ _ hX) (Subtype.ext ?_)
    change (BasisIndex.specialCycle (Γ.polygonOf x₀)).toAlgebra K =
      (specialCycleCorner K Γ h₀ hd (Γ.polygonOf x₀)).val
    rw [BasisIndex.toAlgebra_specialCycle, specialCycleCorner_coe]

private theorem mem_range_rest_U {Y : Γ.Polygon} (hY : Y ≠ Γ.polygonOf (Γ.σ h₀))
    (a : Γ.projCorner K Y (Γ.polygonOf h₀)) :
    leafSlideEndOpOf K Γ h₀ hd 0
      (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y (Γ.polygonOf h₀) a ≫
        inlLeafSlideW K Γ h₀)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  let Γ' := leafSlideConfig Γ h₀ hd
  have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem
    (mem_range_rest_rest K Γ h₀ hd hY hd.polygonOf_σ_ne_polygonOf.symm a)
    ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K (Γ.σ h₀)))
  convert hmem using 1
  rw [leafSlideToEndOpAlgHom_fullArrowElem, leafSlideEndOpOf_mul]
  refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
  rw [leafSlideAngleZeroHom_σ]
  simp only [Category.assoc]
  rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf h₀) _),
    ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp]

omit [DecidableEq H] in
private theorem pivotHom_comp_hp0_orbit_eq_zero {X : Γ.Polygon}
    (f : H) (m : ℕ) (hm_pos : 1 ≤ m) (hX_eq : X = Γ.polygonOf f)
    (hend : (Γ.σ ^ m) f = Γ.partner h₀) :
    leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) X
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m
          (by rw [hend, Γ.polygonOf_partner]) hX_eq) = 0 := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  rw [leafSlidePivotHom_def, projCornerHom_comp, ← projCornerHom_zero K Γ _ X]
  refine congrArg (projCornerHom K Γ _ X) (Subtype.ext ?_)
  change Γ.arrowElem K h₀ hd.not_isTruncated_s *
    (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m _ hX_eq).val = 0
  rw [orbitCorner_coe]
  dsimp only
  by_cases htf : Γ.IsTruncated (Γ.s f)
  · rcases eq_or_lt_of_le hm_pos with rfl | hgt
    · rw [Γ.ofPath_fullOrbitTotalPath_one K f,
        Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated K f htf]
      exact Γ.arrowElem_mul_polygonSpecialCycle K h₀ hd.not_isTruncated_s _
    · have hzero_orb : Γ.fromFullPathAlgHom K (ofPath (Γ.fullOrbitTotalPath f m)) = 0 := by
        have hsplit : m = 1 + (m - 1) := by omega
        rw [hsplit, Γ.ofPath_fullOrbitTotalPath_add K f 1 (m - 1), map_mul,
          Γ.ofPath_fullOrbitTotalPath_one K f,
          Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated K f htf]
        have hfix : (Γ.σ ^ 1) f = f := by
          rw [pow_one]
          exact Γ.σ_apply_eq_self_of_isTruncated htf
        rw [hfix]
        obtain ⟨d, hd_eq⟩ : ∃ d, m - 1 = 1 + d := ⟨m - 2, by omega⟩
        rw [hd_eq, Γ.ofPath_fullOrbitTotalPath_add K f 1 d, map_mul,
          Γ.ofPath_fullOrbitTotalPath_one K f,
          Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated K f htf,
          mul_assoc, Γ.polygonSpecialCycle_mul_polygonSpecialCycle K, mul_zero]
      rw [hzero_orb, mul_zero]
  · rw [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K f htf m]
    have hs_qp : Γ.s (Γ.σ.symm (Γ.partner h₀)) = Γ.s f := by
      rw [Γ.s_σ_symm, ← hend, Γ.s_σ_pow]
    have hnt_qp : ¬ Γ.IsTruncated (Γ.s (Γ.σ.symm (Γ.partner h₀))) := hs_qp.symm ▸ htf
    have hstep : Γ.orbitElem K f htf m =
        Γ.arrowElem K (Γ.σ.symm (Γ.partner h₀)) hnt_qp *
          if m = 1 then Γ.vertexIdem K (Γ.polygonOf f)
          else Γ.orbitElem K f htf (m - 1) := by
      rcases eq_or_lt_of_le hm_pos with rfl | hgt
      · rw [ite_eq_left rfl]
        have hf_qp : f = Γ.σ.symm (Γ.partner h₀) := by
          apply Γ.σ.injective
          rw [Equiv.apply_symm_apply, ← pow_one Γ.σ]
          exact hend
        subst f
        have hl_qp := (Γ.two_le_specialCycleLength_iff_not_isTruncated _).mpr htf
        rw [← Γ.orbitElem_one K _ hnt_qp,
          ← BasisIndex.toAlgebra_properOrbit K _ 1 Nat.zero_lt_one hl_qp (ht := hnt_qp),
          Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_properOrbit, ite_eq_left rfl,
          BasisIndex.toAlgebra_properOrbit K _ 1 Nat.zero_lt_one hl_qp (ht := htf)]
      · rw [ite_eq_right (by omega)]
        have hqp_end : (Γ.σ ^ (m - 1)) f = Γ.σ.symm (Γ.partner h₀) := by
          apply Γ.σ.injective
          rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
            Nat.sub_add_cancel hm_pos, hend]
        have hadd := Γ.orbitElem_add K f htf (m - 1) 1
        rw [Nat.sub_add_cancel hm_pos, Γ.orbitElem_one K _ _] at hadd
        revert hnt_qp
        rw [← hqp_end]
        intro _
        exact hadd
    have hne_hp0 : h₀ ≠ Γ.σ (Γ.σ.symm (Γ.partner h₀)) := by
      rw [Equiv.apply_symm_apply]
      exact fun h ↦ ((Γ.isBrauerTree_iff).mp inferInstance).2.1 h₀ (congrArg Γ.s h.symm)
    rw [hstep, ← mul_assoc,
      Γ.arrowElem_mul_arrowElem_eq_zero_of_ne K hnt_qp hd.not_isTruncated_s hne_hp0,
      zero_mul]

private theorem mem_range_hp0_orbit {X : Γ.Polygon} (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (f : H) (m : ℕ) (hm_pos : 1 ≤ m) (hX_eq : X = Γ.polygonOf f)
    (hend : (Γ.σ ^ m) f = Γ.partner h₀) :
    leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ (Γ.polygonOf h₀) X
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m
            (by rw [hend, Γ.polygonOf_partner]) hX_eq) ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        pivotHom_comp_hp0_orbit_eq_zero K Γ h₀ hd f m hm_pos hX_eq hend, zero_comp]) ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  let qp := Γ.σ.symm (Γ.partner h₀)
  rcases eq_or_lt_of_le hm_pos with rfl | hm_gt1
  · have hf_qp : f = qp := by
      apply Γ.σ.injective
      rw [Equiv.apply_symm_apply, ← pow_one Γ.σ]
      exact hend
    subst f
    subst hX_eq
    have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K qp)
    convert hmem using 1
    rw [leafSlideToEndOpAlgHom_fullArrowElem]
    exact leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl
      (leafSlideAngleZeroHom_symm_partner K Γ h₀ hd).symm
  · have hqp : (Γ.σ ^ (m - 1)) f = qp := by
      apply Γ.σ.injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel hm_pos, hend]
    have hqpU : Γ.polygonOf ((Γ.σ ^ (m - 1)) f) ≠ Γ.polygonOf (Γ.σ h₀) := by
      rw [hqp]
      exact hd.polygonOf_symm_partner_ne_polygonOf_σ
    subst hX_eq
    have hmem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem
      ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K qp))
      (mem_range_orbit_rest_rest K Γ h₀ hd (m - 1) (by omega) f hqpU hX)
    convert hmem using 1
    rw [leafSlideToEndOpAlgHom_fullArrowElem, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
    rw [leafSlideAngleZeroHom_symm_partner]
    have hp_qp : Γ.polygonOf ((Γ.σ ^ (m - 1)) f) = Γ.polygonOf qp := congrArg Γ.polygonOf hqp
    rw [restOrbit_congr K Γ h₀ hd hp_qp rfl hqpU hd.polygonOf_symm_partner_ne_polygonOf_σ
      hX hX f (m - 1) rfl hp_qp.symm rfl rfl]
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ (Γ.polygonOf qp) _),
      ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp,
      ← Category.assoc (projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf qp) _),
      projCornerHom_comp]
    refine congrArg (fun c ↦ fstLeafSlideW K Γ h₀ ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf f) c ≫
        ιLeafSlideRest K Γ h₀ (Γ.polygonOf f) hX) (Subtype.ext ?_)
    change (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf f) f m _ rfl).val =
      (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) (Γ.polygonOf qp) qp 1 _ rfl).val *
      (orbitCorner K Γ h₀ hd (Γ.polygonOf qp) (Γ.polygonOf f) f (m - 1) hp_qp.symm rfl).val
    rw [orbitCorner_coe, orbitCorner_coe, orbitCorner_coe]
    dsimp only
    rw [← map_mul]
    refine congrArg (Γ.fromFullPathAlgHom K) ?_
    have hadd := Γ.ofPath_fullOrbitTotalPath_add K f (m - 1) 1
    rw [hqp, Nat.sub_add_cancel hm_pos] at hadd
    exact hadd

omit [DecidableEq H] in
private theorem endOp_U_rest_sum {ι : Type*} (s : Finset ι) {X : Γ.Polygon}
    (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (c : ι → Γ.projCorner K (Γ.polygonOf h₀) X)
    (hc : ∀ i : ι, leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) X (c i) = 0) :
    ∑ i ∈ s, leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) X (c i) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          hc i, zero_comp]) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) X (∑ i ∈ s, c i) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by
          rw [zero_comp, projCornerHom_sum K Γ _ X s c, Preadditive.sum_comp,
            Preadditive.comp_sum, Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
            hc i, zero_comp]) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← leafSlideEndOpOf_zero K Γ h₀ hd]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [Finset.sum_empty, projCornerHom_zero, zero_comp, comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, ih, leafSlideEndOpOf_add]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (zero_add 0) ?_
    rw [Finset.sum_insert hb, projCornerHom_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem mem_range_U_rest {X : Γ.Polygon} (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (a : Γ.projCorner K (Γ.polygonOf h₀) X)
    (ha : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ (Γ.polygonOf h₀) X a = 0) :
    leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) X a ≫
        ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        ha, zero_comp]) ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let W := Γ.polygonOf h₀
  let hp0 := Γ.partner h₀
  have hmul_zero : Γ.arrowElem K h₀ hd.not_isTruncated_s * a.val = 0 := by
    rw [leafSlidePivotHom_def, projCornerHom_comp, ← projCornerHom_zero K Γ _ X] at ha
    exact congrArg Subtype.val (projCornerHom_injective K Γ _ X ha)
  have hl₀ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr hd.not_isTruncated_s
  let b₀ : Γ.BasisIndex := .properOrbit h₀ 1 Nat.zero_lt_one hl₀
  have hb₀ : b₀.toAlgebra K = Γ.arrowElem K h₀ hd.not_isTruncated_s :=
    (BasisIndex.toAlgebra_properOrbit K h₀ 1 Nat.zero_lt_one hl₀
      (ht := hd.not_isTruncated_s)).trans (Γ.orbitElem_one K h₀ hd.not_isTruncated_s)
  let S := Finset.univ.filter (fun b : Γ.BasisIndex ↦
    b.sourcePolygon = X ∧ b.targetPolygon = W)
  have ha_coord_S : ∑ b ∈ S, Γ.coordLinear K b a.val • b.toAlgebra K = a.val :=
    sum_filter_corner K Γ W X a.property
  have hlt_succ_of_end : ∀ (f : H) (m : ℕ), m < Γ.specialCycleLength f →
      Γ.polygonOf f = X → (Γ.σ ^ m) f = h₀ → m + 1 < Γ.specialCycleLength f := by
    intro f m hm_lt hsrc_f h_end
    have hs_eq : Γ.s f = Γ.s h₀ := (Γ.s_σ_pow m f).symm.trans (congrArg Γ.s h_end)
    have hlen : Γ.specialCycleLength f = Γ.valency (Γ.s h₀) := by
      rw [Γ.specialCycleLength_apply, hs_eq, hd.m_s_eq_one, one_mul]
    by_contra hge
    have hval_eq : Γ.valency (Γ.s f) = Γ.valency (Γ.s h₀) := congrArg Γ.valency hs_eq
    have heq : m + 1 = Γ.valency (Γ.s f) := by omega
    have hf_σ : f = Γ.σ h₀ := by
      have hfix := Γ.σ_pow_valency_apply f
      rw [← heq, pow_succ', Equiv.Perm.mul_apply, h_end] at hfix
      exact hfix.symm
    exact hX (hsrc_f.symm.trans (congrArg Γ.polygonOf hf_σ))
  have hb₀_idem : b₀.toAlgebra K * (BasisIndex.idem W).toAlgebra K = b₀.toAlgebra K := by
    rw [BasisIndex.toAlgebra_idem, Γ.toAlgebra_mul_vertexIdem K,
      BasisIndex.sourcePolygon_properOrbit, ite_eq_left rfl]
  have hb₀_cyc : ∀ V : Γ.Polygon,
      b₀.toAlgebra K * (BasisIndex.specialCycle V).toAlgebra K = 0 := by
    intro V
    rw [BasisIndex.toAlgebra_specialCycle, hb₀, Γ.arrowElem_mul_polygonSpecialCycle K]
  have hb₀_orb : ∀ (f : H) (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength f)
      (hsrc : Γ.polygonOf f = X),
      b₀.toAlgebra K * (BasisIndex.properOrbit f m hm_pos hm_lt).toAlgebra K =
        if h_end : (Γ.σ ^ m) f = h₀ then
          (BasisIndex.properOrbit f (m + 1) (by omega)
            (hlt_succ_of_end f m hm_lt hsrc h_end)).toAlgebra K
        else 0 := by
    intro f m hm_pos hm_lt hsrc
    rw [Γ.properOrbit_mul_properOrbit K f m hm_pos hm_lt h₀ 1 Nat.zero_lt_one hl₀]
    by_cases h_end : (Γ.σ ^ m) f = h₀
    · rw [ite_eq_left h_end.symm, dite_eq_left h_end,
        dite_eq_left (hlt_succ_of_end f m hm_lt hsrc h_end)]
    · rw [ite_eq_right (Ne.symm h_end), dite_eq_right h_end]
  have hidem_zero : ∀ (V : Γ.Polygon), .idem V ∈ S → Γ.coordLinear K (.idem V) a.val = 0 := by
    intro V hV_mem
    obtain ⟨_, _, htgt⟩ := Finset.mem_filter.mp hV_mem
    rw [BasisIndex.targetPolygon_idem] at htgt
    subst htgt
    have hval := congrArg (Γ.coordLinear K b₀) hmul_zero
    rw [map_zero, ← hb₀, ← ha_coord_S, Finset.mul_sum, map_sum,
      Finset.sum_eq_single (.idem W)] at hval
    · rw [mul_smul_comm, map_smul, hb₀_idem,
        Γ.coordLinear_toAlgebra_self K b₀, smul_eq_mul, mul_one] at hval
      exact hval
    · intro b hbS hb_ne
      rw [mul_smul_comm, map_smul]
      obtain ⟨_, hsrc_b, htgt_b⟩ := Finset.mem_filter.mp hbS
      cases b with
      | idem V' =>
        rw [BasisIndex.targetPolygon_idem] at htgt_b
        exact absurd (congrArg BasisIndex.idem htgt_b) hb_ne
      | specialCycle V' =>
        rw [hb₀_cyc V', map_zero, smul_zero]
      | properOrbit f m hm_pos hm_lt =>
        rw [BasisIndex.sourcePolygon_properOrbit] at hsrc_b
        rw [hb₀_orb f m hm_pos hm_lt hsrc_b]
        by_cases h_end : (Γ.σ ^ m) f = h₀
        · rw [dite_eq_left h_end]
          have hne_b₀ : b₀ ≠ .properOrbit f (m + 1) (by omega)
              (hlt_succ_of_end f m hm_lt hsrc_b h_end) := by
            intro he
            dsimp only [b₀] at he
            cases he
            omega
          rw [Γ.coordLinear_toAlgebra_of_ne K hne_b₀, smul_zero]
        · rw [dite_eq_right h_end, map_zero, smul_zero]
    · exact fun hnot ↦ absurd hV_mem hnot
  have horb_h₀_zero : ∀ (f : H) (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength f),
      .properOrbit f m hm_pos hm_lt ∈ S → (Γ.σ ^ m) f = h₀ →
      Γ.coordLinear K (.properOrbit f m hm_pos hm_lt) a.val = 0 := by
    intro f m hm_pos hm_lt hb_mem h_end
    have hsrc_f : Γ.polygonOf f = X := by
      have hs := (Finset.mem_filter.mp hb_mem).2.1
      rwa [BasisIndex.sourcePolygon_properOrbit] at hs
    have hlt_succ := hlt_succ_of_end f m hm_lt hsrc_f h_end
    let b_out : Γ.BasisIndex := .properOrbit f (m + 1) (by omega) hlt_succ
    have hval := congrArg (Γ.coordLinear K b_out) hmul_zero
    rw [map_zero, ← hb₀, ← ha_coord_S, Finset.mul_sum, map_sum,
      Finset.sum_eq_single (.properOrbit f m hm_pos hm_lt)] at hval
    · rw [mul_smul_comm, map_smul, hb₀_orb f m hm_pos hm_lt hsrc_f, dite_eq_left h_end] at hval
      change Γ.coordLinear K (.properOrbit f m hm_pos hm_lt) a.val •
        Γ.coordLinear K b_out (b_out.toAlgebra K) = 0 at hval
      rwa [Γ.coordLinear_toAlgebra_self K b_out, smul_eq_mul, mul_one] at hval
    · intro b' hb'S hb'_ne
      rw [mul_smul_comm, map_smul]
      obtain ⟨_, hsrc_b', htgt_b'⟩ := Finset.mem_filter.mp hb'S
      cases b' with
      | idem V' =>
        rw [BasisIndex.targetPolygon_idem] at htgt_b'
        subst htgt_b'
        have hne_out : b_out ≠ b₀ := by
          intro he
          dsimp only [b_out, b₀] at he
          cases he
          omega
        rw [hb₀_idem, Γ.coordLinear_toAlgebra_of_ne K hne_out, smul_zero]
      | specialCycle V' =>
        rw [hb₀_cyc V', map_zero, smul_zero]
      | properOrbit f' m' hm'_pos hm'_lt =>
        rw [BasisIndex.sourcePolygon_properOrbit] at hsrc_b'
        rw [hb₀_orb f' m' hm'_pos hm'_lt hsrc_b']
        by_cases h_end' : (Γ.σ ^ m') f' = h₀
        · rw [dite_eq_left h_end']
          have hne_out : b_out ≠ .properOrbit f' (m' + 1) (by omega)
              (hlt_succ_of_end f' m' hm'_lt hsrc_b' h_end') := by
            intro he
            dsimp only [b_out] at he
            cases he
            exact hb'_ne rfl
          rw [Γ.coordLinear_toAlgebra_of_ne K hne_out, smul_zero]
        · rw [dite_eq_right h_end', map_zero, smul_zero]
    · exact fun hnot ↦ absurd hb_mem hnot
  have hterm_zero : ∀ b : S, Γ.coordLinear K b.val a.val •
      (⟨Γ.arrowElem K h₀ hd.not_isTruncated_s * b.val.toAlgebra K,
        Γ.mul_mem_projCorner K (arrowElem_h₀_mem_projCorner K Γ h₀ hd)
          (toAlgebra_mem_projCorner K Γ W X b.val (Finset.mem_filter.mp b.property).2.1
            (Finset.mem_filter.mp b.property).2.2)⟩ : Γ.projCorner K _ X) = 0 := fun b ↦ by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_zero]
    dsimp only
    rw [← hb₀]
    obtain ⟨b_val, hb_S⟩ := b
    dsimp only
    obtain ⟨_, hsrc_b, htgt_b⟩ := Finset.mem_filter.mp hb_S
    cases b_val with
    | idem V =>
      rw [hidem_zero V hb_S, zero_smul]
    | properOrbit f m hm_pos hm_lt =>
      rw [BasisIndex.sourcePolygon_properOrbit] at hsrc_b
      rw [hb₀_orb f m hm_pos hm_lt hsrc_b]
      by_cases h_end : (Γ.σ ^ m) f = h₀
      · rw [dite_eq_left h_end, horb_h₀_zero f m hm_pos hm_lt hb_S h_end, zero_smul]
      · rw [dite_eq_right h_end, smul_zero]
    | specialCycle V =>
      rw [hb₀_cyc V, smul_zero]
  let c_fn : S → Γ.projCorner K (Γ.polygonOf h₀) X := fun b ↦
    Γ.coordLinear K b.val a.val •
      ⟨b.val.toAlgebra K, toAlgebra_mem_projCorner K Γ W X b.val
        (Finset.mem_filter.mp b.property).2.1 (Finset.mem_filter.mp b.property).2.2⟩
  have hc_fn : ∀ b : S, leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) X (c_fn b) = 0 := fun b ↦ by
    dsimp only [c_fn]
    rw [leafSlidePivotHom_def, projCornerHom_smul, Linear.comp_smul, projCornerHom_comp,
      ← projCornerHom_smul, hterm_zero b, projCornerHom_zero]
  have ha_eq : ∑ b : S, c_fn b = a := by
    apply Subtype.ext
    dsimp only [c_fn]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact (Finset.sum_coe_sort S (fun b ↦ Γ.coordLinear K b a.val • b.toAlgebra K)).trans ha_coord_S
  have htot : leafSlideEndOpOf K Γ h₀ hd 0
      (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W X a ≫ ιLeafSlideRest K Γ h₀ X hX)
      (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
        ha, zero_comp]) =
      ∑ b : S, leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ (Γ.polygonOf h₀) X (c_fn b) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          hc_fn b, zero_comp]) := by
    rw [endOp_U_rest_sum K Γ h₀ hd Finset.univ hX c_fn hc_fn]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [ha_eq]
  rw [htot]
  refine (leafSlideToEndOpAlgHom K Γ h₀ hd).range.sum_mem fun b _ ↦ ?_
  obtain ⟨b_val, hb_S⟩ := b
  obtain ⟨_, hsrc, htgt⟩ := Finset.mem_filter.mp hb_S
  cases b_val with
  | idem V =>
    have hz := hidem_zero V hb_S
    have ht0 : c_fn ⟨.idem V, hb_S⟩ = 0 := by
      dsimp only [c_fn]
      rw [hz, zero_smul]
    have he0 : leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ (Γ.polygonOf h₀) X (c_fn ⟨.idem V, hb_S⟩) ≫
            ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          hc_fn _, zero_comp]) = 0 := by
      rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
      rw [ht0, projCornerHom_zero, zero_comp, comp_zero]
    rw [he0]
    exact (leafSlideToEndOpAlgHom K Γ h₀ hd).range.zero_mem
  | properOrbit f m hm_pos hm_lt =>
    by_cases h_end : (Γ.σ ^ m) f = h₀
    · have hz := horb_h₀_zero f m hm_pos hm_lt hb_S h_end
      have ht0 : c_fn ⟨.properOrbit f m hm_pos hm_lt, hb_S⟩ = 0 := by
        dsimp only [c_fn]
        rw [hz, zero_smul]
      have he0 : leafSlideEndOpOf K Γ h₀ hd 0
          (fstLeafSlideW K Γ h₀ ≫
            projCornerHom K Γ (Γ.polygonOf h₀) X
              (c_fn ⟨.properOrbit f m hm_pos hm_lt, hb_S⟩) ≫
              ιLeafSlideRest K Γ h₀ X hX)
          (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
            hc_fn _, zero_comp]) = 0 := by
        rw [← leafSlideEndOpOf_zero K Γ h₀ hd]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
        rw [ht0, projCornerHom_zero, zero_comp, comp_zero]
      rw [he0]
      exact (leafSlideToEndOpAlgHom K Γ h₀ hd).range.zero_mem
    · rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
      rw [BasisIndex.targetPolygon_properOrbit] at htgt
      have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 W
      have hend_hp0 : (Γ.σ ^ m) f = hp0 := hedge.eq_partner_of_ne htgt h_end
      have hc_orb : c_fn ⟨.properOrbit f m hm_pos hm_lt, hb_S⟩ =
          Γ.coordLinear K (.properOrbit f m hm_pos hm_lt) a.val •
            orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m
              (by rw [hend_hp0, Γ.polygonOf_partner]) hsrc.symm := by
        dsimp only [c_fn]
        congr 1
        apply Subtype.ext
        change (BasisIndex.properOrbit f m hm_pos hm_lt).toAlgebra K =
          (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m _ hsrc.symm).val
        rw [orbitCorner_coe]
        dsimp only
        have htf := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
        rw [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K f htf m,
          BasisIndex.toAlgebra_properOrbit K f m hm_pos hm_lt (ht := htf)]
      have hmem := Subalgebra.smul_mem (leafSlideToEndOpAlgHom K Γ h₀ hd).range
        (mem_range_hp0_orbit K Γ h₀ hd hX f m hm_pos hsrc.symm hend_hp0)
        (Γ.coordLinear K (.properOrbit f m hm_pos hm_lt) a.val)
      have heq_orb : leafSlideEndOpOf K Γ h₀ hd 0
          (fstLeafSlideW K Γ h₀ ≫
            projCornerHom K Γ (Γ.polygonOf h₀) X
              (c_fn ⟨.properOrbit f m hm_pos hm_lt, hb_S⟩) ≫
              ιLeafSlideRest K Γ h₀ X hX)
          (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
            hc_fn _, zero_comp]) =
          algebraMap K (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ
            (Γ.coordLinear K (.properOrbit f m hm_pos hm_lt) a.val) *
            leafSlideEndOpOf K Γ h₀ hd 0
              (fstLeafSlideW K Γ h₀ ≫
                projCornerHom K Γ (Γ.polygonOf h₀) X
                  (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X f m
                    (by rw [hend_hp0, Γ.polygonOf_partner]) hsrc.symm) ≫
                ιLeafSlideRest K Γ h₀ X hX)
              (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
                pivotHom_comp_hp0_orbit_eq_zero K Γ h₀ hd f m hm_pos hsrc.symm hend_hp0,
                zero_comp]) := by
        rw [← Algebra.smul_def, leafSlideEndOpOf_smul]
        refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (smul_zero _).symm ?_
        rw [hc_orb, projCornerHom_smul, Linear.smul_comp, Linear.comp_smul]
      rw [heq_orb, ← Algebra.smul_def]
      exact hmem
  | specialCycle V =>
    rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
    rw [BasisIndex.targetPolygon_specialCycle] at htgt
    have hXW : X = W := hsrc.symm.trans htgt
    have hVW : V = W := htgt
    have hc_cyc : c_fn ⟨.specialCycle V, hb_S⟩ =
        Γ.coordLinear K (.specialCycle V) a.val •
          orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X hp0 (Γ.specialCycleLength hp0)
            (by rw [Γ.σ_pow_specialCycleLength_apply, Γ.polygonOf_partner])
            (hXW.trans (Γ.polygonOf_partner h₀).symm) := by
      dsimp only [c_fn]
      congr 1
      apply Subtype.ext
      change (BasisIndex.specialCycle V).toAlgebra K =
        (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X hp0 (Γ.specialCycleLength hp0) _ _).val
      rw [hVW, BasisIndex.toAlgebra_specialCycle]
      have hspec := congrArg Subtype.val (orbitCorner_eq_specialCycleCorner K Γ h₀ hd hp0
        (by rw [Γ.σ_pow_specialCycleLength_apply]))
      rw [orbitCorner_coe, specialCycleCorner_coe] at hspec
      dsimp only at hspec
      rw [orbitCorner_coe]
      dsimp only
      rw [hspec, Γ.polygonOf_partner]
    have hmem := Subalgebra.smul_mem (leafSlideToEndOpAlgHom K Γ h₀ hd).range
      (mem_range_hp0_orbit K Γ h₀ hd hX hp0 (Γ.specialCycleLength hp0)
        (Γ.specialCycleLength_pos hp0) (hXW.trans (Γ.polygonOf_partner h₀).symm)
        (Γ.σ_pow_specialCycleLength_apply hp0))
      (Γ.coordLinear K (.specialCycle V) a.val)
    have heq_cyc : leafSlideEndOpOf K Γ h₀ hd 0
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ (Γ.polygonOf h₀) X (c_fn ⟨.specialCycle V, hb_S⟩) ≫
            ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          hc_fn _, zero_comp]) =
        algebraMap K (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ
          (Γ.coordLinear K (.specialCycle V) a.val) *
          leafSlideEndOpOf K Γ h₀ hd 0
            (fstLeafSlideW K Γ h₀ ≫
              projCornerHom K Γ (Γ.polygonOf h₀) X
                (orbitCorner K Γ h₀ hd (Γ.polygonOf h₀) X hp0 (Γ.specialCycleLength hp0)
                  (by rw [Γ.σ_pow_specialCycleLength_apply, Γ.polygonOf_partner])
                  (hXW.trans (Γ.polygonOf_partner h₀).symm)) ≫
              ιLeafSlideRest K Γ h₀ X hX)
            (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
              pivotHom_comp_hp0_orbit_eq_zero K Γ h₀ hd hp0 (Γ.specialCycleLength hp0)
                (Γ.specialCycleLength_pos hp0) (hXW.trans (Γ.polygonOf_partner h₀).symm)
                (Γ.σ_pow_specialCycleLength_apply hp0),
              zero_comp]) := by
      rw [← Algebra.smul_def, leafSlideEndOpOf_smul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (smul_zero _).symm ?_
      rw [hc_cyc, projCornerHom_smul, Linear.smul_comp, Linear.comp_smul]
    rw [heq_cyc, ← Algebra.smul_def]
    exact hmem

private theorem mem_range_U_U
    (f₁ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶
      projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (a₀ : Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
    (hf : leafSlideDiff K Γ h₀ hd ≫
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ a₀ ≫ inlLeafSlideW K Γ h₀) =
      f₁ ≫ leafSlideDiff K Γ h₀ hd) :
    leafSlideEndOpOf K Γ h₀ hd f₁
      (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ a₀ ≫ inlLeafSlideW K Γ h₀) hf ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let Γ' := leafSlideConfig Γ h₀ hd
  let U := Γ.polygonOf (Γ.σ h₀)
  let W := Γ.polygonOf h₀
  obtain ⟨a₁, rfl⟩ := exists_projCornerHom K Γ U U f₁
  have ha₁_decomp : a₁.val =
      Γ.coordLinear K (.idem U) a₁.val • Γ.vertexIdem K U +
        Γ.coordLinear K (.specialCycle U) a₁.val • Γ.polygonSpecialCycle K U := by
    conv_lhs => rw [← sum_filter_corner K Γ U U a₁.property]
    have hfilter : Finset.univ.filter (fun b : Γ.BasisIndex ↦
        b.sourcePolygon = U ∧ b.targetPolygon = U) = {.idem U, .specialCycle U} := by
      ext b
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsrc, htgt⟩
        cases b with
        | idem V =>
          rw [BasisIndex.sourcePolygon_idem] at hsrc
          exact Or.inl (congrArg BasisIndex.idem hsrc)
        | specialCycle V =>
          rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
          exact Or.inr (congrArg BasisIndex.specialCycle hsrc)
        | properOrbit f m hm_pos hm_lt =>
          exfalso
          rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
          rw [BasisIndex.targetPolygon_properOrbit] at htgt
          have htf := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
          have hf_eq : f = Γ.σ h₀ := by
            rcases hd.polygonOf_eq_polygonOf_σ_iff.mp hsrc with h | h
            · exact h
            · exact absurd (h ▸ hd.isTruncated_partner_σ) htf
          subst hf_eq
          have hfix := eq_self_of_isBrauerTree_polygonOf_pow_eq Γ htgt
          have hdvd := (Γ.σ_pow_apply_eq_self_iff (Γ.σ h₀) m).mp hfix
          have hlen : Γ.specialCycleLength (Γ.σ h₀) = Γ.valency (Γ.s (Γ.σ h₀)) := by
            rw [Γ.specialCycleLength_apply, Γ.s_σ, hd.m_s_eq_one, one_mul]
          have hle := Nat.le_of_dvd hm_pos hdvd
          omega
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_univ _, rfl, rfl⟩
        · exact ⟨Finset.mem_univ _, rfl, rfl⟩
    rw [hfilter, Finset.sum_pair (fun h : BasisIndex.idem U = .specialCycle U ↦ by cases h),
      BasisIndex.toAlgebra_idem, BasisIndex.toAlgebra_specialCycle]
  let c₀ := Γ.coordLinear K (.idem U) a₁.val
  let c₁ := Γ.coordLinear K (.specialCycle U) a₁.val
  have hnt₁ : ¬ Γ.IsTruncated (Γ.s (Γ.σ h₀)) := by
    rw [Γ.s_σ]
    exact hd.not_isTruncated_s
  let kv := Γ.valency (Γ.s h₀)
  have hkv : 2 ≤ kv := hd.two_le_valency
  have horb_end : (Γ.σ ^ (kv - 1)) (Γ.σ h₀) = h₀ := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, show kv - 1 + 1 = kv by omega]
    exact Γ.σ_pow_valency_apply h₀
  let cH : Γ.projCorner K W U :=
    ⟨Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1), by
      have hmem := (orbitCorner K Γ h₀ hd W U (Γ.σ h₀) (kv - 1)
        (congrArg Γ.polygonOf horb_end.symm) rfl).property
      rw [orbitCorner_coe] at hmem
      dsimp only at hmem
      rwa [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K (Γ.σ h₀) hnt₁] at hmem⟩
  let h_hom : leafSlideTermZeroObj K Γ h₀ ⟶ projSummandObj K Γ U :=
    fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W U (c₁ • cH)
  have hlen_σ : kv - 1 + 1 = Γ.specialCycleLength (Γ.σ h₀) := by
    rw [Γ.specialCycleLength_apply, Γ.s_σ, hd.m_s_eq_one, one_mul]
    omega
  have hlen_h₀ : 1 + (kv - 1) = Γ.specialCycleLength h₀ := by
    rw [Γ.specialCycleLength_apply, hd.m_s_eq_one, one_mul]
    omega
  have hd_h : leafSlideDiff K Γ h₀ hd ≫ h_hom =
      projCornerHom K Γ U U (c₁ • specialCycleCorner K Γ h₀ hd U) := by
    dsimp only [h_hom]
    rw [← Category.assoc, leafSlideDiff_fstLeafSlideW, leafSlidePivotHom_def,
      projCornerHom_smul, Linear.comp_smul, projCornerHom_comp, ← projCornerHom_smul]
    refine congrArg (projCornerHom K Γ U U) (Subtype.ext ?_)
    rw [Submodule.coe_smul, Submodule.coe_smul, specialCycleCorner_coe]
    dsimp only [cH]
    congr 1
    have hmul_eq : Γ.arrowElem K h₀ hd.not_isTruncated_s * Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1) =
        Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1 + 1) := by
      rw [← Γ.orbitElem_one K h₀ hd.not_isTruncated_s]
      have hgen : ∀ (x : H), x = (Γ.σ ^ (kv - 1)) (Γ.σ h₀) →
          ∀ (hntx : ¬ Γ.IsTruncated (Γ.s x)),
            Γ.orbitElem K x hntx 1 * Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1) =
              Γ.orbitElem K (Γ.σ h₀) hnt₁ (kv - 1 + 1) := by
        rintro _ rfl _
        exact (Γ.orbitElem_add K (Γ.σ h₀) hnt₁ (kv - 1) 1).symm
      exact hgen h₀ horb_end.symm hd.not_isTruncated_s
    rw [hmul_eq, hlen_σ, Γ.orbitElem_specialCycleLength K (Γ.σ h₀) hnt₁,
      Γ.specialCycleClass_eq_polygonSpecialCycle K (Γ.σ h₀) hnt₁]
  have hh_d : h_hom ≫ leafSlideDiff K Γ h₀ hd =
      fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ W W (c₁ • specialCycleCorner K Γ h₀ hd W) ≫
        inlLeafSlideW K Γ h₀ := by
    dsimp only [h_hom]
    rw [leafSlideDiff_def, Category.assoc, ← Category.assoc (projCornerHom K Γ W U _),
      leafSlidePivotHom_def, projCornerHom_smul, Linear.smul_comp, projCornerHom_comp,
      ← projCornerHom_smul]
    congr 1
    congr 1
    refine congrArg (projCornerHom K Γ W W) (Subtype.ext ?_)
    rw [Submodule.coe_smul, Submodule.coe_smul, specialCycleCorner_coe]
    dsimp only [cH]
    congr 1
    rw [← Γ.orbitElem_one K h₀ hd.not_isTruncated_s]
    have hadd := Γ.orbitElem_add K h₀ hd.not_isTruncated_s 1 (kv - 1)
    simp only [pow_one] at hadd
    rw [← hadd, hlen_h₀, Γ.orbitElem_specialCycleLength K h₀ hd.not_isTruncated_s,
      Γ.specialCycleClass_eq_polygonSpecialCycle K h₀ hd.not_isTruncated_s]
  let a' : Γ.projCorner K W W :=
    a₀ - c₁ • specialCycleCorner K Γ h₀ hd W -
      c₀ • ⟨Γ.vertexIdem K W, Γ.vertexIdem_mem_projCorner K W⟩
  have ha'_zero : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ W W a' = 0 := by
    have hf_red : projCornerHom K Γ U U a₁ =
        leafSlideDiff K Γ h₀ hd ≫ h_hom + c₀ • 𝟙 (projSummandObj K Γ U) := by
      rw [hd_h, ← projCornerHom_vertexIdem K Γ U, ← projCornerHom_smul, ← projCornerHom_add,
        add_comm]
      refine congrArg (projCornerHom K Γ U U) (Subtype.ext ?_)
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, specialCycleCorner_coe]
      exact ha₁_decomp
    have hcomm : leafSlideDiff K Γ h₀ hd ≫
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W W a' ≫ inlLeafSlideW K Γ h₀) = 0 := by
      dsimp only [a']
      simp only [projCornerHom_sub, projCornerHom_smul, projCornerHom_vertexIdem,
        Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul]
      rw [Category.id_comp, hf, hf_red, Preadditive.add_comp, Category.assoc, hh_d,
        Linear.smul_comp, Category.id_comp]
      simp only [leafSlideDiff_def, Category.assoc, projCornerHom_smul, Linear.smul_comp,
        Linear.comp_smul]
      have hcollapse : inlLeafSlideW K Γ h₀ ≫ fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀ =
          inlLeafSlideW K Γ h₀ := by
        rw [← Category.assoc, inlLeafSlideW_fstLeafSlideW, Category.id_comp]
      rw [hcollapse]
      abel
    have hcomp := congrArg (· ≫ fstLeafSlideW K Γ h₀) hcomm
    rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW] at hcomp
    simp only [Category.assoc, inlLeafSlideW_fstLeafSlideW] at hcomp
    rwa [Category.comp_id] at hcomp
  let ψ_rem := leafSlideEndOpOf K Γ h₀ hd 0
    (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W W a' ≫ inlLeafSlideW K Γ h₀)
    (by rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
      ha'_zero, zero_comp])
  have hrem_mem : ψ_rem ∈ (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
    have hm := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.mul_mem
      (mem_range_U_rest K Γ h₀ hd hd.polygonOf_σ_ne_polygonOf.symm a' ha'_zero)
      ((leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self (Γ'.fullArrowElem K (Γ.σ h₀)))
    convert hm using 1
    dsimp only [ψ_rem]
    rw [leafSlideToEndOpAlgHom_fullArrowElem, leafSlideEndOpOf_mul]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ zero_comp.symm ?_
    rw [leafSlideAngleZeroHom_σ]
    simp only [Category.assoc]
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ W _),
      ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp]
  have hidem_mem : c₀ • leafSlideEndOpIdemPolygon K Γ h₀ hd U ∈
      (leafSlideToEndOpAlgHom K Γ h₀ hd).range := by
    have hm := (leafSlideToEndOpAlgHom K Γ h₀ hd).mem_range_self
      (Γ'.fullVertexIdem K ((leafSlidePolygonEquiv hd).symm U))
    rw [leafSlideToEndOpAlgHom_fullVertexIdem, Equiv.apply_symm_apply] at hm
    exact Subalgebra.smul_mem (leafSlideToEndOpAlgHom K Γ h₀ hd).range hm c₀
  have hsum_mem := (leafSlideToEndOpAlgHom K Γ h₀ hd).range.add_mem hidem_mem hrem_mem
  convert hsum_mem using 1
  dsimp only [ψ_rem]
  rw [leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_smul, leafSlideEndOpOf_add,
    leafSlideEndOpOf_eq_iff]
  refine ⟨h_hom, ?_, ?_⟩
  · rw [add_zero, hd_h, ← projCornerHom_vertexIdem K Γ U, ← projCornerHom_smul,
      ← projCornerHom_add, add_comm]
    refine congrArg (projCornerHom K Γ U U) (Subtype.ext ?_)
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, specialCycleCorner_coe]
    exact ha₁_decomp
  · rw [hh_d]
    dsimp only [a']
    simp only [projCornerHom_sub, projCornerHom_smul, projCornerHom_vertexIdem,
      Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp, Preadditive.comp_sub]
    rw [Category.id_comp]
    abel

/-- Surjectivity of `leafSlideToEndOpAlgHom : Γ'.FullBrauerAlgebra K →ₐ[K] (End T)ᵐᵒᵖ`. -/
theorem leafSlideToEndOpAlgHom_surjective :
    Function.Surjective (leafSlideToEndOpAlgHom K Γ h₀ hd) := by
  classical
  intro φ
  let Γ' := leafSlideConfig Γ h₀ hd
  let U := Γ.polygonOf (Γ.σ h₀)
  let W := Γ.polygonOf h₀
  have hone : (1 : (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ) =
      ∑ X' : Γ'.Polygon, leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd X') := by
    rw [← map_one (leafSlideToEndOpAlgHom K Γ h₀ hd), ← Γ'.sum_fullVertexIdem K, map_sum]
    exact Finset.sum_congr rfl fun X' _ ↦ leafSlideToEndOpAlgHom_fullVertexIdem K Γ h₀ hd X'
  have hφ_decomp : φ = ∑ Y' : Γ'.Polygon, ∑ X' : Γ'.Polygon,
      leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd Y') * φ *
        leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd X') := by
    have hmul1 : φ = (1 : (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ) * φ * 1 := by
      rw [one_mul, mul_one]
    conv_lhs => rw [hmul1]
    rw [hone, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y' _ ↦ ?_
    rw [Finset.mul_sum]
  rw [← AlgHom.mem_range, hφ_decomp]
  refine (leafSlideToEndOpAlgHom K Γ h₀ hd).range.sum_mem fun Y' _ ↦
    (leafSlideToEndOpAlgHom K Γ h₀ hd).range.sum_mem fun X' _ ↦ ?_
  generalize leafSlidePolygonEquiv hd Y' = Y
  generalize leafSlidePolygonEquiv hd X' = X
  obtain ⟨f₁, f₀, hf, rfl⟩ := exists_leafSlideEndOpOf K Γ h₀ hd φ
  by_cases hY : Y = U
  · subst hY
    by_cases hX : X = U
    · subst hX
      rw [leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpOf_mul, leafSlideEndOpOf_mul]
      obtain ⟨a₀, ha₀⟩ := exists_projCornerHom K Γ W W
        (inlLeafSlideW K Γ h₀ ≫ f₀ ≫ fstLeafSlideW K Γ h₀)
      have hf₀_eq : ((fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀) ≫ f₀) ≫
          fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀ =
          fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W W a₀ ≫ inlLeafSlideW K Γ h₀ := by
        rw [← ha₀]
        simp only [Category.assoc]
      have hf₁_eq : (𝟙 _ ≫ f₁) ≫ 𝟙 _ = f₁ := by
        rw [Category.id_comp, Category.comp_id]
      have hf_new : leafSlideDiff K Γ h₀ hd ≫
          (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W W a₀ ≫ inlLeafSlideW K Γ h₀) =
          f₁ ≫ leafSlideDiff K Γ h₀ hd := by
        rw [← hf₀_eq]
        simp only [Category.assoc]
        rw [← Category.assoc (leafSlideDiff K Γ h₀ hd), leafSlideDiff_fstLeafSlideW,
          ← Category.assoc (leafSlidePivotHom K Γ h₀ hd), ← leafSlideDiff_def,
          ← Category.assoc (leafSlideDiff K Γ h₀ hd), hf,
          Category.assoc, ← Category.assoc (leafSlideDiff K Γ h₀ hd),
          leafSlideDiff_fstLeafSlideW, ← leafSlideDiff_def]
      rw [leafSlideEndOpOf_congr K Γ h₀ hd _ hf_new hf₁_eq hf₀_eq]
      exact mem_range_U_U K Γ h₀ hd f₁ a₀ hf_new
    · rw [leafSlideEndOpIdemPolygon_of_eq, leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX,
        leafSlideEndOpOf_mul, leafSlideEndOpOf_mul]
      obtain ⟨a, ha⟩ := exists_projCornerHom K Γ W X
        (inlLeafSlideW K Γ h₀ ≫ f₀ ≫ πLeafSlideRest K Γ h₀ X hX)
      have hf₀_eq : ((fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀) ≫ f₀) ≫
          πLeafSlideRest K Γ h₀ X hX ≫ ιLeafSlideRest K Γ h₀ X hX =
          fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W X a ≫ ιLeafSlideRest K Γ h₀ X hX := by
        rw [← ha]
        simp only [Category.assoc]
      have hf₁_eq : (𝟙 _ ≫ f₁) ≫ (0 : projSummandObj K Γ U ⟶ projSummandObj K Γ U) = 0 :=
        comp_zero
      have ha_zero : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ W X a = 0 := by
        rw [← ha, ← Category.assoc (leafSlidePivotHom K Γ h₀ hd), ← leafSlideDiff_def,
          ← Category.assoc (leafSlideDiff K Γ h₀ hd), hf, Category.assoc,
          leafSlideDiff_πLeafSlideRest, comp_zero]
      have hf_new : leafSlideDiff K Γ h₀ hd ≫
          (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ W X a ≫ ιLeafSlideRest K Γ h₀ X hX) =
          0 ≫ leafSlideDiff K Γ h₀ hd := by
        rw [zero_comp, ← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
          ha_zero, zero_comp]
      rw [leafSlideEndOpOf_congr K Γ h₀ hd _ hf_new hf₁_eq hf₀_eq]
      exact mem_range_U_rest K Γ h₀ hd hX a ha_zero
  · by_cases hX : X = U
    · subst hX
      rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hY, leafSlideEndOpIdemPolygon_of_eq,
        leafSlideEndOpOf_mul, leafSlideEndOpOf_mul]
      obtain ⟨a, ha⟩ := exists_projCornerHom K Γ Y W
        (ιLeafSlideRest K Γ h₀ Y hY ≫ f₀ ≫ fstLeafSlideW K Γ h₀)
      have hf₀_eq : ((πLeafSlideRest K Γ h₀ Y hY ≫ ιLeafSlideRest K Γ h₀ Y hY) ≫ f₀) ≫
          fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀ =
          πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y W a ≫ inlLeafSlideW K Γ h₀ := by
        rw [← ha]
        simp only [Category.assoc]
      have hf₁_eq : ((0 : projSummandObj K Γ U ⟶ projSummandObj K Γ U) ≫ f₁) ≫ 𝟙 _ = 0 := by
        rw [zero_comp, zero_comp]
      have hf_new : leafSlideDiff K Γ h₀ hd ≫
          (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y W a ≫ inlLeafSlideW K Γ h₀) =
          0 ≫ leafSlideDiff K Γ h₀ hd := by
        rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
      rw [leafSlideEndOpOf_congr K Γ h₀ hd _ hf_new hf₁_eq hf₀_eq]
      exact mem_range_rest_U K Γ h₀ hd hY a
    · rw [leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hY,
        leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX,
        leafSlideEndOpOf_mul, leafSlideEndOpOf_mul]
      obtain ⟨a, ha⟩ := exists_projCornerHom K Γ Y X
        (ιLeafSlideRest K Γ h₀ Y hY ≫ f₀ ≫ πLeafSlideRest K Γ h₀ X hX)
      have hf₀_eq : ((πLeafSlideRest K Γ h₀ Y hY ≫ ιLeafSlideRest K Γ h₀ Y hY) ≫ f₀) ≫
          πLeafSlideRest K Γ h₀ X hX ≫ ιLeafSlideRest K Γ h₀ X hX =
          πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y X a ≫
            ιLeafSlideRest K Γ h₀ X hX := by
        rw [← ha]
        simp only [Category.assoc]
      have hf₁_eq : ((0 : projSummandObj K Γ U ⟶ projSummandObj K Γ U) ≫ f₁) ≫
          (0 : projSummandObj K Γ U ⟶ projSummandObj K Γ U) = 0 :=
        comp_zero
      have hf_new : leafSlideDiff K Γ h₀ hd ≫
          (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y X a ≫
            ιLeafSlideRest K Γ h₀ X hX) =
          0 ≫ leafSlideDiff K Γ h₀ hd := by
        rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]
      rw [leafSlideEndOpOf_congr K Γ h₀ hd _ hf_new hf₁_eq hf₀_eq]
      exact mem_range_rest_rest K Γ h₀ hd hY hX a

end Surjectivity

section DerivedMoritaStep

variable (K : Type w) [Field K] {H : Type u} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

/-- **Kauer Leaf-Slide Endomorphism Algebra Isomorphism**: the unpruned full Brauer algebra of the
leaf-slid Brauer tree `leafSlideConfig Γ h₀ hd` is `K`-algebra isomorphic to the opposite
endomorphism ring `(End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ`. -/
noncomputable def leafSlideEndOpAlgEquiv :
    (leafSlideConfig Γ h₀ hd).FullBrauerAlgebra K ≃ₐ[K]
      (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  AlgEquiv.ofBijective (leafSlideToEndOpAlgHom K Γ h₀ hd)
    ⟨leafSlideToEndOpAlgHom_injective K Γ h₀ hd,
      leafSlideToEndOpAlgHom_surjective K Γ h₀ hd⟩

/-- **Kauer Leaf-Slide Derived Morita Equivalence**: over any field `K`, a Kauer leaf-slide step
preserves `K`-linear derived Morita equivalence of unpruned full Brauer tree algebras. -/
theorem isDerivedMoritaEquivalent_leafSlideConfig :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      (Γ.FullBrauerAlgebra K)
      ((leafSlideConfig Γ h₀ hd).FullBrauerAlgebra K) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  have htilting : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      ((leafSlideConfig Γ h₀ hd).FullBrauerAlgebra K)
      (Γ.BrauerAlgebra K) :=
    TauCeti.rickardKeller_derivedEquivalence_of_tilting K
      (leafSlideTiltingObj K Γ h₀ hd)
      (isTilting_leafSlideTiltingObj K Γ h₀ hd)
      (leafSlideEndOpAlgEquiv K Γ h₀ hd)
  exact (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
    (Γ.fullBrauerAlgEquiv K)).trans htilting.symm

end DerivedMoritaStep

end PaperLib.BrauerTreeDerived
