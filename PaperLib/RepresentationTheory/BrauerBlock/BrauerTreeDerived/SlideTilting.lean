/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.LeafSlide
public import PaperLib.RepresentationTheory.BrauerConfiguration.ProjectiveHom
public import PaperLib.RepresentationTheory.SiltingMutation.ShiftedHom
public import PaperLib.RingTheory.Morita.TiltingComplex.Defs

/-!
# Kauer Leaf-Slide Two-Term Tilting Complex

For a Brauer tree `Γ` over an arbitrary field `K` and a leaf-slide datum
`hd : IsLeafSlideAngle Γ h₀` (`U = [σ h₀]`, `W = [h₀]`), this module constructs the two-term
complex `leafSlideTiltingObj K Γ h₀ hd := twoTerm (leafSlideDiff K Γ h₀ hd)` in
`K^b(proj - Γ.BrauerAlgebra K)` with degree-`(-1)` term `P(U)`, degree-`0` term
`P(W) ⊞ ⨁_{X ≠ U} P(X)`, and differential `(μ, 0)` induced by right multiplication by `α_{h₀}`,
and proves:
1. Factorization of all morphisms `P(U) ⟶ P(Y)` (`Y ≠ U`) through `μ : P(U) ⟶ P(W)` and vanishing
   of `+1`-shifted endomorphisms of `leafSlideTiltingObj`.
2. Right-regularity of `α_{h₀}` on `e_Y Λ_Γ(K) e_U` (`Y ≠ U`) and vanishing of `(-1)`-shifted
   endomorphisms of `leafSlideTiltingObj`.
3. Classical triangulated generation and `IsTilting (leafSlideTiltingObj K Γ h₀ hd)`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject
open scoped ModuleCat.Algebra

section NondegeneracyAndProjectiveObjects

theorem IsLeafSlideAngle.two_le_card_polygon {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    2 ≤ Nat.card Γ.Polygon := by
  classical
  let _ : Fintype Γ.Polygon := Fintype.ofFinite Γ.Polygon
  rw [Nat.card_eq_fintype_card]
  have hcard : ({Γ.polygonOf (Γ.σ h₀), Γ.polygonOf h₀} : Finset Γ.Polygon).card = 2 :=
    Finset.card_pair hd.polygonOf_σ_ne_polygonOf
  have hle : ({Γ.polygonOf (Γ.σ h₀), Γ.polygonOf h₀} : Finset Γ.Polygon).card ≤
      Fintype.card Γ.Polygon :=
    Finset.card_le_univ _
  omega

theorem IsLeafSlideAngle.isNondegenerate {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    Γ.IsNondegenerate :=
  IsBrauerTree.isNondegenerate_of_two_le_card_polygon hd.two_le_card_polygon

theorem IsLeafSlideAngle.isNondegenerate_leafSlideConfig {H : Type u} [Fintype H] [DecidableEq H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).IsNondegenerate := by
  let _ : (leafSlideConfig Γ h₀ hd).IsBrauerTree := hd.isBrauerTree_leafSlideConfig
  refine IsBrauerTree.isNondegenerate_of_two_le_card_polygon ?_
  rw [card_polygon_leafSlideConfig]
  exact hd.two_le_card_polygon

private theorem moduleFinite_projSummand (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X : Γ.Polygon) :
    Module.Finite (Γ.BrauerAlgebra K) (Γ.projSummand K X) := by
  let f : Γ.BrauerAlgebra K →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K X :=
    { toFun := fun b ↦ ⟨b * Γ.vertexIdem K X,
        (Γ.mem_projSummand_iff K X).mpr (by rw [mul_assoc, Γ.vertexIdem_mul_self K X])⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y _)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x _) }
  refine Module.Finite.of_surjective f fun y ↦ ⟨y.val, Subtype.ext ?_⟩
  exact (Γ.mem_projSummand_iff K X).mp y.property

/-- Indecomposable projective summand `P(X) = Λ_Γ(K) e_X` packaged as an object of
`(TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory`. -/
noncomputable def projSummandObj (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X : Γ.Polygon) :
    (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory :=
  ⟨ModuleCat.of (Γ.BrauerAlgebra K) (Γ.projSummand K X),
    TauCeti.finiteProjectiveModules_iff.mpr
      ⟨moduleFinite_projSummand K Γ X, inferInstance⟩⟩

/-- Morphism `P(X) ⟶ P(Y)` in `proj - Λ_Γ(K)` induced by right multiplication by a corner element
`a ∈ e_X Λ_Γ(K) e_Y`. -/
noncomputable def projCornerHom (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon) (a : Γ.projCorner K X Y) :
    projSummandObj K Γ X ⟶ projSummandObj K Γ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom (Γ.projRightMulHom K X Y a))

/-- `K`-linear equivalence `e_X Λ_Γ(K) e_Y ≃ₗ[K] (P(X) ⟶ P(Y))` in `proj - Λ_Γ(K)`. -/
noncomputable def projCornerLinearEquiv (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon) :
    Γ.projCorner K X Y ≃ₗ[K] (projSummandObj K Γ X ⟶ projSummandObj K Γ Y) where
  toFun := projCornerHom K Γ X Y
  map_add' a b := by
    apply ObjectProperty.hom_ext
    change ModuleCat.ofHom (Γ.projRightMulHom K X Y (a + b)) =
      ModuleCat.ofHom (Γ.projRightMulHom K X Y a) + ModuleCat.ofHom (Γ.projRightMulHom K X Y b)
    rw [← ModuleCat.ofHom_add]
    exact congrArg ModuleCat.ofHom ((Γ.projHomEquivCorner K X Y).symm.map_add a b)
  map_smul' c a := by
    apply ObjectProperty.hom_ext
    have hsmul : (c • projCornerHom K Γ X Y a).hom = c • (projCornerHom K Γ X Y a).hom :=
      (InducedCategory.homLinearEquiv (R := K)).map_smul c (projCornerHom K Γ X Y a)
    rw [RingHom.id_apply, hsmul]
    apply ModuleCat.hom_ext
    ext y
    apply Subtype.ext
    unfold projCornerHom projSummandObj at *
    change y.val * (c • a.val) = algebraMap K (Γ.BrauerAlgebra K) c * (y.val * a.val)
    rw [mul_smul_comm, Algebra.smul_def]
  invFun f := Γ.projHomEquivCorner K X Y f.hom.hom
  left_inv a := (Γ.projHomEquivCorner K X Y).apply_symm_apply a
  right_inv f := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact (Γ.projHomEquivCorner K X Y).symm_apply_apply f.hom.hom

@[simp]
theorem projCornerHom_zero (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon) :
    projCornerHom K Γ X Y 0 = 0 :=
  (projCornerLinearEquiv K Γ X Y).map_zero

@[simp]
theorem projCornerHom_vertexIdem (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X : Γ.Polygon) :
    projCornerHom K Γ X X ⟨Γ.vertexIdem K X, Γ.vertexIdem_mem_projCorner K X⟩ =
      𝟙 (projSummandObj K Γ X) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact Γ.projRightMulHom_vertexIdem K X

theorem projCornerHom_comp (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y Z : Γ.Polygon)
    (a : Γ.projCorner K X Y) (b : Γ.projCorner K Y Z) :
    projCornerHom K Γ X Y a ≫ projCornerHom K Γ Y Z b =
      projCornerHom K Γ X Z ⟨a.val * b.val, Γ.mul_mem_projCorner K a.property b.property⟩ := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact Γ.projRightMulHom_comp K X Y Z a b

theorem projCornerHom_add (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon)
    (a b : Γ.projCorner K X Y) :
    projCornerHom K Γ X Y (a + b) = projCornerHom K Γ X Y a + projCornerHom K Γ X Y b :=
  (projCornerLinearEquiv K Γ X Y).map_add a b

theorem projCornerHom_sub (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon)
    (a b : Γ.projCorner K X Y) :
    projCornerHom K Γ X Y (a - b) = projCornerHom K Γ X Y a - projCornerHom K Γ X Y b :=
  (projCornerLinearEquiv K Γ X Y).map_sub a b

theorem projCornerHom_smul (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon)
    (c : K) (a : Γ.projCorner K X Y) :
    projCornerHom K Γ X Y (c • a) = c • projCornerHom K Γ X Y a :=
  (projCornerLinearEquiv K Γ X Y).map_smul c a

theorem projCornerHom_injective (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon) :
    Function.Injective (projCornerHom K Γ X Y) :=
  (projCornerLinearEquiv K Γ X Y).injective

theorem exists_projCornerHom (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon)
    (f : projSummandObj K Γ X ⟶ projSummandObj K Γ Y) :
    ∃ a : Γ.projCorner K X Y, f = projCornerHom K Γ X Y a :=
  ⟨(projCornerLinearEquiv K Γ X Y).symm f,
    ((projCornerLinearEquiv K Γ X Y).apply_symm_apply f).symm⟩

end NondegeneracyAndProjectiveObjects

section CornerFactorizationAndRegularity

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

theorem arrowElem_h₀_mem_projCorner :
    Γ.arrowElem K h₀ hd.not_isTruncated_s ∈
      Γ.projCorner K (Γ.polygonOf (Γ.σ h₀)) (Γ.polygonOf h₀) := by
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr hd.not_isTruncated_s
  let b : Γ.BasisIndex := .properOrbit h₀ 1 Nat.zero_lt_one hl
  have hb : b.toAlgebra K = Γ.arrowElem K h₀ hd.not_isTruncated_s :=
    (BasisIndex.toAlgebra_properOrbit K h₀ 1 Nat.zero_lt_one hl
      (ht := hd.not_isTruncated_s)).trans (Γ.orbitElem_one K h₀ hd.not_isTruncated_s)
  rw [← hb, Γ.mem_projCorner_iff K]
  classical
  refine ⟨?_, ?_⟩
  · rw [Γ.vertexIdem_mul_toAlgebra K, BasisIndex.targetPolygon_properOrbit, pow_one,
      ite_eq_left rfl]
  · rw [Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_properOrbit, ite_eq_left rfl]

theorem eq_σ_h₀_of_polygonOf_eq_of_not_isTruncated
    (hd : IsLeafSlideAngle Γ h₀) {x : H}
    (hp : Γ.polygonOf x = Γ.polygonOf (Γ.σ h₀)) (ht : ¬ Γ.IsTruncated (Γ.s x)) :
    x = Γ.σ h₀ := by
  by_contra hne
  have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf (Γ.σ h₀))
  have hpart := hedge.eq_partner_of_ne hp hne
  exact ht (hpart ▸ hd.isTruncated_partner_σ)

/-- Every corner element in `e_U Λ_Γ(K) e_Y` (`Y ≠ U`) left-factors through `α_{h₀}`. -/
theorem exists_arrow_h₀_mul_of_mem_projCorner {Y : Γ.Polygon}
    (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀)) {a : Γ.BrauerAlgebra K}
    (ha : a ∈ Γ.projCorner K (Γ.polygonOf (Γ.σ h₀)) Y) :
    ∃ g : Γ.projCorner K (Γ.polygonOf h₀) Y,
      a = Γ.arrowElem K h₀ hd.not_isTruncated_s * g.val := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let U := Γ.polygonOf (Γ.σ h₀)
  let W := Γ.polygonOf h₀
  let α₀ := Γ.arrowElem K h₀ hd.not_isTruncated_s
  have hl₀ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr hd.not_isTruncated_s
  let b₀ : Γ.BasisIndex := .properOrbit h₀ 1 Nat.zero_lt_one hl₀
  have hb₀ : b₀.toAlgebra K = α₀ :=
    (BasisIndex.toAlgebra_properOrbit K h₀ 1 Nat.zero_lt_one hl₀
      (ht := hd.not_isTruncated_s)).trans (Γ.orbitElem_one K h₀ hd.not_isTruncated_s)
  have hbasis : ∀ b : Γ.BasisIndex, b.sourcePolygon = Y → b.targetPolygon = U →
      ∃ g : Γ.projCorner K W Y, b.toAlgebra K = α₀ * g.val := by
    intro b hsrc htgt
    cases b with
    | idem V =>
      rw [BasisIndex.sourcePolygon_idem] at hsrc
      rw [BasisIndex.targetPolygon_idem] at htgt
      exact absurd (hsrc.symm.trans htgt) hYU
    | specialCycle V =>
      rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
      rw [BasisIndex.targetPolygon_specialCycle] at htgt
      exact absurd (hsrc.symm.trans htgt) hYU
    | properOrbit f m hm_pos hm_lt =>
      rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
      rw [BasisIndex.targetPolygon_properOrbit] at htgt
      have htf := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
      have ht_end := Γ.not_isTruncated_σ_pow htf m
      have hend := eq_σ_h₀_of_polygonOf_eq_of_not_isTruncated Γ h₀ hd htgt ht_end
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [Nat.succ_eq_add_one, pow_succ', Equiv.Perm.mul_apply] at hend
      have hmid : (Γ.σ ^ m') f = h₀ := Γ.σ.injective hend
      rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hmid
        subst f
        have hYW : W = Y := hsrc
        subst hYW
        refine ⟨⟨Γ.vertexIdem K W, Γ.vertexIdem_mem_projCorner K W⟩, ?_⟩
        have hb_eq : (BasisIndex.properOrbit h₀ 1 hm_pos hm_lt).toAlgebra K = b₀.toAlgebra K := rfl
        rw [hb_eq, hb₀]
        exact (((Γ.mem_projCorner_iff K U W).mp
          (arrowElem_h₀_mem_projCorner K Γ h₀ hd)).2).symm
      · have hm'_lt : m' < Γ.specialCycleLength f := by omega
        let bf : Γ.BasisIndex := .properOrbit f m' hm'_pos hm'_lt
        have hbf_mem : bf.toAlgebra K ∈ Γ.projCorner K W Y := by
          rw [Γ.mem_projCorner_iff K W Y]
          refine ⟨?_, ?_⟩
          · rw [Γ.vertexIdem_mul_toAlgebra K, BasisIndex.targetPolygon_properOrbit, hmid,
              ite_eq_left rfl]
          · rw [Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_properOrbit, hsrc,
              ite_eq_left rfl]
        refine ⟨⟨bf.toAlgebra K, hbf_mem⟩, ?_⟩
        rw [← hb₀]
        have hmul := Γ.properOrbit_mul_properOrbit K f m' hm'_pos hm'_lt h₀ 1 Nat.zero_lt_one hl₀
        rw [ite_eq_left hmid.symm, dite_eq_left hm_lt] at hmul
        exact hmul.symm
  have hcoord := (Γ.mem_projCorner_iff_coordLinear K U Y).mp ha
  choose g_fn hg_fn using fun (b : {b : Γ.BasisIndex // b.sourcePolygon = Y ∧
    b.targetPolygon = U}) ↦ hbasis b.val b.property.1 b.property.2
  refine ⟨∑ b : {b : Γ.BasisIndex // b.sourcePolygon = Y ∧ b.targetPolygon = U},
      Γ.coordLinear K b.val a • g_fn b, ?_⟩
  rw [Submodule.coe_sum, Finset.mul_sum]
  conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K a]
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ ↦ b.val) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Subtype.ext h)
    (fun b _ hb0 ↦ ?_)
    (fun b _ _ ↦ ?_)
  · have hsrc_b : b.sourcePolygon = Y := by
      by_contra hne
      rw [hcoord b (Or.inl hne), zero_smul] at hb0
      exact hb0 rfl
    have htgt_b : b.targetPolygon = U := by
      by_contra hne
      rw [hcoord b (Or.inr hne), zero_smul] at hb0
      exact hb0 rfl
    refine ⟨⟨b, hsrc_b, htgt_b⟩, Finset.mem_univ _, ?_, rfl⟩
    intro hz
    rw [Submodule.coe_smul, mul_smul_comm, ← hg_fn ⟨b, hsrc_b, htgt_b⟩] at hz
    exact hb0 hz
  · rw [Submodule.coe_smul, mul_smul_comm, ← hg_fn b]

/-- Right-annihilator of `α_{h₀}` on `e_Y Λ_Γ(K) e_U` (`Y ≠ U`) is zero. -/
theorem eq_zero_of_mul_arrow_h₀_eq_zero {Y : Γ.Polygon}
    (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀)) {z : Γ.BrauerAlgebra K}
    (hz : z ∈ Γ.projCorner K Y (Γ.polygonOf (Γ.σ h₀)))
    (hmul : z * Γ.arrowElem K h₀ hd.not_isTruncated_s = 0) : z = 0 := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let U := Γ.polygonOf (Γ.σ h₀)
  let W := Γ.polygonOf h₀
  have hl₀ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr hd.not_isTruncated_s
  let b₀ : Γ.BasisIndex := .properOrbit h₀ 1 Nat.zero_lt_one hl₀
  have hb₀ : b₀.toAlgebra K = Γ.arrowElem K h₀ hd.not_isTruncated_s :=
    (BasisIndex.toAlgebra_properOrbit K h₀ 1 Nat.zero_lt_one hl₀
      (ht := hd.not_isTruncated_s)).trans (Γ.orbitElem_one K h₀ hd.not_isTruncated_s)
  have hlen_h₀ : Γ.specialCycleLength h₀ = Γ.valency (Γ.s h₀) := by
    rw [Γ.specialCycleLength_apply, hd.m_s_eq_one, one_mul]
  have hlen_h₁ : Γ.specialCycleLength (Γ.σ h₀) = Γ.valency (Γ.s h₀) := by
    rw [Γ.specialCycleLength_apply, Γ.s_σ, hd.m_s_eq_one, one_mul]
  have hcoord := (Γ.mem_projCorner_iff_coordLinear K Y U).mp hz
  have hclass : ∀ b : Γ.BasisIndex, Γ.coordLinear K b z ≠ 0 →
      ∃ (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength (Γ.σ h₀)),
        b = .properOrbit (Γ.σ h₀) m hm_pos hm_lt := by
    intro b hne0
    have hsrc : b.sourcePolygon = U := by
      by_contra hne
      exact hne0 (hcoord b (Or.inl hne))
    have htgt : b.targetPolygon = Y := by
      by_contra hne
      exact hne0 (hcoord b (Or.inr hne))
    cases b with
    | idem V =>
      rw [BasisIndex.sourcePolygon_idem] at hsrc
      rw [BasisIndex.targetPolygon_idem] at htgt
      exact absurd (htgt.symm.trans hsrc) hYU
    | specialCycle V =>
      rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
      rw [BasisIndex.targetPolygon_specialCycle] at htgt
      exact absurd (htgt.symm.trans hsrc) hYU
    | properOrbit f m hm_pos hm_lt =>
      rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
      have htf := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
      have hf := eq_σ_h₀_of_polygonOf_eq_of_not_isTruncated Γ h₀ hd hsrc htf
      subst f
      exact ⟨m, hm_pos, hm_lt, rfl⟩
  have out_prod : ∀ (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength (Γ.σ h₀)),
      (BasisIndex.properOrbit (Γ.σ h₀) m hm_pos hm_lt).toAlgebra K * b₀.toAlgebra K =
        if hsum : 1 + m < Γ.specialCycleLength h₀ then
          (BasisIndex.properOrbit h₀ (1 + m) (by omega) hsum).toAlgebra K
        else (BasisIndex.specialCycle W).toAlgebra K := by
    intro m hm_pos hm_lt
    have hm1 : Γ.σ h₀ = (Γ.σ ^ 1) h₀ := (pow_one Γ.σ).symm ▸ rfl
    have hp := Γ.properOrbit_mul_properOrbit K h₀ 1 Nat.zero_lt_one hl₀ (Γ.σ h₀) m hm_pos hm_lt
    rw [ite_eq_left hm1] at hp
    by_cases hsum : 1 + m < Γ.specialCycleLength h₀
    · rw [dite_eq_left hsum] at hp
      rw [dite_eq_left hsum]
      exact hp
    · have heq : 1 + m = Γ.specialCycleLength h₀ := by omega
      rw [dite_eq_right hsum, ite_eq_left heq, ← BasisIndex.toAlgebra_specialCycle] at hp
      rw [dite_eq_right hsum]
      exact hp
  rw [← Γ.sum_coordLinear_smul_toAlgebra K z]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  suffices h0 : Γ.coordLinear K b z = 0 by
    rw [h0, zero_smul]
  by_contra hne0
  obtain ⟨m, hm_pos, hm_lt, rfl⟩ := hclass b hne0
  let outIdx : Γ.BasisIndex :=
    if hsum : 1 + m < Γ.specialCycleLength h₀ then
      .properOrbit h₀ (1 + m) (by omega) hsum
    else .specialCycle W
  have hval := congrArg (Γ.coordLinear K outIdx) hmul
  rw [map_zero, ← hb₀] at hval
  conv_lhs at hval => rw [← Γ.sum_coordLinear_smul_toAlgebra K z]
  rw [Finset.sum_mul, map_sum] at hval
  rw [Finset.sum_eq_single (BasisIndex.properOrbit (Γ.σ h₀) m hm_pos hm_lt)] at hval
  · rw [smul_mul_assoc, map_smul, out_prod m hm_pos hm_lt] at hval
    have hout_eq : (if hsum : 1 + m < Γ.specialCycleLength h₀ then
        (BasisIndex.properOrbit h₀ (1 + m) (by omega) hsum).toAlgebra K
      else (BasisIndex.specialCycle W).toAlgebra K) = outIdx.toAlgebra K := by
      dsimp only [outIdx]
      split_ifs
      · rfl
      · rfl
    rw [hout_eq, Γ.coordLinear_toAlgebra_self K outIdx, smul_eq_mul, mul_one] at hval
    exact hne0 hval
  · intro b' _ hb'_ne
    by_cases hc0 : Γ.coordLinear K b' z = 0
    · rw [hc0, zero_smul, zero_mul, map_zero]
    · obtain ⟨m', hm'_pos, hm'_lt, rfl⟩ := hclass b' hc0
      have hm_ne : m' ≠ m := fun heq ↦ hb'_ne (by
        subst heq
        rfl)
      rw [smul_mul_assoc, map_smul, out_prod m' hm'_pos hm'_lt]
      let outIdx' : Γ.BasisIndex :=
        if hsum' : 1 + m' < Γ.specialCycleLength h₀ then
          .properOrbit h₀ (1 + m') (by omega) hsum'
        else .specialCycle W
      have hout'_eq : (if hsum' : 1 + m' < Γ.specialCycleLength h₀ then
          (BasisIndex.properOrbit h₀ (1 + m') (by omega) hsum').toAlgebra K
        else (BasisIndex.specialCycle W).toAlgebra K) = outIdx'.toAlgebra K := by
        dsimp only [outIdx']
        split_ifs
        · rfl
        · rfl
      have hout_ne : outIdx ≠ outIdx' := by
        dsimp only [outIdx, outIdx']
        let getLen : Γ.BasisIndex → ℕ := fun idx ↦
          match idx with
          | .properOrbit _ k _ _ => k
          | _ => 0
        split_ifs with hs₁ hs₂
        · intro he
          have hk := congrArg getLen he
          dsimp only [getLen] at hk
          omega
        · intro he
          cases he
        · intro he
          cases he
        · omega
      rw [hout'_eq, Γ.coordLinear_toAlgebra_of_ne K hout_ne, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end CornerFactorizationAndRegularity

section TermZeroDecomposition

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) (h₀ : H)

/-- Direct sum `⨁_{X ≠ [σ h₀]} P(X)` of unchanged projective summands. -/
noncomputable def leafSlideRestObj :
    (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory :=
  ⨁ fun X : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} ↦ projSummandObj K Γ X.val

/-- Degree-`0` projective object `M₀ = P([h₀]) ⊞ ⨁_{X ≠ [σ h₀]} P(X)` of the Kauer leaf-slide
tilting complex. -/
noncomputable def leafSlideTermZeroObj :
    (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory :=
  projSummandObj K Γ (Γ.polygonOf h₀) ⊞ leafSlideRestObj K Γ h₀

/-- Inclusion `P([h₀]) ⟶ M₀` of the first binary-biproduct summand (`[σ h₀]`-slot). -/
noncomputable def inlLeafSlideW :
    projSummandObj K Γ (Γ.polygonOf h₀) ⟶ leafSlideTermZeroObj K Γ h₀ :=
  biprod.inl

/-- Projection `M₀ ⟶ P([h₀])` onto the first binary-biproduct summand (`[σ h₀]`-slot). -/
noncomputable def fstLeafSlideW :
    leafSlideTermZeroObj K Γ h₀ ⟶ projSummandObj K Γ (Γ.polygonOf h₀) :=
  biprod.fst

private noncomputable def inrLeafSlideRest :
    leafSlideRestObj K Γ h₀ ⟶ leafSlideTermZeroObj K Γ h₀ :=
  biprod.inr

private noncomputable def sndLeafSlideRest :
    leafSlideTermZeroObj K Γ h₀ ⟶ leafSlideRestObj K Γ h₀ :=
  biprod.snd

private noncomputable def ιRestSub (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    projSummandObj K Γ X ⟶ leafSlideRestObj K Γ h₀ :=
  biproduct.ι (fun Y : {Y : Γ.Polygon // Y ≠ Γ.polygonOf (Γ.σ h₀)} ↦ projSummandObj K Γ Y.val)
    ⟨X, hX⟩

private noncomputable def πRestSub (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlideRestObj K Γ h₀ ⟶ projSummandObj K Γ X :=
  biproduct.π (fun Y : {Y : Γ.Polygon // Y ≠ Γ.polygonOf (Γ.σ h₀)} ↦ projSummandObj K Γ Y.val)
    ⟨X, hX⟩

private theorem inrLeafSlideRest_sndLeafSlideRest :
    inrLeafSlideRest K Γ h₀ ≫ sndLeafSlideRest K Γ h₀ = 𝟙 (leafSlideRestObj K Γ h₀) := by
  unfold leafSlideTermZeroObj inrLeafSlideRest sndLeafSlideRest
  exact biprod.inr_snd

private theorem inrLeafSlideRest_fstLeafSlideW :
    inrLeafSlideRest K Γ h₀ ≫ fstLeafSlideW K Γ h₀ = 0 := by
  unfold leafSlideTermZeroObj inrLeafSlideRest fstLeafSlideW
  exact biprod.inr_fst

private theorem inlLeafSlideW_sndLeafSlideRest :
    inlLeafSlideW K Γ h₀ ≫ sndLeafSlideRest K Γ h₀ = 0 := by
  unfold leafSlideTermZeroObj inlLeafSlideW sndLeafSlideRest
  exact biprod.inl_snd

private theorem ιRestSub_πRestSub_self (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    ιRestSub K Γ h₀ X hX ≫ πRestSub K Γ h₀ X hX = 𝟙 (projSummandObj K Γ X) := by
  unfold leafSlideRestObj ιRestSub πRestSub
  exact biproduct.ι_π_self _ _

private theorem ιRestSub_πRestSub_of_ne {X Y : Γ.Polygon}
    (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) (hY : Y ≠ Γ.polygonOf (Γ.σ h₀)) (hXY : X ≠ Y) :
    ιRestSub K Γ h₀ X hX ≫ πRestSub K Γ h₀ Y hY = 0 := by
  unfold leafSlideRestObj ιRestSub πRestSub
  exact biproduct.ι_π_ne _ (fun h ↦ hXY (congrArg Subtype.val h))

/-- Direct-summand inclusion `P(X) ⟶ M₀` for `X ≠ [σ h₀]`. -/
noncomputable def ιLeafSlideRest (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    projSummandObj K Γ X ⟶ leafSlideTermZeroObj K Γ h₀ :=
  ιRestSub K Γ h₀ X hX ≫ inrLeafSlideRest K Γ h₀

/-- Direct-summand projection `M₀ ⟶ P(X)` for `X ≠ [σ h₀]`. -/
noncomputable def πLeafSlideRest (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlideTermZeroObj K Γ h₀ ⟶ projSummandObj K Γ X :=
  sndLeafSlideRest K Γ h₀ ≫ πRestSub K Γ h₀ X hX

@[simp]
theorem inlLeafSlideW_fstLeafSlideW :
    inlLeafSlideW K Γ h₀ ≫ fstLeafSlideW K Γ h₀ = 𝟙 (projSummandObj K Γ (Γ.polygonOf h₀)) := by
  unfold leafSlideTermZeroObj inlLeafSlideW fstLeafSlideW
  exact biprod.inl_fst

@[simp]
theorem ιLeafSlideRest_πLeafSlideRest_self (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    ιLeafSlideRest K Γ h₀ X hX ≫ πLeafSlideRest K Γ h₀ X hX = 𝟙 (projSummandObj K Γ X) := by
  unfold ιLeafSlideRest πLeafSlideRest
  rw [Category.assoc, ← Category.assoc (inrLeafSlideRest K Γ h₀),
    inrLeafSlideRest_sndLeafSlideRest, Category.id_comp, ιRestSub_πRestSub_self]

theorem ιLeafSlideRest_πLeafSlideRest_of_ne {X Y : Γ.Polygon}
    (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) (hY : Y ≠ Γ.polygonOf (Γ.σ h₀)) (hXY : X ≠ Y) :
    ιLeafSlideRest K Γ h₀ X hX ≫ πLeafSlideRest K Γ h₀ Y hY = 0 := by
  unfold ιLeafSlideRest πLeafSlideRest
  rw [Category.assoc, ← Category.assoc (inrLeafSlideRest K Γ h₀),
    inrLeafSlideRest_sndLeafSlideRest, Category.id_comp,
    ιRestSub_πRestSub_of_ne K Γ h₀ hX hY hXY]

@[simp]
theorem ιLeafSlideRest_fstLeafSlideW (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    ιLeafSlideRest K Γ h₀ X hX ≫ fstLeafSlideW K Γ h₀ = 0 := by
  unfold ιLeafSlideRest
  rw [Category.assoc, inrLeafSlideRest_fstLeafSlideW, comp_zero]

@[simp]
theorem inlLeafSlideW_πLeafSlideRest (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    inlLeafSlideW K Γ h₀ ≫ πLeafSlideRest K Γ h₀ X hX = 0 := by
  unfold πLeafSlideRest
  rw [← Category.assoc, inlLeafSlideW_sndLeafSlideRest, zero_comp]

private theorem leafSlideRestObj_hom_ext
    {Z : (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory}
    {f g : Z ⟶ leafSlideRestObj K Γ h₀}
    (hRest : ∀ (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)),
      f ≫ πRestSub K Γ h₀ X hX = g ≫ πRestSub K Γ h₀ X hX) :
    f = g := by
  unfold leafSlideRestObj πRestSub at *
  apply biproduct.hom_ext
  rintro ⟨X, hX⟩
  exact hRest X hX

private theorem leafSlideRestObj_hom_ext'
    {Z : (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory}
    {f g : leafSlideRestObj K Γ h₀ ⟶ Z}
    (hRest : ∀ (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)),
      ιRestSub K Γ h₀ X hX ≫ f = ιRestSub K Γ h₀ X hX ≫ g) :
    f = g := by
  unfold leafSlideRestObj ιRestSub at *
  apply biproduct.hom_ext'
  rintro ⟨X, hX⟩
  exact hRest X hX

theorem leafSlideTermZeroObj_hom_ext
    {Z : (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory}
    {f g : Z ⟶ leafSlideTermZeroObj K Γ h₀}
    (hW : f ≫ fstLeafSlideW K Γ h₀ = g ≫ fstLeafSlideW K Γ h₀)
    (hRest : ∀ (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)),
      f ≫ πLeafSlideRest K Γ h₀ X hX = g ≫ πLeafSlideRest K Γ h₀ X hX) :
    f = g := by
  have hSnd : f ≫ sndLeafSlideRest K Γ h₀ = g ≫ sndLeafSlideRest K Γ h₀ := by
    apply leafSlideRestObj_hom_ext K Γ h₀
    intro X hX
    have hX' := hRest X hX
    unfold πLeafSlideRest at hX'
    rwa [← Category.assoc, ← Category.assoc] at hX'
  unfold leafSlideTermZeroObj fstLeafSlideW sndLeafSlideRest at *
  exact biprod.hom_ext _ _ hW hSnd

theorem leafSlideTermZeroObj_hom_ext'
    {Z : (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory}
    {f g : leafSlideTermZeroObj K Γ h₀ ⟶ Z}
    (hW : inlLeafSlideW K Γ h₀ ≫ f = inlLeafSlideW K Γ h₀ ≫ g)
    (hRest : ∀ (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)),
      ιLeafSlideRest K Γ h₀ X hX ≫ f = ιLeafSlideRest K Γ h₀ X hX ≫ g) :
    f = g := by
  have hInr : inrLeafSlideRest K Γ h₀ ≫ f = inrLeafSlideRest K Γ h₀ ≫ g := by
    apply leafSlideRestObj_hom_ext' K Γ h₀
    intro X hX
    have hX' := hRest X hX
    unfold ιLeafSlideRest at hX'
    rwa [Category.assoc, Category.assoc] at hX'
  unfold leafSlideTermZeroObj inlLeafSlideW inrLeafSlideRest at *
  exact biprod.hom_ext' _ _ hW hInr

theorem leafSlideTermZeroObj_total
    [Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}] :
    fstLeafSlideW K Γ h₀ ≫ inlLeafSlideW K Γ h₀ +
      ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
        πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀ x.val x.property =
      𝟙 (leafSlideTermZeroObj K Γ h₀) := by
  apply leafSlideTermZeroObj_hom_ext'
  · rw [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, inlLeafSlideW_fstLeafSlideW,
      Category.id_comp, Category.comp_id]
    have h0 : ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
        inlLeafSlideW K Γ h₀ ≫ πLeafSlideRest K Γ h₀ x.val x.property ≫ ιLeafSlideRest K Γ h₀
            x.val x.property =
        0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [← Category.assoc, inlLeafSlideW_πLeafSlideRest, zero_comp]
    rw [h0, add_zero]
  · intro X hX
    rw [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, ιLeafSlideRest_fstLeafSlideW,
      zero_comp, zero_add, Category.comp_id]
    rw [Finset.sum_eq_single ⟨X, hX⟩]
    · rw [← Category.assoc, ιLeafSlideRest_πLeafSlideRest_self, Category.id_comp]
    · intro y _ hy
      rw [← Category.assoc,
        ιLeafSlideRest_πLeafSlideRest_of_ne K Γ h₀ hX y.property (fun h ↦ hy (Subtype.ext h.symm)),
        zero_comp]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

private noncomputable def projSummandInclObjHom (X : Γ.Polygon) :
    projSummandObj K Γ X ⟶ TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) :=
  ObjectProperty.homMk (ModuleCat.ofHom (Γ.projSummand K X).subtype)

private noncomputable def projSummandProjLinear (X : Γ.Polygon) :
    Γ.BrauerAlgebra K →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K X where
  toFun b := ⟨b * Γ.vertexIdem K X,
    (Γ.mem_projSummand_iff K X).mpr (by rw [mul_assoc, Γ.vertexIdem_mul_self K X])⟩
  map_add' x y := Subtype.ext (add_mul x y _)
  map_smul' r x := Subtype.ext (mul_assoc r x _)

private noncomputable def projSummandProjObjHom (X : Γ.Polygon) :
    TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) ⟶ projSummandObj K Γ X :=
  ObjectProperty.homMk (ModuleCat.ofHom (projSummandProjLinear K Γ X))

private theorem projSummandIncl_comp_proj_self (X : Γ.Polygon) :
    projSummandInclObjHom K Γ X ≫ projSummandProjObjHom K Γ X = 𝟙 (projSummandObj K Γ X) := by
  apply ObjectProperty.hom_ext
  change ModuleCat.ofHom (Γ.projSummand K X).subtype ≫
    ModuleCat.ofHom (projSummandProjLinear K Γ X) = 𝟙 _
  apply ModuleCat.hom_ext
  ext y
  exact (Γ.mem_projSummand_iff K X).mp y.property

private theorem projSummandIncl_comp_proj_of_ne {X Y : Γ.Polygon} (hXY : X ≠ Y) :
    projSummandInclObjHom K Γ X ≫ projSummandProjObjHom K Γ Y = 0 := by
  apply ObjectProperty.hom_ext
  change ModuleCat.ofHom (Γ.projSummand K X).subtype ≫
    ModuleCat.ofHom (projSummandProjLinear K Γ Y) = 0
  apply ModuleCat.hom_ext
  ext y
  change y.val * Γ.vertexIdem K Y = 0
  rw [← (Γ.mem_projSummand_iff K X).mp y.property, mul_assoc, Γ.vertexIdem_mul_of_ne K hXY,
      mul_zero]

private theorem sum_projSummandProj_comp_incl
    [Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}] :
    projSummandProjObjHom K Γ (Γ.polygonOf (Γ.σ h₀)) ≫
        projSummandInclObjHom K Γ (Γ.polygonOf (Γ.σ h₀)) +
      ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
        projSummandProjObjHom K Γ x.val ≫ projSummandInclObjHom K Γ x.val =
      𝟙 (TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K)) := by
  classical
  let liftEnd : (Γ.BrauerAlgebra K →ₗ[Γ.BrauerAlgebra K] Γ.BrauerAlgebra K) →+
      (TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) ⟶
        TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K)) :=
    { toFun := fun f ↦ ObjectProperty.homMk (ModuleCat.ofHom f)
      map_zero' := by
        apply ObjectProperty.hom_ext
        exact ModuleCat.ofHom_zero
      map_add' := fun f g ↦ by
        apply ObjectProperty.hom_ext
        exact ModuleCat.ofHom_add f g }
  have hterm : ∀ X : Γ.Polygon,
      projSummandProjObjHom K Γ X ≫ projSummandInclObjHom K Γ X =
        liftEnd ((Γ.projSummand K X).subtype.comp (projSummandProjLinear K Γ X)) := fun _ ↦ rfl
  have hid : 𝟙 (TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K)) =
      liftEnd LinearMap.id := rfl
  rw [hterm, hid]
  have hsum : ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
      projSummandProjObjHom K Γ x.val ≫ projSummandInclObjHom K Γ x.val =
      liftEnd (∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
        (Γ.projSummand K x.val).subtype.comp (projSummandProjLinear K Γ x.val)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hterm x.val
  rw [hsum, ← map_add]
  refine congrArg liftEnd (LinearMap.ext fun b ↦ ?_)
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearMap.id_apply]
  change b * Γ.vertexIdem K (Γ.polygonOf (Γ.σ h₀)) +
    ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}, b * Γ.vertexIdem K x.val = b
  have hsub : ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}, b * Γ.vertexIdem K x.val =
      ∑ X ∈ Finset.univ.erase (Γ.polygonOf (Γ.σ h₀)), b * Γ.vertexIdem K X := by
    refine Finset.sum_bij (fun x _ ↦ x.val)
      (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun X hX ↦ ⟨⟨X, (Finset.mem_erase.mp hX).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, Finset.add_sum_erase Finset.univ (fun X ↦ b * Γ.vertexIdem K X)
    (Finset.mem_univ (Γ.polygonOf (Γ.σ h₀))), ← Finset.mul_sum, Γ.sum_vertexIdem K, mul_one]

private noncomputable def restInclObjHom :
    leafSlideRestObj K Γ h₀ ⟶ TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) :=
  biproduct.desc fun X ↦ projSummandInclObjHom K Γ X.val

private noncomputable def restProjObjHom :
    TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) ⟶ leafSlideRestObj K Γ h₀ :=
  biproduct.lift fun X ↦ projSummandProjObjHom K Γ X.val

private theorem projSummandIncl_comp_restProj :
    projSummandInclObjHom K Γ (Γ.polygonOf (Γ.σ h₀)) ≫ restProjObjHom K Γ h₀ = 0 := by
  unfold leafSlideRestObj restProjObjHom
  apply biproduct.hom_ext
  intro X
  rw [Category.assoc, biproduct.lift_π, zero_comp,
    projSummandIncl_comp_proj_of_ne K Γ X.property.symm]

private theorem restIncl_comp_projSummandProj :
    restInclObjHom K Γ h₀ ≫ projSummandProjObjHom K Γ (Γ.polygonOf (Γ.σ h₀)) = 0 := by
  unfold leafSlideRestObj restInclObjHom
  apply biproduct.hom_ext'
  intro X
  rw [biproduct.ι_desc_assoc, comp_zero, projSummandIncl_comp_proj_of_ne K Γ X.property]

private theorem restIncl_comp_restProj :
    restInclObjHom K Γ h₀ ≫ restProjObjHom K Γ h₀ = 𝟙 (leafSlideRestObj K Γ h₀) := by
  unfold leafSlideRestObj restInclObjHom restProjObjHom
  apply biproduct.hom_ext'
  intro X
  apply biproduct.hom_ext
  intro Y
  rw [Category.comp_id, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π]
  by_cases hXY : X = Y
  · subst hXY
    rw [projSummandIncl_comp_proj_self, biproduct.ι_π_self]
  · rw [projSummandIncl_comp_proj_of_ne K Γ (fun h ↦ hXY (Subtype.ext h)),
      biproduct.ι_π_ne _ hXY]

private theorem restProj_comp_restIncl
    [Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}] :
    restProjObjHom K Γ h₀ ≫ restInclObjHom K Γ h₀ =
      ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
        projSummandProjObjHom K Γ x.val ≫ projSummandInclObjHom K Γ x.val := by
  unfold leafSlideRestObj restInclObjHom restProjObjHom
  rw [← Category.id_comp (biproduct.desc _), ← biproduct.total,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Category.assoc, biproduct.ι_desc, ← Category.assoc, biproduct.lift_π]

private noncomputable def projSplitRegularIso :
    (projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⊞ leafSlideRestObj K Γ h₀) ≅
      TauCeti.finiteProjectiveRegularObj (Γ.BrauerAlgebra K) where
  hom := biprod.desc (projSummandInclObjHom K Γ (Γ.polygonOf (Γ.σ h₀))) (restInclObjHom K Γ h₀)
  inv := biprod.lift (projSummandProjObjHom K Γ (Γ.polygonOf (Γ.σ h₀))) (restProjObjHom K Γ h₀)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [projSummandIncl_comp_proj_self]
      · simp [projSummandIncl_comp_restProj]
    · apply biprod.hom_ext
      · simp [restIncl_comp_projSummandProj]
      · simp [restIncl_comp_restProj]
  inv_hom_id := by
    let _ : Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} := Fintype.ofFinite _
    rw [biprod.lift_desc, restProj_comp_restIncl, sum_projSummandProj_comp_incl]

end TermZeroDecomposition

section TwoTermTiltingComplex

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

/-- Pivot projective morphism `μ : P([σ h₀]) ⟶ P([h₀])` induced by right multiplication by
`α_{h₀}`. -/
@[expose]
noncomputable def leafSlidePivotHom :
    projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶ projSummandObj K Γ (Γ.polygonOf h₀) :=
  projCornerHom K Γ (Γ.polygonOf (Γ.σ h₀)) (Γ.polygonOf h₀)
    ⟨Γ.arrowElem K h₀ hd.not_isTruncated_s, arrowElem_h₀_mem_projCorner K Γ h₀ hd⟩

theorem leafSlidePivotHom_def :
    leafSlidePivotHom K Γ h₀ hd =
      projCornerHom K Γ (Γ.polygonOf (Γ.σ h₀)) (Γ.polygonOf h₀)
        ⟨Γ.arrowElem K h₀ hd.not_isTruncated_s, arrowElem_h₀_mem_projCorner K Γ h₀ hd⟩ :=
  rfl

/-- Differential `d = μ ≫ inlLeafSlideW : P([σ h₀]) ⟶ M₀` of the leaf-slide two-term complex. -/
@[expose]
noncomputable def leafSlideDiff :
    projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶ leafSlideTermZeroObj K Γ h₀ :=
  leafSlidePivotHom K Γ h₀ hd ≫ inlLeafSlideW K Γ h₀

theorem leafSlideDiff_def :
    leafSlideDiff K Γ h₀ hd = leafSlidePivotHom K Γ h₀ hd ≫ inlLeafSlideW K Γ h₀ :=
  rfl

@[simp]
theorem leafSlideDiff_fstLeafSlideW :
    leafSlideDiff K Γ h₀ hd ≫ fstLeafSlideW K Γ h₀ = leafSlidePivotHom K Γ h₀ hd := by
  unfold leafSlideDiff
  rw [Category.assoc, inlLeafSlideW_fstLeafSlideW, Category.comp_id]

@[simp]
theorem leafSlideDiff_πLeafSlideRest (X : Γ.Polygon) (hX : X ≠ Γ.polygonOf (Γ.σ h₀)) :
    leafSlideDiff K Γ h₀ hd ≫ πLeafSlideRest K Γ h₀ X hX = 0 := by
  unfold leafSlideDiff
  rw [Category.assoc, inlLeafSlideW_πLeafSlideRest, comp_zero]

/-- Two-term Kauer leaf-slide tilting complex `P([σ h₀]) ⟶ P([h₀]) ⊞ ⨁_{X ≠ [σ h₀]} P(X)` in
`K^b(proj - Γ.BrauerAlgebra K)`. -/
@[expose]
noncomputable def leafSlideTiltingObj :
    TauCeti.HomotopyCategory.Bounded
      (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory :=
  TauCeti.HomotopyCategory.Bounded.twoTerm (leafSlideDiff K Γ h₀ hd)

theorem exists_comp_leafSlidePivotHom {Y : Γ.Polygon}
    (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀))
    (φ : projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)) ⟶ projSummandObj K Γ Y) :
    ∃ ψ : projSummandObj K Γ (Γ.polygonOf h₀) ⟶ projSummandObj K Γ Y,
      φ = leafSlidePivotHom K Γ h₀ hd ≫ ψ := by
  obtain ⟨a, rfl⟩ := exists_projCornerHom K Γ _ Y φ
  obtain ⟨g, hg⟩ := exists_arrow_h₀_mul_of_mem_projCorner K Γ h₀ hd hYU a.property
  refine ⟨projCornerHom K Γ (Γ.polygonOf h₀) Y g, ?_⟩
  unfold leafSlidePivotHom
  rw [projCornerHom_comp]
  exact congrArg (projCornerHom K Γ _ Y) (Subtype.ext hg)

theorem eq_zero_of_comp_leafSlidePivotHom_eq_zero {Y : Γ.Polygon}
    (hYU : Y ≠ Γ.polygonOf (Γ.σ h₀))
    (φ : projSummandObj K Γ Y ⟶ projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
    (h0 : φ ≫ leafSlidePivotHom K Γ h₀ hd = 0) : φ = 0 := by
  obtain ⟨z, rfl⟩ := exists_projCornerHom K Γ Y _ φ
  unfold leafSlidePivotHom at h0
  rw [projCornerHom_comp, ← projCornerHom_zero K Γ Y (Γ.polygonOf h₀)] at h0
  have hmul : z.val * Γ.arrowElem K h₀ hd.not_isTruncated_s = 0 :=
    congrArg Subtype.val (projCornerHom_injective K Γ Y _ h0)
  have hz0 : z = 0 := Subtype.ext (eq_zero_of_mul_arrow_h₀_eq_zero K Γ h₀ hd hYU z.property hmul)
  rw [hz0, projCornerHom_zero]

theorem isPretilting_leafSlideTiltingObj :
    IsPretilting (leafSlideTiltingObj K Γ h₀ hd) := by
  let _ : Fintype {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} := Fintype.ofFinite _
  unfold leafSlideTiltingObj
  rw [TauCeti.HomotopyCategory.Bounded.isPretilting_twoTerm_iff]
  constructor
  · rw [TauCeti.HomotopyCategory.Bounded.forall_hom_twoTerm_shift_one_eq_zero_iff]
    intro w
    obtain ⟨gW, hgW⟩ := exists_comp_leafSlidePivotHom K Γ h₀ hd
      hd.polygonOf_σ_ne_polygonOf.symm (w ≫ fstLeafSlideW K Γ h₀)
    choose gRest hgRest using fun (X : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)}) ↦
      exists_comp_leafSlidePivotHom K Γ h₀ hd X.property
          (w ≫ πLeafSlideRest K Γ h₀ X.val X.property)
    let g : projSummandObj K Γ (Γ.polygonOf h₀) ⟶ leafSlideTermZeroObj K Γ h₀ :=
      gW ≫ inlLeafSlideW K Γ h₀ +
        ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
          gRest x ≫ ιLeafSlideRest K Γ h₀ x.val x.property
    refine ⟨0, fstLeafSlideW K Γ h₀ ≫ g, ?_⟩
    rw [zero_comp, zero_add]
    apply leafSlideTermZeroObj_hom_ext
    · rw [← Category.assoc (leafSlideDiff K Γ h₀ hd), leafSlideDiff_fstLeafSlideW,
        Category.assoc, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
        inlLeafSlideW_fstLeafSlideW, Category.comp_id]
      have h0 : ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
          (gRest x ≫ ιLeafSlideRest K Γ h₀ x.val x.property) ≫ fstLeafSlideW K Γ h₀ = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Category.assoc, ιLeafSlideRest_fstLeafSlideW, comp_zero]
      rw [h0, add_zero, hgW]
    · intro X hX
      rw [← Category.assoc (leafSlideDiff K Γ h₀ hd), leafSlideDiff_fstLeafSlideW,
        Category.assoc, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
        inlLeafSlideW_πLeafSlideRest, comp_zero, zero_add]
      have hsingle : ∑ x : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)},
          (gRest x ≫ ιLeafSlideRest K Γ h₀ x.val x.property) ≫ πLeafSlideRest K Γ h₀ X hX =
          gRest ⟨X, hX⟩ := by
        rw [Finset.sum_eq_single ⟨X, hX⟩]
        · rw [Category.assoc, ιLeafSlideRest_πLeafSlideRest_self, Category.comp_id]
        · intro y _ hy
          rw [Category.assoc,
            ιLeafSlideRest_πLeafSlideRest_of_ne K Γ h₀ y.property hX
              (fun h ↦ hy (Subtype.ext h)),
            comp_zero]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hsingle, hgRest ⟨X, hX⟩]
  · intro ψ
    apply (TauCeti.HomotopyCategory.Bounded.twoTermHomShiftNegOneAddEquiv
      (leafSlideDiff K Γ h₀ hd) (leafSlideDiff K Γ h₀ hd)).injective
    rw [map_zero]
    apply Subtype.ext
    let u := (TauCeti.HomotopyCategory.Bounded.twoTermHomShiftNegOneAddEquiv
      (leafSlideDiff K Γ h₀ hd) (leafSlideDiff K Γ h₀ hd) ψ).val
    have hu_mem := (TauCeti.HomotopyCategory.Bounded.twoTermHomShiftNegOneAddEquiv
      (leafSlideDiff K Γ h₀ hd) (leafSlideDiff K Γ h₀ hd) ψ).property
    have hud : u ≫ leafSlideDiff K Γ h₀ hd = 0 :=
      ((_root_.HomotopyCategory.mem_twoTermNegShiftAddSubgroup_iff _ _ u).mp hu_mem).2
    have huμ : u ≫ leafSlidePivotHom K Γ h₀ hd = 0 := by
      have h1 := congrArg (· ≫ fstLeafSlideW K Γ h₀) hud
      rw [zero_comp, Category.assoc, leafSlideDiff_fstLeafSlideW] at h1
      exact h1
    change u = 0
    apply leafSlideTermZeroObj_hom_ext'
    · rw [comp_zero]
      refine eq_zero_of_comp_leafSlidePivotHom_eq_zero K Γ h₀ hd
        hd.polygonOf_σ_ne_polygonOf.symm (inlLeafSlideW K Γ h₀ ≫ u) ?_
      rw [Category.assoc, huμ, comp_zero]
    · intro X hX
      rw [comp_zero]
      refine eq_zero_of_comp_leafSlidePivotHom_eq_zero K Γ h₀ hd hX
        (ιLeafSlideRest K Γ h₀ X hX ≫ u) ?_
      rw [Category.assoc, huμ, comp_zero]

private noncomputable def additiveFunctorBiprodIso {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] (X Y : A)
    [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp
      · simp
    · apply biprod.hom_ext
      · simp
      · simp

/-- **Tilting Theorem for Kauer Leaf-Slide**: `leafSlideTiltingObj K Γ h₀ hd` is a tilting complex
in `K^b(proj - Γ.BrauerAlgebra K)`. -/
theorem isTilting_leafSlideTiltingObj :
    IsTilting (leafSlideTiltingObj K Γ h₀ hd) := by
  let S₀ := TauCeti.HomotopyCategory.Bounded.singleFunctor
    (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory 0
  let Env := (ObjectProperty.singleton (leafSlideTiltingObj K Γ h₀ hd)).triangEnvelope
  have : (ObjectProperty.singleton (leafSlideTiltingObj K Γ h₀ hd)).Nonempty :=
    ⟨leafSlideTiltingObj K Γ h₀ hd, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hT_mem : Env (leafSlideTiltingObj K Γ h₀ hd) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  have hAddLe : TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd) ≤ Env :=
    TauCeti.additiveClosure_le_triangEnvelope hT_mem
  have hRest_single : ∀ (X : Γ.Polygon), X ≠ Γ.polygonOf (Γ.σ h₀) →
       TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)
        (S₀.obj (projSummandObj K Γ X)) := by
    intro X hX
    let dZ : (0 : (TauCeti.finiteProjectiveModules (Γ.BrauerAlgebra K)).FullSubcategory) ⟶
        projSummandObj K Γ X := 0
    have hretract :
        TauCeti.HomotopyCategory.Bounded.twoTermHom dZ (leafSlideDiff K Γ h₀ hd) 0
          (ιLeafSlideRest K Γ h₀ X hX) (by rw [zero_comp, zero_comp]) ≫
        TauCeti.HomotopyCategory.Bounded.twoTermHom (leafSlideDiff K Γ h₀ hd) dZ 0
          (πLeafSlideRest K Γ h₀ X hX) (by rw [leafSlideDiff_πLeafSlideRest, comp_zero]) =
        𝟙 (TauCeti.HomotopyCategory.Bounded.twoTerm dZ) := by
      rw [TauCeti.HomotopyCategory.Bounded.twoTermHom_comp,
        ← TauCeti.HomotopyCategory.Bounded.twoTermHom_id dZ,
        TauCeti.HomotopyCategory.Bounded.twoTermHom_eq_iff]
      refine ⟨0, ?_, ?_⟩
      · exact (isZero_zero _).eq_of_src _ _
      · rw [zero_comp, zero_add, ιLeafSlideRest_πLeafSlideRest_self]
    let rZ : Retract (TauCeti.HomotopyCategory.Bounded.twoTerm dZ)
        (leafSlideTiltingObj K Γ h₀ hd) :=
      { i := TauCeti.HomotopyCategory.Bounded.twoTermHom dZ (leafSlideDiff K Γ h₀ hd) 0
          (ιLeafSlideRest K Γ h₀ X hX) (by rw [zero_comp, zero_comp])
        r := TauCeti.HomotopyCategory.Bounded.twoTermHom (leafSlideDiff K Γ h₀ hd) dZ 0
          (πLeafSlideRest K Γ h₀ X hX) (by rw [leafSlideDiff_πLeafSlideRest, comp_zero])
        retract := hretract }
    have hZ₀ : TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)
        (TauCeti.HomotopyCategory.Bounded.twoTerm dZ) :=
      (TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)).prop_of_retract rZ
        (TauCeti.additiveClosureSelfObj (leafSlideTiltingObj K Γ h₀ hd)).property
    exact (TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)).prop_of_iso
      (TauCeti.HomotopyCategory.Bounded.twoTermZeroIsoSingleZero (projSummandObj K Γ X)) hZ₀
  have hRestBiprod_mem : TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)
      (S₀.obj (leafSlideRestObj K Γ h₀)) := by
    have hsum : TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)
        (⨁ fun X : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} ↦
          S₀.obj (projSummandObj K Γ X.val)) :=
      TauCeti.additiveClosure_biproduct_of_finite _ fun X ↦ hRest_single X.val X.property
    have hIso : S₀.obj (leafSlideRestObj K Γ h₀) ≅
        ⨁ fun X : {X : Γ.Polygon // X ≠ Γ.polygonOf (Γ.σ h₀)} ↦
          S₀.obj (projSummandObj K Γ X.val) := by
      unfold leafSlideRestObj
      exact S₀.mapBiproduct _
    exact (TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)).prop_of_iso hIso.symm hsum
  have hM₀_mem : Env (S₀.obj (leafSlideTermZeroObj K Γ h₀)) := by
    have hW_mem := hRest_single (Γ.polygonOf h₀) hd.polygonOf_σ_ne_polygonOf.symm
    have hbp := TauCeti.additiveClosure_biprod hW_mem hRestBiprod_mem
    have hIso : S₀.obj (leafSlideTermZeroObj K Γ h₀) ≅
        S₀.obj (projSummandObj K Γ (Γ.polygonOf h₀)) ⊞ S₀.obj (leafSlideRestObj K Γ h₀) := by
      unfold leafSlideTermZeroObj
      exact additiveFunctorBiprodIso S₀ _ _
    exact hAddLe _ ((TauCeti.additiveClosure (leafSlideTiltingObj K Γ h₀ hd)).prop_of_iso
      hIso.symm hbp)
  obtain ⟨g_tri, h_tri, hdist⟩ :=
    TauCeti.HomotopyCategory.Bounded.twoTermDistinguishedTriangle (leafSlideDiff K Γ h₀ hd)
  have hT_mem' : Env (TauCeti.HomotopyCategory.Bounded.twoTerm (leafSlideDiff K Γ h₀ hd)) :=
    hT_mem
  have hPU_mem : Env (S₀.obj (projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))) :=
    Env.ext_of_isTriangulatedClosed₁ _ hdist hM₀_mem hT_mem'
  have hSplit_mem : Env (S₀.obj (projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀))) ⊞
      S₀.obj (leafSlideRestObj K Γ h₀)) :=
    Env.ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished _ _) hPU_mem (hAddLe _ hRestBiprod_mem)
  have hReg_mem : Env (TauCeti.boundedProjectiveRegularGenerator (Γ.BrauerAlgebra K)) := by
    have h1 := Env.prop_of_iso
      (additiveFunctorBiprodIso S₀ (projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))
        (leafSlideRestObj K Γ h₀)).symm hSplit_mem
    exact Env.prop_of_iso (S₀.mapIso (projSplitRegularIso K Γ h₀)) h1
  refine (isTilting_iff _).mpr ⟨isPretilting_leafSlideTiltingObj K Γ h₀ hd, ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  have hRegGen := ((isTilting_iff _).mp
    (TauCeti.isTilting_boundedProjectiveRegularGenerator (Γ.BrauerAlgebra K))).2
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hRegGen
  rw [← hRegGen, ObjectProperty.triangEnvelope_le_iff]
  intro Z hZ
  rw [ObjectProperty.singleton_iff] at hZ
  subst hZ
  exact hReg_mem

end TwoTermTiltingComplex

end PaperLib.BrauerTreeDerived
