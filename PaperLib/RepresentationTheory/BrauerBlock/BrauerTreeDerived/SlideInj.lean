/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.SlideRel
public import PaperLib.RepresentationTheory.BrauerConfiguration.Symmetric

/-!
# Injectivity of the Leaf-Slide Endomorphism Algebra Homomorphism

For a Brauer tree `Γ` over a field `K` and a Kauer leaf-slide angle `hd : IsLeafSlideAngle Γ h₀`
with modified Brauer tree `Γ' := leafSlideConfig Γ h₀ hd` and two-term tilting complex
`T := leafSlideTiltingObj K Γ h₀ hd`, this module proves that
`leafSlideToEndOpAlgHom : Γ'.FullBrauerAlgebra K →ₐ[K] (End T)ᵐᵒᵖ` is injective via the
symmetric Frobenius pairing on `Γ'.BrauerAlgebra K` and diagonal corner evaluation in `(End T)ᵐᵒᵖ`.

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

section CombinatorialOrbitHelpers

private theorem pow_mul_apply_eq_self {H : Type u} (Δ : BrauerConfiguration H) {y : H} {k : ℕ}
    (hy : (Δ.σ ^ k) y = y) : ∀ r : ℕ, (Δ.σ ^ (k * r)) y = y
  | 0 => rfl
  | r + 1 => by
    rw [Nat.mul_succ, Nat.add_comm, pow_add, Equiv.Perm.mul_apply,
      pow_mul_apply_eq_self Δ hy r, hy]

private theorem ofPath_fullOrbitTotalPath_mul_self (K : Type w) [Field K] {H : Type u} [Finite H]
    (Δ : BrauerConfiguration H) {y : H} {k : ℕ} (hy : (Δ.σ ^ k) y = y) :
    ∀ (r : ℕ), 1 ≤ r →
      (ofPath (Δ.fullOrbitTotalPath y k) : pathAlgebra K Δ.FullQuiverVertex) ^ r =
        ofPath (Δ.fullOrbitTotalPath y (k * r))
  | 0, hr => absurd hr (by omega)
  | 1, _ => by
    rw [pow_one, Nat.mul_one]
  | r + 2, _ => by
    have hadd := Δ.ofPath_fullOrbitTotalPath_add K y (k * (r + 1)) k
    rw [pow_mul_apply_eq_self Δ hy (r + 1), ← Nat.mul_succ] at hadd
    rw [pow_succ', ofPath_fullOrbitTotalPath_mul_self K Δ hy (r + 1) (by omega), ← hadd]

theorem eq_self_of_isBrauerTree_polygonOf_pow_eq {H : Type u} [Finite H]
    (Δ : BrauerConfiguration H) [Δ.IsBrauerTree] {f : H} {m : ℕ}
    (hp : Δ.polygonOf ((Δ.σ ^ m) f) = Δ.polygonOf f) :
    (Δ.σ ^ m) f = f := by
  cases nonempty_fintype H
  by_contra hne
  have hedge := ((Δ.isBrauerTree_iff).mp inferInstance).1 (Δ.polygonOf f)
  have hpart := hedge.eq_partner_of_ne hp hne
  have hs := (Δ.s_σ_pow m f).symm.trans (congrArg Δ.s hpart)
  exact ((Δ.isBrauerTree_iff).mp inferInstance).2.1 f hs.symm

theorem toAlgebra_mem_projCorner (K : Type w) [Field K] {H : Type u} [Finite H]
    (Δ : BrauerConfiguration H) [Δ.IsNondegenerate] (X Y : Δ.Polygon) (b : Δ.BasisIndex)
    (hsrc : b.sourcePolygon = Y) (htgt : b.targetPolygon = X) :
    b.toAlgebra K ∈ Δ.projCorner K X Y := by
  classical
  rw [Δ.mem_projCorner_iff K X Y]
  refine ⟨?_, ?_⟩
  · rw [Δ.vertexIdem_mul_toAlgebra K X b, ite_eq_left htgt.symm]
  · rw [Δ.toAlgebra_mul_vertexIdem K b Y, ite_eq_left hsrc.symm]

theorem sum_filter_corner (K : Type w) [Field K] {H : Type u} [Fintype H]
    (Δ : BrauerConfiguration H) [Δ.IsNondegenerate] [DecidableRel Δ.ψ.r]
    (X Y : Δ.Polygon) [DecidableEq Δ.Polygon] {w : Δ.BrauerAlgebra K}
    (hw : w ∈ Δ.projCorner K X Y) :
    ∑ b ∈ Finset.univ.filter (fun b : Δ.BasisIndex ↦
        b.sourcePolygon = Y ∧ b.targetPolygon = X),
      Δ.coordLinear K b w • b.toAlgebra K = w := by
  have hcoord := (Δ.mem_projCorner_iff_coordLinear K X Y).mp hw
  conv_rhs => rw [← Δ.sum_coordLinear_smul_toAlgebra K w]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  have hor : b.sourcePolygon ≠ Y ∨ b.targetPolygon ≠ X := by
    by_cases hs : b.sourcePolygon = Y
    · exact Or.inr fun ht ↦ hnot ⟨Finset.mem_univ b, hs, ht⟩
    · exact Or.inl hs
  rw [hcoord b hor, zero_smul]

theorem projCornerHom_sum {ι : Type*} (K : Type w) [Field K] {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) (X Y : Γ.Polygon) (s : Finset ι)
    (c : ι → Γ.projCorner K X Y) :
    projCornerHom K Γ X Y (∑ i ∈ s, c i) = ∑ i ∈ s, projCornerHom K Γ X Y (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, projCornerHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projCornerHom_add, ih]

end CombinatorialOrbitHelpers

section EndOpSums

variable (K : Type w) [Field K] {H : Type u} [Fintype H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

theorem endOp_rest_sum {ι : Type*} (s : Finset ι) {X Y : Γ.Polygon}
    (hY : Y ≠ Γ.polygonOf (Γ.σ h₀)) (hX : X ≠ Γ.polygonOf (Γ.σ h₀))
    (c : ι → Γ.projCorner K Y X) :
    ∑ i ∈ s, leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y X (c i) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) =
      leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ Y hY ≫ projCornerHom K Γ Y X (∑ i ∈ s, c i) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← leafSlideEndOpOf_zero K Γ h₀ hd]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
    rw [Finset.sum_empty, projCornerHom_zero, zero_comp, comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, leafSlideEndOpOf_add]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (zero_add 0) ?_
    rw [Finset.sum_insert ha, projCornerHom_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem endOp_U_sum_comm {ι : Type*} (s : Finset ι) (c₁ : ι → K)
    (c : ι → Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
    (hc : ∀ i ∈ s, leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) (c i) =
        c₁ i • leafSlidePivotHom K Γ h₀ hd) :
    leafSlideDiff K Γ h₀ hd ≫
      (fstLeafSlideW K Γ h₀ ≫
        projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) (∑ i ∈ s, c i) ≫
          inlLeafSlideW K Γ h₀) =
      ((∑ i ∈ s, c₁ i) • 𝟙 (projSummandObj K Γ (Γ.polygonOf (Γ.σ h₀)))) ≫
        leafSlideDiff K Γ h₀ hd := by
  rw [← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc,
    projCornerHom_sum K Γ _ _ s c, Preadditive.comp_sum,
    Finset.sum_congr rfl fun i hi ↦ hc i hi, ← Finset.sum_smul, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp, ← leafSlideDiff_def]

private theorem endOp_U_sum {ι : Type*} (s : Finset ι) (c₁ : ι → K)
    (c : ι → Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
    (hc : ∀ i : ι, leafSlidePivotHom K Γ h₀ hd ≫
      projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) (c i) =
        c₁ i • leafSlidePivotHom K Γ h₀ hd) :
    ∑ i ∈ s, leafSlideEndOpOf K Γ h₀ hd (c₁ i • 𝟙 _)
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) (c i) ≫
            inlLeafSlideW K Γ h₀)
        (by rw [← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc, hc i,
          Linear.smul_comp, Linear.smul_comp, Category.id_comp, ← leafSlideDiff_def]) =
      leafSlideEndOpOf K Γ h₀ hd ((∑ i ∈ s, c₁ i) • 𝟙 _)
        (fstLeafSlideW K Γ h₀ ≫
          projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf h₀) (∑ i ∈ s, c i) ≫
            inlLeafSlideW K Γ h₀)
        (endOp_U_sum_comm K Γ h₀ hd s c₁ c fun i _ ↦ hc i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← leafSlideEndOpOf_zero K Γ h₀ hd]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ ?_ ?_
    · rw [Finset.sum_empty, zero_smul]
    · rw [Finset.sum_empty, projCornerHom_zero, zero_comp, comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, leafSlideEndOpOf_add]
    refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ ?_ ?_
    · rw [Finset.sum_insert ha, add_smul]
    · rw [Finset.sum_insert ha, projCornerHom_add, Preadditive.add_comp, Preadditive.comp_add]

end EndOpSums

section Injectivity

variable (K : Type w) [Field K] {H : Type u} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀)

section PrunedHomHelpers

variable [Γ.IsNondegenerate] [(leafSlideConfig Γ h₀ hd).IsBrauerTree]
  [(leafSlideConfig Γ h₀ hd).IsNondegenerate]

private noncomputable def leafSlidePrunedToEndOpAlgHom :
    (leafSlideConfig Γ h₀ hd).BrauerAlgebra K →ₐ[K]
      (End (leafSlideTiltingObj K Γ h₀ hd))ᵐᵒᵖ :=
  (leafSlideToEndOpAlgHom K Γ h₀ hd).comp
    ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm.toAlgHom

omit [Γ.IsNondegenerate] [(leafSlideConfig Γ h₀ hd).IsBrauerTree] in
private theorem prunedHom_vertexIdem (X' : (leafSlideConfig Γ h₀ hd).Polygon) :
    leafSlidePrunedToEndOpAlgHom K Γ h₀ hd ((leafSlideConfig Γ h₀ hd).vertexIdem K X') =
      leafSlideEndOpIdemPolygon K Γ h₀ hd (leafSlidePolygonEquiv hd X') := by
  unfold leafSlidePrunedToEndOpAlgHom
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hsymm : ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm
      ((leafSlideConfig Γ h₀ hd).vertexIdem K X') =
      (leafSlideConfig Γ h₀ hd).fullVertexIdem K X' :=
    ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm_apply_eq.mpr
      ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv_fullVertexIdem K X').symm
  rw [hsymm, leafSlideToEndOpAlgHom_fullVertexIdem]

omit [Γ.IsNondegenerate] [(leafSlideConfig Γ h₀ hd).IsBrauerTree] in
private theorem prunedHom_polygonSpecialCycle (X' : (leafSlideConfig Γ h₀ hd).Polygon) :
    leafSlidePrunedToEndOpAlgHom K Γ h₀ hd
        ((leafSlideConfig Γ h₀ hd).polygonSpecialCycle K X') =
      leafSlideEndOpSpecialCycle K Γ h₀ hd (leafSlidePolygonEquiv hd X') := by
  obtain ⟨x₀, rfl⟩ := (leafSlideConfig Γ h₀ hd).exists_polygonOf_eq X'
  unfold leafSlidePrunedToEndOpAlgHom
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hsymm : ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm
      ((leafSlideConfig Γ h₀ hd).polygonSpecialCycle K
        ((leafSlideConfig Γ h₀ hd).polygonOf x₀)) =
      (leafSlideConfig Γ h₀ hd).mkQFullBrauerAlgebra K
        ((leafSlideConfig Γ h₀ hd).fullSpecialCycleElem K x₀) :=
    ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm_apply_eq.mpr
      ((leafSlideConfig Γ h₀ hd).fromFullBrauerAlgHom_mkQFullBrauerAlgebra_fullSpecialCycleElem K
        x₀).symm
  rw [hsymm, leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra,
    leafSlidePathToEndOpAlgHom_fullSpecialCycleElem, leafSlidePolygonEquiv_polygonOf]

omit [Γ.IsNondegenerate] [(leafSlideConfig Γ h₀ hd).IsBrauerTree] in
private theorem prunedHom_properOrbit (f : H) (m : ℕ) (hm_pos : 0 < m)
    (hm_lt : m < (leafSlideConfig Γ h₀ hd).specialCycleLength f) :
    leafSlidePrunedToEndOpAlgHom K Γ h₀ hd
        ((BasisIndex.properOrbit f m hm_pos hm_lt :
          (leafSlideConfig Γ h₀ hd).BasisIndex).toAlgebra K) =
      leafSlidePathToEndOpAlgHom K Γ h₀ hd
        (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath f m)) := by
  unfold leafSlidePrunedToEndOpAlgHom
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hsymm : ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm
      ((BasisIndex.properOrbit f m hm_pos hm_lt :
        (leafSlideConfig Γ h₀ hd).BasisIndex).toAlgebra K) =
      (leafSlideConfig Γ h₀ hd).mkQFullBrauerAlgebra K
        (ofPath ((leafSlideConfig Γ h₀ hd).fullOrbitTotalPath f m)) :=
    ((leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K).symm_apply_eq.mpr
      ((leafSlideConfig Γ h₀ hd).fromFullBrauerAlgHom_fullOrbit_of_lt K f hm_pos hm_lt).symm
  rw [hsymm, leafSlideToEndOpAlgHom_mkQFullBrauerAlgebra]

private theorem prunedHom_diag_basis_of_ne (X' : (leafSlideConfig Γ h₀ hd).Polygon)
    (hX : leafSlidePolygonEquiv hd X' ≠ Γ.polygonOf (Γ.σ h₀))
    (b : (leafSlideConfig Γ h₀ hd).BasisIndex)
    (hsrc : b.sourcePolygon = X') (htgt : b.targetPolygon = X') :
    ∃ c : Γ.projCorner K (leafSlidePolygonEquiv hd X') (leafSlidePolygonEquiv hd X'),
      (b = .specialCycle X' →
        Γ.coordLinear K (.specialCycle (leafSlidePolygonEquiv hd X')) c.val = 1) ∧
      (b ≠ .specialCycle X' →
        Γ.coordLinear K (.specialCycle (leafSlidePolygonEquiv hd X')) c.val = 0) ∧
      leafSlidePrunedToEndOpAlgHom K Γ h₀ hd (b.toAlgebra K) =
        leafSlideEndOpOf K Γ h₀ hd 0
          (πLeafSlideRest K Γ h₀ _ hX ≫ projCornerHom K Γ _ _ c ≫
            ιLeafSlideRest K Γ h₀ _ hX)
          (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) := by
  let Γ' := leafSlideConfig Γ h₀ hd
  let X := leafSlidePolygonEquiv hd X'
  cases b with
  | idem V' =>
    rw [BasisIndex.sourcePolygon_idem] at hsrc
    subst hsrc
    refine ⟨⟨Γ.vertexIdem K X, Γ.vertexIdem_mem_projCorner K X⟩,
      (fun h ↦ by cases h), fun _ ↦ ?_, ?_⟩
    · dsimp only
      rw [← BasisIndex.toAlgebra_idem]
      exact Γ.coordLinear_toAlgebra_of_ne K fun h ↦ by cases h
    · rw [BasisIndex.toAlgebra_idem, prunedHom_vertexIdem,
        leafSlideEndOpIdemPolygon_of_ne K Γ h₀ hd hX]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
      rw [projCornerHom_vertexIdem, Category.id_comp]
  | specialCycle V' =>
    rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
    subst hsrc
    refine ⟨specialCycleCorner K Γ h₀ hd X, fun _ ↦ ?_, fun hne ↦ absurd rfl hne, ?_⟩
    · rw [specialCycleCorner_coe]
      dsimp only
      rw [← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_self K (.specialCycle X)
    · rw [BasisIndex.toAlgebra_specialCycle, prunedHom_polygonSpecialCycle,
        leafSlideEndOpSpecialCycle_of_ne K Γ h₀ hd hX]
  | properOrbit f m hm_pos hm_lt =>
    rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
    rw [BasisIndex.targetPolygon_properOrbit] at htgt
    have hf_X : Γ.polygonOf f = leafSlidePolygonEquiv hd X' := by
      rw [← hsrc, leafSlidePolygonEquiv_polygonOf]
    have hf_fix : (Γ'.σ ^ m) f = f :=
      eq_self_of_isBrauerTree_polygonOf_pow_eq Γ' (htgt.trans hsrc.symm)
    obtain ⟨r, rfl⟩ := (Γ'.σ_pow_apply_eq_self_iff f m).mp hf_fix
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · rw [Nat.mul_zero] at hm_pos
        omega
      · exact hpos
    have hval_pos := Γ'.valency_pos (Γ'.s f)
    have hr_lt : r < Γ'.m (Γ'.s f) := by
      rw [Γ'.specialCycleLength_apply, Nat.mul_comm (Γ'.m (Γ'.s f))] at hm_lt
      exact (Nat.mul_lt_mul_left hval_pos).mp hm_lt
    have hf₁ : f ≠ Γ.σ h₀ := fun h ↦ hX (hf_X.symm.trans (congrArg Γ.polygonOf h))
    have hfp₁ : f ≠ Γ.partner (Γ.σ h₀) := fun h ↦
      hX (hf_X.symm.trans ((congrArg Γ.polygonOf h).trans (Γ.polygonOf_partner (Γ.σ h₀))))
    by_cases hsv : Γ.s f = Γ.s h₀
    · exfalso
      have hm1 : Γ'.m (Γ'.s f) = 1 := by
        rw [leafSlideConfig_m_s, leafSlideToVertex_of_ne Γ h₀ hf₁, hsv, hd.m_s_eq_one]
      omega
    · by_cases hsp : Γ.s f = Γ.s (Γ.partner h₀)
      · have hs' : Γ'.s f = Γ'.s (Γ.σ h₀) := by
          rw [s_leafSlideConfig_eq_iff, leafSlideToVertex_of_ne Γ h₀ hf₁,
            leafSlideToVertex_σ, hsp]
        have hval' : Γ'.valency (Γ'.s f) = Γ.valency (Γ.s (Γ.partner h₀)) + 1 := by
          rw [hs', valency_leafSlideConfig_s_σ hd]
        have hm_eq : Γ'.m (Γ'.s f) = Γ.m (Γ.s f) := by
          rw [leafSlideConfig_m_s, leafSlideToVertex_of_ne Γ h₀ hf₁]
        let kp := Γ.valency (Γ.s (Γ.partner h₀))
        have hkp_pos : 0 < kp := Γ.valency_pos _
        have hkp_eq : kp = Γ.valency (Γ.s f) := congrArg Γ.valency hsp.symm
        have hfix_f : (Γ.σ ^ kp) f = f := by
          rw [hkp_eq]
          exact Γ.σ_pow_valency_apply f
        let aF := orbitCorner K Γ h₀ hd (Γ.polygonOf f) (Γ.polygonOf f) f kp
          (congrArg Γ.polygonOf hfix_f.symm) rfl
        have hr_lt_Γ : r < Γ.m (Γ.s f) := hm_eq ▸ hr_lt
        have hlt_kr : kp * r < Γ.specialCycleLength f := by
          rw [Γ.specialCycleLength_apply, ← hkp_eq, Nat.mul_comm (Γ.m (Γ.s f))]
          exact (Nat.mul_lt_mul_left hkp_pos).mpr hr_lt_Γ
        have hc_val : aF.val ^ r =
            (BasisIndex.properOrbit f (kp * r) (Nat.mul_pos hkp_pos hr_pos)
              hlt_kr).toAlgebra K := by
          dsimp only [aF]
          rw [orbitCorner_coe]
          dsimp only
          have hnt_f : ¬ Γ.IsTruncated (Γ.s f) :=
            not_isTruncated_of_lt_specialCycleLength (Nat.mul_pos hkp_pos hr_pos) hlt_kr
          rw [← map_pow, ofPath_fullOrbitTotalPath_mul_self K Γ hfix_f r hr_pos,
            Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K f hnt_f (kp * r),
            BasisIndex.toAlgebra_properOrbit K f (kp * r) _ _ (ht := hnt_f)]
        have hc_mem : aF.val ^ r ∈ Γ.projCorner K X X := by
          dsimp only [X]
          rw [← hf_X]
          exact corner_pow_mem K Γ aF r hr_pos
        refine ⟨⟨aF.val ^ r, hc_mem⟩, (fun h ↦ by cases h), fun _ ↦ ?_, ?_⟩
        · dsimp only
          rw [hc_val]
          exact Γ.coordLinear_toAlgebra_of_ne K fun h ↦ by cases h
        · rw [prunedHom_properOrbit]
          have hfix' : (Γ'.σ ^ (kp + 1)) f = f := by
            have hp := Γ'.σ_pow_valency_apply f
            rwa [hval'] at hp
          have hpath_pow : (ofPath (Γ'.fullOrbitTotalPath f (Γ'.valency (Γ'.s f) * r)) :
              pathAlgebra K Γ'.FullQuiverVertex) =
              ofPath (Γ'.fullOrbitTotalPath f (kp + 1)) ^ r := by
            rw [hval']
            exact (ofPath_fullOrbitTotalPath_mul_self K Γ' hfix' r hr_pos).symm
          have hfU : Γ.polygonOf f ≠ Γ.polygonOf (Γ.σ h₀) := hf_X ▸ hX
          rw [hpath_pow, map_pow,
            leafSlidePathToEndOpAlgHom_fullOrbit_p_turn K Γ h₀ hd f hfU hsp,
            endOp_rest_pow K Γ h₀ hd hfU aF r hr_pos]
          refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ rfl ?_
          dsimp only [X] at hc_mem ⊢
          revert hX hc_mem
          rw [← hf_X]
          intro _ _
          rfl
      · have hlen_eq : Γ'.specialCycleLength f = Γ.specialCycleLength f := by
          rw [Γ'.specialCycleLength_apply, Γ.specialCycleLength_apply,
            valency_leafSlideConfig_s_of_ne_vp hd hsv hsp, leafSlideConfig_m_s,
            leafSlideToVertex_of_ne Γ h₀ hf₁]
        let m₀ := Γ'.valency (Γ'.s f) * r
        have hm₀_pos : 1 ≤ m₀ := by omega
        have hm₀_lt : m₀ < Γ.specialCycleLength f := hlen_eq ▸ hm_lt
        have havoid : ∀ j < m₀,
            (Γ'.σ ^ j) f ≠ Γ.σ h₀ ∧ (Γ'.σ ^ j) f ≠ Γ.partner (Γ.σ h₀) ∧
            (Γ'.σ ^ j) f ≠ Γ.σ.symm (Γ.partner h₀) ∧ (Γ'.σ ^ j) f ≠ h₀ := by
          intro j _
          rw [leafSlideConfig_σ, leafSlidePerm_pow_of_ne_vp hsv hsp j]
          have hsj : Γ.s ((Γ.σ ^ j) f) = Γ.s f := Γ.s_σ_pow j f
          refine ⟨fun h ↦ hsv (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀))),
            fun h ↦ hfp₁ (hd.eq_partner_σ_of_s_eq (hsj.symm.trans (congrArg Γ.s h))),
            fun h ↦ hsp (hsj.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ_symm _))),
            fun h ↦ hsv (hsj.symm.trans (congrArg Γ.s h))⟩
        have hfix_Γ : (Γ.σ ^ m₀) f = f := by
          have hp := hf_fix
          rwa [leafSlideConfig_σ, leafSlidePerm_pow_of_ne_vp hsv hsp m₀] at hp
        let c := orbitCorner K Γ h₀ hd X X f m₀ (by rw [hfix_Γ, hf_X]) hf_X.symm
        refine ⟨c, (fun h ↦ by cases h), fun _ ↦ ?_, ?_⟩
        · dsimp only [c]
          rw [orbitCorner_coe]
          dsimp only
          have hnt_f := not_isTruncated_of_lt_specialCycleLength hm_pos hm₀_lt
          rw [Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K f hnt_f m₀,
            ← BasisIndex.toAlgebra_properOrbit K f m₀ hm_pos hm₀_lt (ht := hnt_f)]
          exact Γ.coordLinear_toAlgebra_of_ne K fun h ↦ by cases h
        · rw [prunedHom_properOrbit]
          exact leafSlidePathToEndOpAlgHom_fullOrbit_of_avoid K Γ h₀ hd f m₀ hm₀_pos havoid
            (by rw [hfix_Γ, hf_X]) hf_X.symm hX hX

private theorem prunedHom_diag_basis_of_eq (X' : (leafSlideConfig Γ h₀ hd).Polygon)
    (hX : leafSlidePolygonEquiv hd X' = Γ.polygonOf (Γ.σ h₀))
    (b : (leafSlideConfig Γ h₀ hd).BasisIndex)
    (hsrc : b.sourcePolygon = X') (htgt : b.targetPolygon = X') :
    ∃ (c₁ : K) (c : Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀))
      (hc : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ _ _ c =
        c₁ • leafSlidePivotHom K Γ h₀ hd),
      (b = .specialCycle X' → Γ.coordLinear K (.specialCycle (Γ.polygonOf h₀)) c.val = 1) ∧
      (b ≠ .specialCycle X' → Γ.coordLinear K (.specialCycle (Γ.polygonOf h₀)) c.val = 0) ∧
      leafSlidePrunedToEndOpAlgHom K Γ h₀ hd (b.toAlgebra K) =
        leafSlideEndOpOf K Γ h₀ hd (c₁ • 𝟙 _)
          (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ c ≫ inlLeafSlideW K Γ h₀)
          (by rw [← Category.assoc, leafSlideDiff_fstLeafSlideW, ← Category.assoc, hc,
            Linear.smul_comp, Linear.smul_comp, Category.id_comp, ← leafSlideDiff_def]) := by
  let Γ' := leafSlideConfig Γ h₀ hd
  let W := Γ.polygonOf h₀
  cases b with
  | idem V' =>
    rw [BasisIndex.sourcePolygon_idem] at hsrc
    subst hsrc
    refine ⟨1, ⟨Γ.vertexIdem K W, Γ.vertexIdem_mem_projCorner K W⟩, ?_,
      (fun h ↦ by cases h), fun _ ↦ ?_, ?_⟩
    · rw [projCornerHom_vertexIdem, Category.comp_id, one_smul]
    · dsimp only
      rw [← BasisIndex.toAlgebra_idem]
      exact Γ.coordLinear_toAlgebra_of_ne K fun h ↦ by cases h
    · rw [BasisIndex.toAlgebra_idem, prunedHom_vertexIdem, hX,
        leafSlideEndOpIdemPolygon_of_eq]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (one_smul K _).symm ?_
      rw [projCornerHom_vertexIdem, Category.id_comp]
  | specialCycle V' =>
    rw [BasisIndex.sourcePolygon_specialCycle] at hsrc
    subst hsrc
    refine ⟨0, specialCycleCorner K Γ h₀ hd W, ?_, fun _ ↦ ?_,
      fun hne ↦ absurd rfl hne, ?_⟩
    · rw [pivotHom_comp_specialCycleCorner, zero_smul]
    · rw [specialCycleCorner_coe]
      dsimp only
      rw [← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_self K (.specialCycle W)
    · rw [BasisIndex.toAlgebra_specialCycle, prunedHom_polygonSpecialCycle, hX,
        leafSlideEndOpSpecialCycle_of_eq]
      exact leafSlideEndOpOf_congr K Γ h₀ hd _ _ (zero_smul K _).symm rfl
  | properOrbit f m hm_pos hm_lt =>
    rw [BasisIndex.sourcePolygon_properOrbit] at hsrc
    rw [BasisIndex.targetPolygon_properOrbit] at htgt
    have hf_U : Γ.polygonOf f = Γ.polygonOf (Γ.σ h₀) := by
      rw [← hX, ← hsrc, leafSlidePolygonEquiv_polygonOf]
    have hnt' := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
    have hf_eq : f = Γ.σ h₀ := by
      rcases hd.polygonOf_eq_polygonOf_σ_iff.mp hf_U with h | h
      · exact h
      · exact absurd (h ▸ isTruncated_leafSlideConfig_partner_σ hd) hnt'
    subst hf_eq
    have hf_fix : (Γ'.σ ^ m) (Γ.σ h₀) = Γ.σ h₀ :=
      eq_self_of_isBrauerTree_polygonOf_pow_eq Γ' (htgt.trans hsrc.symm)
    obtain ⟨r, rfl⟩ := (Γ'.σ_pow_apply_eq_self_iff (Γ.σ h₀) m).mp hf_fix
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · rw [Nat.mul_zero] at hm_pos
        omega
      · exact hpos
    let kp := Γ.valency (Γ.s (Γ.partner h₀))
    let hp0 := Γ.partner h₀
    have hkp_pos : 0 < kp := Γ.valency_pos _
    have hval' : Γ'.valency (Γ'.s (Γ.σ h₀)) = kp + 1 := valency_leafSlideConfig_s_σ hd
    have hm_eq : Γ'.m (Γ'.s (Γ.σ h₀)) = Γ.m (Γ.s hp0) := by
      rw [leafSlideConfig_m_s, leafSlideToVertex_σ]
    have hr_lt : r < Γ.m (Γ.s hp0) := by
      rw [Γ'.specialCycleLength_apply, hm_eq, hval', Nat.mul_comm (Γ.m (Γ.s hp0))] at hm_lt
      exact (Nat.mul_lt_mul_left (by omega : 0 < kp + 1)).mp hm_lt
    let aW := orbitCorner K Γ h₀ hd W W hp0 kp
      (by rw [Γ.σ_pow_valency_apply, Γ.polygonOf_partner]) (Γ.polygonOf_partner h₀).symm
    have haW_zero : leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ W W aW = 0 :=
      pivotHom_comp_orbitCorner_hp0_turn K Γ h₀ hd
    have hc_zero : leafSlidePivotHom K Γ h₀ hd ≫
        projCornerHom K Γ W W ⟨aW.val ^ r, corner_pow_mem K Γ aW r hr_pos⟩ =
        (0 : K) • leafSlidePivotHom K Γ h₀ hd := by
      rw [pivot_comp_corner_pow_eq_zero K Γ h₀ hd aW haW_zero r hr_pos, zero_smul]
    have hkp_hp0 : kp = Γ.valency (Γ.s hp0) := rfl
    have hlt_kr : kp * r < Γ.specialCycleLength hp0 := by
      rw [Γ.specialCycleLength_apply, ← hkp_hp0, Nat.mul_comm (Γ.m (Γ.s hp0))]
      exact (Nat.mul_lt_mul_left hkp_pos).mpr hr_lt
    have hc_val : aW.val ^ r =
        (BasisIndex.properOrbit hp0 (kp * r) (Nat.mul_pos hkp_pos hr_pos)
          hlt_kr).toAlgebra K := by
      dsimp only [aW]
      rw [orbitCorner_coe]
      dsimp only
      have hnt_hp0 : ¬ Γ.IsTruncated (Γ.s hp0) :=
        not_isTruncated_of_lt_specialCycleLength (Nat.mul_pos hkp_pos hr_pos) hlt_kr
      rw [← map_pow,
        ofPath_fullOrbitTotalPath_mul_self K Γ (Γ.σ_pow_valency_apply hp0) r hr_pos,
        Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated K hp0 hnt_hp0 (kp * r),
        BasisIndex.toAlgebra_properOrbit K hp0 (kp * r) _ _ (ht := hnt_hp0)]
    refine ⟨0, ⟨aW.val ^ r, corner_pow_mem K Γ aW r hr_pos⟩, hc_zero,
      (fun h ↦ by cases h), fun _ ↦ ?_, ?_⟩
    · dsimp only
      rw [hc_val]
      exact Γ.coordLinear_toAlgebra_of_ne K fun h ↦ by cases h
    · rw [prunedHom_properOrbit]
      have hfix' : (Γ'.σ ^ (kp + 1)) (Γ.σ h₀) = Γ.σ h₀ := by
        have hp := Γ'.σ_pow_valency_apply (Γ.σ h₀)
        rwa [hval'] at hp
      have hpath_pow : (ofPath (Γ'.fullOrbitTotalPath (Γ.σ h₀)
          (Γ'.valency (Γ'.s (Γ.σ h₀)) * r)) : pathAlgebra K Γ'.FullQuiverVertex) =
          ofPath (Γ'.fullOrbitTotalPath (Γ.σ h₀) (kp + 1)) ^ r := by
        rw [hval']
        exact (ofPath_fullOrbitTotalPath_mul_self K Γ' hfix' r hr_pos).symm
      rw [hpath_pow, map_pow, leafSlidePathToEndOpAlgHom_fullOrbit_σ_turn K Γ h₀ hd,
        endOp_W_pow K Γ h₀ hd aW haW_zero r hr_pos]
      exact leafSlideEndOpOf_congr K Γ h₀ hd _ _ (zero_smul K _).symm rfl

private theorem coordLinear_specialCycle_eq_zero_of_prunedHom_eq_zero
    {z : (leafSlideConfig Γ h₀ hd).BrauerAlgebra K}
    (hz : leafSlidePrunedToEndOpAlgHom K Γ h₀ hd z = 0)
    (X' : (leafSlideConfig Γ h₀ hd).Polygon) :
    (leafSlideConfig Γ h₀ hd).coordLinear K (.specialCycle X') z = 0 := by
  classical
  let Γ' := leafSlideConfig Γ h₀ hd
  let w := Γ'.vertexIdem K X' * z * Γ'.vertexIdem K X'
  have hw_map : leafSlidePrunedToEndOpAlgHom K Γ h₀ hd w = 0 := by
    dsimp only [w]
    rw [map_mul, map_mul, hz, mul_zero, zero_mul]
  have hw_mem : w ∈ Γ'.projCorner K X' X' := by
    rw [Γ'.mem_projCorner_iff K X' X']
    dsimp only [w]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, Γ'.vertexIdem_mul_self K X']
    · rw [mul_assoc, Γ'.vertexIdem_mul_self K X']
  have hw_coord : Γ'.coordLinear K (.specialCycle X') w =
      Γ'.coordLinear K (.specialCycle X') z := by
    dsimp only [w]
    conv_lhs => rw [← Γ'.sum_coordLinear_smul_toAlgebra K z]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single (.specialCycle X')]
    · rw [mul_smul_comm, smul_mul_assoc, map_smul, Γ'.vertexIdem_mul_toAlgebra K,
        BasisIndex.targetPolygon_specialCycle, ite_eq_left rfl, Γ'.toAlgebra_mul_vertexIdem K,
        BasisIndex.sourcePolygon_specialCycle, ite_eq_left rfl,
        Γ'.coordLinear_toAlgebra_self K, smul_eq_mul, mul_one]
    · intro b _ hb_ne
      rw [mul_smul_comm, smul_mul_assoc, map_smul, Γ'.vertexIdem_mul_toAlgebra K]
      by_cases ht : X' = b.targetPolygon
      · rw [ite_eq_left ht, Γ'.toAlgebra_mul_vertexIdem K]
        by_cases hs : X' = b.sourcePolygon
        · rw [ite_eq_left hs, Γ'.coordLinear_toAlgebra_of_ne K (Ne.symm hb_ne), smul_zero]
        · rw [ite_eq_right hs, map_zero, smul_zero]
      · rw [ite_eq_right ht, zero_mul, map_zero, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [← hw_coord]
  let S := Finset.univ.filter (fun b : Γ'.BasisIndex ↦
    b.sourcePolygon = X' ∧ b.targetPolygon = X')
  have hw_sum : ∑ b : S, Γ'.coordLinear K b.val w • b.val.toAlgebra K = w :=
    (Finset.sum_coe_sort S (fun b ↦ Γ'.coordLinear K b w • b.toAlgebra K)).trans
      (sum_filter_corner K Γ' X' X' hw_mem)
  have hcyc_mem : (BasisIndex.specialCycle X' : Γ'.BasisIndex) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  by_cases hX : leafSlidePolygonEquiv hd X' = Γ.polygonOf (Γ.σ h₀)
  · choose c₁ c hc hcyc_eq hcyc_ne hmap_b using fun b : S ↦
      prunedHom_diag_basis_of_eq K Γ h₀ hd X' hX b.val (Finset.mem_filter.mp b.property).2.1
        (Finset.mem_filter.mp b.property).2.2
    let c₁' : S → K := fun b ↦ Γ'.coordLinear K b.val w * c₁ b
    let c' : S → Γ.projCorner K (Γ.polygonOf h₀) (Γ.polygonOf h₀) :=
      fun b ↦ Γ'.coordLinear K b.val w • c b
    have hc' : ∀ b : S, leafSlidePivotHom K Γ h₀ hd ≫ projCornerHom K Γ _ _ (c' b) =
        c₁' b • leafSlidePivotHom K Γ h₀ hd := fun b ↦ by
      dsimp only [c', c₁']
      rw [projCornerHom_smul, Linear.comp_smul, hc b, mul_smul]
    have hsum_zero : leafSlideEndOpOf K Γ h₀ hd ((∑ b : S, c₁' b) • 𝟙 _)
        (fstLeafSlideW K Γ h₀ ≫ projCornerHom K Γ _ _ (∑ b : S, c' b) ≫
          inlLeafSlideW K Γ h₀)
        (endOp_U_sum_comm K Γ h₀ hd Finset.univ c₁' c' fun b _ ↦ hc' b) = 0 := by
      rw [← endOp_U_sum K Γ h₀ hd Finset.univ c₁' c' hc', ← hw_map, ← hw_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hmap_b b, leafSlideEndOpOf_smul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ ?_ ?_
      · rw [smul_smul]
      · dsimp only [c']
        rw [projCornerHom_smul, Linear.smul_comp, Linear.comp_smul]
    obtain ⟨h_hom, hh₁, hh₀⟩ := (leafSlideEndOpOf_eq_zero_iff K Γ h₀ hd _ _ _).mp hsum_zero
    obtain ⟨q, hq⟩ := exists_projCornerHom K Γ (Γ.polygonOf h₀) (Γ.polygonOf (Γ.σ h₀))
      (inlLeafSlideW K Γ h₀ ≫ h_hom)
    have hmul_left : (∑ b : S, c₁' b) • Γ.vertexIdem K (Γ.polygonOf (Γ.σ h₀)) =
        Γ.arrowElem K h₀ hd.not_isTruncated_s * q.val := by
      rw [leafSlideDiff_def, Category.assoc, hq, leafSlidePivotHom_def, projCornerHom_comp,
        ← projCornerHom_vertexIdem K Γ (Γ.polygonOf (Γ.σ h₀)), ← projCornerHom_smul] at hh₁
      exact congrArg Subtype.val (projCornerHom_injective K Γ _ _ hh₁)
    have hC₁_zero : ∑ b : S, c₁' b = 0 := by
      have haug := congrArg (Γ.augAlgHom K (Γ.polygonOf (Γ.σ h₀))) hmul_left
      rw [map_smul, Γ.augAlgHom_vertexIdem_self K, smul_eq_mul, mul_one, map_mul,
        ← Γ.orbitElem_one K h₀ hd.not_isTruncated_s,
        Γ.augAlgHom_orbitElem_of_pos K _ h₀ hd.not_isTruncated_s Nat.zero_lt_one,
        zero_mul] at haug
      exact haug
    rw [hC₁_zero, zero_smul] at hmul_left
    let aW := ∑ b : S, c' b
    have haW_eq : aW.val = q.val * Γ.arrowElem K h₀ hd.not_isTruncated_s := by
      have hcomp := congrArg (fun φ ↦ inlLeafSlideW K Γ h₀ ≫ φ ≫ fstLeafSlideW K Γ h₀) hh₀
      simp only [Category.assoc] at hcomp
      rw [inlLeafSlideW_fstLeafSlideW, Category.comp_id, ← Category.assoc (inlLeafSlideW K Γ h₀),
        inlLeafSlideW_fstLeafSlideW, Category.id_comp, leafSlideDiff_def] at hcomp
      simp only [Category.assoc] at hcomp
      rw [inlLeafSlideW_fstLeafSlideW, Category.comp_id, ← Category.assoc, hq,
        leafSlidePivotHom_def, projCornerHom_comp] at hcomp
      exact congrArg Subtype.val (projCornerHom_injective K Γ _ _ hcomp)
    have hfrob_zero : Γ.frobeniusForm K aW.val = 0 := by
      rw [haW_eq, Γ.frobeniusForm_mul_comm K, ← hmul_left, map_zero]
    have hfrob_eq : Γ.frobeniusForm K aW.val =
        Γ.coordLinear K (.specialCycle (Γ.polygonOf h₀)) aW.val := by
      rw [Γ.frobeniusForm_def K, LinearMap.sum_apply, Finset.sum_eq_single (Γ.polygonOf h₀)]
      · intro V _ hVW
        exact (Γ.mem_projCorner_iff_coordLinear K _ _).mp aW.property (.specialCycle V)
          (Or.inl hVW)
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    have haW_coord : Γ.coordLinear K (.specialCycle (Γ.polygonOf h₀)) aW.val =
        Γ'.coordLinear K (.specialCycle X') w := by
      dsimp only [aW, c']
      rw [Submodule.coe_sum, map_sum,
        Finset.sum_eq_single ⟨.specialCycle X', hcyc_mem⟩]
      · rw [Submodule.coe_smul, map_smul, hcyc_eq ⟨.specialCycle X', hcyc_mem⟩ rfl,
          smul_eq_mul, mul_one]
      · intro b _ hb_ne
        have hb_ne' : b.val ≠ .specialCycle X' := fun h ↦ hb_ne (Subtype.ext h)
        rw [Submodule.coe_smul, map_smul, hcyc_ne b hb_ne', smul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    rw [← haW_coord, ← hfrob_eq, hfrob_zero]
  · let X := leafSlidePolygonEquiv hd X'
    choose c hcyc_eq hcyc_ne hmap_b using fun b : S ↦
      prunedHom_diag_basis_of_ne K Γ h₀ hd X' hX b.val (Finset.mem_filter.mp b.property).2.1
        (Finset.mem_filter.mp b.property).2.2
    let c' : S → Γ.projCorner K X X := fun b ↦ Γ'.coordLinear K b.val w • c b
    have hsum_zero : leafSlideEndOpOf K Γ h₀ hd 0
        (πLeafSlideRest K Γ h₀ X hX ≫ projCornerHom K Γ X X (∑ b : S, c' b) ≫
          ιLeafSlideRest K Γ h₀ X hX)
        (by rw [zero_comp, ← Category.assoc, leafSlideDiff_πLeafSlideRest, zero_comp]) = 0 := by
      rw [← endOp_rest_sum K Γ h₀ hd Finset.univ hX hX c', ← hw_map, ← hw_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hmap_b b, leafSlideEndOpOf_smul]
      refine leafSlideEndOpOf_congr K Γ h₀ hd _ _ (smul_zero _).symm ?_
      dsimp only [c']
      rw [projCornerHom_smul, Linear.smul_comp, Linear.comp_smul]
    obtain ⟨h_hom, _, hh₀⟩ := (leafSlideEndOpOf_eq_zero_iff K Γ h₀ hd _ _ _).mp hsum_zero
    have hcomp := congrArg (fun φ ↦ ιLeafSlideRest K Γ h₀ X hX ≫ φ ≫
      πLeafSlideRest K Γ h₀ X hX) hh₀
    simp only [Category.assoc] at hcomp
    rw [← Category.assoc (ιLeafSlideRest K Γ h₀ X hX), ιLeafSlideRest_πLeafSlideRest_self,
      Category.id_comp, Category.comp_id, leafSlideDiff_πLeafSlideRest, comp_zero,
      comp_zero] at hcomp
    have haX_zero : ∑ b : S, c' b = 0 :=
      projCornerHom_injective K Γ X X (hcomp.trans (projCornerHom_zero K Γ X X).symm)
    have haX_coord : Γ.coordLinear K (.specialCycle X) (∑ b : S, c' b).val =
        Γ'.coordLinear K (.specialCycle X') w := by
      dsimp only [c']
      rw [Submodule.coe_sum, map_sum,
        Finset.sum_eq_single ⟨.specialCycle X', hcyc_mem⟩]
      · rw [Submodule.coe_smul, map_smul, hcyc_eq ⟨.specialCycle X', hcyc_mem⟩ rfl,
          smul_eq_mul, mul_one]
      · intro b _ hb_ne
        have hb_ne' : b.val ≠ .specialCycle X' := fun h ↦ hb_ne (Subtype.ext h)
        rw [Submodule.coe_smul, map_smul, hcyc_ne b hb_ne', smul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    rw [← haX_coord, haX_zero, Submodule.coe_zero, map_zero]

end PrunedHomHelpers

/-- Injectivity of `leafSlideToEndOpAlgHom : Γ'.FullBrauerAlgebra K →ₐ[K] (End T)ᵐᵒᵖ`. -/
theorem leafSlideToEndOpAlgHom_injective :
    Function.Injective (leafSlideToEndOpAlgHom K Γ h₀ hd) := by
  classical
  let _ : Γ.IsNondegenerate := hd.isNondegenerate
  let _ : (leafSlideConfig Γ h₀ hd).IsBrauerTree := hd.isBrauerTree_leafSlideConfig
  let _ : (leafSlideConfig Γ h₀ hd).IsNondegenerate := hd.isNondegenerate_leafSlideConfig
  have hpruned_inj : Function.Injective (leafSlidePrunedToEndOpAlgHom K Γ h₀ hd) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← (leafSlideConfig Γ h₀ hd).sum_frobeniusForm_dual_mul_smul_toAlgebra K x]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hyx : leafSlidePrunedToEndOpAlgHom K Γ h₀ hd (b.dual.toAlgebra K * x) = 0 := by
      rw [map_mul, hx, mul_zero]
    have hfrob : (leafSlideConfig Γ h₀ hd).frobeniusForm K (b.dual.toAlgebra K * x) = 0 := by
      rw [(leafSlideConfig Γ h₀ hd).frobeniusForm_def K, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun X' _ ↦
        coordLinear_specialCycle_eq_zero_of_prunedHom_eq_zero K Γ h₀ hd hyx X'
    rw [hfrob, zero_smul]
  intro u v huv
  let eqv := (leafSlideConfig Γ h₀ hd).fullBrauerAlgEquiv K
  have huv' : leafSlidePrunedToEndOpAlgHom K Γ h₀ hd (eqv u) =
      leafSlidePrunedToEndOpAlgHom K Γ h₀ hd (eqv v) := by
    unfold leafSlidePrunedToEndOpAlgHom
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      eqv.symm_apply_apply, eqv.symm_apply_apply]
    exact huv
  exact eqv.injective (hpruned_inj huv')

end Injectivity

end PaperLib.BrauerTreeDerived
