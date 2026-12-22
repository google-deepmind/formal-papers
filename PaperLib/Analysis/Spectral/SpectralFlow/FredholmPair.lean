/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.SpectralFlow.SymplecticGrassmannian
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.SmallPerturbation

/-!
# Fredholm Pairs and the Fredholm Lagrangian Grassmannian

This module develops Fredholm pairs `(L₀, L)` of subspaces of a real normed space, the Fredholm
Lagrangian Grassmannian `FredholmLagrangianGrassmannian ω L₀`, the graph-chart Fredholm
criterion, openness of `FredholmLagrangianGrassmannian ω L₀` in
`HilbertableLagrangianGrassmannian ω`, and existence of a Lagrangian complement simultaneously
complementary to both members of a Fredholm pair.

## Main declarations

* `Submodule.IsFredholmPair`, `Submodule.isFredholmPair_def`, `Submodule.IsFredholmPair.symm`,
  `Submodule.IsFredholmPair.of_isCompl`, `Submodule.IsFredholmPair.map_equiv`:
  Fredholm pairs of subspaces of a real normed space.
* `SpectralFlow.FredholmLagrangianGrassmannian`,
  `SpectralFlow.FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm`,
  `SpectralFlow.FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian`,
  `SpectralFlow.FredholmLagrangianGrassmannian.isOpen_fredholmLagrangianGrassmannian`:
  Fredholm Lagrangian Grassmannian, graph-chart Fredholm criterion, common complementary
  Lagrangians, and openness.

## References

* Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in
  a Symplectic Reduction*, arXiv:2410.06930 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open SpectralFlow

universe u v

private theorem eq_orthogonal_of_isLagrangian {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

private theorem isLagrangian_iff_eq_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} :
    ω.IsLagrangian L ↔ ω.orthogonal L = L :=
  ⟨eq_orthogonal_of_isLagrangian, fun h ↦ TauCeti.SymplecticForm.isLagrangian_iff.mpr
    ⟨TauCeti.SymplecticForm.isIsotropic_iff_le.mpr h.symm.le,
     TauCeti.SymplecticForm.isCoisotropic_iff_le.mpr h.le⟩⟩

private noncomputable abbrev hasOrthProjOfClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Submodule ℝ H} (hK : IsClosed (K : Set H)) :
    K.HasOrthogonalProjection :=
  let _ : CompleteSpace K := hK.completeSpace_coe
  inferInstance

private theorem isCompl_map_clm_iff {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) (U V : Submodule ℝ A) :
    IsCompl (U.map (e : A →ₗ[ℝ] B)) (V.map (e : A →ₗ[ℝ] B)) ↔ IsCompl U V := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.isCompl_map e.toLinearEquiv h⟩
  have h1 := Submodule.isCompl_map e.symm.toLinearEquiv h
  have hu : (U.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = U := by ext x; simp
  have hv : (V.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = V := by ext x; simp
  change IsCompl ((U.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A))
    ((V.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A)) at h1
  rwa [hu, hv] at h1


namespace Submodule

section FredholmPair
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pair `(L₀, L)` of submodules of a real normed space `E` is a *Fredholm pair* if
`L₀ ⊓ L` is finite-dimensional and `L₀ ⊔ L` is closed and finite-codimensional in `E`. -/
@[expose] def IsFredholmPair (L₀ L : Submodule ℝ E) : Prop :=
  FiniteDimensional ℝ ↥(L₀ ⊓ L) ∧ IsClosed ((L₀ ⊔ L : Submodule ℝ E) : Set E) ∧ (L₀ ⊔ L).CoFG

/-- Definitional unfolding of `Submodule.IsFredholmPair`. -/
theorem isFredholmPair_def (L₀ L : Submodule ℝ E) :
    IsFredholmPair L₀ L ↔
      FiniteDimensional ℝ ↥(L₀ ⊓ L) ∧ IsClosed ((L₀ ⊔ L : Submodule ℝ E) : Set E) ∧ (L₀ ⊔ L).CoFG :=
  Iff.rfl

/-- Symmetry of the Fredholm-pair relation. -/
theorem IsFredholmPair.symm {L₀ L : Submodule ℝ E} (h : IsFredholmPair L₀ L) :
    IsFredholmPair L L₀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inf_comm]; exact h.1
  · rw [sup_comm]; exact h.2.1
  · rw [sup_comm]; exact h.2.2

/-- Complementary subspaces always form a Fredholm pair. -/
theorem IsFredholmPair.of_isCompl {L₀ L : Submodule ℝ E} (h : IsCompl L₀ L) :
    IsFredholmPair L₀ L := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.inf_eq_bot]; infer_instance
  · rw [h.sup_eq_top]; exact isClosed_univ
  · rw [h.sup_eq_top]; exact Submodule.CoFG.top

/-- Transport of `Submodule.IsFredholmPair` along a continuous linear equivalence. -/
theorem IsFredholmPair.map_equiv {L₀ L : Submodule ℝ E} (h : IsFredholmPair L₀ L)
    (e : E ≃L[ℝ] F) :
    IsFredholmPair (L₀.map (e : E →ₗ[ℝ] F)) (L.map (e : E →ₗ[ℝ] F)) := by
  have hinf : (L₀.map (e : E →ₗ[ℝ] F)) ⊓ (L.map (e : E →ₗ[ℝ] F)) =
      (L₀ ⊓ L).map (e : E →ₗ[ℝ] F) := (Submodule.map_inf _ e.injective).symm
  have hsup : (L₀.map (e : E →ₗ[ℝ] F)) ⊔ (L.map (e : E →ₗ[ℝ] F)) =
      (L₀ ⊔ L).map (e : E →ₗ[ℝ] F) := (Submodule.map_sup _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · have : FiniteDimensional ℝ ↥(L₀ ⊓ L) := h.1
    rw [hinf]; exact (e.toLinearEquiv.submoduleMap (L₀ ⊓ L)).finiteDimensional
  · rw [hsup, Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr h.2.1
  · rw [hsup]; have : (L₀ ⊔ L).CoFG := h.2.2
    exact (Submodule.Quotient.equiv (L₀ ⊔ L) _ e.toLinearEquiv rfl).finiteDimensional

end FredholmPair
end Submodule

namespace SpectralFlow

/-- The Fredholm Lagrangian Grassmannian relative to a reference Lagrangian `L₀`:
the subtype of `L ∈ HilbertableLagrangianGrassmannian ω` forming a Fredholm pair with `L₀`. -/
abbrev FredholmLagrangianGrassmannian {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E)
    (L₀ : HilbertableLagrangianGrassmannian ω) : Type u :=
  {L : HilbertableLagrangianGrassmannian ω // Submodule.IsFredholmPair L₀.val L.val}

namespace FredholmLagrangianGrassmannian

section Basic
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ω : ContinuousSymplecticForm E} {L₀ : HilbertableLagrangianGrassmannian ω}

/-- Extensionality for `FredholmLagrangianGrassmannian`. -/
@[ext] theorem ext {L₁ L₂ : FredholmLagrangianGrassmannian ω L₀} (h : L₁.val = L₂.val) : L₁ = L₂ :=
  Subtype.ext h

/-- Subspace topology on `FredholmLagrangianGrassmannian` inherited from
`HilbertableLagrangianGrassmannian`. -/
instance instTopologicalSpace [IsHilbertable ℝ E] :
    TopologicalSpace (FredholmLagrangianGrassmannian ω L₀) :=
  instTopologicalSpaceSubtype

end Basic

section ChartCriterion
open scoped InnerProductSpace
open ContinuousLinearMap
open HilbertableLagrangianGrassmannian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsHilbertable ℝ E] {ω : ContinuousSymplecticForm E}

private theorem isFredholm_of_banach_parts {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [IsHilbertable ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (T : A →L[ℝ] B) (hker : FiniteDimensional ℝ T.ker)
    (hclosed : IsClosed (T.range : Set B)) (hcofg : T.range.CoFG) : T.IsFredholm := by
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have hstrict : Topology.IsStrictMap T := by
    have h1 : (T : A → B) = Subtype.val ∘ T.rangeRestrict := rfl
    rw [h1, ← Topology.IsEmbedding.subtypeVal.isStrictMap_iff]
    exact (T.rangeRestrict.isOpenMap T.surjective_rangeRestrict).isStrictMap
      T.rangeRestrict.continuous
  have hcomp_ker : T.ker.ClosedComplemented := by
    let e := IsHilbertable.modelEquiv ℝ A
    let K' := T.ker.map (e : A →ₗ[ℝ] HilbertableModel ℝ A)
    have hK'_cl : IsClosed (K' : Set (HilbertableModel ℝ A)) := by
      rw [Submodule.map_coe]
      exact e.toHomeomorph.isClosed_image.mpr (Submodule.isClosed_of_finiteDimensional T.ker)
    have : K'.HasOrthogonalProjection := hasOrthProjOfClosed hK'_cl
    have hmap : (K'.orthogonal.comap (e : A →ₗ[ℝ] HilbertableModel ℝ A)).map
        (e : A →ₗ[ℝ] HilbertableModel ℝ A) = K'.orthogonal :=
      Submodule.map_comap_eq_of_surjective e.surjective _
    have hq_cl : IsClosed ((K'.orthogonal.comap (e : A →ₗ[ℝ] HilbertableModel ℝ A)) : Set A) :=
      K'.isClosed_orthogonal.preimage e.continuous
    refine Submodule.ClosedComplemented.of_isCompl_isClosed ?_
      (Submodule.isClosed_of_finiteDimensional T.ker) hq_cl
    have hc := K'.isCompl_orthogonal; rw [← hmap] at hc
    exact (isCompl_map_clm_iff e T.ker _).mp hc
  exact ⟨hstrict, hclosed, hker, hcofg, hcomp_ker⟩

/-- **Fredholm Pair Chart Criterion**: in a chart `(L₀, L₁)`, `(L₀, L)` is a Fredholm pair iff
the symmetric graph bilinear form `graphBilinForm L₀ L₁ L` is Fredholm. -/
theorem isFredholmPair_iff_isFredholm_graphBilinForm
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀ : IsCompl L₀.val L₁.val) (hL : IsCompl L.val L₁.val) :
    Submodule.IsFredholmPair L₀.val L.val ↔ (graphBilinForm L₀ L₁ L).IsFredholm := by
  have : CompleteSpace L₀.val := L₀.instIsClosedVal.completeSpace_coe
  have : CompleteSpace L₁.val := L₁.instIsClosedVal.completeSpace_coe
  have : IsClosed (L₀.val : Set E) := L₀.instIsClosedVal
  obtain ⟨ePair, hePair⟩ := isInvertible_pairingCLM hL₀
  have hform_eq : graphBilinForm L₀ L₁ L =
      (ePair : L₁.val →L[ℝ] StrongDual ℝ L₀.val) ∘L graphOp L₀ L₁ L := by
    ext u v; rw [comp_apply, graphBilinForm_apply]
    exact (DFunLike.congr_fun (DFunLike.congr_fun hePair (graphOp L₀ L₁ L u)) v).symm
  rw [hform_eq, isFredholm_equiv_comp]
  let T := graphOp L₀ L₁ L
  have hker_equiv : T.ker ≃ₗ[ℝ] ↥(L₀.val ⊓ L.val) :=
    { toFun := fun u ↦ ⟨(u.val : E), ⟨u.val.property, by
        rw [← graphSubmodule_graphOp_eq hL₀ hL]
        have hTu : (T u.val : E) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
        exact ⟨u.val, by change (u.val : E) + (T u.val : E) = (u.val : E); rw [hTu, add_zero]⟩⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, LinearMap.mem_ker.mpr <| Subtype.ext <| by
        have hxG : x.val ∈ CodimGrassmannian.graphSubmodule T := by
          rw [graphSubmodule_graphOp_eq hL₀ hL]; exact x.property.2
        obtain ⟨u, hu⟩ := hxG
        have hu' : (u : E) + (T u : E) = x.val := hu
        have hTu0 : (T u : E) = 0 := hL₀.disjoint.le_bot
          ⟨by
            have hsub : (T u : E) = x.val - (u : E) := eq_sub_of_add_eq' hu'
            rw [hsub]; exact L₀.val.sub_mem x.property.1 u.property, (T u).property⟩
        have hu_eq : u = ⟨x.val, x.property.1⟩ := Subtype.ext (by rw [← hu', hTu0, add_zero])
        rw [← hu_eq]; exact hTu0⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let φ : (L₀.val × L₁.val) ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective
    (L₀.val.subtypeL.coprod L₁.val.subtypeL)
    (LinearMap.ker_eq_bot.mpr (L₀.val.prodEquivOfIsCompl L₁.val hL₀).bijective.1)
    (LinearMap.range_eq_top.mpr (L₀.val.prodEquivOfIsCompl L₁.val hL₀).bijective.2)
  have hsup_eq : (L₀.val ⊔ L.val) =
      ((⊤ : Submodule ℝ L₀.val).prod T.range).map (φ : L₀.val × L₁.val →ₗ[ℝ] E) := by
    rw [← graphSubmodule_graphOp_eq hL₀ hL]
    ext x; simp only [Submodule.mem_sup, CodimGrassmannian.mem_graphSubmodule_iff,
      Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, _, ⟨u, rfl⟩, rfl⟩
      refine ⟨(⟨a, ha⟩ + u, T u), ⟨u, rfl⟩, ?_⟩
      change (a + (u : E)) + (T u : E) = a + ((u : E) + (T u : E)); abel
    · rintro ⟨⟨v, w⟩, ⟨u, rfl⟩, rfl⟩
      refine ⟨(v - u : E), L₀.val.sub_mem v.property u.property, (u : E) + (T u : E), ⟨u, rfl⟩, ?_⟩
      change (v.val - u.val) + (u.val + (T u : E)) = v.val + (T u : E); abel
  have hclosed_iff : IsClosed ((L₀.val ⊔ L.val : Submodule ℝ E) : Set E) ↔
      IsClosed (T.range : Set L₁.val) := by
    rw [hsup_eq, Submodule.map_coe]
    change
      IsClosed
        (φ.toHomeomorph '' ((⊤ : Submodule ℝ L₀.val).prod T.range : Set (L₀.val × L₁.val))) ↔ _
    rw [φ.toHomeomorph.isClosed_image, Submodule.prod_coe]
    exact ⟨fun h ↦ by
      have : (T.range : Set L₁.val) = (fun w : L₁.val ↦ ((0 : L₀.val), w)) ⁻¹'
          ((Set.univ : Set L₀.val) ×ˢ (T.range : Set L₁.val)) := by ext w; simp
      rw [this]; exact h.preimage (by fun_prop),
     fun h ↦ isClosed_univ.prod h⟩
  have hcofg_iff : (L₀.val ⊔ L.val).CoFG ↔ T.range.CoFG := by
    rw [hsup_eq]
    have hq1 := Submodule.Quotient.equiv ((⊤ : Submodule ℝ L₀.val).prod T.range)
      (((⊤ : Submodule ℝ L₀.val).prod T.range).map (φ : L₀.val × L₁.val →ₗ[ℝ] E))
      φ.toLinearEquiv rfl
    have hq2 : (L₁.val ⧸ T.range) ≃ₗ[ℝ]
        ((L₀.val × L₁.val) ⧸ ((⊤ : Submodule ℝ L₀.val).prod T.range)) :=
      { toFun := Submodule.liftQ T.range
          ((Submodule.mkQ _).comp (LinearMap.inr ℝ L₀.val L₁.val)) fun w hw ↦
            (Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.mem_prod.mpr ⟨Submodule.mem_top, by simpa using hw⟩)
        invFun := Submodule.liftQ ((⊤ : Submodule ℝ L₀.val).prod T.range)
          ((Submodule.mkQ _).comp (LinearMap.snd ℝ L₀.val L₁.val)) fun p hp ↦
            (Submodule.Quotient.mk_eq_zero _).mpr hp.2
        left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
        right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun ⟨u, w⟩ ↦ by
          change Submodule.Quotient.mk ((0 : L₀.val), w) = Submodule.Quotient.mk (u, w)
          rw [Submodule.Quotient.eq]
          exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, by simp [T.range.zero_mem]⟩
        map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂
        map_smul' := fun c q ↦ map_smul _ c q }
    exact ⟨fun h ↦ let _ := h; (hq2.trans hq1).symm.finiteDimensional,
      fun h ↦ let _ := h; (hq2.trans hq1).finiteDimensional⟩
  refine ⟨fun ⟨hker, hcl, hcofg⟩ ↦ ?_, fun hF ↦ ?_⟩
  · have : FiniteDimensional ℝ ↥(L₀.val ⊓ L.val) := hker
    exact isFredholm_of_banach_parts T
      hker_equiv.symm.finiteDimensional (hclosed_iff.mp hcl) (hcofg_iff.mp hcofg)
  · have : FiniteDimensional ℝ T.ker := hF.finite_ker
    exact ⟨hker_equiv.finiteDimensional, hclosed_iff.mpr hF.isClosed_range,
      hcofg_iff.mpr hF.finite_coker⟩

end ChartCriterion


section CommonComplement
open scoped InnerProductSpace
open ContinuousLinearMap
open HilbertableLagrangianGrassmannian

private theorem exists_common_isCompl_lagrangian_stdJ
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ω : ContinuousSymplecticForm H) (J : H ≃L[ℝ] H)
    (hJJ : ∀ x : H, J (J x) = -x) (hJadj : (J : H →L[ℝ] H).adjoint = -(J : H →L[ℝ] H))
    (hωJ : ∀ x y : H, ω x y = ⟪J x, y⟫_ℝ)
    {L₀ L : HilbertableLagrangianGrassmannian ω}
    (hfin : FiniteDimensional ℝ ↥(L₀.val ⊓ L.val))
    (hcl : IsClosed ((L₀.val ⊔ L.val : Submodule ℝ H) : Set H)) :
    ∃ L₁ : HilbertableLagrangianGrassmannian ω, IsCompl L₀.val L₁.val ∧ IsCompl L.val L₁.val := by
  have hL₀_orth : ω.toSymplecticForm.orthogonal L₀.val = L₀.val :=
    eq_orthogonal_of_isLagrangian L₀.property
  have hL_orth : ω.toSymplecticForm.orthogonal L.val = L.val :=
    eq_orthogonal_of_isLagrangian L.property
  have hω₀ {x y : H} (hx : x ∈ L₀.val) (hy : y ∈ L₀.val) : ⟪J x, y⟫_ℝ = 0 := by
    have h1 : ω.toSymplecticForm x y = 0 :=
      (TauCeti.SymplecticForm.mem_orthogonal_iff.mp (by rw [hL₀_orth]; exact hy)) x hx
    rwa [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ] at h1
  have hωL {x y : H} (hx : x ∈ L.val) (hy : y ∈ L.val) : ⟪J x, y⟫_ℝ = 0 := by
    have h1 : ω.toSymplecticForm x y = 0 :=
      (TauCeti.SymplecticForm.mem_orthogonal_iff.mp (by rw [hL_orth]; exact hy)) x hx
    rwa [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ] at h1
  have hJ_adj_inner (x y : H) : ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ := by
    have ha := (ContinuousLinearMap.adjoint_inner_right (J : H →L[ℝ] H) x (J y)).symm
    rw [hJadj] at ha; change ⟪J x, J y⟫_ℝ = ⟪x, -(J (J y))⟫_ℝ at ha; rwa [hJJ, neg_neg] at ha
  let K : Submodule ℝ H := L₀.val ⊓ L.val
  let JK : Submodule ℝ H := K.map (J : H →ₗ[ℝ] H)
  let KJ : Submodule ℝ H := K ⊔ JK
  have hJK_fin : FiniteDimensional ℝ JK := (J.toLinearEquiv.submoduleMap K).finiteDimensional
  have hKJ_fin : FiniteDimensional ℝ KJ := Submodule.finite_sup K JK
  have : KJ.HasOrthogonalProjection :=
    hasOrthProjOfClosed (Submodule.isClosed_of_finiteDimensional KJ)
  let V : Submodule ℝ H := KJᗮ
  have hV_cl : IsClosed (V : Set H) := KJ.isClosed_orthogonal
  have hKJ_V_zero {z : H} (hz : z ∈ KJ) (hv : z ∈ V) : z = 0 := inner_self_eq_zero.mp (hv z hz)
  have hJ_V : ∀ v ∈ V, J v ∈ V := fun v hv z hz ↦ by
    obtain ⟨k₁, hk₁, _, ⟨k₂, hk₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
    have ha := (ContinuousLinearMap.adjoint_inner_left (J : H →L[ℝ] H) v (k₁ + J k₂)).symm
    rw [hJadj] at ha; change ⟪k₁ + J k₂, J v⟫_ℝ = ⟪-(J (k₁ + J k₂)), v⟫_ℝ at ha
    rw [inner_neg_left] at ha
    have hJz : J (k₁ + J k₂) ∈ KJ := by
      rw [J.map_add, hJJ, add_comm]; exact Submodule.add_mem_sup (K.neg_mem hk₂) ⟨k₁, hk₁, rfl⟩
    rw [ha, hv _ hJz, neg_zero]
  have hK_JK_orth : ∀ k₁ ∈ K, ∀ z ∈ JK, ⟪k₁, z⟫_ℝ = 0 := by
    rintro k₁ hk₁ _ ⟨k₂, hk₂, rfl⟩; rw [real_inner_comm]; exact hω₀ hk₂.1 hk₁.1
  have split_lag (W : Submodule ℝ H) (hW_lag : ω.toSymplecticForm.IsLagrangian W)
      (hKW : K ≤ W) : W = K ⊔ (W ⊓ V) := by
    have hW_orth : ω.toSymplecticForm.orthogonal W = W := eq_orthogonal_of_isLagrangian hW_lag
    have hωW {x y : H} (hx : x ∈ W) (hy : y ∈ W) : ⟪J x, y⟫_ℝ = 0 := by
      have h1 : ω.toSymplecticForm x y = 0 :=
        (TauCeti.SymplecticForm.mem_orthogonal_iff.mp (by rw [hW_orth]; exact hy)) x hx
      rwa [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ] at h1
    refine le_antisymm (fun x hx ↦ ?_) (sup_le hKW inf_le_left)
    have hx_top : x ∈ KJ ⊔ KJᗮ := by rw [KJ.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨k₁, hk₁, _, ⟨k₂, hk₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    have hk₂_0 : k₂ = 0 := by
      have h1 : ⟪J (k₁ + J k₂ + v), k₂⟫_ℝ = 0 := hωW hx (hKW hk₂)
      rw [J.map_add, J.map_add, hJJ, inner_add_left, inner_add_left, inner_neg_left,
        hωW (hKW hk₁) (hKW hk₂), zero_add,
        show ⟪J v, k₂⟫_ℝ = 0 from by
          rw [real_inner_comm]; exact hJ_V v hv k₂ (Submodule.mem_sup_left hk₂),
        add_zero, neg_eq_zero, inner_self_eq_zero] at h1
      exact h1
    subst hk₂_0; rw [map_zero, add_zero] at hx ⊢
    exact Submodule.add_mem_sup hk₁ ⟨by simpa using W.sub_mem hx (hKW hk₁), hv⟩
  let M₀ : Submodule ℝ H := L₀.val ⊓ V
  let M : Submodule ℝ H := L.val ⊓ V
  have hL₀_split : L₀.val = K ⊔ M₀ := split_lag L₀.val L₀.property inf_le_left
  have hL_split : L.val = K ⊔ M := split_lag L.val L.property inf_le_right
  have hM₀_cl : IsClosed (M₀ : Set H) := L₀.instIsClosedVal.inter hV_cl
  have hM_cl : IsClosed (M : Set H) := L.instIsClosedVal.inter hV_cl
  let JM₀ : Submodule ℝ H := M₀.map (J : H →ₗ[ℝ] H)
  have hJM₀_V : JM₀ ≤ V := by rintro _ ⟨u, hu, rfl⟩; exact hJ_V u hu.2
  have hωJ' (x y : H) : ω.toContinuousBilin x y = ⟪J x, y⟫_ℝ := hωJ x y
  have hM₀_orth_V : ∀ v ∈ V, (∀ u ∈ M₀, ⟪J v, u⟫_ℝ = 0) → v ∈ M₀ := fun v hv hall ↦ by
    refine ⟨?_, hv⟩; change v ∈ L₀.val; rw [← hL₀_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]
    intro x hx; rw [hL₀_split] at hx
    obtain ⟨k, hk, m₀, hm₀, rfl⟩ := Submodule.mem_sup.mp hx
    rw [ContinuousSymplecticForm.coe_toSymplecticForm]
    dsimp only
    rw [ω.skew_symm, neg_eq_zero, hωJ', inner_add_right,
      show ⟪J v, k⟫_ℝ = 0 from by
        simpa [real_inner_comm] using hJ_V v hv k (Submodule.mem_sup_left hk),
      hall m₀ hm₀, add_zero]
  have hM_orth_V : ∀ v ∈ V, (∀ m ∈ M, ⟪J v, m⟫_ℝ = 0) → v ∈ M := fun v hv hall ↦ by
    refine ⟨?_, hv⟩; change v ∈ L.val; rw [← hL_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]
    intro x hx; rw [hL_split] at hx
    obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
    rw [ContinuousSymplecticForm.coe_toSymplecticForm]
    dsimp only
    rw [ω.skew_symm, neg_eq_zero, hωJ', inner_add_right,
      show ⟪J v, k⟫_ℝ = 0 from by
        simpa [real_inner_comm] using hJ_V v hv k (Submodule.mem_sup_left hk),
      hall m hm, add_zero]
  have hM₀_M_disj : Disjoint M₀ M := disjoint_iff.mpr <|
      (Submodule.eq_bot_iff _).mpr fun x ⟨hx₀, hx⟩ ↦
    hKJ_V_zero (Submodule.mem_sup_left ⟨hx₀.1, hx.1⟩) hx₀.2
  have hM₀_JM₀_orth : ∀ u ∈ M₀, ∀ z ∈ JM₀, ⟪u, z⟫_ℝ = 0 := by
    rintro u hu _ ⟨v, hv, rfl⟩; rw [real_inner_comm]; exact hω₀ hv.1 hu.1
  have hV_split_JM₀ : V = JM₀ ⊔ M₀ := by
    have : M₀.HasOrthogonalProjection := hasOrthProjOfClosed hM₀_cl
    refine le_antisymm (fun v hv ↦ ?_) (sup_le hJM₀_V inf_le_right)
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := M₀) v
    let y : H := M₀ᗮ.starProjection v
    have hyV : y ∈ V := by
      have h1 : y = v - (M₀.starProjection v : H) := eq_sub_of_add_eq' hsum
      rw [h1]; exact V.sub_mem hv (M₀.starProjection_apply_mem v).2
    have hJy_M₀ : J y ∈ M₀ := hM₀_orth_V (J y) (hJ_V y hyV) fun u hu ↦ by
      rw [hJJ, inner_neg_left, real_inner_comm, (M₀ᗮ.starProjection_apply_mem v) u hu, neg_zero]
    rw [← hsum, add_comm,
      show (M₀ᗮ.starProjection v : H) = J (-(J y)) by dsimp only [y]; rw [map_neg, hJJ, neg_neg]]
    exact Submodule.add_mem_sup ⟨-(J y), M₀.neg_mem hJy_M₀, rfl⟩ (M₀.starProjection_apply_mem v)
  have hV_split_M : V = M ⊔ M₀ := by
    have hM_sup_M₀_cl : IsClosed ((M ⊔ M₀ : Submodule ℝ H) : Set H) := by
      have heq : M ⊔ M₀ = (L₀.val ⊔ L.val) ⊓ V := by
        refine le_antisymm (sup_le (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
          (le_inf (inf_le_left.trans le_sup_left) inf_le_right)) fun x ⟨hx_sup, hxV⟩ ↦ ?_
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx_sup
        rw [hL₀_split] at ha; rw [hL_split] at hb
        obtain ⟨k₁, hk₁, m₀, hm₀, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨k₂, hk₂, m, hm, rfl⟩ := Submodule.mem_sup.mp hb
        have hk_sum : k₁ + k₂ = 0 := hKJ_V_zero (Submodule.mem_sup_left (K.add_mem hk₁ hk₂)) (by
          have hmem : (k₁ + k₂) + (m₀ + m) ∈ V := by
            have heq_v : (k₁ + k₂) + (m₀ + m) = (k₁ + m₀) + (k₂ + m) := by abel
            rw [heq_v]; exact hxV
          simpa using V.sub_mem hmem (V.add_mem hm₀.2 hm.2))
        have heq_m : (k₁ + m₀) + (k₂ + m) = m + m₀ := by
          calc (k₁ + m₀) + (k₂ + m) = (k₁ + k₂) + (m + m₀) := by abel
            _ = m + m₀ := by rw [hk_sum, zero_add]
        rw [heq_m]; exact Submodule.add_mem_sup hm hm₀
      rw [heq]; exact hcl.inter hV_cl
    have : (M ⊔ M₀).HasOrthogonalProjection := hasOrthProjOfClosed hM_sup_M₀_cl
    refine le_antisymm (fun v hv ↦ ?_) (sup_le inf_le_right inf_le_right)
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := M ⊔ M₀) v
    let y : H := (M ⊔ M₀)ᗮ.starProjection v
    have hyV : y ∈ V := by
      have h1 : y = v - ((M ⊔ M₀).starProjection v : H) := eq_sub_of_add_eq' hsum
      have hwV : ((M ⊔ M₀).starProjection v : H) ∈ V :=
        (sup_le inf_le_right inf_le_right : M ⊔ M₀ ≤ V) ((M ⊔ M₀).starProjection_apply_mem v)
      rw [h1]; exact V.sub_mem hv hwV
    have hy0 : y = 0 := by
      have hJy0 : J y = 0 := hM₀_M_disj.le_bot
        ⟨hM₀_orth_V (J y) (hJ_V y hyV) fun u hu ↦ by
          rw [hJJ, inner_neg_left, real_inner_comm,
            (M ⊔ M₀)ᗮ.starProjection_apply_mem v u (Submodule.mem_sup_right hu), neg_zero],
         hM_orth_V (J y) (hJ_V y hyV) fun m hm ↦ by
          rw [hJJ, inner_neg_left, real_inner_comm,
            (M ⊔ M₀)ᗮ.starProjection_apply_mem v m (Submodule.mem_sup_left hm), neg_zero]⟩
      have h1 := congrArg J hJy0; rw [hJJ, map_zero, neg_eq_zero] at h1; exact h1
    have hy0' : ((M ⊔ M₀)ᗮ.starProjection v : H) = 0 := hy0
    rw [← hsum, hy0', add_zero]; exact (M ⊔ M₀).starProjection_apply_mem v
  let M_V : Submodule ℝ V := M.comap V.subtype
  let M₀_V : Submodule ℝ V := M₀.comap V.subtype
  have : CompleteSpace V := hV_cl.completeSpace_coe
  have hMM₀_V : IsCompl M_V M₀_V := by
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxM, hx₀⟩ ↦
      Subtype.ext (hM₀_M_disj.le_bot ⟨hx₀, hxM⟩)),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    have hxV : x.val ∈ M ⊔ M₀ := by rw [← hV_split_M]; exact x.property
    obtain ⟨m, hm, m₀, hm₀, hsum⟩ := Submodule.mem_sup.mp hxV
    have h1 : x = ⟨m, hm.2⟩ + ⟨m₀, hm₀.2⟩ := Subtype.ext hsum.symm
    rw [h1]; exact Submodule.add_mem_sup hm hm₀
  have hTop_MV := Submodule.IsCompl.isTopCompl_of_isClosed hMM₀_V
    (hM_cl.preimage continuous_subtypeVal) (hM₀_cl.preimage continuous_subtypeVal)
  let B_op (u : M₀) : H :=
    (M_V.projectionOntoL M₀_V hTop_MV ⟨J u.val, hJ_V u.val u.property.2⟩ : H) - J u.val
  have hB_mem (u : M₀) : B_op u ∈ M₀ := by
    let j : V := ⟨J u.val, hJ_V u.val u.property.2⟩
    have hval : (M_V.projectionOntoL M₀_V hTop_MV j : H) +
        (M₀_V.projectionOntoL M_V hTop_MV.symm j : H) = J u.val := by
      have h0 := congrArg (fun z : V ↦ (z : H))
        (Submodule.projectionL_add_projectionL_eq_self hTop_MV j)
      simpa [Submodule.coe_add] using h0
    have hsub : B_op u = -(M₀_V.projectionOntoL M_V hTop_MV.symm j : H) := by
      change (M_V.projectionOntoL M₀_V hTop_MV j : H) - J u.val = _
      rw [← hval]; abel
    rw [hsub]; exact M₀.neg_mem (M₀_V.projectionOntoL M_V hTop_MV.symm j).property
  have hJB_mem_M (u : M₀) : J u.val + B_op u ∈ M := by
    have heq : J u.val + B_op u =
        (M_V.projectionOntoL M₀_V hTop_MV ⟨J u.val, hJ_V u.val u.property.2⟩ : H) := by
      dsimp only [B_op]; abel
    rw [heq]; exact (M_V.projectionOntoL M₀_V hTop_MV _).property
  have hB_symm (u v : M₀) : ⟪B_op u, v.val⟫_ℝ = ⟪u.val, B_op v⟫_ℝ := by
    have h0 := hωL (hJB_mem_M u).1 (hJB_mem_M v).1
    rw [J.map_add, hJJ, inner_add_left, inner_add_right, inner_add_right, inner_neg_left,
      inner_neg_left,
      show ⟪u.val, J v.val⟫_ℝ = 0 from hM₀_JM₀_orth u.val u.property _ ⟨v.val, v.property, rfl⟩,
      show ⟪J (B_op u), B_op v⟫_ℝ = 0 from hω₀ (hB_mem u).1 (hB_mem v).1,
      show ⟪u.val, B_op v⟫_ℝ = ⟪u.val, B_op v⟫_ℝ from rfl,
      hJ_adj_inner] at h0
    linarith
  let φ_N : M₀ →ₗ[ℝ] H :=
    { toFun := fun u ↦ J u.val + B_op u + u.val
      map_add' := fun u v ↦ by
        have hJu : (⟨J (u + v).val, hJ_V _ (u + v).property.2⟩ : V) =
            ⟨J u.val, hJ_V u.val u.property.2⟩ + ⟨J v.val, hJ_V v.val v.property.2⟩ :=
          Subtype.ext (map_add J u.val v.val)
        dsimp only [B_op]; rw [hJu, map_add]; simp only [Submodule.coe_add, map_add]; abel
      map_smul' := fun c u ↦ by
        have hJu : (⟨J (c • u).val, hJ_V _ (c • u).property.2⟩ : V) =
            c • ⟨J u.val, hJ_V u.val u.property.2⟩ := Subtype.ext (map_smul J c u.val)
        dsimp only [B_op]; rw [hJu, map_smul]; simp only [RingHom.id_apply, SetLike.val_smul,
          map_smul]; module }
  let N_V : Submodule ℝ H := LinearMap.range φ_N
  have hNV_V : N_V ≤ V := by
    rintro _ ⟨u, rfl⟩
    exact V.add_mem (V.add_mem (hJ_V u.val u.property.2) (hB_mem u).2) u.property.2
  have hNV_iso (u v : M₀) : ⟪J (φ_N u), φ_N v⟫_ℝ = 0 := by
    dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk]
    rw [J.map_add, J.map_add, hJJ, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right, inner_neg_left,
      inner_neg_left, inner_neg_left,
      show ⟪u.val, J v.val⟫_ℝ = 0 from hM₀_JM₀_orth u.val u.property _ ⟨v.val, v.property, rfl⟩,
      show ⟪J (B_op u), B_op v⟫_ℝ = 0 from hω₀ (hB_mem u).1 (hB_mem v).1,
      hJ_adj_inner (B_op u) v.val,
      show ⟪J (B_op u), v.val⟫_ℝ = 0 from hω₀ (hB_mem u).1 v.property.1,
      hJ_adj_inner u.val v.val,
      show ⟪J u.val, B_op v⟫_ℝ = 0 from by
        rw [real_inner_comm]; exact hM₀_JM₀_orth (B_op v) (hB_mem v) _ ⟨u.val, u.property, rfl⟩,
      show ⟪J u.val, v.val⟫_ℝ = 0 from hω₀ u.property.1 v.property.1, hB_symm u v]
    ring
  let L₁M : Submodule ℝ H := JK ⊔ N_V
  have hL₁_lag : ω.toSymplecticForm.IsLagrangian L₁M := by
    rw [isLagrangian_iff_eq_orthogonal]
    refine le_antisymm (fun z hz ↦ ?_) (fun x hx ↦ TauCeti.SymplecticForm.mem_orthogonal_iff.mpr
      fun y hy ↦ ?_)
    · have hz_top : z ∈ KJ ⊔ KJᗮ := by rw [KJ.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_top
      obtain ⟨k₁, hk₁, _, ⟨k₂, hk₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
      have hk₁_0 : k₁ = 0 := by
        have h1 := TauCeti.SymplecticForm.mem_orthogonal_iff.mp hz (J k₁)
          (Submodule.mem_sup_left ⟨k₁, hk₁, rfl⟩)
        rw [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ, hJJ, inner_neg_left,
          neg_eq_zero, inner_add_right, inner_add_right,
          show ⟪k₁, (J : H →ₗ[ℝ] H) k₂⟫_ℝ = 0 from hK_JK_orth k₁ hk₁ _ ⟨k₂, hk₂, rfl⟩,
          show ⟪k₁, v⟫_ℝ = 0 from by
            simpa [real_inner_comm] using hv k₁ (Submodule.mem_sup_left hk₁),
          add_zero, add_zero, inner_self_eq_zero] at h1
        exact h1
      subst hk₁_0; rw [zero_add] at hz ⊢
      have hv_jm : v ∈ JM₀ ⊔ M₀ := by rw [← hV_split_JM₀]; exact hv
      obtain ⟨jw, hjw, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hv_jm
      obtain ⟨w₁, hw₁, rfl⟩ := Submodule.mem_map.mp hjw
      let u₀ : M₀ := ⟨w₂, hw₂⟩ - ⟨w₁, hw₁⟩ - ⟨B_op ⟨w₁, hw₁⟩, hB_mem ⟨w₁, hw₁⟩⟩
      have hu0 : u₀ = 0 := Subtype.ext <| by
        have h1 := TauCeti.SymplecticForm.mem_orthogonal_iff.mp hz (φ_N u₀)
          (Submodule.mem_sup_right ⟨u₀, rfl⟩)
        rw [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ] at h1
        have horth_k : ⟪J (φ_N u₀), (J : H →ₗ[ℝ] H) k₂⟫_ℝ = 0 := by
          rw [real_inner_comm]
          change ⟪J k₂, J (φ_N u₀)⟫_ℝ = 0
          rw [hJ_adj_inner]
          exact (hNV_V ⟨u₀, rfl⟩) k₂ (Submodule.mem_sup_left hk₂)
        rw [inner_add_right, horth_k, zero_add] at h1
        have hexp : ⟪J (φ_N u₀), (J : H →ₗ[ℝ] H) w₁ + w₂⟫_ℝ = -⟪u₀.val, u₀.val⟫_ℝ := by
          rw [real_inner_comm]; dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk]
          change ⟪J w₁ + w₂, J (J u₀.val + B_op u₀ + u₀.val)⟫_ℝ = _
          rw [J.map_add, J.map_add, hJJ, inner_add_left, inner_add_right, inner_add_right,
            inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
            show ⟪J w₁, u₀.val⟫_ℝ = 0 from hω₀ hw₁.1 u₀.property.1,
            hJ_adj_inner w₁ (B_op u₀),
            hJ_adj_inner w₁ u₀.val,
            show ⟪w₂, J (B_op u₀)⟫_ℝ = 0 from
              hM₀_JM₀_orth w₂ hw₂ _ ⟨B_op u₀, hB_mem u₀, rfl⟩,
            show ⟪w₂, J u₀.val⟫_ℝ = 0 from hM₀_JM₀_orth w₂ hw₂ _ ⟨u₀.val, u₀.property, rfl⟩,
            ← hB_symm ⟨w₁, hw₁⟩ u₀]
          have hu_val : u₀.val = w₂ - w₁ - B_op ⟨w₁, hw₁⟩ := by
            dsimp only [u₀]; simp [sub_eq_add_neg]
          have hrhs :
              -(⟪w₂, u₀.val⟫_ℝ - ⟪w₁, u₀.val⟫_ℝ - ⟪B_op ⟨w₁, hw₁⟩, u₀.val⟫_ℝ) =
                -⟪u₀.val, u₀.val⟫_ℝ := by
            rw [← inner_sub_left, ← inner_sub_left, ← hu_val]
          rw [← hrhs]; ring
        rw [hexp, neg_eq_zero, inner_self_eq_zero] at h1; exact h1
      have hw₂_eq : w₂ = w₁ + B_op ⟨w₁, hw₁⟩ := by
        have h1 : u₀.val = 0 := congrArg Subtype.val hu0
        dsimp only [u₀] at h1; simp only [Submodule.coe_sub] at h1
        exact sub_eq_zero.mp (by rw [← sub_sub]; exact h1)
      rw [hw₂_eq, ← add_assoc]
      exact Submodule.mem_sup.mpr ⟨(J : H →ₗ[ℝ] H) k₂, ⟨k₂, hk₂, rfl⟩,
        φ_N ⟨w₁, hw₁⟩, ⟨⟨w₁, hw₁⟩, rfl⟩,
        by dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk]
           simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]; abel⟩
    · obtain ⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨u₁, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨_, ⟨k₂, hk₂, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
      rw [ContinuousSymplecticForm.coe_toSymplecticForm, hωJ, J.map_add]
      change ⟪J (J k₂) + J (φ_N u₂), (J : H →ₗ[ℝ] H) k₁ + φ_N u₁⟫_ℝ = 0
      rw [hJJ, inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_left,
        show ⟪k₂, (J : H →ₗ[ℝ] H) k₁⟫_ℝ = 0 from hK_JK_orth k₂ hk₂ _ ⟨k₁, hk₁, rfl⟩,
        show ⟪k₂, φ_N u₁⟫_ℝ = 0 from (hNV_V ⟨u₁, rfl⟩) k₂ (Submodule.mem_sup_left hk₂),
        show ⟪J (φ_N u₂), (J : H →ₗ[ℝ] H) k₁⟫_ℝ = 0 from by
          change ⟪J (φ_N u₂), J k₁⟫_ℝ = 0
          rw [hJ_adj_inner, real_inner_comm]
          exact (hNV_V ⟨u₂, rfl⟩) k₁ (Submodule.mem_sup_left hk₁),
        hNV_iso u₂ u₁]
      ring
  let L₁ : HilbertableLagrangianGrassmannian ω := ⟨L₁M, hL₁_lag⟩
  have h_decomp_H (x : H) : ∃ (k₁ k₂ : H) (_ : k₁ ∈ K) (_ : k₂ ∈ K) (w₁ w₂ : M₀),
      x = (k₁ + J k₂) + (J w₁.val + w₂.val) := by
    have hx_top : x ∈ KJ ⊔ KJᗮ := by rw [KJ.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨k₁, hk₁, _, ⟨k₂, hk₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    have hv_jm : v ∈ JM₀ ⊔ M₀ := by rw [← hV_split_JM₀]; exact hv
    obtain ⟨jw, hjw, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hv_jm
    obtain ⟨w₁, hw₁, rfl⟩ := Submodule.mem_map.mp hjw
    exact ⟨k₁, k₂, hk₁, hk₂, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, rfl⟩
  refine ⟨L₁, ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hx₀, hx₁⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩,
    ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hx₁⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩⟩
  · rw [hL₀_split] at hx₀
    obtain ⟨k, hk, m₀, hm₀, rfl⟩ := Submodule.mem_sup.mp hx₀
    obtain ⟨_, ⟨k₂, hk₂, rfl⟩, _, ⟨u, rfl⟩, heq⟩ := Submodule.mem_sup.mp hx₁
    have h1 : k - J k₂ = φ_N u - m₀ := by
      have h2 : (J k₂ : H) + φ_N u = k + m₀ := heq
      exact sub_eq_of_eq_add (by calc k = k + m₀ - m₀ := by abel
        _ = J k₂ + φ_N u - m₀ := by rw [← h2]
        _ = φ_N u - m₀ + J k₂ := by abel)
    have hkj0 : k - J k₂ = 0 := hKJ_V_zero
      (KJ.sub_mem (Submodule.mem_sup_left hk) (Submodule.mem_sup_right ⟨k₂, hk₂, rfl⟩))
      (h1 ▸ V.sub_mem (hNV_V ⟨u, rfl⟩) hm₀.2)
    have hvm0 : φ_N u = m₀ := sub_eq_zero.mp (h1.symm.trans hkj0)
    have hJu0 : J u.val = 0 := by
      have h2 : J u.val = m₀ - (B_op u + u.val) := by
        have h3 : J u.val + B_op u + u.val = m₀ := hvm0
        exact eq_sub_of_add_eq (by rw [← add_assoc]; exact h3)
      exact inner_self_eq_zero.mp
        (hM₀_JM₀_orth _ (h2 ▸ M₀.sub_mem hm₀ (M₀.add_mem (hB_mem u) u.property)) _
          ⟨u.val, u.property, rfl⟩)
    have hu0 : u = 0 := Subtype.ext <| by
      have h2 := congrArg J hJu0; rw [hJJ, map_zero, neg_eq_zero] at h2; exact h2
    rw [← heq, hu0, map_zero, add_zero]
    have hk0 : k = J k₂ := sub_eq_zero.mp hkj0
    change J k₂ = 0; rw [← hk0]
    exact inner_self_eq_zero.mp (hK_JK_orth k hk k (hk0 ▸ ⟨k₂, hk₂, rfl⟩))
  · obtain ⟨k₁, k₂, hk₁, hk₂, w₁, w₂, rfl⟩ := h_decomp_H x
    have h1 : (k₁ + J k₂) + (J w₁.val + w₂.val) =
        (k₁ + (w₂.val - B_op w₁ - w₁.val)) + (J k₂ + φ_N w₁) := by
      dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk]; abel
    rw [h1]
    exact Submodule.add_mem_sup
      (hL₀_split ▸
        Submodule.add_mem_sup hk₁ (M₀.sub_mem (M₀.sub_mem w₂.property (hB_mem w₁)) w₁.property))
      (Submodule.add_mem_sup ⟨k₂, hk₂, rfl⟩ ⟨w₁, rfl⟩)
  · rw [hL_split] at hxL
    obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hxL
    obtain ⟨_, ⟨k₂, hk₂, rfl⟩, _, ⟨u, rfl⟩, heq⟩ := Submodule.mem_sup.mp hx₁
    have h1 : k - J k₂ = φ_N u - m := by
      have h2 : (J k₂ : H) + φ_N u = k + m := heq
      exact sub_eq_of_eq_add (by calc k = k + m - m := by abel
        _ = J k₂ + φ_N u - m := by rw [← h2]
        _ = φ_N u - m + J k₂ := by abel)
    have hkj0 : k - J k₂ = 0 := hKJ_V_zero
      (KJ.sub_mem (Submodule.mem_sup_left hk) (Submodule.mem_sup_right ⟨k₂, hk₂, rfl⟩))
      (h1 ▸ V.sub_mem (hNV_V ⟨u, rfl⟩) hm.2)
    have hvm : φ_N u = m := sub_eq_zero.mp (h1.symm.trans hkj0)
    have hu_M : u.val ∈ M := by
      have h3 : J u.val + B_op u + u.val = m := hvm
      rw [eq_sub_of_add_eq' h3]; exact M.sub_mem hm (hJB_mem_M u)
    have hu0 : u = 0 := Subtype.ext (hM₀_M_disj.le_bot ⟨u.property, hu_M⟩)
    rw [← heq, hu0, map_zero, add_zero]
    have hk0 : k = J k₂ := sub_eq_zero.mp hkj0
    change J k₂ = 0; rw [← hk0]
    exact inner_self_eq_zero.mp (hK_JK_orth k hk k (hk0 ▸ ⟨k₂, hk₂, rfl⟩))
  · obtain ⟨k₁, k₂, hk₁, hk₂, w₁, w₂, rfl⟩ := h_decomp_H x
    let u : M₀ := w₂ - ⟨B_op w₁, hB_mem w₁⟩
    let v : M₀ := w₁ - u
    have hB_lin : B_op v + B_op u = B_op w₁ := by
      have hv_u : v + u = w₁ := sub_add_cancel w₁ u
      have h1 : φ_N (v + u) = φ_N v + φ_N u := map_add φ_N v u
      dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [hv_u] at h1
      have h1' : J w₁.val + B_op w₁ + w₁.val =
          (J v.val + B_op v + v.val) + (J u.val + B_op u + u.val) := h1
      have h1'' : (J v.val + B_op v + v.val) + (J u.val + B_op u + u.val) =
          (B_op w₁) + (J w₁.val + w₁.val) := by rw [← h1']; abel
      have hsum_eq : (J v.val + B_op v + v.val) + (J u.val + B_op u + u.val) =
          (B_op v + B_op u) + (J w₁.val + w₁.val) := by
        dsimp only [v]; simp only [Submodule.coe_sub, J.map_sub]; abel
      exact add_right_cancel (b := J w₁.val + w₁.val) (hsum_eq.symm.trans h1'')
    have hv_split : J w₁.val + w₂.val = (J v.val + B_op v) + φ_N u := by
      have hw₂ : w₂.val = u.val + B_op w₁ := by dsimp only [u]; simp
      dsimp only [φ_N, LinearMap.coe_mk, AddHom.coe_mk, v]
      rw [hw₂, ← hB_lin]; simp only [Submodule.coe_sub, J.map_sub]; abel
    have h1 : (k₁ + J k₂) + (J w₁.val + w₂.val) =
        (k₁ + (J v.val + B_op v)) + (J k₂ + φ_N u) := by rw [hv_split]; abel
    rw [h1]
    exact Submodule.add_mem_sup
      (hL_split ▸ Submodule.add_mem_sup hk₁ (hJB_mem_M v))
      (Submodule.add_mem_sup ⟨k₂, hk₂, rfl⟩ ⟨u, rfl⟩)

/-- **Existence of common complementary Lagrangians**: whenever `(L₀, L)` has finite-dimensional
intersection and closed sum (in particular for every Fredholm pair of Lagrangians), there exists a
Lagrangian `L₁` complementary to both `L₀` and `L`. -/
theorem exists_common_isCompl_lagrangian
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]
    {ω : ContinuousSymplecticForm E} {L₀ L : HilbertableLagrangianGrassmannian ω}
    (hfin : FiniteDimensional ℝ ↥(L₀.val ⊓ L.val))
    (hcl : IsClosed ((L₀.val ⊔ L.val : Submodule ℝ E) : Set E)) :
    ∃ L₁ : HilbertableLagrangianGrassmannian ω, IsCompl L₀.val L₁.val ∧ IsCompl L.val L₁.val := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  obtain ⟨Φ, J, hJJ, hJadj, _, hJΦ, hωΦ⟩ := (ω.congr e.symm).exists_compatible_complex_structure
  let ψ : M ≃L[ℝ] E := Φ.symm.trans e.symm
  let ω' := ω.congr ψ
  have hω'J (x y : M) : ω' x y = ⟪J x, y⟫_ℝ := by
    change (ω.congr e.symm) (Φ.symm x) (Φ.symm y) = ⟪J x, y⟫_ℝ
    rw [hωΦ, ← hJΦ (Φ.symm x), Φ.apply_symm_apply, Φ.apply_symm_apply]
  let L₀' : HilbertableLagrangianGrassmannian ω' := (mapEquiv ψ ω).symm L₀
  let L' : HilbertableLagrangianGrassmannian ω' := (mapEquiv ψ ω).symm L
  have hfin' : FiniteDimensional ℝ ↥(L₀'.val ⊓ L'.val) := by
    change FiniteDimensional ℝ
      ↥(L₀.val.map (ψ.symm : E →ₗ[ℝ] M) ⊓ L.val.map (ψ.symm : E →ₗ[ℝ] M))
    rw [← Submodule.map_inf _ ψ.symm.injective]
    exact (ψ.symm.toLinearEquiv.submoduleMap (L₀.val ⊓ L.val)).finiteDimensional
  have hcl' : IsClosed ((L₀'.val ⊔ L'.val : Submodule ℝ M) : Set M) := by
    change IsClosed (((L₀.val.map (ψ.symm : E →ₗ[ℝ] M)) ⊔ (L.val.map (ψ.symm : E →ₗ[ℝ] M)) :
      Submodule ℝ M) : Set M)
    rw [← Submodule.map_sup, Submodule.map_coe]
    exact ψ.symm.toHomeomorph.isClosed_image.mpr hcl
  obtain ⟨L₁', hC₀', hC'⟩ := exists_common_isCompl_lagrangian_stdJ ω' J hJJ hJadj hω'J hfin' hcl'
  refine ⟨mapEquiv ψ ω L₁', ?_, ?_⟩
  · have h0 : (mapEquiv ψ ω L₀').val = L₀.val :=
      congrArg Subtype.val ((mapEquiv ψ ω).apply_symm_apply L₀)
    rw [← h0]; exact Submodule.isCompl_map ψ.toLinearEquiv hC₀'
  · have h1 : (mapEquiv ψ ω L').val = L.val :=
      congrArg Subtype.val ((mapEquiv ψ ω).apply_symm_apply L)
    rw [← h1]; exact Submodule.isCompl_map ψ.toLinearEquiv hC'

/-- The Fredholm Lagrangian Grassmannian `{L | Submodule.IsFredholmPair L₀.val L.val}` is open in
`HilbertableLagrangianGrassmannian ω`. -/
theorem isOpen_fredholmLagrangianGrassmannian
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E]
    {ω : ContinuousSymplecticForm E} (L₀ : HilbertableLagrangianGrassmannian ω) :
    IsOpen {L : HilbertableLagrangianGrassmannian ω | Submodule.IsFredholmPair L₀.val L.val} := by
  rw [isOpen_iff_mem_nhds]
  intro L hFred
  obtain ⟨L₁, hL₁₀, hL₁⟩ := exists_common_isCompl_lagrangian hFred.1 hFred.2.1
  let hChart := graphChartHomeomorph L₀ L₁ hL₁₀
  let φ : graphChartDomain L₁ → L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ := fun X ↦ graphBilinForm L₀ L₁ X.val
  have hφ_eq : φ = fun X ↦ (hChart X).val :=
    funext fun X ↦ (graphChartHomeomorph_coe L₀ L₁ hL₁₀ X).symm
  have hφ_cont : Continuous φ := by rw [hφ_eq]; exact continuous_subtypeVal.comp hChart.continuous
  let V_sub : Set (graphChartDomain L₁) := φ ⁻¹' {B : L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ | B.IsFredholm}
  have hV_open : IsOpen V_sub := isOpen_setOfPred_isFredholm.preimage hφ_cont
  have hL_in_V : (⟨L, hL₁⟩ : graphChartDomain L₁) ∈ V_sub :=
    (isFredholmPair_iff_isFredholm_graphBilinForm hL₁₀ hL₁).mp hFred
  have hU_open :
      IsOpen ((Subtype.val : graphChartDomain L₁ → HilbertableLagrangianGrassmannian ω) ''
        V_sub) :=
    (isOpen_graphChartDomain L₁).isOpenMap_subtypeVal V_sub hV_open
  refine Filter.mem_of_superset (hU_open.mem_nhds ⟨⟨L, hL₁⟩, hL_in_V, rfl⟩) ?_
  rintro _ ⟨X, hX, rfl⟩
  exact (isFredholmPair_iff_isFredholm_graphBilinForm hL₁₀ X.property).mpr hX

end CommonComplement
end FredholmLagrangianGrassmannian
end SpectralFlow
