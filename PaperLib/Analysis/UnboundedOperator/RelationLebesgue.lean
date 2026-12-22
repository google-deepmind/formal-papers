/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.UnboundedOperator.LinearRelation

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Closability, Singularity, and Canonical Lebesgue Decompositions of Linear Relations

Closed-domain bounded-adjoint criteria, Fillmore–Williams infinite codimension of non-closed
operator ranges, closability and singularity criteria for postcomposed Hilbert-space linear
relations `R T`, canonical Lebesgue decompositions `T = T_reg + T_sing`, and domination
preservation under passage to the regular part.

## Main declarations

* `Submodule.exists_clm_graph_eq_of_isClosed_of_relDom_eq_top`,
  `Submodule.exists_bounded_operatorPart_of_isClosed_relDom`,
  `Submodule.relDom_adjoint_eq_orthogonal_relIndet_of_isClosed_relDom`,
  `Submodule.isClosed_relDom_adjoint_of_isClosed_relDom`,
  `Submodule.isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure`,
  `Submodule.relDom_topologicalClosure_eq_topologicalClosure_relDom_of_isClosed_relDom_adjoint`,
  `Submodule.exists_clm_topologicalClosure_of_relDom_adjoint_eq_top`: closed-domain operator parts
  and closedness equivalence between `dom T†` and `dom T**`.
* `ContinuousLinearMap.not_finiteDimensional_quotient_of_not_isClosed_range`,
  `ContinuousLinearMap.exists_finrank_eq_disjoint_of_not_isClosed_range`,
  `Submodule.exists_finrank_eq_disjoint_relDom_adjoint`,
  `Submodule.topologicalClosure_inf_orthogonal_of_dense_of_finiteDimensional`: Fillmore–Williams
  infinite codimension and finite-codimension dense intersection.
* `Submodule.relIndet_lmCompRel_eq_bot_iff`, `Submodule.relDom_adjoint_lmCompRel_eq_ker_sup`,
  `Submodule.map_relDom_adjoint_lmCompRel`, `Submodule.isRelClosable_lmCompRel_iff`,
  `Submodule.topologicalClosure_range_inf_relDom_adjoint_of_isRelClosable_lmCompRel`,
  `Submodule.range_le_topologicalClosure_relDom_adjoint_iff_relIndet_le_ker`,
  `Submodule.relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel`,
  `Submodule.range_le_topologicalClosure_relDom_adjoint_of_isRelClosable_lmCompRel`,
  `Submodule.isRelClosable_lmCompRel_iff_closure_range_inf_of_isClosed_range`,
  `Submodule.isRelClosable_lmCompRel_iff_of_isUnit`,
  `Submodule.isRelClosable_of_isRelClosable_lmCompRel_of_inf_ker_eq_bot`,
  `Submodule.isRelClosable_lmCompRel_iff_range_le_of_isClosed_relDom_adjoint`,
  `Submodule.exists_clm_topologicalClosure_lmCompRel_of_isClosed_relDom_adjoint`,
  `Submodule.isRelSingular_lmCompRel_iff`,
  `Submodule.isRelSingular_lmCompRel_iff_of_dense_relRange`,
  `Submodule.isRelClosable_lmCompRel_iff_relIndet_le_ker_and_closure_cdom`: closability and
  singularity of postcomposed relations `R T`.
* `Submodule.relSingProj`, `Submodule.relRegPart`, `Submodule.relSingPart`,
  `Submodule.eq_relAdd_relRegPart_relSingPart`, `Submodule.topologicalClosure_relRegPart_eq`,
  `Submodule.relDom_topologicalClosure_relRegPart_eq`,
  `Submodule.isBounded_relRegPart_iff_isClosed_relDom_adjoint`: canonical Lebesgue decomposition.
* `Submodule.RelDominated`, `Submodule.RelContractiveDominated`,
  `Submodule.relDominated_iff_norm_le_of_relIndet_eq_bot`,
  `Submodule.relContractiveDominated_iff_norm_le_of_relIndet_eq_bot`,
  `Submodule.RelDominated.relRegPart`, `Submodule.RelContractiveDominated.relRegPart`: relation
  domination and preservation under regular parts.
* `Submodule.exists_relDominated_and_not_relContractiveDominated_real`,
  `Submodule.exists_relContractiveDominated_real`, `Submodule.exists_not_relDominated_real`,
  `Submodule.exists_isRelClosable_and_not_lmCompRel_real`,
  `Submodule.exists_isRelSingular_and_not_lmCompRel_real`, `Submodule.exists_lebesgue_decomp_real`,
  `Submodule.dense_relRange_and_not_isClosed_relDom_adjoint_invSuccDiagLp`: concrete witnesses.

## References

* P. A. Fillmore and J. P. Williams, *On operator ranges*, Adv. Math. 7 (1971), 254–281.
* S. Hassi, Z. Sebestyén, and H. S. V. de Snoo, *Lebesgue type decompositions for linear
  relations and Ando's uniqueness criterion*, Acta Sci. Math. (Szeged) 84 (2018), 465–507.
* S. Hassi and H. S. V. de Snoo, *Complementation and Lebesgue-type decompositions of linear
  operators and relations*, J. London Math. Soc. 109 (2024), e12900.
* Seppo Hassi, Henk de Snoo, *Complementation and Lebesgue type decompositions of linear
  operators and relations*, arXiv:2308.09408 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

/-! ### Shared private helpers -/

private lemma apply_starProjection_orthoKer {𝕜 E K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] (B : E →L[𝕜] K) (x : E) :
    have : CompleteSpace ↥(LinearMap.ker B.toLinearMap) := B.isClosed_ker.completeSpace_coe
    B ((LinearMap.ker B.toLinearMap)ᗮ.starProjection x) = B x := by
  have : CompleteSpace ↥(LinearMap.ker B.toLinearMap) := B.isClosed_ker.completeSpace_coe
  have hdiff : x - (LinearMap.ker B.toLinearMap)ᗮ.starProjection x ∈
      LinearMap.ker B.toLinearMap := by
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker B.toLinearMap)ᗮ) x
    rwa [(LinearMap.ker B.toLinearMap).orthogonal_orthogonal] at h1
  have hsub : B x - B ((LinearMap.ker B.toLinearMap)ᗮ.starProjection x) = 0 := by
    simpa only [← map_sub, ContinuousLinearMap.coe_coe] using LinearMap.mem_ker.mp hdiff
  exact (sub_eq_zero.mp hsub).symm

private lemma map_eq_bot_iff_le_ker {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {p : Submodule R M} {f : M →ₗ[R] N} :
    p.map f = ⊥ ↔ p ≤ LinearMap.ker f := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]; rfl

/-! ### Closed-domain operator parts and bounded-adjoint criteria -/

namespace Submodule

section ClosedGraphRelation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Closed Graph Theorem for linear relations:** a closed single-valued linear relation with full
domain between Banach spaces is the graph of a continuous linear map. -/
theorem exists_clm_graph_eq_of_isClosed_of_relDom_eq_top
    {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F)))
    (hdom : T.relDom = ⊤) (hind : T.relIndet = ⊥) :
    ∃ B : E →L[𝕜] F, T = B.toLinearMap.graph := by
  obtain ⟨f, hf⟩ := exists_eq_graph_iff.mpr ⟨hdom, hind⟩
  exact ⟨ContinuousLinearMap.ofIsClosedGraph (hf ▸ hT), by
    rw [ContinuousLinearMap.coe_ofIsClosedGraph, hf]⟩

end ClosedGraphRelation

section ClosedDomainHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If `T : Submodule 𝕜 (E × F)` is closed and `T.relDom` is closed in `E`, then `T` admits a
unique continuous operator part `B : ↥T.relDom →L[𝕜] F` taking values in `T.relIndetᗮ` with
`((e : E), B e) ∈ T` for every `e : T.relDom`. -/
theorem exists_bounded_operatorPart_of_isClosed_relDom
    {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F)))
    (hdom : IsClosed (T.relDom : Set E)) :
    ∃! B : ↥T.relDom →L[𝕜] F, ∀ e : T.relDom, ((e : E), B e) ∈ T ∧ B e ∈ T.relIndetᗮ := by
  have : CompleteSpace ↥T.relDom := hdom.completeSpace_coe
  have : CompleteSpace ↥T.relIndet := (isClosed_relIndet_of_isClosed hT).completeSpace_coe
  let S : Submodule 𝕜 (↥T.relDom × F) :=
    T.relCompLm T.relDom.subtype ⊓ (⊤ : Submodule 𝕜 ↥T.relDom).prod T.relIndetᗮ
  have hS_closed : IsClosed (S : Set (↥T.relDom × F)) := by
    have h1 : IsClosed ((T.relCompLm T.relDom.subtype : Submodule 𝕜 (↥T.relDom × F)) :
        Set (↥T.relDom × F)) :=
      hT.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    have h2 : IsClosed (((⊤ : Submodule 𝕜 ↥T.relDom).prod T.relIndetᗮ :
        Submodule 𝕜 (↥T.relDom × F)) : Set (↥T.relDom × F)) := by
      rw [prod_coe, top_coe]; exact isClosed_univ.prod T.relIndet.isClosed_orthogonal
    exact h1.inter h2
  have hS_dom : S.relDom = ⊤ := eq_top_iff.mpr fun e _ ↦ by
    obtain ⟨y, hy⟩ := mem_relDom.mp e.property
    let y' : F := T.relIndetᗮ.starProjection y
    have hdiff : y - y' ∈ T.relIndet := by
      have hsub : y - y' = T.relIndet.starProjection y := by
        simp only [y', starProjection_orthogonal_val, sub_sub_cancel]
      exact hsub ▸ T.relIndet.starProjection_apply_mem y
    have hmemT : ((e : E), y') ∈ T :=
      (by ext <;> simp : ((e : E), y') = ((e : E), y) - ((0 : E), y - y')) ▸
        T.sub_mem hy (mem_relIndet.mp hdiff)
    exact mem_relDom.mpr ⟨y', ⟨hmemT, ⟨trivial, T.relIndetᗮ.starProjection_apply_mem y⟩⟩⟩
  have hS_ind : S.relIndet = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    obtain ⟨hyT, ⟨-, hyorth⟩⟩ := mem_relIndet.mp hy
    exact T.relIndet.orthogonal_disjoint.eq_bot ▸
      (⟨mem_relIndet.mpr hyT, hyorth⟩ : y ∈ T.relIndet ⊓ T.relIndetᗮ)
  obtain ⟨B, hB⟩ := exists_clm_graph_eq_of_isClosed_of_relDom_eq_top hS_closed hS_dom hS_ind
  have hBe : ∀ e : T.relDom, ((e : E), B e) ∈ T ∧ B e ∈ T.relIndetᗮ := fun e ↦ by
    have hmem : (e, B e) ∈ S := by rw [hB, LinearMap.mem_graph_iff]; rfl
    exact ⟨hmem.1, hmem.2.2⟩
  refine ⟨B, hBe, fun B' hB' ↦ ContinuousLinearMap.ext fun e ↦ ?_⟩
  have hdiff_ind : B' e - B e ∈ T.relIndet := mem_relIndet.mpr <| by
    simpa only [Prod.mk_sub_mk, sub_self] using T.sub_mem (hB' e).1 (hBe e).1
  exact sub_eq_zero.mp <| (mem_bot 𝕜).mp <| T.relIndet.orthogonal_disjoint.eq_bot ▸
    (⟨hdiff_ind, T.relIndetᗮ.sub_mem (hB' e).2 (hBe e).2⟩ : B' e - B e ∈ T.relIndet ⊓ T.relIndetᗮ)

/-- If `T` is closed with closed domain, then `T.adjoint.relDom = T.relIndetᗮ`. -/
theorem relDom_adjoint_eq_orthogonal_relIndet_of_isClosed_relDom
    {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F)))
    (hdom : IsClosed (T.relDom : Set E)) :
    T.adjoint.relDom = T.relIndetᗮ := by
  have : CompleteSpace ↥T.relDom := hdom.completeSpace_coe
  obtain ⟨B, hB, -⟩ := exists_bounded_operatorPart_of_isClosed_relDom hT hdom
  refine le_antisymm ?_ fun k hk ↦ ?_
  · calc
      T.adjoint.relDom ≤ T.adjoint.relDom.topologicalClosure := le_topologicalClosure _
      _ = T.topologicalClosure.relIndetᗮ :=
        topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet T
      _ = T.relIndetᗮ := by rw [hT.submodule_topologicalClosure_eq]
  · refine mem_relDom.mpr ⟨(B.adjoint k : E), (mem_adjoint_iff T _).mpr fun a b hab ↦ ?_⟩
    let e : ↥T.relDom := ⟨a, mem_relDom.mpr ⟨b, hab⟩⟩
    have hdiff : b - B e ∈ T.relIndet := mem_relIndet.mpr <| by
      have hBe : (a, B e) ∈ T := (hB e).1
      simpa only [Prod.mk_sub_mk, sub_self] using T.sub_mem hab hBe
    have hbk : ⟪b, k⟫_𝕜 = ⟪B e, k⟫_𝕜 := sub_eq_zero.mp <|
      inner_sub_left (𝕜 := 𝕜) b (B e) k ▸ (mem_orthogonal T.relIndet k).mp hk (b - B e) hdiff
    rw [hbk, ← ContinuousLinearMap.adjoint_inner_right]; exact sub_self _

/-- If `T` is closed with closed domain, then `T.adjoint.relDom` is closed in `F`. -/
theorem isClosed_relDom_adjoint_of_isClosed_relDom
    {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F)))
    (hdom : IsClosed (T.relDom : Set E)) :
    IsClosed (T.adjoint.relDom : Set F) :=
  relDom_adjoint_eq_orthogonal_relIndet_of_isClosed_relDom hT hdom ▸ T.relIndet.isClosed_orthogonal

/-- For any linear relation `T : Submodule 𝕜 (E × F)` between Hilbert spaces, `T.adjoint.relDom` is
closed in `F` if and only if `T.topologicalClosure.relDom` is closed in `E`. -/
theorem isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure
    (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.adjoint.relDom : Set F) ↔ IsClosed (T.topologicalClosure.relDom : Set E) :=
  ⟨fun h ↦ adjoint_adjoint_eq_topologicalClosure_linear_relation T ▸
      isClosed_relDom_adjoint_of_isClosed_relDom (isClosed_adjoint T) h,
   fun h ↦ adjoint_topologicalClosure T ▸
      isClosed_relDom_adjoint_of_isClosed_relDom T.isClosed_topologicalClosure h⟩

/-- When `T.adjoint.relDom` is closed, `T.topologicalClosure.relDom` equals
`T.relDom.topologicalClosure`. -/
theorem relDom_topologicalClosure_eq_topologicalClosure_relDom_of_isClosed_relDom_adjoint
    {T : Submodule 𝕜 (E × F)} (hdom : IsClosed (T.adjoint.relDom : Set F)) :
    T.topologicalClosure.relDom = T.relDom.topologicalClosure := by
  have hcl := (isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure T).mp hdom
  rw [← hcl.submodule_topologicalClosure_eq, topologicalClosure_relDom_topologicalClosure]

/-- If `T.adjoint.relDom = ⊤`, then `T.topologicalClosure.relDom = T.relDom.topologicalClosure`,
`T` is closable, and `T.topologicalClosure` is the graph of a bounded linear operator
`B : ↥T.relDom.topologicalClosure →L[𝕜] F`. -/
theorem exists_clm_topologicalClosure_of_relDom_adjoint_eq_top
    {T : Submodule 𝕜 (E × F)} (hdom : T.adjoint.relDom = ⊤) :
    T.topologicalClosure.relDom = T.relDom.topologicalClosure ∧
      IsRelClosable T ∧
      ∃ B : ↥T.relDom.topologicalClosure →L[𝕜] F,
        ∀ (f : E) (g : F), (f, g) ∈ T.topologicalClosure ↔
          ∃ hf : f ∈ T.relDom.topologicalClosure, g = B ⟨f, hf⟩ := by
  have hdom_cl : IsClosed (T.adjoint.relDom : Set F) := by rw [hdom, top_coe]; exact isClosed_univ
  have hdom_eq := relDom_topologicalClosure_eq_topologicalClosure_relDom_of_isClosed_relDom_adjoint
    hdom_cl
  have hclos : IsRelClosable T := by
    rw [isRelClosable_iff, relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint, hdom,
      top_orthogonal_eq_bot]
  have hcl_dom := (isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure T).mp hdom_cl
  obtain ⟨B₀, hB₀, -⟩ :=
    exists_bounded_operatorPart_of_isClosed_relDom T.isClosed_topologicalClosure hcl_dom
  let e : ↥T.relDom.topologicalClosure ≃ₗᵢ[𝕜] ↥T.topologicalClosure.relDom :=
    LinearIsometryEquiv.ofEq _ _ hdom_eq.symm
  let B : ↥T.relDom.topologicalClosure →L[𝕜] F := B₀ ∘L e.toLinearIsometry.toContinuousLinearMap
  refine ⟨hdom_eq, hclos, B, fun f g ↦ ⟨fun hfg ↦ ?_, fun ⟨hf, hg⟩ ↦ hg ▸ (hB₀ (e ⟨f, hf⟩)).1⟩⟩
  have hf : f ∈ T.relDom.topologicalClosure := hdom_eq ▸ mem_relDom.mpr ⟨g, hfg⟩
  refine ⟨hf, sub_eq_zero.mp <| (mem_bot 𝕜).mp <| (isRelClosable_iff T).mp hclos ▸
    mem_relIndet.mpr ?_⟩
  have hBf : (f, B ⟨f, hf⟩) ∈ T.topologicalClosure := (hB₀ (e ⟨f, hf⟩)).1
  simpa only [Prod.mk_sub_mk, sub_self] using T.topologicalClosure.sub_mem hfg hBf

end ClosedDomainHilbert

end Submodule

/-! ### Fillmore–Williams infinite codimension and finite-codimension dense intersections -/

namespace ContinuousLinearMap

section FillmoreWilliams

variable {𝕜 E K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Fillmore–Williams theorem (infinite codimension of non-closed operator ranges):** if a
bounded linear operator `B : E →L[𝕜] K` between Hilbert spaces does not have closed range, then
the quotient of `cran B` by `ran B` is infinite-dimensional. -/
theorem not_finiteDimensional_quotient_of_not_isClosed_range
    {B : E →L[𝕜] K} (hnc : ¬ IsClosed (LinearMap.range B.toLinearMap : Set K)) :
    ¬ FiniteDimensional 𝕜
      ((LinearMap.range B.toLinearMap).topologicalClosure ⧸
        (LinearMap.range B.toLinearMap).comap
          (LinearMap.range B.toLinearMap).topologicalClosure.subtype) := by
  intro hfin
  let C : Submodule 𝕜 K := (LinearMap.range B.toLinearMap).topologicalClosure
  let R : Submodule 𝕜 ↥C := (LinearMap.range B.toLinearMap).comap C.subtype
  have hC_closed : IsClosed (C : Set K) :=
    (LinearMap.range B.toLinearMap).isClosed_topologicalClosure
  have : CompleteSpace ↥C := hC_closed.completeSpace_coe
  have : CompleteSpace ↥(LinearMap.ker B.toLinearMap) := B.isClosed_ker.completeSpace_coe
  have : CompleteSpace ↥(LinearMap.ker B.toLinearMap)ᗮ :=
    (LinearMap.ker B.toLinearMap).isClosed_orthogonal.completeSpace_coe
  obtain ⟨M, hcompl⟩ := Submodule.exists_isCompl R
  have : FiniteDimensional 𝕜 ↥M := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl R M hcompl)
  let B₀ : ↥(LinearMap.ker B.toLinearMap)ᗮ →L[𝕜] ↥C :=
    (B.comp (LinearMap.ker B.toLinearMap)ᗮ.subtypeL).codRestrict C
      fun u ↦ Submodule.le_topologicalClosure _ ⟨(u : E), rfl⟩
  have hB₀_ker : B₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hmem : (u : E) ∈ LinearMap.ker B.toLinearMap ⊓ (LinearMap.ker B.toLinearMap)ᗮ :=
      ⟨LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hu)), u.property⟩
    rw [(LinearMap.ker B.toLinearMap).orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext hmem)
  have hB₀_range : B₀.range = R := by
    ext x
    simp only [LinearMap.mem_range, coe_coe, Submodule.mem_comap, Submodule.coe_subtype, R]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨(u : E), congrArg Subtype.val hu⟩, fun ⟨e, he⟩ ↦
      ⟨(LinearMap.ker B.toLinearMap)ᗮ.orthogonalProjectionOnto e,
        Subtype.ext ((apply_starProjection_orthoKer B e).trans he)⟩⟩
  have hR_closed : IsClosed (R : Set ↥C) := hB₀_range ▸
    B₀.closed_complemented_range_of_isCompl_of_ker_eq_bot M (hB₀_range ▸ hcompl)
      (Submodule.isClosed_of_finiteDimensional M) hB₀_ker
  have hrange_eq : (LinearMap.range B.toLinearMap : Set K) = Subtype.val '' (R : Set ↥C) :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hy, rfl⟩,
      fun ⟨_, hx, hx'⟩ ↦ hx' ▸ hx⟩
  exact hnc (hrange_eq ▸ hC_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hR_closed)

/-- If `B : E →L[𝕜] K` does not have closed range, then for every `n : ℕ` there exists an
`n`-dimensional subspace `L ≤ cran B` disjoint from `ran B`. -/
theorem exists_finrank_eq_disjoint_of_not_isClosed_range
    {B : E →L[𝕜] K} (hnc : ¬ IsClosed (LinearMap.range B.toLinearMap : Set K)) (n : ℕ) :
    ∃ L : Submodule 𝕜 K,
      L ≤ (LinearMap.range B.toLinearMap).topologicalClosure ∧
      L ⊓ LinearMap.range B.toLinearMap = ⊥ ∧
      Module.finrank 𝕜 L = n := by
  let C : Submodule 𝕜 K := (LinearMap.range B.toLinearMap).topologicalClosure
  let R : Submodule 𝕜 ↥C := (LinearMap.range B.toLinearMap).comap C.subtype
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 (↥C ⧸ R) :=
    (Cardinal.natCast_lt_aleph0 (n := n)).le.trans <| by
      by_contra hlt
      exact not_finiteDimensional_quotient_of_not_isClosed_range hnc
        (Module.rank_lt_aleph0_iff.mp (lt_of_not_ge hlt))
  obtain ⟨q, hq⟩ := exists_linearIndependent_of_le_rank hrank
  choose v hv using fun i : Fin n ↦ R.mkQ_surjective (q i)
  have hv_li : LinearIndependent 𝕜 v := LinearIndependent.of_comp R.mkQ
    (show LinearIndependent 𝕜 (R.mkQ ∘ v) by simpa only [Function.comp_def, hv] using hq)
  let w : Fin n → K := fun i ↦ (v i : K)
  have hw_li : LinearIndependent 𝕜 w := hv_li.map' C.subtype (Submodule.ker_subtype C)
  refine ⟨Submodule.span 𝕜 (Set.range w),
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property),
    ?_, by rw [finrank_span_eq_card hw_li, Fintype.card_fin]⟩
  rw [Submodule.eq_bot_iff]; intro y ⟨hyL, hyB⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hyL
  let x : ↥C := c.sum fun i a ↦ a • v i
  have hx_val : (x : K) = y := hc ▸ (map_finsuppSum C.subtype c fun i a ↦ a • v i).trans rfl
  have hq0 : (c.sum fun i a ↦ a • q i) = 0 := by
    have hmk : R.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero R).mpr
      (show (x : K) ∈ LinearMap.range B.toLinearMap from hx_val.symm ▸ hyB)
    rw [← hmk]; simp only [x, Finsupp.sum, map_sum, map_smul, hv]
  have hc0 : c = 0 := linearIndependent_iff.mp hq c (by rwa [Finsupp.linearCombination_apply])
  rw [← hx_val]; simp [x, hc0]

end FillmoreWilliams

end ContinuousLinearMap

namespace Submodule

section FillmoreWilliamsRelation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If `T : Submodule 𝕜 (E × F)` has non-closed adjoint domain `T.adjoint.relDom`, then for every
`n : ℕ` there exists an `n`-dimensional subspace `L ≤ T.adjoint.relDom.topologicalClosure`
disjoint from `T.adjoint.relDom`. -/
theorem exists_finrank_eq_disjoint_relDom_adjoint
    {T : Submodule 𝕜 (E × F)} (hnc : ¬ IsClosed (T.adjoint.relDom : Set F)) (n : ℕ) :
    ∃ L : Submodule 𝕜 F,
      L ≤ T.adjoint.relDom.topologicalClosure ∧
      L ⊓ T.adjoint.relDom = ⊥ ∧
      Module.finrank 𝕜 L = n := by
  let e := WithLp.prodContinuousLinearEquiv 2 𝕜 F E
  let S : Submodule 𝕜 (WithLp 2 (F × E)) := T.adjoint.comap e.toLinearMap
  have : CompleteSpace ↥S := ((isClosed_adjoint T).preimage e.continuous).completeSpace_coe
  let B : ↥S →L[𝕜] F := (WithLp.fstL 2 𝕜 F E).comp S.subtypeL
  have hrange : LinearMap.range B.toLinearMap = T.adjoint.relDom := by
    ext k
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mem_relDom]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨(e p.val).2, (hp : (e p.val).1 =
        k) ▸ (p.property : ((e p.val).1, (e p.val).2) ∈ _)⟩,
      fun ⟨h, hkh⟩ ↦ ⟨⟨e.symm (k, h), ?_⟩, rfl⟩⟩
    change e (e.symm (k, h)) ∈ T.adjoint; rwa [e.apply_symm_apply]
  exact hrange ▸ ContinuousLinearMap.exists_finrank_eq_disjoint_of_not_isClosed_range
    (hrange.symm ▸ hnc) n

end FillmoreWilliamsRelation

section FiniteCodimensionDense

variable {𝕜 W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- In a Hilbert space `W`, intersecting a dense subspace `D` with the orthogonal complement `Lᗮ`
of a finite-dimensional subspace `L` remains dense in `Lᗮ`. -/
theorem topologicalClosure_inf_orthogonal_of_dense_of_finiteDimensional
    {D L : Submodule 𝕜 W} (hD : D.topologicalClosure = ⊤) [FiniteDimensional 𝕜 L] :
    (D ⊓ Lᗮ).topologicalClosure = Lᗮ := by
  have : CompleteSpace ↥L := L.isComplete_of_finiteDimensional.completeSpace_coe
  have hle : (D ⊓ Lᗮ).topologicalClosure ≤ Lᗮ :=
    topologicalClosure_minimal _ inf_le_right L.isClosed_orthogonal
  let M : Submodule 𝕜 W := (D ⊓ Lᗮ).topologicalClosure
  have : CompleteSpace ↥M := (D ⊓ Lᗮ).isClosed_topologicalClosure.completeSpace_coe
  refine le_antisymm hle fun w hwL ↦ ?_
  let w' : W := w - M.starProjection w
  have hw'_L : w' ∈ Lᗮ := Lᗮ.sub_mem hwL (hle (M.starProjection_apply_mem w))
  have hw'_orth : w' ∈ (D ⊓ Lᗮ)ᗮ :=
    orthogonal_le (le_topologicalClosure _) (sub_starProjection_mem_orthogonal w)
  suffices hw'_zero : w' = 0 from (sub_eq_zero.mp hw'_zero) ▸ M.starProjection_apply_mem w
  let f : ↥D →ₗ[𝕜] ↥L := L.orthogonalProjectionOnto.toLinearMap.comp D.subtype
  let φ : ↥D →ₗ[𝕜] 𝕜 := (innerSL 𝕜 w').toLinearMap.comp D.subtype
  have hker : LinearMap.ker f ≤ LinearMap.ker φ := fun x hx ↦
    LinearMap.mem_ker.mpr ((mem_orthogonal' (D ⊓ Lᗮ) w').mp hw'_orth (x : W)
      ⟨x.property, orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hx)⟩)
  obtain ⟨R', hcompl⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let π : ↥L →ₗ[𝕜] ↥(LinearMap.range f) := Submodule.projectionOnto (LinearMap.range f) R' hcompl
  let q : (↥D ⧸ LinearMap.ker f) →ₗ[𝕜] 𝕜 := (LinearMap.ker f).liftQ φ hker
  let ψ : ↥L →ₗ[𝕜] 𝕜 := (q.comp f.quotKerEquivRange.symm.toLinearMap).comp π
  let ψc : ↥L →L[𝕜] 𝕜 := ⟨ψ, ψ.continuous_of_finiteDimensional⟩
  let u : ↥L := (InnerProductSpace.toDual 𝕜 ↥L).symm ψc
  have hinner : ∀ x : D, ⟪w', (x : W)⟫_𝕜 = ⟪(u : W), (x : W)⟫_𝕜 := fun x ↦ by
    have h1 : ψc (f x) = φ x := by
      change q (f.quotKerEquivRange.symm (π (f x))) = φ x
      rw [Submodule.projectionOnto_apply_left hcompl ⟨f x, ⟨x, rfl⟩⟩,
        show f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩ = (LinearMap.ker f).mkQ x from
          f.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)]
      rfl
    have h2 : ψc (f x) = ⟪u, f x⟫_𝕜 := by
      have := DFunLike.congr_fun ((InnerProductSpace.toDual 𝕜 ↥L).apply_symm_apply ψc) (f x)
      simpa only [InnerProductSpace.toDual_apply_apply] using this.symm
    have h4 : ⟪(u : W), L.starProjection (x : W)⟫_𝕜 = ⟪(u : W), (x : W)⟫_𝕜 :=
      (sub_eq_zero.mp (inner_sub_right (𝕜 := 𝕜) (u : W) (x : W) (L.starProjection x) ▸
        (mem_orthogonal L _).mp (sub_starProjection_mem_orthogonal (x : W))
            (u : W) u.property)).symm
    exact h1.symm.trans (h2.trans h4)
  have hwu : w' = (u : W) := sub_eq_zero.mp <| (mem_bot 𝕜).mp <|
    topologicalClosure_eq_top_iff.mp hD ▸ ((mem_orthogonal' D _).mpr fun x hx ↦ by
      rw [inner_sub_left, hinner ⟨x, hx⟩, sub_self])
  exact (mem_bot 𝕜).mp (L.orthogonal_disjoint.eq_bot ▸ (⟨hwu ▸ u.property, hw'_L⟩ : w' ∈ L ⊓ Lᗮ))

end FiniteCodimensionDense

/-! ### Closability and singularity of postcomposed relations `R T` -/

section PostcompAlgebra

variable {𝕜 E F G : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [AddCommMonoid G] [Module 𝕜 G]

/-- Postcomposition `T.lmCompRel R` is single-valued iff `T.relIndet ≤ LinearMap.ker R`. -/
theorem relIndet_lmCompRel_eq_bot_iff (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    (T.lmCompRel R).relIndet = ⊥ ↔ T.relIndet ≤ LinearMap.ker R := by
  rw [relIndet_lmCompRel, map_eq_bot_iff_le_ker]

end PostcompAlgebra

section PostcompTopological

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- If `T.lmCompRel R.toLinearMap` is closable for a bounded linear operator `R : F →L[𝕜] G`, then
`T.topologicalClosure.relIndet ≤ LinearMap.ker R.toLinearMap`. -/
theorem relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] G}
    (hRT : IsRelClosable (T.lmCompRel R.toLinearMap)) :
    T.topologicalClosure.relIndet ≤ LinearMap.ker R.toLinearMap :=
  map_eq_bot_iff_le_ker.mp <| eq_bot_iff.mpr <|
    (relIndet_lmCompRel_topologicalClosure_le R T).trans ((isRelClosable_iff _).mp hRT).le

/-- If `T.lmCompRel R.toLinearMap` is closable and `T.topologicalClosure.relIndet ⊓ ker R = ⊥`,
then `T` is closable. -/
theorem isRelClosable_of_isRelClosable_lmCompRel_of_inf_ker_eq_bot
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] G}
    (hRT : IsRelClosable (T.lmCompRel R.toLinearMap))
    (hinf : T.topologicalClosure.relIndet ⊓ LinearMap.ker R.toLinearMap = ⊥) :
    IsRelClosable T := by
  rw [isRelClosable_iff, ← inf_eq_left.mpr
    (relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel hRT), hinf]

private lemma ker_eq_bot_of_isUnit {R : F →L[𝕜] F} (hR : IsUnit R) :
    LinearMap.ker R.toLinearMap = ⊥ := by
  obtain ⟨u, rfl⟩ := hR
  refine eq_bot_iff.mpr fun y hy ↦ (mem_bot 𝕜).mpr ?_
  have hinv := DFunLike.congr_fun u.inv_mul y
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    show (u : F →L[𝕜] F) y = 0 from LinearMap.mem_ker.mp hy, map_zero, one_apply_eq_self] at hinv
  exact hinv.symm

/-- Postcomposition by an invertible bounded operator `R : F →L[𝕜] F` preserves and reflects
closability. -/
theorem isRelClosable_lmCompRel_iff_of_isUnit
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsUnit R) :
    IsRelClosable (T.lmCompRel R.toLinearMap) ↔ IsRelClosable T := by
  refine ⟨fun hRT ↦ isRelClosable_of_isRelClosable_lmCompRel_of_inf_ker_eq_bot hRT
    (by rw [ker_eq_bot_of_isUnit hR, inf_bot_eq]), fun hT ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hR
  have hcomp : (T.lmCompRel (u : F →L[𝕜] F).toLinearMap).lmCompRel
      ((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F).toLinearMap = T := by
    rw [lmCompRel_comp, show (((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F).toLinearMap).comp
        (u : F →L[𝕜] F).toLinearMap = LinearMap.id from LinearMap.ext fun y ↦ by
      have h := DFunLike.congr_fun u.inv_mul y
      rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] at h,
      lmCompRel_id]
  exact isRelClosable_of_isRelClosable_lmCompRel_of_inf_ker_eq_bot (hcomp.symm ▸ hT)
    (by rw [ker_eq_bot_of_isUnit (Units.isUnit u⁻¹), inf_bot_eq])

end PostcompTopological

section PostcompSelfAdjointDomain

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Orthogonal decomposition of `(T.lmCompRel R.toLinearMap).adjoint.relDom` for self-adjoint
`R : F →L[𝕜] F`: `dom (R T)† = ker R ⊕ (cran R ∩ R⁻¹(dom T†))`. -/
theorem relDom_adjoint_lmCompRel_eq_ker_sup
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    (T.lmCompRel R.toLinearMap).adjoint.relDom =
        LinearMap.ker R.toLinearMap ⊔
          ((LinearMap.range R.toLinearMap).topologicalClosure ⊓
            T.adjoint.relDom.comap R.toLinearMap) ∧
      ((LinearMap.range R.toLinearMap).topologicalClosure ⊓
        T.adjoint.relDom.comap R.toLinearMap) ≤ (LinearMap.ker R.toLinearMap)ᗮ ∧
      LinearMap.ker R.toLinearMap ⊓
        ((LinearMap.range R.toLinearMap).topologicalClosure ⊓
          T.adjoint.relDom.comap R.toLinearMap) = ⊥ := by
  have : CompleteSpace ↥(LinearMap.ker R.toLinearMap) := R.isClosed_ker.completeSpace_coe
  have hker_orth : (LinearMap.ker R.toLinearMap)ᗮ =
      (LinearMap.range R.toLinearMap).topologicalClosure := by
    rw [ContinuousLinearMap.orthogonal_ker, hR.adjoint_eq]
  have hD_le : (LinearMap.range R.toLinearMap).topologicalClosure ⊓
      T.adjoint.relDom.comap R.toLinearMap ≤ (LinearMap.ker R.toLinearMap)ᗮ :=
    inf_le_left.trans_eq hker_orth.symm
  refine ⟨?_, hD_le, eq_bot_iff.mpr <| (inf_le_inf_left _ hD_le).trans
    (LinearMap.ker R.toLinearMap).orthogonal_disjoint.eq_bot.le⟩
  rw [adjoint_clmCompRel, hR.adjoint_eq, relDom_relCompLm]
  refine le_antisymm (fun k hk ↦ ?_) (sup_le (fun k hk ↦ mem_comap.mpr <| by
    have hRk : R k = 0 := LinearMap.mem_ker.mp hk
    simpa only [ContinuousLinearMap.coe_coe, hRk] using zero_mem _) inf_le_right)
  exact ((LinearMap.ker R.toLinearMap).starProjection_add_starProjection_orthogonal k).symm ▸
    mem_sup.mpr ⟨_, (LinearMap.ker R.toLinearMap).starProjection_apply_mem k, _,
      ⟨hker_orth ▸ (LinearMap.ker R.toLinearMap)ᗮ.starProjection_apply_mem k,
        mem_comap.mpr ((apply_starProjection_orthoKer R k).symm ▸ mem_comap.mp hk)⟩, rfl⟩

/-- Image identities `R (dom (R T)†) = R (cran R ∩ R⁻¹(dom T†)) = ran R ∩ dom T†` for self-adjoint
`R : F →L[𝕜] F`. -/
theorem map_relDom_adjoint_lmCompRel
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    ((T.lmCompRel R.toLinearMap).adjoint.relDom).map R.toLinearMap =
        LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom ∧
      ((LinearMap.range R.toLinearMap).topologicalClosure ⊓
        T.adjoint.relDom.comap R.toLinearMap).map R.toLinearMap =
        LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom := by
  have h1 : ((T.lmCompRel R.toLinearMap).adjoint.relDom).map R.toLinearMap =
      LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom := by
    rw [adjoint_clmCompRel, hR.adjoint_eq, relDom_relCompLm, map_comap_eq]
  refine ⟨h1, ?_⟩
  rw [← h1, (relDom_adjoint_lmCompRel_eq_ker_sup (T := T) hR).1, map_sup,
    map_eq_bot_iff_le_ker.mpr le_rfl, bot_sup_eq]

end PostcompSelfAdjointDomain

section PostcompSelfAdjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma topologicalClosure_sup_eq_top_iff_of_le_orthogonal
    {K D : Submodule 𝕜 F} [K.HasOrthogonalProjection] (hKcl : IsClosed (K : Set F))
    (hD : D ≤ Kᗮ) :
    (K ⊔ D).topologicalClosure = ⊤ ↔ D.topologicalClosure = Kᗮ := by
  have : CompleteSpace ↥K := hKcl.completeSpace_coe
  have hsup_orth : (K ⊔ D)ᗮ = Kᗮ ⊓ Dᗮ := le_antisymm
    (le_inf (orthogonal_le le_sup_left) (orthogonal_le le_sup_right))
    fun x ⟨hxK, hxD⟩ ↦ (mem_orthogonal _ x).mpr fun y hy ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hy
      rw [inner_add_left, (mem_orthogonal K x).mp hxK a ha,
        (mem_orthogonal D x).mp hxD b hb, add_zero]
  rw [topologicalClosure_eq_top_iff, hsup_orth]
  refine ⟨fun hbot ↦ ?_, fun hcl ↦ by
    rw [show Dᗮ = K by rw [← orthogonal_closure, hcl, K.orthogonal_orthogonal], inf_comm,
      K.orthogonal_disjoint.eq_bot]⟩
  have hDorth : Dᗮ = K := le_antisymm (fun x hx ↦ by
    have hx₁_D : Kᗮ.starProjection x ∈ Dᗮ := by
      rw [starProjection_orthogonal_val]
      exact Dᗮ.sub_mem hx
        ((K.orthogonal_orthogonal ▸ orthogonal_le hD) (K.starProjection_apply_mem x))
    have hx₁_zero : Kᗮ.starProjection x = 0 := (mem_bot 𝕜).mp <|
      hbot ▸ (⟨Kᗮ.starProjection_apply_mem x, hx₁_D⟩ : Kᗮ.starProjection x ∈ Kᗮ ⊓ Dᗮ)
    rw [← K.starProjection_add_starProjection_orthogonal x, hx₁_zero, add_zero]
    exact K.starProjection_apply_mem x) (K.orthogonal_orthogonal ▸ orthogonal_le hD)
  rw [← orthogonal_orthogonal_eq_closure, hDorth]

/-- For self-adjoint `R : F →L[𝕜] F`, `T.lmCompRel R.toLinearMap` is closable iff
`cran R ∩ R⁻¹(dom T†)` is dense in `cran R`. -/
theorem isRelClosable_lmCompRel_iff
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    IsRelClosable (T.lmCompRel R.toLinearMap) ↔
      ((LinearMap.range R.toLinearMap).topologicalClosure ⊓
        T.adjoint.relDom.comap R.toLinearMap).topologicalClosure =
        (LinearMap.range R.toLinearMap).topologicalClosure := by
  have : CompleteSpace ↥(LinearMap.ker R.toLinearMap) := R.isClosed_ker.completeSpace_coe
  have hker_orth : (LinearMap.ker R.toLinearMap)ᗮ =
      (LinearMap.range R.toLinearMap).topologicalClosure := by
    rw [ContinuousLinearMap.orthogonal_ker, hR.adjoint_eq]
  obtain ⟨hsup, hD_le, -⟩ := relDom_adjoint_lmCompRel_eq_ker_sup (T := T) hR
  rw [isRelClosable_iff_dense_relDom_adjoint, dense_iff_topologicalClosure_eq_top, hsup,
    topologicalClosure_sup_eq_top_iff_of_le_orthogonal R.isClosed_ker hD_le, hker_orth]

/-- If `R` is self-adjoint and `T.lmCompRel R.toLinearMap` is closable, then `ran R ∩ dom T†` is
dense in `cran R`. -/
theorem topologicalClosure_range_inf_relDom_adjoint_of_isRelClosable_lmCompRel
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hRT : IsRelClosable (T.lmCompRel R.toLinearMap)) :
    (LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom).topologicalClosure =
      (LinearMap.range R.toLinearMap).topologicalClosure := by
  have : CompleteSpace ↥(LinearMap.ker R.toLinearMap) := R.isClosed_ker.completeSpace_coe
  have hker_orth : (LinearMap.ker R.toLinearMap)ᗮ =
      (LinearMap.range R.toLinearMap).topologicalClosure := by
    rw [ContinuousLinearMap.orthogonal_ker, hR.adjoint_eq]
  let D := (LinearMap.range R.toLinearMap).topologicalClosure ⊓ T.adjoint.relDom.comap R.toLinearMap
  refine le_antisymm
    (topologicalClosure_minimal _ (inf_le_left.trans (le_topologicalClosure _))
      (LinearMap.range R.toLinearMap).isClosed_topologicalClosure)
    (topologicalClosure_minimal _ ?_
      (LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom).isClosed_topologicalClosure)
  rintro _ ⟨x, rfl⟩
  have hx₁_cl : (LinearMap.ker R.toLinearMap)ᗮ.starProjection x ∈ closure (D : Set F) := by
    rw [← topologicalClosure_coe, (isRelClosable_lmCompRel_iff hR).mp hRT, ← hker_orth]
    exact (LinearMap.ker R.toLinearMap)ᗮ.starProjection_apply_mem x
  change R x ∈ _
  rw [← apply_starProjection_orthoKer R x, ← (map_relDom_adjoint_lmCompRel (T := T) hR).2,
    ← SetLike.mem_coe, topologicalClosure_coe, map_coe]
  exact image_closure_subset_closure_image R.continuous ⟨_, hx₁_cl, rfl⟩

/-- For self-adjoint `R : F →L[𝕜] F`, `ran R ≤ cdom T†` iff `mul T** ≤ ker R`. -/
theorem range_le_topologicalClosure_relDom_adjoint_iff_relIndet_le_ker
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    LinearMap.range R.toLinearMap ≤ T.adjoint.relDom.topologicalClosure ↔
      T.topologicalClosure.relIndet ≤ LinearMap.ker R.toLinearMap := by
  have hker_orth : (LinearMap.ker R.toLinearMap)ᗮ =
      (LinearMap.range R.toLinearMap).topologicalClosure := by
    rw [ContinuousLinearMap.orthogonal_ker, hR.adjoint_eq]
  have hran_orth : (LinearMap.range R.toLinearMap)ᗮ = LinearMap.ker R.toLinearMap := by
    rw [ContinuousLinearMap.orthogonal_range, hR.adjoint_eq]
  rw [topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet]
  exact ⟨fun h ↦ (le_orthogonal_orthogonal _).trans ((orthogonal_le h).trans_eq hran_orth),
    fun h ↦ (le_topologicalClosure _).trans (hker_orth.symm.trans_le (orthogonal_le h))⟩

/-- If `R` is self-adjoint and `T.lmCompRel R.toLinearMap` is closable, then `ran R ≤ cdom T†`. -/
theorem range_le_topologicalClosure_relDom_adjoint_of_isRelClosable_lmCompRel
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hRT : IsRelClosable (T.lmCompRel R.toLinearMap)) :
    LinearMap.range R.toLinearMap ≤ T.adjoint.relDom.topologicalClosure :=
  (range_le_topologicalClosure_relDom_adjoint_iff_relIndet_le_ker hR).mpr
    (relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel hRT)

/-- When `R` is self-adjoint with closed range, `T.lmCompRel R.toLinearMap` is closable iff
`ran R ∩ dom T†` is dense in `cran R`. -/
theorem isRelClosable_lmCompRel_iff_closure_range_inf_of_isClosed_range
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hcl : IsClosed (LinearMap.range R.toLinearMap : Set F)) :
    IsRelClosable (T.lmCompRel R.toLinearMap) ↔
      (LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom).topologicalClosure =
        (LinearMap.range R.toLinearMap).topologicalClosure := by
  refine ⟨topologicalClosure_range_inf_relDom_adjoint_of_isRelClosable_lmCompRel hR, fun h ↦ ?_⟩
  rw [isRelClosable_lmCompRel_iff hR]
  let C : Submodule 𝕜 F := LinearMap.range R.toLinearMap
  have hC_cl : C.topologicalClosure = C := hcl.submodule_topologicalClosure_eq
  have : CompleteSpace ↥C := hcl.completeSpace_coe
  have : CompleteSpace ↥(LinearMap.ker R.toLinearMap) := R.isClosed_ker.completeSpace_coe
  have hker_orth : (LinearMap.ker R.toLinearMap)ᗮ = C := by
    rw [ContinuousLinearMap.orthogonal_ker, hR.adjoint_eq, hC_cl]
  let RC : ↥C →L[𝕜] ↥C := (R.comp C.subtypeL).codRestrict C fun u ↦ ⟨(u : F), rfl⟩
  have hRC_ker : RC.ker = ⊥ := eq_bot_iff.mpr fun u hu ↦ by
    have hmem : (u : F) ∈ LinearMap.ker R.toLinearMap ⊓ (LinearMap.ker R.toLinearMap)ᗮ :=
      ⟨LinearMap.mem_ker.mpr (congrArg Subtype.val
          (LinearMap.mem_ker.mp hu)), hker_orth.symm ▸ u.property⟩
    rw [(LinearMap.ker R.toLinearMap).orthogonal_disjoint.eq_bot, mem_bot] at hmem
    exact (mem_bot 𝕜).mpr (Subtype.ext hmem)
  have hRC_range : RC.range = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨⟨(LinearMap.ker R.toLinearMap)ᗮ.starProjection x,
      hker_orth ▸ (LinearMap.ker R.toLinearMap)ᗮ.starProjection_apply_mem x⟩,
      Subtype.ext ((apply_starProjection_orthoKer R x).trans hx)⟩
  let e : ↥C ≃L[𝕜] ↥C := ContinuousLinearEquiv.ofBijective RC hRC_ker hRC_range
  rw [hC_cl] at h ⊢
  refine le_antisymm (topologicalClosure_minimal _ inf_le_left hcl) fun y hyC ↦ ?_
  let ysub : ↥C := ⟨y, hyC⟩
  have hval : (e ysub : F) ∈ closure ((C ⊓ T.adjoint.relDom : Submodule 𝕜 F) : Set F) := by
    rw [← topologicalClosure_coe, h]; exact (e ysub).property
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hval
  let v : ℕ → ↥C := fun n ↦ ⟨u n, (hu n).1⟩
  have hvlim : Filter.Tendsto v Filter.atTop (nhds (e ysub)) := tendsto_subtype_rng.mpr hulim
  have hwlim : Filter.Tendsto (fun n ↦ (e.symm (v n) : F)) Filter.atTop (nhds y) := by
    have h1 := (e.symm.continuous.tendsto (e ysub)).comp hvlim
    rw [e.symm_apply_apply] at h1
    exact continuous_subtypeVal.continuousAt.tendsto.comp h1
  refine mem_closure_of_tendsto hwlim (Filter.Eventually.of_forall fun n ↦ ⟨(e.symm
      (v n)).property, ?_⟩)
  change R (e.symm (v n) : F) ∈ T.adjoint.relDom
  have hev : R (e.symm (v n) : F) = u n := congrArg Subtype.val (e.apply_symm_apply (v n))
  exact hev.symm ▸ (hu n).2

/-- When `R` is self-adjoint and `T.adjoint.relDom` is closed, `T.lmCompRel R.toLinearMap` is
closable iff `ran R ≤ dom T†`. -/
theorem isRelClosable_lmCompRel_iff_range_le_of_isClosed_relDom_adjoint
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hdom : IsClosed (T.adjoint.relDom : Set F)) :
    IsRelClosable (T.lmCompRel R.toLinearMap) ↔
      LinearMap.range R.toLinearMap ≤ T.adjoint.relDom := by
  refine ⟨fun hRT ↦ hdom.submodule_topologicalClosure_eq ▸
      range_le_topologicalClosure_relDom_adjoint_of_isRelClosable_lmCompRel hR hRT, fun hle ↦ ?_⟩
  rw [isRelClosable_iff_dense_relDom_adjoint, dense_iff_topologicalClosure_eq_top]
  have htop : (T.lmCompRel R.toLinearMap).adjoint.relDom = ⊤ := by
    rw [adjoint_clmCompRel, hR.adjoint_eq, relDom_relCompLm, eq_top_iff]
    exact fun k _ ↦ mem_comap.mpr (hle ⟨k, rfl⟩)
  rw [htop]; exact top_le_iff.mp (le_topologicalClosure _)

/-- When `R` is self-adjoint, `T.adjoint.relDom` is closed, and `T.lmCompRel R.toLinearMap` is
closable, `(T.lmCompRel R.toLinearMap).topologicalClosure` is the graph of a bounded linear
operator `B : ↥T.relDom.topologicalClosure →L[𝕜] F`. -/
theorem exists_clm_topologicalClosure_lmCompRel_of_isClosed_relDom_adjoint
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hdom : IsClosed (T.adjoint.relDom : Set F))
    (hRT : IsRelClosable (T.lmCompRel R.toLinearMap)) :
    (T.lmCompRel R.toLinearMap).topologicalClosure.relDom = T.relDom.topologicalClosure ∧
      ∃ B : ↥T.relDom.topologicalClosure →L[𝕜] F,
        ∀ (f : E) (g : F), (f, g) ∈ (T.lmCompRel R.toLinearMap).topologicalClosure ↔
          ∃ hf : f ∈ T.relDom.topologicalClosure, g = B ⟨f, hf⟩ := by
  have hle := (isRelClosable_lmCompRel_iff_range_le_of_isClosed_relDom_adjoint hR hdom).mp hRT
  have htop : (T.lmCompRel R.toLinearMap).adjoint.relDom = ⊤ := by
    rw [adjoint_clmCompRel, hR.adjoint_eq, relDom_relCompLm, eq_top_iff]
    exact fun k _ ↦ mem_comap.mpr (hle ⟨k, rfl⟩)
  obtain ⟨hdom_eq, -, hB⟩ := exists_clm_topologicalClosure_of_relDom_adjoint_eq_top htop
  rw [relDom_lmCompRel] at hdom_eq hB; exact ⟨hdom_eq, hB⟩

/-- For self-adjoint `R : F →L[𝕜] F`, `T.lmCompRel R.toLinearMap` is singular iff
`ran R ∩ dom T† ≤ ker T†`. -/
theorem isRelSingular_lmCompRel_iff
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    IsRelSingular (T.lmCompRel R.toLinearMap) ↔
      LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom ≤ T.adjoint.relKer := by
  rw [isRelSingular_iff_relDom_adjoint_le_relKer_adjoint,
    show (T.lmCompRel R.toLinearMap).adjoint.relKer = T.adjoint.relKer.comap R.toLinearMap by
      rw [adjoint_clmCompRel, hR.adjoint_eq, relKer_relCompLm],
    ← map_le_iff_le_comap, (map_relDom_adjoint_lmCompRel hR).1]

/-- If `R` is self-adjoint and `T` has dense range, then `T.lmCompRel R.toLinearMap` is singular
iff `ran R ∩ dom T† = ⊥`. -/
theorem isRelSingular_lmCompRel_iff_of_dense_relRange
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R)
    (hrange : T.relRange.topologicalClosure = ⊤) :
    IsRelSingular (T.lmCompRel R.toLinearMap) ↔
      LinearMap.range R.toLinearMap ⊓ T.adjoint.relDom = ⊥ := by
  rw [isRelSingular_lmCompRel_iff hR, relKer_adjoint,
    topologicalClosure_eq_top_iff.mp hrange, le_bot_iff]

/-- Alternative closability criterion for `T.lmCompRel R.toLinearMap` (self-adjoint `R`):
`T.lmCompRel R.toLinearMap` is closable iff `mul T** ≤ ker R` and `cdom T† ∩ R⁻¹(dom T†)` is dense
in `cdom T†`. -/
theorem isRelClosable_lmCompRel_iff_relIndet_le_ker_and_closure_cdom
    {T : Submodule 𝕜 (E × F)} {R : F →L[𝕜] F} (hR : IsSelfAdjoint R) :
    IsRelClosable (T.lmCompRel R.toLinearMap) ↔
      T.topologicalClosure.relIndet ≤ LinearMap.ker R.toLinearMap ∧
        (T.adjoint.relDom.topologicalClosure ⊓
          T.adjoint.relDom.comap R.toLinearMap).topologicalClosure =
          T.adjoint.relDom.topologicalClosure := by
  let M : Submodule 𝕜 F := T.topologicalClosure.relIndet
  have hMcl : IsClosed (M : Set F) := isClosed_relIndet_topologicalClosure T
  have hMorth : Mᗮ = T.adjoint.relDom.topologicalClosure :=
    (topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet T).symm
  have hdom_adj : (T.lmCompRel R.toLinearMap).adjoint.relDom =
      T.adjoint.relDom.comap R.toLinearMap := by
    rw [adjoint_clmCompRel, hR.adjoint_eq, relDom_relCompLm]
  let D' : Submodule 𝕜 F := Mᗮ ⊓ T.adjoint.relDom.comap R.toLinearMap
  have hdecomp : M ≤ LinearMap.ker R.toLinearMap →
      T.adjoint.relDom.comap R.toLinearMap = M ⊔ D' := fun hMker ↦
    le_antisymm (fun k hk ↦ by
      have hk_eq := (M.starProjection_add_starProjection_orthogonal k).symm
      have hRk₁ : R (Mᗮ.starProjection k) = R k := by
        have h1 : R k = R (M.starProjection k) + R (Mᗮ.starProjection k) := by
          rw [← map_add, ← hk_eq]
        have h0 : R (M.starProjection k) = 0 :=
          LinearMap.mem_ker.mp (hMker (M.starProjection_apply_mem k))
        rw [h1, h0, zero_add]
      exact hk_eq ▸ mem_sup.mpr ⟨_, M.starProjection_apply_mem k, _,
        ⟨Mᗮ.starProjection_apply_mem k, mem_comap.mpr (hRk₁.symm ▸ mem_comap.mp hk)⟩, rfl⟩)
      (sup_le (fun k hk ↦ mem_comap.mpr <| by
        have hRk : R k = 0 := LinearMap.mem_ker.mp (hMker hk)
        simpa only [ContinuousLinearMap.coe_coe, hRk] using zero_mem _) inf_le_right)
  refine ⟨fun hRT ↦ ?_, fun ⟨hMker, hcl⟩ ↦ ?_⟩
  · have hMker := relIndet_topologicalClosure_le_ker_of_isRelClosable_lmCompRel hRT
    refine ⟨hMker, ?_⟩
    rw [isRelClosable_iff_dense_relDom_adjoint, dense_iff_topologicalClosure_eq_top, hdom_adj,
      hdecomp hMker, topologicalClosure_sup_eq_top_iff_of_le_orthogonal hMcl inf_le_left] at hRT
    simpa only [D', hMorth] using hRT
  · rw [isRelClosable_iff_dense_relDom_adjoint, dense_iff_topologicalClosure_eq_top, hdom_adj,
      hdecomp hMker, topologicalClosure_sup_eq_top_iff_of_le_orthogonal hMcl inf_le_left]
    simpa only [D', hMorth] using hcl

end PostcompSelfAdjoint

/-! ### Canonical Lebesgue decomposition and relation domination -/

section CanonicalLebesgueDef

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The orthogonal projection `P₀ : F →L[𝕜] F` onto the closed multivalued part
`T.topologicalClosure.relIndet` of a linear relation `T : Submodule 𝕜 (E × F)`. -/
def relSingProj (T : Submodule 𝕜 (E × F)) : F →L[𝕜] F :=
  T.topologicalClosure.relIndet.starProjection

/-- Definitional expansion of `Submodule.relSingProj`. -/
theorem relSingProj_def (T : Submodule 𝕜 (E × F)) :
    T.relSingProj = T.topologicalClosure.relIndet.starProjection := rfl

/-- `T.relSingProj` is an orthogonal (self-adjoint idempotent) projection. -/
theorem isStarProjection_relSingProj (T : Submodule 𝕜 (E × F)) :
    IsStarProjection T.relSingProj := isStarProjection_starProjection

theorem relSingProj_apply_mem (T : Submodule 𝕜 (E × F)) (y : F) :
    T.relSingProj y ∈ T.topologicalClosure.relIndet :=
  T.topologicalClosure.relIndet.starProjection_apply_mem y

theorem relSingProj_eq_self_iff (T : Submodule 𝕜 (E × F)) {y : F} :
    T.relSingProj y = y ↔ y ∈ T.topologicalClosure.relIndet :=
  starProjection_eq_self_iff

/-- The range of `T.relSingProj` equals `T.topologicalClosure.relIndet`. -/
@[simp]
theorem range_relSingProj (T : Submodule 𝕜 (E × F)) :
    LinearMap.range T.relSingProj.toLinearMap = T.topologicalClosure.relIndet :=
  Submodule.range_starProjection T.topologicalClosure.relIndet

/-- The kernel of `1 - T.relSingProj` equals `T.topologicalClosure.relIndet`. -/
theorem ker_one_sub_relSingProj (T : Submodule 𝕜 (E × F)) :
    LinearMap.ker (1 - T.relSingProj).toLinearMap = T.topologicalClosure.relIndet := by
  have : CompleteSpace ↥T.topologicalClosure.relIndet :=
    (isClosed_relIndet_topologicalClosure T).completeSpace_coe
  rw [relSingProj_def, ← starProjection_orthogonal', ker_starProjection, orthogonal_orthogonal]

/-- The canonical regular part `T_reg = (1 - P₀) T` of a linear relation `T`. -/
def relRegPart (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 (E × F) :=
  T.lmCompRel (1 - T.relSingProj).toLinearMap

/-- Definitional expansion of `Submodule.relRegPart`. -/
theorem relRegPart_def (T : Submodule 𝕜 (E × F)) :
    T.relRegPart = T.lmCompRel (1 - T.relSingProj).toLinearMap := rfl

@[simp, grind =]
theorem mem_relRegPart {T : Submodule 𝕜 (E × F)} {p : E × F} :
    p ∈ T.relRegPart ↔ ∃ y : F, (p.1, y) ∈ T ∧ y - T.relSingProj y = p.2 := by
  simp only [relRegPart_def, mem_lmCompRel, ContinuousLinearMap.coe_coe, sub_apply,
    one_apply_eq_self]

/-- The canonical singular part `T_sing = P₀ T` of a linear relation `T`. -/
def relSingPart (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 (E × F) :=
  T.lmCompRel T.relSingProj.toLinearMap

/-- Definitional expansion of `Submodule.relSingPart`. -/
theorem relSingPart_def (T : Submodule 𝕜 (E × F)) :
    T.relSingPart = T.lmCompRel T.relSingProj.toLinearMap := rfl

@[simp, grind =]
theorem mem_relSingPart {T : Submodule 𝕜 (E × F)} {p : E × F} :
    p ∈ T.relSingPart ↔ ∃ y : F, (p.1, y) ∈ T ∧ T.relSingProj y = p.2 := by
  simp only [relSingPart_def, mem_lmCompRel, ContinuousLinearMap.coe_coe]

@[simp]
theorem relDom_relRegPart (T : Submodule 𝕜 (E × F)) : T.relRegPart.relDom = T.relDom :=
  relDom_lmCompRel T _

@[simp]
theorem relDom_relSingPart (T : Submodule 𝕜 (E × F)) : T.relSingPart.relDom = T.relDom :=
  relDom_lmCompRel T _

/-- If `T` is closable, its canonical regular part equals `T`. -/
theorem relRegPart_eq_self_of_isRelClosable {T : Submodule 𝕜 (E × F)} (hT : IsRelClosable T) :
    T.relRegPart = T := by
  have hP0 : T.relSingProj = 0 := ContinuousLinearMap.ext fun y ↦ by
    have hy := T.relSingProj_apply_mem y
    rw [(isRelClosable_iff T).mp hT, mem_bot] at hy; exact hy
  rw [relRegPart_def, hP0, sub_zero]; exact lmCompRel_id T

/-- If `T` is closable, its canonical singular part has trivial range. -/
theorem relSingPart_relRange_eq_bot_of_isRelClosable {T : Submodule 𝕜 (E × F)}
    (hT : IsRelClosable T) :
    T.relSingPart.relRange = ⊥ := by
  rw [relSingPart_def, relRange_lmCompRel, eq_bot_iff]
  rintro _ ⟨y, -, rfl⟩; exact (isRelClosable_iff T).mp hT ▸ T.relSingProj_apply_mem y

end CanonicalLebesgueDef

section CanonicalLebesgueTopGroup

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma relRegPart_le_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    T.relRegPart ≤ T.topologicalClosure := fun ⟨x, _⟩ hxy ↦ by
  obtain ⟨y₀, hy₀, rfl⟩ := mem_relRegPart.mp hxy
  exact (by ext <;> simp : (x, y₀ - T.relSingProj y₀) = (x, y₀) - ((0 : E), T.relSingProj y₀)) ▸
    T.topologicalClosure.sub_mem (T.le_topologicalClosure hy₀)
      (mem_relIndet.mp (T.relSingProj_apply_mem y₀))

private lemma relRegPart_snd_mem_orthogonal {T : Submodule 𝕜 (E × F)} {x : E} {y : F}
    (hxy : (x, y) ∈ T.relRegPart) : y ∈ T.topologicalClosure.relIndetᗮ := by
  obtain ⟨y₀, -, rfl⟩ := mem_relRegPart.mp hxy
  simpa only [relSingProj_def, ← starProjection_orthogonal_val] using
    T.topologicalClosure.relIndetᗮ.starProjection_apply_mem y₀

/-- The closure of the canonical regular part coincides with the canonical regular part of the
closure: `T.relRegPart.topologicalClosure = T.topologicalClosure.relRegPart`. -/
theorem topologicalClosure_relRegPart_eq (T : Submodule 𝕜 (E × F)) :
    T.relRegPart.topologicalClosure = T.topologicalClosure.relRegPart := by
  have hPeq : T.topologicalClosure.relSingProj = T.relSingProj := by
    simp only [relSingProj_def, T.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
  refine le_antisymm ?_ (by rw [relRegPart_def, relRegPart_def, hPeq]; exact
    lmCompRel_topologicalClosure_le (1 - T.relSingProj) T)
  have hprod_cl : IsClosed (((⊤ : Submodule 𝕜 E).prod T.topologicalClosure.relIndetᗮ :
      Submodule 𝕜 (E × F)) : Set (E × F)) := by
    rw [prod_coe, top_coe]
    exact isClosed_univ.prod T.topologicalClosure.relIndet.isClosed_orthogonal
  have hboth : T.relRegPart.topologicalClosure ≤
      T.topologicalClosure ⊓ (⊤ : Submodule 𝕜 E).prod T.topologicalClosure.relIndetᗮ :=
    le_inf (topologicalClosure_minimal _ (relRegPart_le_topologicalClosure T)
        T.isClosed_topologicalClosure)
      (topologicalClosure_minimal _
        (fun ⟨_, _⟩ hxy ↦ ⟨trivial, relRegPart_snd_mem_orthogonal hxy⟩) hprod_cl)
  intro ⟨x, y⟩ hxy
  obtain ⟨hxy_cl, ⟨-, hy_orth⟩⟩ := hboth hxy
  refine mem_relRegPart.mpr ⟨y, hxy_cl, ?_⟩
  rw [hPeq, relSingProj_def, ← starProjection_orthogonal_val]
  exact starProjection_eq_self_iff.mpr hy_orth

/-- Domain identities for the closure and canonical regular part:
`dom T** = dom (T**)_reg = dom (T_reg)**`. -/
theorem relDom_topologicalClosure_relRegPart_eq (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relDom = T.topologicalClosure.relRegPart.relDom ∧
      T.topologicalClosure.relDom = T.relRegPart.topologicalClosure.relDom :=
  ⟨(relDom_relRegPart T.topologicalClosure).symm, by
    rw [topologicalClosure_relRegPart_eq, relDom_relRegPart]⟩

/-- **Canonical Lebesgue decomposition:** every linear relation `T : Submodule 𝕜 (E × F)`
decomposes as the operator-wise sum `T = T.relRegPart.relAdd T.relSingPart`. -/
theorem eq_relAdd_relRegPart_relSingPart (T : Submodule 𝕜 (E × F)) :
    T = T.relRegPart.relAdd T.relSingPart := by
  have hsub : T ≤ T.relRegPart.relAdd T.relSingPart := fun ⟨_, y⟩ hxy ↦
    mem_relAdd.mpr ⟨y - T.relSingProj y, T.relSingProj y,
      mem_relRegPart.mpr ⟨y, hxy, rfl⟩, mem_relSingPart.mpr ⟨y, hxy, rfl⟩, sub_add_cancel _ _⟩
  rw [rel_eq_relAdd_iff_relIndet_le hsub (relDom_relRegPart T).symm (relDom_relSingPart T).symm]
  refine ⟨?_, ?_⟩
  · rw [relRegPart_def, relIndet_lmCompRel, map_eq_bot_iff_le_ker.mpr (by
      rw [ker_one_sub_relSingProj]; exact relIndet_mono T.le_topologicalClosure)]
    exact bot_le
  · rw [relSingPart_def, relIndet_lmCompRel]
    rintro _ ⟨y, hy, rfl⟩
    rw [ContinuousLinearMap.coe_coe,
      (relSingProj_eq_self_iff T).mpr (relIndet_mono T.le_topologicalClosure hy)]
    exact hy

end CanonicalLebesgueTopGroup

section CanonicalLebesgueHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The kernel of `T.relSingProj` equals `T.adjoint.relDom.topologicalClosure`. -/
@[simp]
theorem ker_relSingProj (T : Submodule 𝕜 (E × F)) :
    LinearMap.ker T.relSingProj.toLinearMap = T.adjoint.relDom.topologicalClosure := by
  rw [relSingProj_def, ker_starProjection, topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet]

/-- The range of `1 - T.relSingProj` equals `T.adjoint.relDom.topologicalClosure`. -/
theorem range_one_sub_relSingProj (T : Submodule 𝕜 (E × F)) :
    LinearMap.range (1 - T.relSingProj).toLinearMap = T.adjoint.relDom.topologicalClosure := by
  rw [relSingProj_def, ← starProjection_orthogonal', range_starProjection,
    topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet]

/-- The canonical regular part `T.relRegPart` is closable. -/
theorem isRelClosable_relRegPart (T : Submodule 𝕜 (E × F)) : IsRelClosable T.relRegPart := by
  have hsa := (IsSelfAdjoint.one _).sub (isStarProjection_relSingProj T).isSelfAdjoint
  have hcl : IsClosed (LinearMap.range (1 - T.relSingProj).toLinearMap : Set F) :=
    range_one_sub_relSingProj T ▸ T.adjoint.relDom.isClosed_topologicalClosure
  rw [relRegPart_def, isRelClosable_lmCompRel_iff_closure_range_inf_of_isClosed_range hsa hcl,
    range_one_sub_relSingProj, inf_eq_right.mpr (le_topologicalClosure _),
    T.adjoint.relDom.isClosed_topologicalClosure.submodule_topologicalClosure_eq]

/-- The canonical singular part `T.relSingPart` is singular. -/
theorem isRelSingular_relSingPart (T : Submodule 𝕜 (E × F)) : IsRelSingular T.relSingPart := by
  rw [relSingPart_def, isRelSingular_lmCompRel_iff (isStarProjection_relSingProj T).isSelfAdjoint,
    range_relSingProj, relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint, inf_comm,
    T.adjoint.relDom.orthogonal_disjoint.eq_bot]
  exact bot_le

/-- The canonical regular part `T.relRegPart` is bounded if and only if `T.adjoint.relDom` is
closed in `F`. -/
theorem isBounded_relRegPart_iff_isClosed_relDom_adjoint (T : Submodule 𝕜 (E × F)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (g : F), (f, g) ∈ T.relRegPart → ‖g‖ ≤ C * ‖f‖) ↔
      IsClosed (T.adjoint.relDom : Set F) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    rw [isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure]
    have hdom_eq : T.topologicalClosure.relDom = T.relDom.topologicalClosure := by
      refine le_antisymm (relDom_topologicalClosure_le T) fun f hf ↦ ?_
      rw [(relDom_topologicalClosure_relRegPart_eq T).2]
      obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.mp
        (show f ∈ closure (T.relRegPart.relDom : Set E) by
          rw [relDom_relRegPart, ← topologicalClosure_coe]; exact hf)
      choose y hy using fun n ↦ mem_relDom.mp (hx n)
      have hy_cauchy : CauchySeq y := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        have hC1 : 0 < C + 1 := by linarith
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hxlim.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        calc
          ‖y m - y n‖ ≤ C * ‖x m - x n‖ := hbound _ _ (T.relRegPart.sub_mem (hy m) (hy n))
          _ ≤ (C + 1) * ‖x m - x n‖ := by gcongr; linarith
          _ = (C + 1) * dist (x m) (x n) := by rw [dist_eq_norm]
          _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hC1
          _ = ε := mul_div_cancel₀ ε hC1.ne'
      obtain ⟨g, hglim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
      exact mem_relDom.mpr ⟨g, mem_closure_of_tendsto (hxlim.prodMk_nhds hglim)
        (Filter.Eventually.of_forall hy)⟩
    exact hdom_eq ▸ T.relDom.isClosed_topologicalClosure
  · intro hdom
    have hcl_dom := (isClosed_relDom_adjoint_iff_isClosed_relDom_topologicalClosure T).mp hdom
    obtain ⟨B, hB, -⟩ :=
      exists_bounded_operatorPart_of_isClosed_relDom T.isClosed_topologicalClosure hcl_dom
    refine ⟨‖B‖, norm_nonneg B, fun f g hfg ↦ ?_⟩
    have hfg_cl := relRegPart_le_topologicalClosure T hfg
    let e : ↥T.topologicalClosure.relDom := ⟨f, mem_relDom.mpr ⟨g, hfg_cl⟩⟩
    have hdiff_ind : g - B e ∈ T.topologicalClosure.relIndet := mem_relIndet.mpr <| by
      have hBe : (f, B e) ∈ T.topologicalClosure := (hB e).1
      simpa only [Prod.mk_sub_mk, sub_self] using T.topologicalClosure.sub_mem hfg_cl hBe
    have hg_eq : g = B e := sub_eq_zero.mp <| (mem_bot 𝕜).mp <|
      T.topologicalClosure.relIndet.orthogonal_disjoint.eq_bot ▸
        (⟨hdiff_ind, T.topologicalClosure.relIndetᗮ.sub_mem (relRegPart_snd_mem_orthogonal hfg)
          (hB e).2⟩ : g - B e ∈ T.topologicalClosure.relIndet ⊓ T.topologicalClosure.relIndetᗮ)
    exact hg_eq ▸ B.le_opNorm e

end CanonicalLebesgueHilbert

section RelationDomination

section DominationBasic

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- A linear relation `S₁` is *dominated* by `S₂` if `S₂.lmCompRel C.toLinearMap ≤ S₁` for some
continuous linear operator `C : F →L[𝕜] F`. -/
def RelDominated (S₁ S₂ : Submodule 𝕜 (E × F)) : Prop :=
  ∃ C : F →L[𝕜] F, S₂.lmCompRel C.toLinearMap ≤ S₁

/-- Definitional expansion of `Submodule.RelDominated`. -/
theorem relDominated_def (S₁ S₂ : Submodule 𝕜 (E × F)) :
    RelDominated S₁ S₂ = (∃ C : F →L[𝕜] F, S₂.lmCompRel C.toLinearMap ≤ S₁) := rfl

@[simp, grind =]
theorem relDominated_iff (S₁ S₂ : Submodule 𝕜 (E × F)) :
    RelDominated S₁ S₂ ↔ ∃ C : F →L[𝕜] F, S₂.lmCompRel C.toLinearMap ≤ S₁ := Iff.rfl

/-- `RelDominated` is reflexive. -/
theorem RelDominated.refl (S : Submodule 𝕜 (E × F)) : RelDominated S S :=
  ⟨ContinuousLinearMap.id 𝕜 F, (lmCompRel_id S).le⟩

/-- `RelDominated` is transitive. -/
theorem RelDominated.trans {S₁ S₂ S₃ : Submodule 𝕜 (E × F)}
    (h₁₂ : RelDominated S₁ S₂) (h₂₃ : RelDominated S₂ S₃) : RelDominated S₁ S₃ := by
  obtain ⟨C₁, hC₁⟩ := h₁₂; obtain ⟨C₂, hC₂⟩ := h₂₃
  refine ⟨C₁.comp C₂, ?_⟩
  change S₃.lmCompRel (C₁.toLinearMap.comp C₂.toLinearMap) ≤ S₁
  rw [← lmCompRel_comp]; exact (lmCompRel_mono hC₂ C₁.toLinearMap).trans hC₁

/-- If `RelDominated S₁ S₂`, then `S₂.relDom ≤ S₁.relDom`. -/
theorem RelDominated.relDom_le {S₁ S₂ : Submodule 𝕜 (E × F)} (h : RelDominated S₁ S₂) :
    S₂.relDom ≤ S₁.relDom := by
  obtain ⟨C, hC⟩ := h; simpa only [relDom_lmCompRel] using relDom_mono hC

end DominationBasic

section ContractiveDominationBasic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A linear relation `S₁` is *contractively dominated* by `S₂` if
`S₂.lmCompRel C.toLinearMap ≤ S₁` for some contraction `C : F →L[𝕜] F` with `‖C‖ ≤ 1`. -/
def RelContractiveDominated (S₁ S₂ : Submodule 𝕜 (E × F)) : Prop :=
  ∃ C : F →L[𝕜] F, ‖C‖ ≤ 1 ∧ S₂.lmCompRel C.toLinearMap ≤ S₁

/-- Definitional expansion of `Submodule.RelContractiveDominated`. -/
theorem relContractiveDominated_def (S₁ S₂ : Submodule 𝕜 (E × F)) :
    RelContractiveDominated S₁ S₂ =
      (∃ C : F →L[𝕜] F, ‖C‖ ≤ 1 ∧ S₂.lmCompRel C.toLinearMap ≤ S₁) := rfl

@[simp, grind =]
theorem relContractiveDominated_iff (S₁ S₂ : Submodule 𝕜 (E × F)) :
    RelContractiveDominated S₁ S₂ ↔
      ∃ C : F →L[𝕜] F, ‖C‖ ≤ 1 ∧ S₂.lmCompRel C.toLinearMap ≤ S₁ := Iff.rfl

/-- Contractive domination implies domination. -/
theorem RelContractiveDominated.relDominated {S₁ S₂ : Submodule 𝕜 (E × F)}
    (h : RelContractiveDominated S₁ S₂) : RelDominated S₁ S₂ := by
  obtain ⟨C, -, hC⟩ := h; exact ⟨C, hC⟩

/-- `RelContractiveDominated` is reflexive. -/
theorem RelContractiveDominated.refl (S : Submodule 𝕜 (E × F)) : RelContractiveDominated S S :=
  ⟨ContinuousLinearMap.id 𝕜 F,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp, (lmCompRel_id S).le⟩

/-- `RelContractiveDominated` is transitive. -/
theorem RelContractiveDominated.trans {S₁ S₂ S₃ : Submodule 𝕜 (E × F)}
    (h₁₂ : RelContractiveDominated S₁ S₂) (h₂₃ : RelContractiveDominated S₂ S₃) :
    RelContractiveDominated S₁ S₃ := by
  obtain ⟨C₁, hn₁, hC₁⟩ := h₁₂; obtain ⟨C₂, hn₂, hC₂⟩ := h₂₃
  refine ⟨C₁.comp C₂, (ContinuousLinearMap.opNorm_comp_le C₁ C₂).trans
    ((mul_le_mul hn₁ hn₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)), ?_⟩
  change S₃.lmCompRel (C₁.toLinearMap.comp C₂.toLinearMap) ≤ S₁
  rw [← lmCompRel_comp]; exact (lmCompRel_mono hC₂ C₁.toLinearMap).trans hC₁

end ContractiveDominationBasic

section DominationHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma norm_le_of_lmCompRel_le_of_relIndet_eq_bot
    {S₁ S₂ : Submodule 𝕜 (E × F)} {C : F →L[𝕜] F} (hS₁ : S₁.relIndet = ⊥)
    (hC : S₂.lmCompRel C.toLinearMap ≤ S₁) {h : E} {g₁ g₂ : F}
    (h1 : (h, g₁) ∈ S₁) (h2 : (h, g₂) ∈ S₂) : ‖g₁‖ ≤ ‖C‖ * ‖g₂‖ := by
  have hdiff : g₁ - C g₂ ∈ S₁.relIndet := mem_relIndet.mpr <| by
    simpa only [Prod.mk_sub_mk, sub_self, ContinuousLinearMap.coe_coe] using
      S₁.sub_mem h1 (hC (apply_mem_lmCompRel C.toLinearMap h2))
  rw [hS₁, mem_bot, sub_eq_zero] at hdiff
  exact hdiff ▸ C.le_opNorm g₂

private lemma exists_clm_domination_of_norm_bound
    {S₁ S₂ : Submodule 𝕜 (E × F)} {c : ℝ} (hc : 0 ≤ c)
    (hdom : S₂.relDom ≤ S₁.relDom)
    (hbound : ∀ (h : E) (g₁ g₂ : F), (h, g₁) ∈ S₁ → (h, g₂) ∈ S₂ → ‖g₁‖ ≤ c * ‖g₂‖) :
    ∃ C : F →L[𝕜] F, ‖C‖ ≤ c ∧ S₂.lmCompRel C.toLinearMap ≤ S₁ := by
  have huniq : ∀ {h h' : E} {g₁ g₁' y : F},
      (h, g₁) ∈ S₁ → (h, y) ∈ S₂ → (h', g₁') ∈ S₁ → (h', y) ∈ S₂ → g₁ = g₁' := by
    intro h h' g₁ g₁' y h1 h2 h1' h2'
    exact sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
      simpa only [norm_zero, mul_zero] using hbound _ (g₁ - g₁') 0 (S₁.sub_mem h1 h1')
        (by simpa only [Prod.mk_sub_mk, sub_self] using S₂.sub_mem h2 h2')
  have hex : ∀ y : ↥S₂.relRange, ∃ g₁ : F, ∃ h : E, (h, (y : F)) ∈ S₂ ∧ (h, g₁) ∈ S₁ := fun y ↦ by
    obtain ⟨h, hh⟩ := mem_relRange.mp y.property
    obtain ⟨g₁, hg₁⟩ := mem_relDom.mp (hdom (mem_relDom.mpr ⟨(y : F), hh⟩))
    exact ⟨g₁, h, hh, hg₁⟩
  choose f hf_ex using hex
  have hf_eq : ∀ {h : E} {g₁ : F} (y : ↥S₂.relRange),
      (h, (y : F)) ∈ S₂ → (h, g₁) ∈ S₁ → f y = g₁ := fun y h2 h1 ↦ by
    obtain ⟨_, h₀2, h₀1⟩ := hf_ex y; exact huniq h₀1 h₀2 h1 h2
  let fL : ↥S₂.relRange →ₗ[𝕜] F :=
    { toFun := f
      map_add' := fun y z ↦ by
        obtain ⟨_, h₁2, h₁1⟩ := hf_ex y; obtain ⟨_, h₂2, h₂1⟩ := hf_ex z
        exact hf_eq (y + z) (S₂.add_mem h₁2 h₂2) (S₁.add_mem h₁1 h₂1)
      map_smul' := fun a y ↦ by
        obtain ⟨_, h₁2, h₁1⟩ := hf_ex y
        exact hf_eq (a • y) (S₂.smul_mem a h₁2) (S₁.smul_mem a h₁1) }
  have hfL_bound : ∀ y : ↥S₂.relRange, ‖fL y‖ ≤ c * ‖y‖ := fun y ↦ by
    obtain ⟨h, h2, h1⟩ := hf_ex y; exact hbound h (f y) (y : F) h1 h2
  let M : Submodule 𝕜 F := S₂.relRange.topologicalClosure
  have : CompleteSpace ↥M := S₂.relRange.isClosed_topologicalClosure.completeSpace_coe
  let ι : ↥S₂.relRange →ₗ[𝕜] ↥M :=
    LinearMap.codRestrict M S₂.relRange.subtype fun y ↦ le_topologicalClosure _ y.property
  have hι_dense : DenseRange ι := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    rintro ⟨z, hz⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hz : z ∈ closure (S₂.relRange : Set F))
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr hlim)
      (Filter.Eventually.of_forall fun n ↦ ⟨⟨u n, hu n⟩, rfl⟩)
  let C₂ : ↥M →L[𝕜] F := fL.extendOfNorm ι
  let C : F →L[𝕜] F := C₂.comp M.orthogonalProjectionOnto
  have hP_norm : ‖M.orthogonalProjectionOnto‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      exact M.norm_starProjection_apply_le x
  refine ⟨C, (ContinuousLinearMap.opNorm_comp_le C₂ M.orthogonalProjectionOnto).trans
    ((mul_le_mul (LinearMap.opNorm_extendOfNorm_le hι_dense hc hfL_bound) hP_norm
      (norm_nonneg _) hc).trans_eq (mul_one c)), fun ⟨h, _⟩ hmem ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_lmCompRel.mp hmem
  let ysub : ↥S₂.relRange := ⟨y, mem_relRange.mpr ⟨h, hy⟩⟩
  have hCy : C y = f ysub := by
    change C₂ (M.orthogonalProjectionOnto (ι ysub : F)) = fL ysub
    rw [M.orthogonalProjectionOnto_mem_subspace_eq_self (ι ysub),
      LinearMap.extendOfNorm_eq hι_dense ⟨c, hfL_bound⟩]
  obtain ⟨g₁, hg₁⟩ := mem_relDom.mp (hdom (mem_relDom.mpr ⟨y, hy⟩))
  simpa only [ContinuousLinearMap.coe_coe, hCy, hf_eq ysub hy hg₁] using hg₁

/-- For single-valued `S₁` (`S₁.relIndet = ⊥`), `RelDominated S₁ S₂` holds iff
`S₂.relDom ≤ S₁.relDom` and `S₁` is uniformly norm-bounded by a constant multiple of `S₂`. -/
theorem relDominated_iff_norm_le_of_relIndet_eq_bot
    {S₁ S₂ : Submodule 𝕜 (E × F)} (hS₁ : S₁.relIndet = ⊥) :
    RelDominated S₁ S₂ ↔
      S₂.relDom ≤ S₁.relDom ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ (h : E) (g₁ g₂ : F), (h, g₁) ∈ S₁ → (h, g₂) ∈ S₂ →
          ‖g₁‖ ≤ c * ‖g₂‖ :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨RelDominated.relDom_le ⟨C, hC⟩, ‖C‖, norm_nonneg C,
      fun _ _ _ h1 h2 ↦ norm_le_of_lmCompRel_le_of_relIndet_eq_bot hS₁ hC h1 h2⟩,
   fun ⟨hdom, c, hc, hbound⟩ ↦ by
      obtain ⟨C, -, hC⟩ := exists_clm_domination_of_norm_bound hc hdom hbound; exact ⟨C, hC⟩⟩

/-- For single-valued `S₁` (`S₁.relIndet = ⊥`), `RelContractiveDominated S₁ S₂` holds iff
`S₂.relDom ≤ S₁.relDom` and `‖g₁‖ ≤ ‖g₂‖` whenever `(h, g₁) ∈ S₁` and `(h, g₂) ∈ S₂`. -/
theorem relContractiveDominated_iff_norm_le_of_relIndet_eq_bot
    {S₁ S₂ : Submodule 𝕜 (E × F)} (hS₁ : S₁.relIndet = ⊥) :
    RelContractiveDominated S₁ S₂ ↔
      S₂.relDom ≤ S₁.relDom ∧
        ∀ (h : E) (g₁ g₂ : F), (h, g₁) ∈ S₁ → (h, g₂) ∈ S₂ → ‖g₁‖ ≤ ‖g₂‖ :=
  ⟨fun ⟨C, hCn, hC⟩ ↦ ⟨RelDominated.relDom_le ⟨C, hC⟩, fun _ _ _ h1 h2 ↦
      (norm_le_of_lmCompRel_le_of_relIndet_eq_bot hS₁ hC h1 h2).trans
        ((mul_le_mul_of_nonneg_right hCn (norm_nonneg _)).trans_eq (one_mul _))⟩,
   fun ⟨hdom, hbound⟩ ↦ exists_clm_domination_of_norm_bound zero_le_one hdom
      fun h g₁ g₂ h1 h2 ↦ by simpa only [one_mul] using hbound h g₁ g₂ h1 h2⟩

end DominationHilbert

section DominationRegPart

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma relRegPart_domination_transfer {S₁ S₂ : Submodule 𝕜 (E × F)} {C : F →L[𝕜] F}
    (hC : S₂.lmCompRel C.toLinearMap ≤ S₁) :
    let C' : F →L[𝕜] F := (1 - S₁.relSingProj).comp C
    ‖C'‖ ≤ ‖C‖ ∧ S₂.relRegPart.lmCompRel C'.toLinearMap ≤ S₁.relRegPart := by
  intro C'
  have hP1_norm : ‖1 - S₁.relSingProj‖ ≤ 1 := by
    rw [relSingProj_def, ← starProjection_orthogonal']
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa only [one_mul] using S₁.topologicalClosure.relIndetᗮ.norm_starProjection_apply_le x
  have hmap_ind : S₂.topologicalClosure.relIndet.map C.toLinearMap ≤
      S₁.topologicalClosure.relIndet :=
    (relIndet_lmCompRel_topologicalClosure_le C S₂).trans
      (relIndet_mono (topologicalClosure_mono hC))
  have hcomp_eq : C'.comp (1 - S₂.relSingProj) = C' := ContinuousLinearMap.ext fun y ↦ by
    simp only [C', ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
      sub_eq_self]
    have hCP2y : C (S₂.relSingProj y) ∈ S₁.topologicalClosure.relIndet :=
      hmap_ind ⟨S₂.relSingProj y, S₂.relSingProj_apply_mem y, rfl⟩
    rw [(relSingProj_eq_self_iff S₁).mpr hCP2y, sub_self]
  refine ⟨(ContinuousLinearMap.opNorm_comp_le _ C).trans
    ((mul_le_mul_of_nonneg_right hP1_norm (norm_nonneg C)).trans_eq (one_mul _)), ?_⟩
  rw [relRegPart_def, relRegPart_def, lmCompRel_comp]
  change S₂.lmCompRel (C'.comp (1 - S₂.relSingProj)).toLinearMap ≤ _
  rw [hcomp_eq]
  change S₂.lmCompRel ((1 - S₁.relSingProj).toLinearMap.comp C.toLinearMap) ≤ _
  rw [← lmCompRel_comp]; exact lmCompRel_mono hC (1 - S₁.relSingProj).toLinearMap

/-- Relation domination is preserved by passage to the canonical regular part. -/
theorem RelDominated.relRegPart {S₁ S₂ : Submodule 𝕜 (E × F)} (h : RelDominated S₁ S₂) :
    RelDominated S₁.relRegPart S₂.relRegPart := by
  obtain ⟨C, hC⟩ := h; exact ⟨(1 - S₁.relSingProj).comp C, (relRegPart_domination_transfer hC).2⟩

/-- Contractive relation domination is preserved by passage to the canonical regular part. -/
theorem RelContractiveDominated.relRegPart {S₁ S₂ : Submodule 𝕜 (E × F)}
    (h : RelContractiveDominated S₁ S₂) :
    RelContractiveDominated S₁.relRegPart S₂.relRegPart := by
  obtain ⟨C, hCnorm, hC⟩ := h
  obtain ⟨hnorm, hle⟩ := relRegPart_domination_transfer hC
  exact ⟨(1 - S₁.relSingProj).comp C, hnorm.trans hCnorm, hle⟩

end DominationRegPart

end RelationDomination

/-! ### Concrete `[Nontrivial]` witnesses on `ℝ` and `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- Positive contractive-domination witness on `ℝ`: `((1/2) • id).graph` is contractively dominated
by `id.graph`. -/
theorem exists_relContractiveDominated_real :
    ∃ S₁ S₂ : Submodule ℝ (ℝ × ℝ), S₁ ≠ S₂ ∧ S₁ ≠ ⊥ ∧ RelContractiveDominated S₁ S₂ := by
  let f₁ : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
  let f₂ : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  refine ⟨f₁.graph, f₂.graph, fun heq ↦ ?_, fun hbot ↦ ?_, ?_⟩
  · have h1 : ((1 : ℝ), (1 : ℝ)) ∈ f₁.graph := heq ▸ by simp [f₂]
    simp [f₁] at h1
  · have h1 : ((1 : ℝ), (1 / 2 : ℝ)) ∈ f₁.graph := by simp [f₁]
    rw [hbot, mem_bot] at h1; exact one_ne_zero (congrArg Prod.fst h1)
  · rw [relContractiveDominated_iff_norm_le_of_relIndet_eq_bot (relIndet_graph f₁)]
    refine ⟨by simp, fun h g₁ g₂ h1 h2 ↦ ?_⟩
    simp only [LinearMap.mem_graph_iff, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      f₁, f₂] at h1 h2
    rw [h1, h2, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg h]

/-- Separation witness on `ℝ`: `((2 : ℝ) • id).graph` is dominated by `id.graph` but not
contractively dominated by `id.graph`. -/
theorem exists_relDominated_and_not_relContractiveDominated_real :
    ∃ S₁ S₂ : Submodule ℝ (ℝ × ℝ), RelDominated S₁ S₂ ∧ ¬ RelContractiveDominated S₁ S₂ := by
  let f₁ : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id
  let f₂ : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  refine ⟨f₁.graph, f₂.graph, ?_, ?_⟩
  · rw [relDominated_iff_norm_le_of_relIndet_eq_bot (relIndet_graph f₁)]
    refine ⟨by simp, 2, by norm_num, fun h g₁ g₂ h1 h2 ↦ ?_⟩
    simp only [LinearMap.mem_graph_iff, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      f₁, f₂] at h1 h2
    rw [h1, h2, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [relContractiveDominated_iff_norm_le_of_relIndet_eq_bot (relIndet_graph f₁)]
    rintro ⟨-, hbound⟩
    have h21 := hbound 1 2 1 (by simp [f₁]) (by simp [f₂]); norm_num at h21

/-- Negative domination witness on `ℝ`: `⊥` is not dominated by `id.graph`. -/
theorem exists_not_relDominated_real :
    ∃ S₁ S₂ : Submodule ℝ (ℝ × ℝ), ¬ RelDominated S₁ S₂ := by
  refine ⟨⊥, (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph, fun h ↦ ?_⟩
  have hdom : (⊤ : Submodule ℝ ℝ) ≤ ⊥ := by simpa only [relDom_graph, relDom_bot] using h.relDom_le
  exact one_ne_zero ((mem_bot ℝ).mp (hdom trivial))

/-- Positive and negative closability witnesses for postcomposition `R T` on `ℝ`. -/
theorem exists_isRelClosable_and_not_lmCompRel_real :
    ∃ (T : Submodule ℝ (ℝ × ℝ)) (R₁ R₂ : ℝ →L[ℝ] ℝ),
      IsSelfAdjoint R₁ ∧ IsSelfAdjoint R₂ ∧
      IsRelClosable (T.lmCompRel R₁.toLinearMap) ∧
      ¬ IsRelClosable (T.lmCompRel R₂.toLinearMap) := by
  let T : Submodule ℝ (ℝ × ℝ) := relZeroIndet (E := ℝ) (⊤ : Submodule ℝ ℝ)
  refine ⟨T, 0, ContinuousLinearMap.id ℝ ℝ, IsSelfAdjoint.zero _, IsSelfAdjoint.one _, ?_, ?_⟩
  · have hsub : T.lmCompRel (0 : ℝ →L[ℝ] ℝ).toLinearMap = ⊥ := by
      ext ⟨x, y⟩
      simp only [T, mem_lmCompRel, mem_relZeroIndet, mem_top, and_true,
        ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply, mem_bot, Prod.mk_eq_zero]
      exact ⟨fun ⟨_, hx, hy⟩ ↦ ⟨hx, hy.symm⟩, fun ⟨hx, hy⟩ ↦ ⟨0, hx, hy.symm⟩⟩
    rw [isRelClosable_iff, hsub, isClosed_singleton.submodule_topologicalClosure_eq, relIndet_bot]
  · intro hclos
    have h1 : (1 : ℝ) ∈ T.relIndet := by simp [T]
    change IsRelClosable (T.lmCompRel LinearMap.id) at hclos
    rw [lmCompRel_id T] at hclos; rw [hclos.relIndet_eq_bot, mem_bot] at h1; exact one_ne_zero h1

/-- Positive and negative singularity witnesses for postcomposition `R T` on `ℝ`. -/
theorem exists_isRelSingular_and_not_lmCompRel_real :
    ∃ (T : Submodule ℝ (ℝ × ℝ)) (R₁ R₂ : ℝ →L[ℝ] ℝ),
      IsSelfAdjoint R₁ ∧ IsSelfAdjoint R₂ ∧
      IsRelSingular (T.lmCompRel R₁.toLinearMap) ∧
      ¬ IsRelSingular (T.lmCompRel R₂.toLinearMap) := by
  let T : Submodule ℝ (ℝ × ℝ) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph
  refine ⟨T, 0, ContinuousLinearMap.id ℝ ℝ, IsSelfAdjoint.zero _, IsSelfAdjoint.one _, ?_, ?_⟩
  · rw [isRelSingular_iff_relRange_le_relIndet_topologicalClosure, relRange_lmCompRel]
    rintro _ ⟨_, -, rfl⟩; exact zero_mem _
  · intro hsing
    change IsRelSingular (T.lmCompRel LinearMap.id) at hsing
    rw [lmCompRel_id T] at hsing
    have hcl : IsClosed (T : Set (ℝ × ℝ)) := by
      have hset : (T : Set (ℝ × ℝ)) = {p : ℝ × ℝ | p.2 = p.1} := by ext ⟨x, y⟩; simp [T, eq_comm]
      exact hset ▸ isClosed_eq continuous_snd continuous_fst
    have h1 : (1 : ℝ) ∈ T.topologicalClosure.relIndet := hsing (by
      rw [hcl.submodule_topologicalClosure_eq]; exact mem_relRange.mpr ⟨1, by simp [T]⟩)
    rw [hcl.submodule_topologicalClosure_eq, relIndet_graph, mem_bot] at h1; exact one_ne_zero h1

/-- Concrete canonical Lebesgue decomposition witness on `ℝ`: `T = T_reg + T_sing` with both
closable regular part and singular part verified. -/
theorem exists_lebesgue_decomp_real :
    ∃ T : Submodule ℝ (ℝ × ℝ), T ≠ ⊥ ∧
      T = T.relRegPart.relAdd T.relSingPart ∧
      IsRelClosable T.relRegPart ∧ IsRelSingular T.relSingPart := by
  let T : Submodule ℝ (ℝ × ℝ) := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph
  refine ⟨T, fun hbot ↦ ?_, eq_relAdd_relRegPart_relSingPart T,
    isRelClosable_relRegPart T, isRelSingular_relSingPart T⟩
  have h1 : ((1 : ℝ), (1 : ℝ)) ∈ T := by simp [T]
  rw [hbot, mem_bot] at h1; exact one_ne_zero (congrArg Prod.fst h1)

/-- Active infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the operator-pair relation
`T = L(invSuccDiagLp, id)` has dense range `T.relRange.topologicalClosure = ⊤` while its adjoint
domain `T.adjoint.relDom = ran invSuccDiagLp` is not closed (so Fillmore–Williams infinite
codimension applies actively and `T.relRegPart` is unbounded). -/
theorem dense_relRange_and_not_isClosed_relDom_adjoint_invSuccDiagLp :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let T : Submodule ℝ (H × H) :=
      ofOperatorPair (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℝ)).toLinearMap
        (ContinuousLinearMap.id ℝ H).toLinearMap
    T.relRange.topologicalClosure = ⊤ ∧ ¬ IsClosed (T.adjoint.relDom : Set H) := by
  intro H T
  refine ⟨?_, ?_⟩
  · have hran : T.relRange = ⊤ := by
      rw [relRange_ofOperatorPair]; exact LinearMap.range_eq_top.mpr fun y ↦ ⟨y, rfl⟩
    rw [hran]; exact top_le_iff.mp (le_topologicalClosure _)
  · have hdom : T.adjoint.relDom =
        LinearMap.range (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℝ)).toLinearMap := by
      rw [relDom_adjoint_ofOperatorPair, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.isSelfAdjoint_invSuccDiagLp.adjoint_eq]; exact comap_id _
    rw [hdom]; exact ContinuousLinearMap.not_isClosed_range_invSuccDiagLp

end Witnesses

end Submodule

end
