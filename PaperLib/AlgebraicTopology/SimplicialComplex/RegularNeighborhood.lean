/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Retraction
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Epsilon-Neighborhoods and Argmax Regular Open Neighborhoods of Full Subcomplexes

Let `K` be an abstract simplicial complex on an arbitrary vertex set `ι` and let `W : Set ι` be a
set of vertices. The full subcomplex `K.restrict W` embeds as the closed subpolyhedron
`{x : Realization K | (x.1.support : Set ι) ⊆ W}` via `K.restrictRealizationHomeomorph W`, inside
the open star `K.openStarRealizationSet W`.

This module develops two canonical families of open regular neighborhoods of full subcomplexes
inside `K.openStarRealizationSet W`, both strongly deformation retracting onto `Realization
(K.restrict W)` along `K.openStarDeformation W` without any finiteness or local finiteness
hypotheses on `K`:

1. **Argmax regular open neighborhoods (`argmaxOpenNhds`)**: points `x : Realization K` whose
   barycentric coordinates outside `W` are strictly dominated by some coordinate in `W`, or
   equivalently whose maximal barycentric coordinates are attained only at vertices of `W`.
   Unlike the open star, `argmaxOpenNhds` commutes with arbitrary intersections of vertex sets
   (`argmaxOpenNhds_iInter`).
2. **Epsilon-neighborhoods (`epsOpenNhds`)**: points `x : Realization K` whose total barycentric
   weight `K.massOn W x` on `W` strictly exceeds `1 - ε`. For `0 < ε ≤ 1`, `K.epsOpenNhds ε W`
   strongly deformation retracts onto `Realization (K.restrict W)`. On a `1`-dimensional complex,
   `K.argmaxOpenNhds W = K.epsOpenNhds (1 / 2) W`, and for any directed vertex-set family along
   edges, `epsOpenNhds ε` commutes with arbitrary intersections (`iInter_epsOpenNhds_eq`,
   `biInter_epsOpenNhds_eq`, `biInter_finset_epsOpenNhds_eq`).
3. **Naturality and singular homology compatibility**: both homotopy equivalences are strictly
   natural in the inclusion direction and homotopy-natural in the retraction direction under vertex
   set inclusions `W₁ ⊆ W₂`, transfer path-connectedness, and induce natural isomorphisms on
   singular homology commuting with inclusions.

## Main declarations

- `AbstractSimplicialComplex.maxCoord`, `AbstractSimplicialComplex.continuous_maxCoord`:
  the maximum barycentric coordinate on `Realization K` and its continuity.
- `AbstractSimplicialComplex.argmaxOpenNhds`,
  `AbstractSimplicialComplex.mem_argmaxOpenNhds_iff_maxCoord`,
  `AbstractSimplicialComplex.isOpen_argmaxOpenNhds`,
  `AbstractSimplicialComplex.argmaxOpenNhds_inter`,
  `AbstractSimplicialComplex.argmaxOpenNhds_iInter`,
  `AbstractSimplicialComplex.argmaxOpenNhds_biInter`,
  `AbstractSimplicialComplex.argmaxOpenNhds_biInter_finset`,
  `AbstractSimplicialComplex.argmaxOpenNhds_nonempty_iff`,
  `AbstractSimplicialComplex.iUnion_argmaxOpenNhds_eq_univ`:
  argmax regular open neighborhoods and their intersection, nonemptiness, and covering properties.
- `AbstractSimplicialComplex.restrictRealizationInclusion`,
  `AbstractSimplicialComplex.restrictRealizationInclusion_eq_realizationMap`:
  canonical continuous inclusion `Realization (K.restrict W₁) → Realization (K.restrict W₂)`.
- `AbstractSimplicialComplex.openStarDeformation_mem_argmaxOpenNhds`,
  `AbstractSimplicialComplex.argmaxOpenNhdsRetraction`,
  `AbstractSimplicialComplex.argmaxOpenNhdsDeformation`,
  `AbstractSimplicialComplex.argmaxOpenNhdsHomotopyEquiv`,
  `AbstractSimplicialComplex.argmaxOpenNhdsHomotopyEquiv_invFun_naturality`,
  `AbstractSimplicialComplex.argmaxOpenNhdsHomotopyEquiv_toFun_naturality`,
  `AbstractSimplicialComplex.isPathConnected_argmaxOpenNhds_iff`:
  strong deformation retraction, natural homotopy equivalence, and path-connectedness transfer.
- `AbstractSimplicialComplex.massOn`, `AbstractSimplicialComplex.continuous_massOn`,
  `AbstractSimplicialComplex.epsOpenNhds`, `AbstractSimplicialComplex.isOpen_epsOpenNhds`,
  `AbstractSimplicialComplex.openStarDeformation_mem_epsOpenNhds`,
  `AbstractSimplicialComplex.epsOpenNhdsRetraction`,
  `AbstractSimplicialComplex.epsOpenNhdsDeformation`,
  `AbstractSimplicialComplex.epsOpenNhdsHomotopyEquiv`,
  `AbstractSimplicialComplex.epsOpenNhdsHomotopyEquiv_invFun_naturality`,
  `AbstractSimplicialComplex.epsOpenNhdsHomotopyEquiv_toFun_naturality`,
  `AbstractSimplicialComplex.isPathConnected_epsOpenNhds_iff`,
  `AbstractSimplicialComplex.iUnion_epsOpenNhds_eq_univ`:
  epsilon-neighborhoods, strong deformation retraction, naturality, and covering criterion.
- `AbstractSimplicialComplex.argmaxOpenNhds_eq_epsOpenNhds_half`,
  `AbstractSimplicialComplex.iInter_epsOpenNhds_eq`,
  `AbstractSimplicialComplex.biInter_epsOpenNhds_eq`,
  `AbstractSimplicialComplex.biInter_finset_epsOpenNhds_eq`,
  `AbstractSimplicialComplex.biInter_epsOpenNhds_nonempty_iff`,
  `AbstractSimplicialComplex.biInter_finset_epsOpenNhds_nonempty_iff`:
  exact intersection and nonemptiness preservation for directed vertex families on `1`-dimensional
  simplicial complexes.
- `AbstractSimplicialComplex.argmaxOpenNhdsHomotopyEquiv_singularHomologyIso_inv_naturality`,
  `AbstractSimplicialComplex.argmaxOpenNhdsHomotopyEquiv_singularHomologyIso_hom_naturality`,
  `AbstractSimplicialComplex.epsOpenNhdsHomotopyEquiv_singularHomologyIso_inv_naturality`,
  `AbstractSimplicialComplex.epsOpenNhdsHomotopyEquiv_singularHomologyIso_hom_naturality`:
  naturality of the induced singular homology isomorphisms under vertex set inclusions.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike CategoryTheory Limits AlgebraicTopology

namespace AbstractSimplicialComplex

/-! ### Private topological and homotopy-equivalence helpers -/

section PrivateHelpers

variable {ι : Type*}

private lemma isOpen_iff_faceInclusion {K : AbstractSimplicialComplex ι} {s : Set (Realization K)} :
    IsOpen s ↔ ∀ σ : Face K, IsOpen (faceInclusion K σ ⁻¹' s) := by
  rw [← isClosed_compl_iff, isClosed_iff_faceInclusion]
  exact forall_congr' fun σ ↦ by rw [preimage_compl, isClosed_compl_iff]

private lemma continuous_standardSimplex_coord {σ : Finset ι} (v : ι) :
    Continuous fun y : StandardSimplex σ ↦ y.val v :=
  (continuous_apply v).comp
    (continuous_induced_dom (f := fun y : StandardSimplex σ ↦ (y.val : ι → ℝ)))

private lemma continuous_finset_sup' {X β : Type*} [TopologicalSpace X] {σ : Finset β}
    (hσ : σ.Nonempty) (f : β → X → ℝ) (hf : ∀ b ∈ σ, Continuous (f b)) :
    Continuous fun x ↦ σ.sup' hσ fun b ↦ f b x := by
  classical
  refine Finset.Nonempty.cons_induction (fun b hf' ↦ ?_) (fun a s has hs ih hf' ↦ ?_) hσ hf
  · simpa using hf' b (Finset.mem_singleton_self b)
  · have hfun :
        (fun x ↦ (s.cons a has).sup' (Finset.cons_nonempty has) fun b ↦ f b x) =
          fun x ↦ max (f a x) (s.sup' hs fun b ↦ f b x) := by
      ext x
      rw [Finset.sup'_cons (H := hs)]
    rw [hfun]
    exact (hf' a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf' b (Finset.mem_cons_of_mem hb))

private lemma pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace X] :
    PathConnectedSpace Y := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨H⟩ := e.right_inv
  refine ⟨⟨e x₀⟩, fun y₁ y₂ ↦ ?_⟩
  have hjoin (y : Y) : Joined (e (e.symm y)) y :=
    ⟨{ toFun := fun t ↦ H (t, y)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left y
       target' := H.map_one_left y }⟩
  exact (hjoin y₁).symm.trans
    (((PathConnectedSpace.joined (e.symm y₁) (e.symm y₂)).map e.continuous).trans (hjoin y₂))

private lemma pathConnectedSpace_iff_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace X ↔ PathConnectedSpace Y :=
  ⟨fun _ ↦ pathConnectedSpace_of_homotopyEquiv e,
   fun _ ↦ pathConnectedSpace_of_homotopyEquiv e.symm⟩

private lemma homotopic_toFun_naturality_of_invFun {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : ContinuousMap.HomotopyEquiv X₁ Y₁) (e₂ : ContinuousMap.HomotopyEquiv X₂ Y₂)
    (j : C(X₁, X₂)) (i : C(Y₁, Y₂)) (hinv : j.comp e₁.invFun = e₂.invFun.comp i) :
    (i.comp e₁.toFun).Homotopic (e₂.toFun.comp j) := by
  have h1 : (e₂.toFun.comp j).Homotopic (e₂.toFun.comp (j.comp (e₁.invFun.comp e₁.toFun))) := by
    have := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (e₂.toFun.comp j))
      e₁.left_inv.symm
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using this
  have h2 : e₂.toFun.comp (j.comp (e₁.invFun.comp e₁.toFun)) =
      (e₂.toFun.comp e₂.invFun).comp (i.comp e₁.toFun) := by
    apply ContinuousMap.ext
    intro x
    have hx := DFunLike.congr_fun hinv (e₁.toFun x)
    simp only [ContinuousMap.comp_apply] at hx ⊢
    rw [hx]
  have h3 : ((e₂.toFun.comp e₂.invFun).comp (i.comp e₁.toFun)).Homotopic (i.comp e₁.toFun) := by
    have := ContinuousMap.Homotopic.comp e₂.right_inv
      (ContinuousMap.Homotopic.refl (i.comp e₁.toFun))
    simpa only [ContinuousMap.id_comp] using this
  exact (h1.trans (h2 ▸ h3)).symm

private def subStarRetraction (K : AbstractSimplicialComplex ι) (W : Set ι)
    {U : Set (Realization K)} (hstar : U ⊆ K.openStarRealizationSet W) :
    C(U, {x : Realization K | (x.val.support : Set ι) ⊆ W}) :=
  (K.openStarRetraction W).comp (ContinuousMap.inclusion hstar)

private def subStarDeformation (K : AbstractSimplicialComplex ι) (W : Set ι)
    {U : Set (Realization K)} (hsub : {x : Realization K | (x.val.support : Set ι) ⊆ W} ⊆ U)
    (hstar : U ⊆ K.openStarRealizationSet W)
    (hdef : ∀ (t : unitInterval) {x : Realization K} (hx : x ∈ U),
      (K.openStarDeformation W (t, ⟨x, hstar hx⟩) : Realization K) ∈ U) :
    (ContinuousMap.id U).HomotopyRel
      ((ContinuousMap.inclusion hsub).comp (subStarRetraction K W hstar))
      {x | ((x : Realization K).val.support : Set ι) ⊆ W} where
  toFun p := ⟨(K.openStarDeformation W (p.1, ⟨p.2.val, hstar p.2.property⟩) : Realization K),
    hdef p.1 p.2.property⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp ((K.openStarDeformation W).continuous.comp
      (continuous_id.prodMap (ContinuousMap.inclusion hstar).continuous))).subtype_mk _
  map_zero_left x := Subtype.ext (by
    change (K.openStarDeformation W (0, ⟨x.val, hstar x.property⟩) : Realization K) = x.val
    rw [(K.openStarDeformation W).apply_zero]; rfl)
  map_one_left x := Subtype.ext (by
    change (K.openStarDeformation W (1, ⟨x.val, hstar x.property⟩) : Realization K) =
      (K.openStarRetraction W ⟨x.val, hstar x.property⟩ : Realization K)
    rw [(K.openStarDeformation W).apply_one]; rfl)
  prop' t x hx := Subtype.ext (by
    change (K.openStarDeformation W (t, ⟨x.val, hstar x.property⟩) : Realization K) = x.val
    exact congrArg Subtype.val ((K.openStarDeformation W).eq_fst t (x :=
      ⟨x.val, hstar x.property⟩) hx))

private def subStarHomotopyEquiv (K : AbstractSimplicialComplex ι) (W : Set ι)
    {U : Set (Realization K)} (hsub : {x : Realization K | (x.val.support : Set ι) ⊆ W} ⊆ U)
    (hstar : U ⊆ K.openStarRealizationSet W)
    (hdef : ∀ (t : unitInterval) {x : Realization K} (hx : x ∈ U),
      (K.openStarDeformation W (t, ⟨x, hstar hx⟩) : Realization K) ∈ U) :
    ContinuousMap.HomotopyEquiv U (Realization (K.restrict W)) where
  toFun := (K.restrictRealizationHomeomorph W).symm.toContinuousMap.comp
    (subStarRetraction K W hstar)
  invFun := (ContinuousMap.inclusion hsub).comp
    (K.restrictRealizationHomeomorph W).toContinuousMap
  left_inv := by
    have hcomp :
        ((ContinuousMap.inclusion hsub).comp
          (K.restrictRealizationHomeomorph W).toContinuousMap).comp
          ((K.restrictRealizationHomeomorph W).symm.toContinuousMap.comp
            (subStarRetraction K W hstar)) =
        (ContinuousMap.inclusion hsub).comp (subStarRetraction K W hstar) := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext
      change ((K.restrictRealizationHomeomorph W)
        ((K.restrictRealizationHomeomorph W).symm (subStarRetraction K W hstar x))).val =
        (subStarRetraction K W hstar x).val
      rw [(K.restrictRealizationHomeomorph W).apply_symm_apply]
    rw [hcomp]
    exact ⟨(subStarDeformation K W hsub hstar hdef).symm.toHomotopy⟩
  right_inv := by
    have hcomp :
        ((K.restrictRealizationHomeomorph W).symm.toContinuousMap.comp
            (subStarRetraction K W hstar)).comp
          ((ContinuousMap.inclusion hsub).comp
            (K.restrictRealizationHomeomorph W).toContinuousMap) =
        ContinuousMap.id (Realization (K.restrict W)) := by
      apply ContinuousMap.ext; intro y
      have hr := K.openStarRetraction_inclusion W (K.restrictRealizationHomeomorph W y)
      change (K.restrictRealizationHomeomorph W).symm
        (K.openStarRetraction W
          (Set.inclusion (K.setOf_support_subset_subset_openStarRealizationSet W)
            (K.restrictRealizationHomeomorph W y))) = y
      rw [hr]
      exact (K.restrictRealizationHomeomorph W).symm_apply_apply y
    rw [hcomp]

end PrivateHelpers

/-! ### Restriction inclusions on realizations -/

section RestrictInclusion

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The canonical continuous inclusion `Realization (K.restrict W₁) → Realization (K.restrict W₂)`
induced by an inclusion `W₁ ⊆ W₂` of vertex sets, defined via `restrictRealizationHomeomorph`
without requiring decidable equality on `ι`. -/
def restrictRealizationInclusion {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    C(Realization (K.restrict W₁), Realization (K.restrict W₂)) :=
  ((K.restrictRealizationHomeomorph W₂).symm.toContinuousMap.comp
    (ContinuousMap.inclusion (s := {x : Realization K | (x.val.support : Set ι) ⊆ W₁})
      (t := {x : Realization K | (x.val.support : Set ι) ⊆ W₂})
      fun _ hx ↦ Set.Subset.trans hx h)).comp
    (K.restrictRealizationHomeomorph W₁).toContinuousMap

/-- Compatibility of `restrictRealizationInclusion` with `restrictRealizationHomeomorph`. -/
theorem restrictRealizationHomeomorph_restrictRealizationInclusion {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂)
    (x : Realization (K.restrict W₁)) :
    (K.restrictRealizationHomeomorph W₂ (K.restrictRealizationInclusion h x)).val =
      (K.restrictRealizationHomeomorph W₁ x).val := by
  let y : {z : Realization K // (z.val.support : Set ι) ⊆ W₂} :=
    ⟨(K.restrictRealizationHomeomorph W₁ x).val,
      (K.restrictRealizationHomeomorph W₁ x).property.trans h⟩
  change ((K.restrictRealizationHomeomorph W₂) ((K.restrictRealizationHomeomorph W₂).symm y)).val =
    (K.restrictRealizationHomeomorph W₁ x).val
  rw [(K.restrictRealizationHomeomorph W₂).apply_symm_apply]

/-- `restrictRealizationInclusion` pushes barycentric coordinates forward along `Set.inclusion h`.
-/
theorem restrictRealizationInclusion_val {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂)
    (x : Realization (K.restrict W₁)) :
    (K.restrictRealizationInclusion h x).val = Finsupp.mapDomain (Set.inclusion h) x.val := by
  classical
  ext w
  have hval := congrArg (fun z : Realization K ↦ z.val w.val)
    (K.restrictRealizationHomeomorph_restrictRealizationInclusion h x)
  simp only [restrictRealizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_restrictInclusion] at hval
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ w] at hval
  rw [hval]
  by_cases hw : w.val ∈ W₁
  · have hw' : w = Set.inclusion h ⟨w.val, hw⟩ := rfl
    conv_rhs => rw [hw']
    rw [Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective h)]
    have : w.val = (⟨w.val, hw⟩ : W₁).val := rfl
    conv_lhs => rw [this]
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨w.val, hw⟩
  · have h1 : w.val ∉ range (Subtype.val : W₁ → ι) := fun ⟨⟨_, hv⟩, heq⟩ ↦ hw (heq ▸ hv)
    have h2 : w ∉ range (Set.inclusion h) := fun ⟨⟨_, hv⟩, heq⟩ ↦ hw (congrArg Subtype.val heq ▸ hv)
    rw [Finsupp.mapDomain_of_notMem_range _ _ h1, Finsupp.mapDomain_of_notMem_range _ _ h2]

/-- `restrictRealizationInclusion` coincides with the simplicial realization of
`K.restrictInclusionOfSubset h`. -/
theorem restrictRealizationInclusion_eq_realizationMap {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    K.restrictRealizationInclusion h =
      @PreAbstractSimplicialComplex.SimplicialMap.realizationMap _ _
        (@Subtype.instDecidableEq _ _ (Classical.decEq ι)) _ _
        (K.restrictInclusionOfSubset h) := by
  apply ContinuousMap.ext; intro x; apply Subtype.ext
  have h1 := K.restrictRealizationInclusion_val h x
  have h2 := @PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _
    (@Subtype.instDecidableEq _ _ (Classical.decEq ι)) _ _ (K.restrictInclusionOfSubset h) x
  rw [coe_restrictInclusionOfSubset] at h2
  exact h1.trans h2.symm

@[simp]
theorem restrictRealizationInclusion_refl (W : Set ι) :
    K.restrictRealizationInclusion (Subset.refl W) =
      ContinuousMap.id (Realization (K.restrict W)) := by
  apply ContinuousMap.ext; intro x
  exact (K.restrictRealizationHomeomorph W).injective
    (Subtype.ext (K.restrictRealizationHomeomorph_restrictRealizationInclusion (Subset.refl W) x))

/-- `restrictRealizationInclusion` respects composition of vertex set inclusions. -/
theorem restrictRealizationInclusion_comp {W₁ W₂ W₃ : Set ι} (h₁₂ : W₁ ⊆ W₂) (h₂₃ : W₂ ⊆ W₃) :
    (K.restrictRealizationInclusion h₂₃).comp (K.restrictRealizationInclusion h₁₂) =
      K.restrictRealizationInclusion (h₁₂.trans h₂₃) := by
  apply ContinuousMap.ext; intro x
  have h1 : (K.restrictRealizationHomeomorph W₃
      (K.restrictRealizationInclusion h₂₃ (K.restrictRealizationInclusion h₁₂ x))).val =
      (K.restrictRealizationHomeomorph W₁ x).val := by
    rw [restrictRealizationHomeomorph_restrictRealizationInclusion,
      restrictRealizationHomeomorph_restrictRealizationInclusion]
  exact (K.restrictRealizationHomeomorph W₃).injective
    (Subtype.ext (h1.trans
      (K.restrictRealizationHomeomorph_restrictRealizationInclusion (h₁₂.trans h₂₃) x).symm))

end RestrictInclusion

/-! ### 1. Argmax Regular Open Neighborhoods -/

section ArgmaxOpenNhds

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The maximum barycentric coordinate of a point in the geometric realization of `K`. -/
def maxCoord (x : Realization K) : ℝ :=
  x.val.support.sup' (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)) fun v ↦ x.val v

/-- Definitional unfolding of `AbstractSimplicialComplex.maxCoord`. -/
theorem maxCoord_def (x : Realization K) :
    K.maxCoord x =
      x.val.support.sup' (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)) fun v ↦ x.val v := by
  rfl

/-- The maximum barycentric coordinate of any realization point is strictly positive. -/
theorem maxCoord_pos (x : Realization K) : 0 < K.maxCoord x := by
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  exact (Realization.pos_of_mem_support K x hv).trans_le (Finset.le_sup' (fun w ↦ x.val w) hv)

/-- Every barycentric coordinate is bounded above by `maxCoord`. -/
theorem le_maxCoord (x : Realization K) (w : ι) : x.val w ≤ K.maxCoord x := by
  by_cases hw : w ∈ x.val.support
  · exact Finset.le_sup' (fun v ↦ x.val v) hw
  · rw [Finsupp.notMem_support_iff.mp hw]
    exact (K.maxCoord_pos x).le

/-- The maximum barycentric coordinate is at most `1`. -/
theorem maxCoord_le_one (x : Realization K) : K.maxCoord x ≤ 1 :=
  Finset.sup'_le _ _ fun v _ ↦ Realization.le_one K x v

/-- The maximum barycentric coordinate is achieved at some vertex in the support. -/
theorem exists_eq_maxCoord (x : Realization K) :
    ∃ v ∈ x.val.support, x.val v = K.maxCoord x := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup'
    (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)) fun w ↦ x.val w
  exact ⟨v, hv, heq.symm⟩

/-- Any vertex achieving `maxCoord` belongs to the support of the point. -/
theorem mem_support_of_eq_maxCoord {x : Realization K} {w : ι} (hw : x.val w = K.maxCoord x) :
    w ∈ x.val.support :=
  Finsupp.mem_support_iff.mpr (by rw [hw]; exact (K.maxCoord_pos x).ne')

/-- On any nonempty finite vertex set containing the support of `x`, `maxCoord` equals the maximum
over that finite set. -/
theorem maxCoord_eq_sup'_of_support_subset {x : Realization K} {σ : Finset ι} (hσ : σ.Nonempty)
    (hsub : x.val.support ⊆ σ) :
    K.maxCoord x = σ.sup' hσ fun v ↦ x.val v :=
  le_antisymm (Finset.sup'_le _ _ fun _ hv ↦ Finset.le_sup' (fun w ↦ x.val w) (hsub hv))
    (Finset.sup'_le _ _ fun v _ ↦ K.le_maxCoord x v)

/-- The maximum barycentric coordinate is continuous on the weak realization. -/
theorem continuous_maxCoord : Continuous K.maxCoord := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have hσ := K.isRelLowerSet_faces.prop_of_mem σ.property
  have heq : (K.maxCoord ∘ faceInclusion K σ) =
      fun y : StandardSimplex σ.val ↦ σ.val.sup' hσ fun v ↦ y.val v := by
    funext y
    have hsub : (faceInclusion K σ y).val.support ⊆ σ.val := by
      rw [faceInclusion_val]; exact StandardSimplex.support_subset y
    rw [Function.comp_apply, K.maxCoord_eq_sup'_of_support_subset hσ hsub]
    congr 1; funext v; rw [faceInclusion_val]
  rw [heq]
  exact continuous_finset_sup' hσ (fun v (y : StandardSimplex σ.val) ↦ y.val v)
    fun v _ ↦ continuous_standardSimplex_coord v

/-- The argmax regular open neighborhood of the full subcomplex spanned by `W`: the points whose
barycentric coordinates outside `W` are strictly dominated by some coordinate in `W`. -/
def argmaxOpenNhds (W : Set ι) : Set (Realization K) :=
  {x | ∀ w ∉ W, ∃ v ∈ W, x.val w < x.val v}

/-- Definitional unfolding of `AbstractSimplicialComplex.argmaxOpenNhds`. -/
theorem argmaxOpenNhds_def (W : Set ι) :
    K.argmaxOpenNhds W = {x | ∀ w ∉ W, ∃ v ∈ W, x.val w < x.val v} := by
  rfl

@[simp, grind =]
theorem mem_argmaxOpenNhds {W : Set ι} {x : Realization K} :
    x ∈ K.argmaxOpenNhds W ↔ ∀ w ∉ W, ∃ v ∈ W, x.val w < x.val v :=
  Iff.rfl

/-- A point lies in `K.argmaxOpenNhds W` if and only if every vertex attaining `K.maxCoord x`
belongs to `W`. -/
theorem mem_argmaxOpenNhds_iff_maxCoord {W : Set ι} {x : Realization K} :
    x ∈ K.argmaxOpenNhds W ↔ ∀ w, x.val w = K.maxCoord x → w ∈ W := by
  constructor
  · intro hx w hw
    by_contra hwW
    obtain ⟨v, _, hlt⟩ := hx w hwW
    exact hlt.not_ge ((K.le_maxCoord x v).trans_eq hw.symm)
  · intro hx w hwW
    obtain ⟨v, _, hv⟩ := K.exists_eq_maxCoord x
    exact ⟨v, hx v hv, hv ▸ (K.le_maxCoord x w).lt_of_ne fun heq ↦ hwW (hx w heq)⟩

/-- The argmax regular open neighborhood is open in the weak realization topology. -/
theorem isOpen_argmaxOpenNhds (W : Set ι) : IsOpen (K.argmaxOpenNhds W) := by
  refine isOpen_iff_faceInclusion.mpr fun σ ↦ ?_
  have heq : faceInclusion K σ ⁻¹' K.argmaxOpenNhds W =
      ⋂ w ∈ ({w : ι | w ∈ σ.val ∧ w ∉ W} : Set ι),
        {y : StandardSimplex σ.val | y.val w < K.maxCoord (faceInclusion K σ y)} := by
    ext y
    simp only [mem_preimage, mem_argmaxOpenNhds_iff_maxCoord, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hy w ⟨_, hwW⟩
      have hle : y.val w ≤ K.maxCoord (faceInclusion K σ y) := by
        simpa only [faceInclusion_val] using K.le_maxCoord (faceInclusion K σ y) w
      exact hle.lt_of_ne fun heq ↦ hwW (hy w (by simpa only [faceInclusion_val] using heq))
    · intro hy w hw
      by_contra hwW
      have hsupp : w ∈ (faceInclusion K σ y).val.support := K.mem_support_of_eq_maxCoord hw
      rw [faceInclusion_val] at hsupp
      have hlt := hy w ⟨StandardSimplex.support_subset y hsupp, hwW⟩
      rw [faceInclusion_val] at hw
      exact hlt.ne hw
  rw [heq]
  have hfin : ({w : ι | w ∈ σ.val ∧ w ∉ W} : Set ι).Finite :=
    σ.val.finite_toSet.subset fun _ hw ↦ hw.1
  exact hfin.isOpen_biInter fun w _ ↦
    isOpen_lt (continuous_standardSimplex_coord w)
      (K.continuous_maxCoord.comp (continuous_faceInclusion K σ))

/-- The polyhedron of the full subcomplex spanned by `W` lies in `K.argmaxOpenNhds W`. -/
theorem restrict_subset_argmaxOpenNhds (W : Set ι) :
    {x : Realization K | (x.val.support : Set ι) ⊆ W} ⊆ K.argmaxOpenNhds W := fun _ hx ↦
  (K.mem_argmaxOpenNhds_iff_maxCoord).mpr fun _ hw ↦ hx (K.mem_support_of_eq_maxCoord hw)

/-- `K.argmaxOpenNhds W` is contained in the open star `K.openStarRealizationSet W`. -/
theorem argmaxOpenNhds_subset_openStarRealizationSet (W : Set ι) :
    K.argmaxOpenNhds W ⊆ K.openStarRealizationSet W := fun x hx ↦ by
  rw [mem_openStarRealizationSet]
  obtain ⟨v, _, hv⟩ := K.exists_eq_maxCoord x
  exact ⟨v, (K.mem_argmaxOpenNhds_iff_maxCoord).mp hx v hv, hv.symm ▸ K.maxCoord_pos x⟩

/-- `argmaxOpenNhds` is monotone in the vertex set. -/
theorem argmaxOpenNhds_mono {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    K.argmaxOpenNhds W₁ ⊆ K.argmaxOpenNhds W₂ := fun _ hx ↦
  (K.mem_argmaxOpenNhds_iff_maxCoord).mpr fun w hw ↦
    h ((K.mem_argmaxOpenNhds_iff_maxCoord).mp hx w hw)

@[simp]
theorem argmaxOpenNhds_empty : K.argmaxOpenNhds ∅ = ∅ := by
  ext x
  simp only [mem_argmaxOpenNhds_iff_maxCoord, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨v, _, hv⟩ := K.exists_eq_maxCoord x
  exact h v hv

@[simp]
theorem argmaxOpenNhds_univ : K.argmaxOpenNhds Set.univ = Set.univ := by
  ext x; simp

/-- `argmaxOpenNhds` preserves binary intersections exactly. -/
theorem argmaxOpenNhds_inter (W₁ W₂ : Set ι) :
    K.argmaxOpenNhds W₁ ∩ K.argmaxOpenNhds W₂ = K.argmaxOpenNhds (W₁ ∩ W₂) := by
  ext x
  simp only [mem_inter_iff, mem_argmaxOpenNhds_iff_maxCoord]
  exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
    fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩

/-- `argmaxOpenNhds` preserves arbitrary indexed intersections exactly. -/
theorem argmaxOpenNhds_iInter {α : Sort*} (W : α → Set ι) :
    (⋂ a, K.argmaxOpenNhds (W a)) = K.argmaxOpenNhds (⋂ a, W a) := by
  ext x
  simp only [mem_iInter, mem_argmaxOpenNhds_iff_maxCoord]
  exact ⟨fun h w hw a ↦ h a w hw, fun h a w hw ↦ h w hw a⟩

/-- `argmaxOpenNhds` preserves bounded intersections over arbitrary index sets. -/
theorem argmaxOpenNhds_biInter {α : Type*} (s : Set α) (W : α → Set ι) :
    (⋂ a ∈ s, K.argmaxOpenNhds (W a)) = K.argmaxOpenNhds (⋂ a ∈ s, W a) := by
  ext x
  simp only [mem_iInter, mem_argmaxOpenNhds_iff_maxCoord]
  exact ⟨fun h w hw a ha ↦ h a ha w hw, fun h a ha w hw ↦ h w hw a ha⟩

/-- `argmaxOpenNhds` preserves intersections indexed by a finite set. -/
theorem argmaxOpenNhds_biInter_finset {α : Type*} (s : Finset α) (W : α → Set ι) :
    (⋂ a ∈ s, K.argmaxOpenNhds (W a)) = K.argmaxOpenNhds (⋂ a ∈ s, W a) := by
  ext x
  simp only [mem_iInter, mem_argmaxOpenNhds_iff_maxCoord]
  exact ⟨fun h w hw a ha ↦ h a ha w hw, fun h a ha w hw ↦ h w hw a ha⟩

/-- `argmaxOpenNhds` preserves intersections of arbitrary families of vertex sets. -/
theorem argmaxOpenNhds_sInter (S : Set (Set ι)) :
    (⋂ W ∈ S, K.argmaxOpenNhds W) = K.argmaxOpenNhds (⋂₀ S) := by
  rw [sInter_eq_biInter]
  exact K.argmaxOpenNhds_biInter S id

/-- `K.argmaxOpenNhds W` is nonempty if and only if `W` contains a vertex of `K`. -/
theorem argmaxOpenNhds_nonempty_iff (W : Set ι) :
    (K.argmaxOpenNhds W).Nonempty ↔ ∃ v ∈ W, ({v} : Finset ι) ∈ K := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, _, hv⟩ := K.exists_eq_maxCoord x
    exact ⟨v, (K.mem_argmaxOpenNhds_iff_maxCoord).mp hx v hv, K.singleton_mem v⟩
  · rintro ⟨v, hvW, _⟩
    exact ⟨vertex K v, K.restrict_subset_argmaxOpenNhds W (by simp [hvW])⟩

/-- `K.argmaxOpenNhds W` is nonempty if and only if `W` is nonempty. -/
theorem argmaxOpenNhds_nonempty_iff_nonempty (W : Set ι) :
    (K.argmaxOpenNhds W).Nonempty ↔ W.Nonempty := by
  rw [K.argmaxOpenNhds_nonempty_iff]
  exact ⟨fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv, K.singleton_mem v⟩⟩

/-- `K.argmaxOpenNhds W` is nonempty if and only if `Realization (K.restrict W)` is nonempty. -/
theorem argmaxOpenNhds_nonempty_iff_nonempty_restrict (W : Set ι) :
    (K.argmaxOpenNhds W).Nonempty ↔ Nonempty (Realization (K.restrict W)) := by
  rw [K.argmaxOpenNhds_nonempty_iff_nonempty]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨vertex (K.restrict W) ⟨v, hv⟩⟩, fun ⟨y⟩ ↦ ?_⟩
  obtain ⟨v, _⟩ := (K.restrict W).isRelLowerSet_faces.prop_of_mem (support_mem (K.restrict W) y)
  exact ⟨v.val, v.property⟩

/-- Covering criterion for `argmaxOpenNhds`: if every face of `K` is contained in some `W a`, then
the open neighborhoods `K.argmaxOpenNhds (W a)` cover `Realization K`. -/
theorem iUnion_argmaxOpenNhds_eq_univ {α : Sort*} (W : α → Set ι)
    (hcov : ∀ σ ∈ K, ∃ a, (σ : Set ι) ⊆ W a) :
    (⋃ a, K.argmaxOpenNhds (W a)) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨a, ha⟩ := hcov x.val.support (support_mem K x)
  exact mem_iUnion.mpr ⟨a, K.restrict_subset_argmaxOpenNhds (W a) ha⟩

/-- The open-star straight-line deformation preserves `K.argmaxOpenNhds W` at all times. -/
theorem openStarDeformation_mem_argmaxOpenNhds (W : Set ι) (t : unitInterval)
    {x : Realization K} (hx : x ∈ K.argmaxOpenNhds W) :
    (K.openStarDeformation W (t, ⟨x, K.argmaxOpenNhds_subset_openStarRealizationSet W hx⟩) :
      Realization K) ∈ K.argmaxOpenNhds W := by
  classical
  have hxStar := K.argmaxOpenNhds_subset_openStarRealizationSet W hx
  let S : ℝ := (x.val.filter (· ∈ W)).sum fun _ r ↦ r
  have hS_pos : 0 < S := by
    obtain ⟨u, huW, hupos⟩ := (K.mem_openStarRealizationSet W).mp hxStar
    have hmem : u ∈ (x.val.filter (· ∈ W)).support := by
      rw [Finsupp.support_filter]
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hupos.ne', huW⟩
    exact Finset.sum_pos' (fun w _ ↦ by
      by_cases hw : w ∈ W <;> simp [hw, Realization.nonneg K x w])
      ⟨u, hmem, by simpa [Finsupp.filter_apply, huW] using hupos⟩
  intro w hwW
  obtain ⟨v, hvW, hlt⟩ := hx w hwW
  have hv_pos : 0 < x.val v := (Realization.nonneg K x w).trans_lt hlt
  refine ⟨v, hvW, ?_⟩
  simp only [openStarDeformation_apply_coe, openStarRetraction_apply_coe, add_apply,
    smul_apply, Finsupp.filter_apply, smul_eq_mul, hwW, hvW, ↓reduceIte, mul_zero, add_zero]
  change (1 - (t : ℝ)) * x.val w < (1 - (t : ℝ)) * x.val v + (t : ℝ) * (S⁻¹ * x.val v)
  rcases t.property.2.eq_or_lt with ht1 | ht1
  · rw [ht1, sub_self, zero_mul, zero_mul, zero_add, one_mul]
    exact mul_pos (inv_pos.mpr hS_pos) hv_pos
  · have h1 := mul_lt_mul_of_pos_left hlt (sub_pos.mpr ht1)
    have h2 : 0 ≤ (t : ℝ) * (S⁻¹ * x.val v) :=
      mul_nonneg t.property.1 (mul_nonneg (inv_nonneg.mpr hS_pos.le) hv_pos.le)
    linarith

/-- The retraction of `K.argmaxOpenNhds W` onto the polyhedron of the full subcomplex spanned by
`W`, obtained by restricting `K.openStarRetraction W`. -/
def argmaxOpenNhdsRetraction (W : Set ι) :
    C(K.argmaxOpenNhds W, {x : Realization K | (x.val.support : Set ι) ⊆ W}) :=
  subStarRetraction K W (K.argmaxOpenNhds_subset_openStarRealizationSet W)

/-- Coordinates of `argmaxOpenNhdsRetraction` agree with `openStarRetraction`. -/
theorem argmaxOpenNhdsRetraction_apply_coe (W : Set ι) [DecidablePred (· ∈ W)]
    (x : K.argmaxOpenNhds W) :
    ((K.argmaxOpenNhdsRetraction W x : Realization K) : ι →₀ ℝ) =
      ((x.val.val.filter (· ∈ W)).sum fun _ r ↦ r)⁻¹ • x.val.val.filter (· ∈ W) :=
  K.openStarRetraction_apply_coe W ⟨x.val,
    K.argmaxOpenNhds_subset_openStarRealizationSet W x.property⟩

@[simp]
theorem argmaxOpenNhdsRetraction_inclusion (W : Set ι)
    (x : {x : Realization K | (x.val.support : Set ι) ⊆ W}) :
    K.argmaxOpenNhdsRetraction W
      (Set.inclusion (K.restrict_subset_argmaxOpenNhds W) x) = x :=
  K.openStarRetraction_inclusion W x

/-- **Strong deformation retraction of the argmax regular open neighborhood onto the full
subcomplex.** The straight-line deformation `K.openStarDeformation W` restricts to a homotopy
relative to `{x | (x.1.support : Set ι) ⊆ W}` from the identity of `K.argmaxOpenNhds W` to
`K.argmaxOpenNhdsRetraction W`. -/
def argmaxOpenNhdsDeformation (W : Set ι) :
    (ContinuousMap.id (K.argmaxOpenNhds W)).HomotopyRel
      ((ContinuousMap.inclusion (K.restrict_subset_argmaxOpenNhds W)).comp
        (K.argmaxOpenNhdsRetraction W))
      {x | ((x : Realization K).val.support : Set ι) ⊆ W} :=
  subStarDeformation K W (K.restrict_subset_argmaxOpenNhds W)
    (K.argmaxOpenNhds_subset_openStarRealizationSet W)
    (fun t _ hx ↦ K.openStarDeformation_mem_argmaxOpenNhds W t hx)

@[simp]
theorem argmaxOpenNhdsDeformation_apply_coe (W : Set ι) (t : unitInterval)
    (x : K.argmaxOpenNhds W) :
    ((K.argmaxOpenNhdsDeformation W (t, x) : Realization K) : ι →₀ ℝ) =
      (1 - (t : ℝ)) • x.val.val +
        (t : ℝ) • ((K.argmaxOpenNhdsRetraction W x : Realization K) : ι →₀ ℝ) :=
  K.openStarDeformation_apply_coe W t ⟨x.val,
    K.argmaxOpenNhds_subset_openStarRealizationSet W x.property⟩

/-- The canonical homotopy equivalence between `K.argmaxOpenNhds W` and the realization of the full
subcomplex `K.restrict W`. -/
def argmaxOpenNhdsHomotopyEquiv (W : Set ι) :
    ContinuousMap.HomotopyEquiv (K.argmaxOpenNhds W) (Realization (K.restrict W)) :=
  subStarHomotopyEquiv K W (K.restrict_subset_argmaxOpenNhds W)
    (K.argmaxOpenNhds_subset_openStarRealizationSet W)
    (fun t _ hx ↦ K.openStarDeformation_mem_argmaxOpenNhds W t hx)

@[simp]
theorem argmaxOpenNhdsHomotopyEquiv_apply (W : Set ι) (x : K.argmaxOpenNhds W) :
    K.argmaxOpenNhdsHomotopyEquiv W x =
      (K.restrictRealizationHomeomorph W).symm (K.argmaxOpenNhdsRetraction W x) := by
  rfl

@[simp]
theorem argmaxOpenNhdsHomotopyEquiv_symm_apply (W : Set ι) (y : Realization (K.restrict W)) :
    ((K.argmaxOpenNhdsHomotopyEquiv W).symm y : Realization K) =
      (K.restrictRealizationHomeomorph W y).val := by
  rfl

/-- Strict naturality of the inclusion direction of `argmaxOpenNhdsHomotopyEquiv` under vertex set
inclusions `W₁ ⊆ W₂`. -/
theorem argmaxOpenNhdsHomotopyEquiv_invFun_naturality {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h)).comp
        (K.argmaxOpenNhdsHomotopyEquiv W₁).invFun =
      (K.argmaxOpenNhdsHomotopyEquiv W₂).invFun.comp (K.restrictRealizationInclusion h) := by
  apply ContinuousMap.ext; intro y; apply Subtype.ext
  exact (K.restrictRealizationHomeomorph_restrictRealizationInclusion h y).symm

/-- Homotopy naturality of the retraction direction of `argmaxOpenNhdsHomotopyEquiv` under vertex
set inclusions `W₁ ⊆ W₂`. -/
theorem argmaxOpenNhdsHomotopyEquiv_toFun_naturality {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    ((K.restrictRealizationInclusion h).comp (K.argmaxOpenNhdsHomotopyEquiv W₁).toFun).Homotopic
      ((K.argmaxOpenNhdsHomotopyEquiv W₂).toFun.comp
        (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))) :=
  homotopic_toFun_naturality_of_invFun (K.argmaxOpenNhdsHomotopyEquiv W₁)
    (K.argmaxOpenNhdsHomotopyEquiv W₂) (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))
    (K.restrictRealizationInclusion h) (K.argmaxOpenNhdsHomotopyEquiv_invFun_naturality h)

/-- `K.argmaxOpenNhds W` is path-connected if and only if `Realization (K.restrict W)` is
path-connected. -/
theorem isPathConnected_argmaxOpenNhds_iff (W : Set ι) :
    IsPathConnected (K.argmaxOpenNhds W) ↔ PathConnectedSpace (Realization (K.restrict W)) := by
  rw [isPathConnected_iff_pathConnectedSpace]
  exact pathConnectedSpace_iff_of_homotopyEquiv (K.argmaxOpenNhdsHomotopyEquiv W)

end ArgmaxOpenNhds

/-! ### 2. Epsilon-Neighborhoods of Full Subcomplexes -/

section EpsOpenNhds

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The total barycentric weight of `x : Realization K` supported on the vertex set `W`. -/
def massOn (W : Set ι) (x : Realization K) : ℝ :=
  x.val.sum fun v r ↦ W.indicator (fun _ ↦ r) v

/-- Definitional unfolding of `AbstractSimplicialComplex.massOn`. -/
theorem massOn_def (W : Set ι) (x : Realization K) :
    K.massOn W x = x.val.sum fun v r ↦ W.indicator (fun _ ↦ r) v := by
  rfl

/-- With a decidable membership predicate on `W`, `massOn` is the filtered finite sum over the
support of `x`. -/
theorem massOn_eq_sum_filter (W : Set ι) [DecidablePred (· ∈ W)] (x : Realization K) :
    K.massOn W x = ∑ v ∈ x.val.support with v ∈ W, x.val v := by
  rw [massOn_def, Finsupp.sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ W <;> simp [hv]

/-- With a decidable membership predicate on `W`, `massOn` equals the sum of `x.1.filter (· ∈ W)`.
-/
theorem massOn_eq_finsupp_filter_sum (W : Set ι) [DecidablePred (· ∈ W)] (x : Realization K) :
    K.massOn W x = (x.val.filter (· ∈ W)).sum fun _ r ↦ r := by
  rw [massOn_eq_sum_filter, Finsupp.sum, Finsupp.support_filter]
  exact Finset.sum_congr rfl fun v hv ↦
    (Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hv).2).symm

/-- On any finite vertex set containing the support of `x`, `massOn` is the finite sum over that
set. -/
theorem massOn_eq_sum_of_support_subset (W : Set ι) {x : Realization K} {σ : Finset ι}
    (hσ : x.val.support ⊆ σ) :
    K.massOn W x = ∑ v ∈ σ, W.indicator (fun _ ↦ x.val v) v :=
  Finsupp.sum_of_support_subset _ hσ _ fun v _ ↦ by by_cases hv : v ∈ W <;> simp [hv]

/-- `massOn` is always nonnegative. -/
theorem massOn_nonneg (W : Set ι) (x : Realization K) : 0 ≤ K.massOn W x :=
  Finset.sum_nonneg fun v _ ↦ by by_cases hv : v ∈ W <;> simp [hv, Realization.nonneg K x v]

/-- The masses on `W` and its complement `Wᶜ` sum to `1`. -/
theorem massOn_add_massOn_compl (W : Set ι) (x : Realization K) :
    K.massOn W x + K.massOn Wᶜ x = 1 := by
  rw [massOn_def, massOn_def, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  have h : (∑ v ∈ x.val.support, (W.indicator (fun _ ↦ x.val v) v +
    Wᶜ.indicator (fun _ ↦ x.val v) v)) =
      ∑ v ∈ x.val.support, x.val v :=
    Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ W <;> simp [hv]
  rw [h]
  exact Realization.sum_eq_one K x

/-- `massOn` is at most `1`. -/
theorem massOn_le_one (W : Set ι) (x : Realization K) : K.massOn W x ≤ 1 := by
  linarith [K.massOn_add_massOn_compl W x, K.massOn_nonneg Wᶜ x]

/-- `massOn` is monotone in the vertex set `W`. -/
theorem massOn_mono {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) (x : Realization K) :
    K.massOn W₁ x ≤ K.massOn W₂ x :=
  Finset.sum_le_sum fun v _ ↦ by
    by_cases hv₁ : v ∈ W₁
    · simp [hv₁, h hv₁]
    · by_cases hv₂ : v ∈ W₂ <;> simp [hv₁, hv₂, Realization.nonneg K x v]

@[simp]
theorem massOn_empty (x : Realization K) : K.massOn ∅ x = 0 := by
  simp [massOn_def, Finsupp.sum]

@[simp]
theorem massOn_univ (x : Realization K) : K.massOn Set.univ x = 1 := by
  simpa [massOn_def, Finsupp.sum] using Realization.sum_eq_one K x

/-- `K.massOn W x = 1` if and only if the support of `x` is contained in `W`. -/
theorem massOn_eq_one_iff (W : Set ι) (x : Realization K) :
    K.massOn W x = 1 ↔ (x.val.support : Set ι) ⊆ W := by
  have hcompl := K.massOn_add_massOn_compl W x
  constructor
  · intro h1 v hv
    have h0 : K.massOn Wᶜ x = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
      by_cases hw : w ∈ Wᶜ <;> simp [hw, Realization.nonneg K x w]).mp h0
    by_contra hvW
    have hv0 := hall v hv
    simp only [mem_compl_iff, hvW, not_false_eq_true, indicator_of_mem] at hv0
    exact (Realization.pos_of_mem_support K x hv).ne' hv0
  · intro hsub
    rw [massOn_def, Finsupp.sum]
    have heq : (∑ v ∈ x.val.support, W.indicator (fun _ ↦ x.val v) v) =
      ∑ v ∈ x.val.support, x.val v :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hsub hv]
    rw [heq]
    exact Realization.sum_eq_one K x

/-- `K.massOn W x` is strictly positive if and only if `x` lies in the open star of `W`. -/
theorem massOn_pos_iff (W : Set ι) (x : Realization K) :
    0 < K.massOn W x ↔ x ∈ K.openStarRealizationSet W := by
  rw [mem_openStarRealizationSet]
  constructor
  · intro hpos
    by_contra hnot
    have h0 : K.massOn W x = 0 := Finset.sum_eq_zero fun v hv ↦ by
      by_cases hvW : v ∈ W
      · exact False.elim (hnot ⟨v, hvW, Realization.pos_of_mem_support K x hv⟩)
      · simp [hvW]
    linarith
  · rintro ⟨v, hvW, hvpos⟩
    exact Finset.sum_pos' (fun w _ ↦ by
      by_cases hw : w ∈ W <;> simp [hw, Realization.nonneg K x w])
      ⟨v, Finsupp.mem_support_iff.mpr hvpos.ne', by simpa [hvW] using hvpos⟩

/-- The total weight `K.massOn W` is continuous on the weak realization. -/
theorem continuous_massOn (W : Set ι) : Continuous (K.massOn W) := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have heq : (K.massOn W ∘ faceInclusion K σ) =
      fun y : StandardSimplex σ.val ↦ ∑ v ∈ σ.val, W.indicator (fun _ ↦ y.val v) v := by
    funext y
    have hsub : (faceInclusion K σ y).val.support ⊆ σ.val := by
      rw [faceInclusion_val]; exact StandardSimplex.support_subset y
    rw [Function.comp_apply, K.massOn_eq_sum_of_support_subset W hsub]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [faceInclusion_val]
  rw [heq]
  refine continuous_finsetSum σ.val fun v _ ↦ ?_
  by_cases hv : v ∈ W
  · simpa [hv] using continuous_standardSimplex_coord (σ := σ.val) v
  · simpa [hv] using continuous_const

/-- The `ε`-neighborhood of the full subcomplex spanned by `W`: points of `Realization K` whose
total barycentric weight on `W` strictly exceeds `1 - ε`. -/
def epsOpenNhds (ε : ℝ) (W : Set ι) : Set (Realization K) :=
  {x | 1 - ε < K.massOn W x}

/-- Definitional unfolding of `AbstractSimplicialComplex.epsOpenNhds`. -/
theorem epsOpenNhds_def (ε : ℝ) (W : Set ι) :
    K.epsOpenNhds ε W = {x | 1 - ε < K.massOn W x} := by
  rfl

@[simp, grind =]
theorem mem_epsOpenNhds {ε : ℝ} {W : Set ι} {x : Realization K} :
    x ∈ K.epsOpenNhds ε W ↔ 1 - ε < K.massOn W x :=
  Iff.rfl

/-- Membership in `epsOpenNhds` written with a filtered finite sum when `W` is decidable. -/
theorem mem_epsOpenNhds_iff_sum_filter {ε : ℝ} {W : Set ι} [DecidablePred (· ∈ W)]
    {x : Realization K} :
    x ∈ K.epsOpenNhds ε W ↔ 1 - ε < ∑ v ∈ x.val.support with v ∈ W, x.val v := by
  rw [mem_epsOpenNhds, massOn_eq_sum_filter]

/-- A point lies in `K.epsOpenNhds ε W` if and only if its barycentric weight outside `W` is
strictly less than `ε`. -/
theorem mem_epsOpenNhds_iff_massOn_compl {ε : ℝ} {W : Set ι} {x : Realization K} :
    x ∈ K.epsOpenNhds ε W ↔ K.massOn Wᶜ x < ε := by
  have h := K.massOn_add_massOn_compl W x
  rw [mem_epsOpenNhds]
  constructor <;> intro h' <;> linarith

/-- `K.epsOpenNhds ε W` is open in the weak realization topology for every real parameter `ε`. -/
theorem isOpen_epsOpenNhds (ε : ℝ) (W : Set ι) : IsOpen (K.epsOpenNhds ε W) :=
  isOpen_lt continuous_const (K.continuous_massOn W)

/-- For `0 < ε`, the polyhedron of the full subcomplex spanned by `W` lies in `K.epsOpenNhds ε W`.
-/
theorem restrict_subset_epsOpenNhds {ε : ℝ} (W : Set ι) (hε : 0 < ε) :
    {x : Realization K | (x.val.support : Set ι) ⊆ W} ⊆ K.epsOpenNhds ε W := fun x hx ↦ by
  rw [mem_epsOpenNhds, (K.massOn_eq_one_iff W x).mpr hx]; linarith

/-- For `ε ≤ 1`, `K.epsOpenNhds ε W` is contained in the open star `K.openStarRealizationSet W`. -/
theorem epsOpenNhds_subset_openStarRealizationSet {ε : ℝ} (W : Set ι) (hε : ε ≤ 1) :
    K.epsOpenNhds ε W ⊆ K.openStarRealizationSet W := fun x hx ↦ by
  rw [← K.massOn_pos_iff W x]; rw [mem_epsOpenNhds] at hx; linarith

/-- `epsOpenNhds` is monotone in the vertex set `W`. -/
theorem epsOpenNhds_mono_set (ε : ℝ) {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) :
    K.epsOpenNhds ε W₁ ⊆ K.epsOpenNhds ε W₂ := fun x hx ↦ lt_of_lt_of_le hx (K.massOn_mono h x)

/-- `epsOpenNhds` is monotone in the radius parameter `ε`. -/
theorem epsOpenNhds_mono_eps {ε₁ ε₂ : ℝ} (W : Set ι) (hε : ε₁ ≤ ε₂) :
    K.epsOpenNhds ε₁ W ⊆ K.epsOpenNhds ε₂ W := fun _ hx ↦ by rw [mem_epsOpenNhds] at hx ⊢; linarith

/-- `epsOpenNhds` is simultaneously monotone in `ε` and `W`. -/
theorem epsOpenNhds_mono {ε₁ ε₂ : ℝ} {W₁ W₂ : Set ι} (hε : ε₁ ≤ ε₂) (hW : W₁ ⊆ W₂) :
    K.epsOpenNhds ε₁ W₁ ⊆ K.epsOpenNhds ε₂ W₂ :=
  (K.epsOpenNhds_mono_eps W₁ hε).trans (K.epsOpenNhds_mono_set ε₂ hW)

/-- For `ε ≤ 1`, the `ε`-neighborhood of the empty vertex set is empty. -/
theorem epsOpenNhds_empty_of_le_one {ε : ℝ} (hε : ε ≤ 1) : K.epsOpenNhds ε ∅ = ∅ := by
  ext x; simp only [mem_epsOpenNhds, massOn_empty, mem_empty_iff_false, iff_false, not_lt]; linarith

/-- For `0 < ε`, the `ε`-neighborhood of `Set.univ` is the entire realization. -/
theorem epsOpenNhds_univ_of_pos {ε : ℝ} (hε : 0 < ε) : K.epsOpenNhds ε Set.univ = Set.univ := by
  ext x; simp only [mem_epsOpenNhds, massOn_univ, mem_univ, iff_true]; linarith

/-- For `0 < ε ≤ 1`, `K.epsOpenNhds ε W` is nonempty if and only if `W` contains a vertex of `K`. -/
theorem epsOpenNhds_nonempty_iff {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (K.epsOpenNhds ε W).Nonempty ↔ ∃ v ∈ W, ({v} : Finset ι) ∈ K := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, hvW, _⟩ := (K.mem_openStarRealizationSet W).mp
      (K.epsOpenNhds_subset_openStarRealizationSet W hε₁ hx)
    exact ⟨v, hvW, K.singleton_mem v⟩
  · rintro ⟨v, hvW, _⟩
    exact ⟨vertex K v, K.restrict_subset_epsOpenNhds W hε₀ (by simp [hvW])⟩

/-- For `0 < ε ≤ 1`, `K.epsOpenNhds ε W` is nonempty if and only if `Realization (K.restrict W)` is
nonempty. -/
theorem epsOpenNhds_nonempty_iff_nonempty_restrict {ε : ℝ} (W : Set ι)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (K.epsOpenNhds ε W).Nonempty ↔ Nonempty (Realization (K.restrict W)) := by
  rw [K.epsOpenNhds_nonempty_iff W hε₀ hε₁, ← K.argmaxOpenNhds_nonempty_iff W,
    K.argmaxOpenNhds_nonempty_iff_nonempty_restrict W]

/-- Covering criterion for `epsOpenNhds`: if `0 < ε` and every face of `K` is contained in some
`W a`, then the open sets `K.epsOpenNhds ε (W a)` cover `Realization K`. -/
theorem iUnion_epsOpenNhds_eq_univ {α : Sort*} {ε : ℝ} (W : α → Set ι) (hε : 0 < ε)
    (hcov : ∀ σ ∈ K, ∃ a, (σ : Set ι) ⊆ W a) :
    (⋃ a, K.epsOpenNhds ε (W a)) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨a, ha⟩ := hcov x.val.support (support_mem K x)
  exact mem_iUnion.mpr ⟨a, K.restrict_subset_epsOpenNhds (W a) hε ha⟩

/-- The open-star straight-line deformation increases total barycentric mass on `W` from `S` to
`(1 - t) * S + t` and therefore preserves `K.epsOpenNhds ε W` whenever `ε ≤ 1`. -/
theorem openStarDeformation_mem_epsOpenNhds {ε : ℝ} (W : Set ι) (hε₁ : ε ≤ 1) (t : unitInterval)
    {x : Realization K} (hx : x ∈ K.epsOpenNhds ε W) :
    (K.openStarDeformation W (t, ⟨x, K.epsOpenNhds_subset_openStarRealizationSet W hε₁ hx⟩) :
      Realization K) ∈ K.epsOpenNhds ε W := by
  have hxStar := K.epsOpenNhds_subset_openStarRealizationSet W hε₁ hx
  let r := K.openStarRetraction W ⟨x, hxStar⟩
  have hr_mass : K.massOn W r.val = 1 := (K.massOn_eq_one_iff W r.val).mpr r.property
  have h_add (f g : ι →₀ ℝ) :
      (f + g).sum (fun v a ↦ W.indicator (fun _ ↦ a) v) =
        f.sum (fun v a ↦ W.indicator (fun _ ↦ a) v) +
        g.sum (fun v a ↦ W.indicator (fun _ ↦ a) v) :=
    Finsupp.sum_add_index' (fun v ↦ by by_cases hv : v ∈ W <;> simp [hv])
      (fun v a b ↦ by by_cases hv : v ∈ W <;> simp [hv])
  have h_smul (c : ℝ) (f : ι →₀ ℝ) :
      (c • f).sum (fun v a ↦ W.indicator (fun _ ↦ a) v) =
        c * f.sum (fun v a ↦ W.indicator (fun _ ↦ a) v) := by
    rw [Finsupp.sum_smul_index' (fun v ↦ by by_cases hv : v ∈ W <;> simp [hv]), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ W <;> simp [hv]
  have hmass :
      K.massOn W (K.openStarDeformation W (t, ⟨x, hxStar⟩) : Realization K) =
        (1 - (t : ℝ)) * K.massOn W x + (t : ℝ) := by
    rw [massOn_def, openStarDeformation_apply_coe, h_add, h_smul, h_smul]
    change (1 - (t : ℝ)) * K.massOn W x + (t : ℝ) * K.massOn W r.val = _
    rw [hr_mass, mul_one]
  rw [mem_epsOpenNhds, hmass]
  have hnonneg : 0 ≤ (t : ℝ) * (1 - K.massOn W x) :=
    mul_nonneg t.property.1 (sub_nonneg.mpr (K.massOn_le_one W x))
  rw [mem_epsOpenNhds] at hx
  linarith

/-- The retraction of `K.epsOpenNhds ε W` onto the polyhedron of the full subcomplex spanned by
`W`, obtained by restricting `K.openStarRetraction W`. -/
def epsOpenNhdsRetraction {ε : ℝ} (W : Set ι) (hε₁ : ε ≤ 1) :
    C(K.epsOpenNhds ε W, {x : Realization K | (x.val.support : Set ι) ⊆ W}) :=
  subStarRetraction K W (K.epsOpenNhds_subset_openStarRealizationSet W hε₁)

/-- Coordinates of `epsOpenNhdsRetraction` agree with `openStarRetraction`. -/
theorem epsOpenNhdsRetraction_apply_coe {ε : ℝ} (W : Set ι) [DecidablePred (· ∈ W)]
    (hε₁ : ε ≤ 1) (x : K.epsOpenNhds ε W) :
    ((K.epsOpenNhdsRetraction W hε₁ x : Realization K) : ι →₀ ℝ) =
      ((x.val.val.filter (· ∈ W)).sum fun _ r ↦ r)⁻¹ • x.val.val.filter (· ∈ W) :=
  K.openStarRetraction_apply_coe W ⟨x.val,
    K.epsOpenNhds_subset_openStarRealizationSet W hε₁ x.property⟩

@[simp]
theorem epsOpenNhdsRetraction_inclusion {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (x : {x : Realization K | (x.val.support : Set ι) ⊆ W}) :
    K.epsOpenNhdsRetraction W hε₁
      (Set.inclusion (K.restrict_subset_epsOpenNhds W hε₀) x) = x :=
  K.openStarRetraction_inclusion W x

/-- **Strong deformation retraction of `K.epsOpenNhds ε W` onto the full subcomplex.** For
`0 < ε ≤ 1`, the straight-line deformation `K.openStarDeformation W` restricts to a homotopy
relative to `{x | (x.1.support : Set ι) ⊆ W}` from the identity of `K.epsOpenNhds ε W` to
`K.epsOpenNhdsRetraction W hε₁`. -/
def epsOpenNhdsDeformation {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (ContinuousMap.id (K.epsOpenNhds ε W)).HomotopyRel
      ((ContinuousMap.inclusion (K.restrict_subset_epsOpenNhds W hε₀)).comp
        (K.epsOpenNhdsRetraction W hε₁))
      {x | ((x : Realization K).val.support : Set ι) ⊆ W} :=
  subStarDeformation K W (K.restrict_subset_epsOpenNhds W hε₀)
    (K.epsOpenNhds_subset_openStarRealizationSet W hε₁)
    (fun t _ hx ↦ K.openStarDeformation_mem_epsOpenNhds W hε₁ t hx)

@[simp]
theorem epsOpenNhdsDeformation_apply_coe {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (t : unitInterval) (x : K.epsOpenNhds ε W) :
    ((K.epsOpenNhdsDeformation W hε₀ hε₁ (t, x) : Realization K) : ι →₀ ℝ) =
      (1 - (t : ℝ)) • x.val.val +
        (t : ℝ) • ((K.epsOpenNhdsRetraction W hε₁ x : Realization K) : ι →₀ ℝ) :=
  K.openStarDeformation_apply_coe W t ⟨x.val,
    K.epsOpenNhds_subset_openStarRealizationSet W hε₁ x.property⟩

/-- The canonical homotopy equivalence between `K.epsOpenNhds ε W` and `Realization (K.restrict W)`
for `0 < ε ≤ 1`. -/
def epsOpenNhdsHomotopyEquiv {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ContinuousMap.HomotopyEquiv (K.epsOpenNhds ε W) (Realization (K.restrict W)) :=
  subStarHomotopyEquiv K W (K.restrict_subset_epsOpenNhds W hε₀)
    (K.epsOpenNhds_subset_openStarRealizationSet W hε₁)
    (fun t _ hx ↦ K.openStarDeformation_mem_epsOpenNhds W hε₁ t hx)

@[simp]
theorem epsOpenNhdsHomotopyEquiv_apply {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (x : K.epsOpenNhds ε W) :
    K.epsOpenNhdsHomotopyEquiv W hε₀ hε₁ x =
      (K.restrictRealizationHomeomorph W).symm (K.epsOpenNhdsRetraction W hε₁ x) := by
  rfl

@[simp]
theorem epsOpenNhdsHomotopyEquiv_symm_apply {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (y : Realization (K.restrict W)) :
    ((K.epsOpenNhdsHomotopyEquiv W hε₀ hε₁).symm y : Realization K) =
      (K.restrictRealizationHomeomorph W y).val := by
  rfl

/-- Strict naturality of the inclusion direction of `epsOpenNhdsHomotopyEquiv` under vertex set
inclusions `W₁ ⊆ W₂`. -/
theorem epsOpenNhdsHomotopyEquiv_invFun_naturality {ε : ℝ} {W₁ W₂ : Set ι}
    (h : W₁ ⊆ W₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h)).comp
        (K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁).invFun =
      (K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁).invFun.comp (K.restrictRealizationInclusion h) := by
  apply ContinuousMap.ext; intro y; apply Subtype.ext
  exact (K.restrictRealizationHomeomorph_restrictRealizationInclusion h y).symm

/-- Homotopy naturality of the retraction direction of `epsOpenNhdsHomotopyEquiv` under vertex set
inclusions `W₁ ⊆ W₂`. -/
theorem epsOpenNhdsHomotopyEquiv_toFun_naturality {ε : ℝ} {W₁ W₂ : Set ι}
    (h : W₁ ⊆ W₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((K.restrictRealizationInclusion h).comp
        (K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁).toFun).Homotopic
      ((K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁).toFun.comp
        (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))) :=
  homotopic_toFun_naturality_of_invFun (K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁)
    (K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁) (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))
    (K.restrictRealizationInclusion h) (K.epsOpenNhdsHomotopyEquiv_invFun_naturality h hε₀ hε₁)

/-- For `0 < ε ≤ 1`, `K.epsOpenNhds ε W` is path-connected if and only if
`Realization (K.restrict W)` is path-connected. -/
theorem isPathConnected_epsOpenNhds_iff {ε : ℝ} (W : Set ι) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    IsPathConnected (K.epsOpenNhds ε W) ↔ PathConnectedSpace (Realization (K.restrict W)) := by
  rw [isPathConnected_iff_pathConnectedSpace]
  exact pathConnectedSpace_iff_of_homotopyEquiv (K.epsOpenNhdsHomotopyEquiv W hε₀ hε₁)

end EpsOpenNhds

/-! ### 3. One-Dimensional Complexes and Exact Intersections of Epsilon-Neighborhoods -/

section OneDimensional

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

private lemma support_eq_singleton_or_pair [DecidableEq ι] (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (x : Realization K) :
    (∃ u, x.val.support = {u}) ∨ (∃ u v, u ≠ v ∧ x.val.support = {u, v}) := by
  have hle := hdim x.val.support (support_mem K x)
  have hpos := Finset.one_le_card.mpr (K.isRelLowerSet_faces.prop_of_mem (support_mem K x))
  rcases (by omega : x.val.support.card = 1 ∨ x.val.support.card = 2) with h1 | h2
  · exact Or.inl (Finset.card_eq_one.mp h1)
  · exact Or.inr (Finset.card_eq_two.mp h2)

/-- On any `1`-dimensional simplicial complex, the argmax neighborhood coincides with the
`(1 / 2)`-neighborhood. -/
theorem argmaxOpenNhds_eq_epsOpenNhds_half (hdim : ∀ σ ∈ K, σ.card ≤ 2) (W : Set ι) :
    K.argmaxOpenNhds W = K.epsOpenNhds (1 / 2) W := by
  classical
  ext x
  rw [mem_argmaxOpenNhds_iff_maxCoord, mem_epsOpenNhds]
  rcases support_eq_singleton_or_pair K hdim x with ⟨u, hu⟩ | ⟨u, v, huv, huv_supp⟩
  · have hxu : x.val u = 1 := by
      simpa [Finsupp.sum, hu] using Realization.sum_eq_one K x
    have hmax : K.maxCoord x = 1 := by rw [maxCoord_def]; simp [hu, hxu]
    have hmass : K.massOn W x = if u ∈ W then 1 else 0 := by
      rw [massOn_def, Finsupp.sum, hu, Finset.sum_singleton]
      by_cases hw : u ∈ W <;> simp [hw, hxu]
    rw [hmax, hmass]
    constructor
    · intro hx; simp [hx u hxu]
    · intro hx w hw
      have huW : u ∈ W := by by_contra huW; simp [huW] at hx; norm_num at hx
      have hws : w ∈ ({u} : Finset ι) := hu ▸ K.mem_support_of_eq_maxCoord (hw.trans hmax.symm)
      rwa [Finset.mem_singleton.mp hws]
  · have hsum : x.val u + x.val v = 1 := by
      simpa [Finsupp.sum, huv_supp, Finset.sum_pair huv] using Realization.sum_eq_one K x
    have hmax : K.maxCoord x = max (x.val u) (x.val v) := by
      rw [maxCoord_def]; simp [huv_supp, Finset.sup'_insert]
    have hmass : K.massOn W x =
      (if u ∈ W then x.val u else 0) + (if v ∈ W then x.val v else 0) := by
      rw [massOn_def, Finsupp.sum, huv_supp, Finset.sum_pair huv]
      by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W <;> simp [huW, hvW]
    have hmem_pair {w : ι} (hw : x.val w = K.maxCoord x) : w = u ∨ w = v := by
      have hws := K.mem_support_of_eq_maxCoord hw
      rwa [huv_supp, Finset.mem_insert, Finset.mem_singleton] at hws
    rw [hmass]
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
    · simp only [huW, hvW, ↓reduceIte, hsum]
      refine ⟨fun _ ↦ by norm_num, fun _ _ hw ↦ ?_⟩
      rcases hmem_pair hw with rfl | rfl <;> assumption
    · simp only [huW, hvW, ↓reduceIte, add_zero]
      refine ⟨fun hx ↦ ?_, fun hx _ hw ↦ ?_⟩
      · have hlt : x.val v < x.val u := by
          by_contra hle; push Not at hle; exact hvW (hx v (by rw [hmax, max_eq_right hle]))
        linarith
      · rcases hmem_pair hw with rfl | rfl
        · exact huW
        · exfalso; have := K.le_maxCoord x u; linarith
    · simp only [huW, hvW, ↓reduceIte, zero_add]
      refine ⟨fun hx ↦ ?_, fun hx _ hw ↦ ?_⟩
      · have hlt : x.val u < x.val v := by
          by_contra hle; push Not at hle; exact huW (hx u (by rw [hmax, max_eq_left hle]))
        linarith
      · rcases hmem_pair hw with rfl | rfl
        · exfalso; have := K.le_maxCoord x v; linarith
        · exact hvW
    · simp only [huW, hvW, ↓reduceIte, add_zero]
      refine ⟨fun hx ↦ False.elim ?_, fun hx ↦ False.elim (by norm_num at hx)⟩
      rcases le_total (x.val u) (x.val v) with hle | hle
      · exact hvW (hx v (by rw [hmax, max_eq_right hle]))
      · exact huW (hx u (by rw [hmax, max_eq_left hle]))

/-- Converting a pairwise edge-direction hypothesis on `{u, v} ∈ K` to the face-level form used
by `iInter_epsOpenNhds_eq`. -/
theorem directed_on_faces_of_pair [DecidableEq ι] {α : Sort*} {W : α → Set ι}
    (hpair : ∀ u v : ι, ({u, v} : Finset ι) ∈ K →
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a)) :
    ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a) := by
  intro σ hσ u hu v hv
  have hsub : ({u, v} : Finset ι) ⊆ σ := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  exact hpair u v (K.isRelLowerSet_faces.mem_of_le hσ hsub (Finset.insert_nonempty u {v}))

/-- **Exact arbitrary-intersection preservation for `epsOpenNhds` on a `1`-dimensional complex.**
If every face of `K` has at most `2` vertices, `0 < ε ≤ 1`, and along every edge `{u, v}` of `K`
either `u ∈ W a → v ∈ W a` for all `a` or `v ∈ W a → u ∈ W a` for all `a`, then
`⋂ a, K.epsOpenNhds ε (W a) = K.epsOpenNhds ε (⋂ a, W a)`. -/
theorem iInter_epsOpenNhds_eq {α : Sort*} {ε : ℝ} (W : α → Set ι)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hdir : ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (⋂ a, K.epsOpenNhds ε (W a)) = K.epsOpenNhds ε (⋂ a, W a) := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_iInter fun a ↦ K.epsOpenNhds_mono_set ε (iInter_subset W a))
  rw [mem_iInter] at hx
  rcases support_eq_singleton_or_pair K hdim x with ⟨u, hu⟩ | ⟨u, v, huv, huv_supp⟩
  · have hu_all : ∀ a, u ∈ W a := fun a ↦ by
      by_contra huWa
      have h0 : K.massOn (W a) x = 0 := by
        rw [massOn_def, Finsupp.sum, hu, Finset.sum_singleton]; simp [huWa]
      have hxa : 1 - ε < K.massOn (W a) x := hx a
      linarith
    exact K.restrict_subset_epsOpenNhds (⋂ a, W a) hε₀ fun w hw ↦ by
      rw [Finset.mem_coe, hu, Finset.mem_singleton] at hw
      exact hw ▸ mem_iInter.mpr hu_all
  · have hmass (U : Set ι) :
        K.massOn U x = (if u ∈ U then x.val u else 0) + (if v ∈ U then x.val v else 0) := by
      rw [massOn_def, Finsupp.sum, huv_supp, Finset.sum_pair huv]
      by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;> simp [huU, hvU]
    have haux {u' v' : ι} (hsupp' : x.val.support = {u', v'})
        (hmass' : ∀ U : Set ι,
          K.massOn U x = (if u' ∈ U then x.val u' else 0) + (if v' ∈ U then x.val v' else 0))
        (himp : ∀ a, u' ∈ W a → v' ∈ W a) :
        x ∈ K.epsOpenNhds ε (⋂ a, W a) := by
      have hv_all : ∀ a, v' ∈ W a := fun a ↦ by
        by_contra hvWa
        have huWa : u' ∉ W a := fun h ↦ hvWa (himp a h)
        have hxa : 1 - ε < K.massOn (W a) x := hx a
        rw [hmass' (W a)] at hxa; simp only [huWa, hvWa, ↓reduceIte, add_zero] at hxa; linarith
      have hv_inter : v' ∈ ⋂ a, W a := mem_iInter.mpr hv_all
      by_cases hu_inter : u' ∈ ⋂ a, W a
      · exact K.restrict_subset_epsOpenNhds (⋂ a, W a) hε₀ fun w hw ↦ by
          rw [Finset.mem_coe, hsupp', Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
      · rw [mem_iInter] at hu_inter; push Not at hu_inter
        obtain ⟨a₀, ha₀⟩ := hu_inter
        have hxa₀ : 1 - ε < K.massOn (W a₀) x := hx a₀
        rw [mem_epsOpenNhds, hmass' (⋂ a, W a)]
        rw [hmass' (W a₀)] at hxa₀
        have hu_not : u' ∉ ⋂ a, W a := fun h ↦ ha₀ (mem_iInter.mp h a₀)
        simp only [hu_not, hv_inter, ↓reduceIte, zero_add]
        simpa only [ha₀, hv_all a₀, ↓reduceIte, zero_add] using hxa₀
    rcases hdir (support_mem K x) u (by simp [huv_supp]) v (by simp [huv_supp]) with
      himp | himp
    · exact haux huv_supp hmass himp
    · exact haux (by simpa [Finset.pair_comm] using huv_supp) (fun U ↦ by rw [hmass U, add_comm])
        himp

/-- Bounded set-indexed version of `iInter_epsOpenNhds_eq`. -/
theorem biInter_epsOpenNhds_eq {α : Type*} {ε : ℝ} (s : Set α) (W : α → Set ι)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hdir : ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (⋂ a ∈ s, K.epsOpenNhds ε (W a)) = K.epsOpenNhds ε (⋂ a ∈ s, W a) := by
  have h1 : (⋂ a ∈ s, K.epsOpenNhds ε (W a)) = ⋂ a : s, K.epsOpenNhds ε (W a.val) := by ext x; simp
  have h2 : (⋂ a ∈ s, W a) = ⋂ a : s, W a.val := by ext x; simp
  rw [h1, h2]
  exact K.iInter_epsOpenNhds_eq (fun a : s ↦ W a.val) hdim
    (fun _ hσ u hu v hv ↦ (hdir hσ u hu v hv).imp (fun h a ↦ h a.val) (fun h a ↦ h a.val))
    hε₀ hε₁

/-- Finite-set-indexed version of `iInter_epsOpenNhds_eq`. -/
theorem biInter_finset_epsOpenNhds_eq {α : Type*} {ε : ℝ} (s : Finset α) (W : α → Set ι)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hdir : ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (⋂ a ∈ s, K.epsOpenNhds ε (W a)) = K.epsOpenNhds ε (⋂ a ∈ s, W a) :=
  K.biInter_epsOpenNhds_eq (s : Set α) W hdim hdir hε₀ hε₁

/-- Nonemptiness characterization for bounded intersections of `epsOpenNhds` on a `1`-dimensional
complex with a directed vertex-set family. -/
theorem biInter_epsOpenNhds_nonempty_iff {α : Type*} {ε : ℝ} (s : Set α) (W : α → Set ι)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hdir : ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (⋂ a ∈ s, K.epsOpenNhds ε (W a)).Nonempty ↔ ∃ v ∈ ⋂ a ∈ s, W a, ({v} : Finset ι) ∈ K := by
  rw [K.biInter_epsOpenNhds_eq s W hdim hdir hε₀ hε₁]
  exact K.epsOpenNhds_nonempty_iff (⋂ a ∈ s, W a) hε₀ hε₁

/-- Nonemptiness characterization for finite intersections of `epsOpenNhds` on a `1`-dimensional
complex with a directed vertex-set family. -/
theorem biInter_finset_epsOpenNhds_nonempty_iff {α : Type*} {ε : ℝ} (s : Finset α) (W : α → Set ι)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (hdir : ∀ ⦃σ : Finset ι⦄, σ ∈ K → ∀ u ∈ σ, ∀ v ∈ σ,
      (∀ a, u ∈ W a → v ∈ W a) ∨ (∀ a, v ∈ W a → u ∈ W a))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (⋂ a ∈ s, K.epsOpenNhds ε (W a)).Nonempty ↔ ∃ v ∈ ⋂ a ∈ s, W a, ({v} : Finset ι) ∈ K :=
  K.biInter_epsOpenNhds_nonempty_iff (s : Set α) W hdim hdir hε₀ hε₁

end OneDimensional

/-! ### 4. Singular Homology Compatibility -/

section SingularHomology

universe u v w

variable {ι : Type u} (K : AbstractSimplicialComplex ι)
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]

private lemma singularHomologyIso_inv_naturality_of_invFun
    {X₁ X₂ Y₁ Y₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : ContinuousMap.HomotopyEquiv X₁ Y₁) (e₂ : ContinuousMap.HomotopyEquiv X₂ Y₂)
    (j : C(X₁, X₂)) (i : C(Y₁, Y₂))
    (hinv : j.comp e₁.invFun = e₂.invFun.comp i) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom i) ≫
        (e₂.singularHomologyIso M q).inv =
      (e₁.singularHomologyIso M q).inv ≫
        ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom j) := by
  simp only [ContinuousMap.HomotopyEquiv.singularHomologyIso_inv, ← Functor.map_comp]
  congr 1; ext y; exact (DFunLike.congr_fun hinv y).symm

private lemma singularHomologyIso_hom_naturality_of_invFun
    {X₁ X₂ Y₁ Y₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : ContinuousMap.HomotopyEquiv X₁ Y₁) (e₂ : ContinuousMap.HomotopyEquiv X₂ Y₂)
    (j : C(X₁, X₂)) (i : C(Y₁, Y₂))
    (hinv : j.comp e₁.invFun = e₂.invFun.comp i) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom j) ≫
        (e₂.singularHomologyIso M q).hom =
      (e₁.singularHomologyIso M q).hom ≫
        ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom i) := by
  have h := singularHomologyIso_inv_naturality_of_invFun e₁ e₂ j i hinv M q
  calc
    ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom j) ≫
        (e₂.singularHomologyIso M q).hom
      = (e₁.singularHomologyIso M q).hom ≫
          ((e₁.singularHomologyIso M q).inv ≫
            ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom j)) ≫
            (e₂.singularHomologyIso M q).hom := by
      simp only [Iso.hom_inv_id_assoc, Category.assoc]
    _ = (e₁.singularHomologyIso M q).hom ≫
          (((singularHomologyFunctor C q).obj M).map (TopCat.ofHom i) ≫
            (e₂.singularHomologyIso M q).inv) ≫ (e₂.singularHomologyIso M q).hom := by rw [← h]
    _ = (e₁.singularHomologyIso M q).hom ≫
          ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom i) := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse of the singular homology isomorphism induced by `argmaxOpenNhdsHomotopyEquiv`
commutes with vertex-set inclusions `W₁ ⊆ W₂`. -/
@[reassoc]
theorem argmaxOpenNhdsHomotopyEquiv_singularHomologyIso_inv_naturality
    {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom (K.restrictRealizationInclusion h)) ≫
        ((K.argmaxOpenNhdsHomotopyEquiv W₂).singularHomologyIso M q).inv =
      ((K.argmaxOpenNhdsHomotopyEquiv W₁).singularHomologyIso M q).inv ≫
        ((singularHomologyFunctor C q).obj M).map
          (TopCat.ofHom (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))) :=
  singularHomologyIso_inv_naturality_of_invFun (K.argmaxOpenNhdsHomotopyEquiv W₁)
    (K.argmaxOpenNhdsHomotopyEquiv W₂) (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))
    (K.restrictRealizationInclusion h) (K.argmaxOpenNhdsHomotopyEquiv_invFun_naturality h) M q

/-- The singular homology isomorphism induced by `argmaxOpenNhdsHomotopyEquiv` commutes with
vertex-set inclusions `W₁ ⊆ W₂`. -/
@[reassoc]
theorem argmaxOpenNhdsHomotopyEquiv_singularHomologyIso_hom_naturality
    {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map
        (TopCat.ofHom (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))) ≫
        ((K.argmaxOpenNhdsHomotopyEquiv W₂).singularHomologyIso M q).hom =
      ((K.argmaxOpenNhdsHomotopyEquiv W₁).singularHomologyIso M q).hom ≫
        ((singularHomologyFunctor C q).obj M).map
          (TopCat.ofHom (K.restrictRealizationInclusion h)) :=
  singularHomologyIso_hom_naturality_of_invFun (K.argmaxOpenNhdsHomotopyEquiv W₁)
    (K.argmaxOpenNhdsHomotopyEquiv W₂) (ContinuousMap.inclusion (K.argmaxOpenNhds_mono h))
    (K.restrictRealizationInclusion h) (K.argmaxOpenNhdsHomotopyEquiv_invFun_naturality h) M q

/-- The inverse of the singular homology isomorphism induced by `epsOpenNhdsHomotopyEquiv`
commutes with vertex-set inclusions `W₁ ⊆ W₂`. -/
@[reassoc]
theorem epsOpenNhdsHomotopyEquiv_singularHomologyIso_inv_naturality
    {ε : ℝ} {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map (TopCat.ofHom (K.restrictRealizationInclusion h)) ≫
        ((K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁).singularHomologyIso M q).inv =
      ((K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁).singularHomologyIso M q).inv ≫
        ((singularHomologyFunctor C q).obj M).map
          (TopCat.ofHom (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))) :=
  singularHomologyIso_inv_naturality_of_invFun (K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁)
    (K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁)
    (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))
    (K.restrictRealizationInclusion h)
    (K.epsOpenNhdsHomotopyEquiv_invFun_naturality h hε₀ hε₁) M q

/-- The singular homology isomorphism induced by `epsOpenNhdsHomotopyEquiv` commutes with
vertex-set inclusions `W₁ ⊆ W₂`. -/
@[reassoc]
theorem epsOpenNhdsHomotopyEquiv_singularHomologyIso_hom_naturality
    {ε : ℝ} {W₁ W₂ : Set ι} (h : W₁ ⊆ W₂) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (M : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj M).map
        (TopCat.ofHom (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))) ≫
        ((K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁).singularHomologyIso M q).hom =
      ((K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁).singularHomologyIso M q).hom ≫
        ((singularHomologyFunctor C q).obj M).map
          (TopCat.ofHom (K.restrictRealizationInclusion h)) :=
  singularHomologyIso_hom_naturality_of_invFun (K.epsOpenNhdsHomotopyEquiv W₁ hε₀ hε₁)
    (K.epsOpenNhdsHomotopyEquiv W₂ hε₀ hε₁)
    (ContinuousMap.inclusion (K.epsOpenNhds_mono_set ε h))
    (K.restrictRealizationInclusion h)
    (K.epsOpenNhdsHomotopyEquiv_invFun_naturality h hε₀ hε₁) M q

end SingularHomology

end AbstractSimplicialComplex
