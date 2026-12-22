module

public import PaperLib.Geometry.Manifold.Transversality.Parametric
public import TauCeti.Geometry.Manifold.Sard.Meagre

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Thom Parametric Transversality Theorem

This module proves the **Thom Parametric Transversality Theorem** for smooth (`C^∞`) parametric
families `F : U → Y` defined on open subsets `U ⊆ X × A` of products of finite-dimensional
boundaryless `C^∞` real manifolds:

1. **Meagreness of non-transverse parameters**: if `F : U → Y` is `C^∞` and transverse to a
   `d`-dimensional `C^∞` embedded submanifold `Z ⊆ Y`, and `U` is Lindelöf (in particular when
   `X` and `A` are second-countable), then the set of parameters `a : A` for which the slice map
   `Manifold.parametricSliceMap F a : parametricSliceOpens U a → Y` fails to be transverse to `Z`
   is meagre in `A` (`Manifold.isMeagre_not_isTransverseToSubmanifold_parametricSliceMap`).
   Equivalently, the set of transverse parameters belongs to `residual A`
   (`Manifold.mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap`).
2. **Density of transverse parameters**: whenever `A` is a Baire space (in particular whenever `A`
   is Hausdorff, via `Manifold.locallyCompact_of_finiteDimensional` and
   `BaireSpace.of_t2Space_locallyCompactSpace`), the set of parameters `a : A` for which
   `Manifold.parametricSliceMap F a` is transverse to `Z` is dense in `A`
   (`Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap`,
   `Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_t2Space`).
3. **Product slice domains and ball perturbations**: `Manifold.parametricSliceOpens_prod`
   identifies the slice domain of a product open set `U_X ×ˢ W` at `a ∈ W`, and
   `Manifold.exists_mem_ball_isTransverseToSubmanifold_parametricSliceMap` /
   `Manifold.exists_mem_ball_isTransverseToSubmanifold_on_opens` produce transverse parameters
   inside any open ball `Metric.ball a₀ ε` in a finite-dimensional normed parameter space `E_A`.
4. **Nontrivial witnesses**: for `F(x, a) = x ^ 2 + a` on `ℝ × ℝ` and `Z = {0}`, the bad
   parameters form a meagre set, the good parameters are dense, `a = 0` fails transversality, and
   `a = 1` is transverse.

## Main declarations

- `Manifold.isMeagre_not_isTransverseToSubmanifold_parametricSliceMap`,
  `Manifold.mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap`,
  `Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap`,
  `Manifold.dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_t2Space`.
- `Manifold.parametricSliceOpens_prod`, `Manifold.isTransverseToSubmanifoldAt_comp_inclusion_iff`,
  `Manifold.IsTransverseToSubmanifold.comp_inclusion`,
  `Manifold.isTransverseToSubmanifold_parametricSliceMap_prod_iff`,
  `Manifold.exists_mem_ball_isTransverseToSubmanifold_parametricSliceMap`,
  `Manifold.exists_mem_ball_isTransverseToSubmanifold_on_opens`.
- `Manifold.isMeagre_not_isTransverseToSubmanifold_add_sq`,
  `Manifold.dense_isTransverseToSubmanifold_add_sq`,
  `Manifold.not_isTransverseToSubmanifold_add_sq_zero`,
  `Manifold.isTransverseToSubmanifold_add_sq_one`,
  `Manifold.isTransverseToSubmanifold_add_sq_neg_one`.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Internal topological and open-inclusion helpers -/

section Helpers

/-- Any Lindelöf charted space modeled on a finite-dimensional real normed space is hereditarily
Lindelöf. -/
private theorem hereditarilyLindelofSpace_of_chartedSpace_lindelof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M] :
    HereditarilyLindelofSpace M := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨c, hc, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  refine ⟨fun s _ ↦ ?_⟩
  have hseq : s = ⋃ x ∈ c, s ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, hcov, inter_univ]
  rw [hseq]
  refine hc.isLindelof_biUnion fun x _ ↦ ?_
  let u := s ∩ (chartAt H x).source
  have hu_sub : (chartAt H x) '' u ⊆ (chartAt H x).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt H x).map_source hz.2
  have hu_img : (chartAt H x).symm '' ((chartAt H x) '' u) = u := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [(chartAt H x).left_inv hw.2]
    · intro hz
      exact ⟨chartAt H x z, ⟨z, hz, rfl⟩, (chartAt H x).left_inv hz.2⟩
  change IsLindelof u
  rw [← hu_img]
  exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    ((chartAt H x).continuousOn_symm.mono hu_sub)

/-- Restriction along an open inclusion `U ≤ V` does not change `mfderiv` at points of `U`. -/
private theorem mfderiv_comp_inclusion_apply
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {U V : TopologicalSpace.Opens M} (hUV : U ≤ V) {g : V → N} (x : U) (v : TangentSpace I x) :
    mfderiv I J (fun y : U ↦ g ⟨y.val, hUV y.property⟩) x v =
      mfderiv I J g ⟨x.val, hUV x.property⟩ v := by
  let y₀ : N := g ⟨x.val, hUV x.property⟩
  let f₀ : M → N := Function.extend (Subtype.val : U → M) (fun y : U ↦ g ⟨y.val, hUV y.property⟩)
    (fun _ ↦ y₀)
  have hev1 : (fun y : U ↦ g ⟨y.val, hUV y.property⟩) =ᶠ[𝓝 x] (fun y : U ↦ f₀ y.val) :=
    Filter.Eventually.of_forall fun y ↦
      (Subtype.val_injective.extend_apply (fun z : U ↦ g ⟨z.val, hUV z.property⟩)
          (fun _ ↦ y₀) y).symm
  have hev2 : (fun z : V ↦ f₀ z.val) =ᶠ[𝓝 ⟨x.val, hUV x.property⟩] g := by
    have hnhds : (Subtype.val : V → M) ⁻¹' (U : Set M) ∈ 𝓝 (⟨x.val, hUV x.property⟩ : V) :=
      (U.is_open'.preimage continuous_subtypeVal).mem_nhds x.property
    filter_upwards [hnhds] with z hz
    exact Subtype.val_injective.extend_apply
      (fun y : U ↦ g ⟨y.val, hUV y.property⟩) (fun _ ↦ y₀) ⟨z.val, hz⟩
  have hm1 : mfderiv I J (fun y : U ↦ g ⟨y.val, hUV y.property⟩) x v =
      mfderiv I J (fun y : U ↦ f₀ y.val) x v :=
    DFunLike.congr_fun (hev1.mfderiv_eq (I := I) (I' := J)) v
  have hm2 : mfderiv I J (fun y : U ↦ f₀ y.val) x v = mfderiv I J f₀ x.val v :=
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := J) (J := I) (f := f₀) v
  have hm3 : mfderiv I J (fun z : V ↦ f₀ z.val) ⟨x.val, hUV x.property⟩ v =
      mfderiv I J f₀ x.val v :=
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := J) (J := I) (U := V) (f := f₀)
      (x := ⟨x.val, hUV x.property⟩) v
  have hm4 : mfderiv I J (fun z : V ↦ f₀ z.val) ⟨x.val, hUV x.property⟩ v =
      mfderiv I J g ⟨x.val, hUV x.property⟩ v :=
    DFunLike.congr_fun (hev2.mfderiv_eq (I := I) (I' := J)) v
  exact hm1.trans (hm2.trans (hm3.symm.trans hm4))

/-- Product of a Lindelöf open set `U_X ⊆ X` (in a finite-dimensional charted manifold) and an open
subset `S ⊆ E_A` (in a finite-dimensional normed space) is Lindelöf. -/
private theorem lindelofSpace_opens_prod_normedSpace
    {E_X H_X X E_A : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
    [TopologicalSpace H_X] (I_X : ModelWithCorners ℝ E_X H_X)
    [TopologicalSpace X] [ChartedSpace H_X X]
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
    (U_X : TopologicalSpace.Opens X) [LindelofSpace U_X] (S : TopologicalSpace.Opens E_A) :
    LindelofSpace
      (⟨(U_X : Set X) ×ˢ (S : Set E_A), U_X.is_open'.prod S.is_open'⟩ :
        TopologicalSpace.Opens (X × E_A)) := by
  let U₀ : TopologicalSpace.Opens (X × E_A) :=
    ⟨(U_X : Set X) ×ˢ (S : Set E_A), U_X.is_open'.prod S.is_open'⟩
  obtain ⟨c, hc, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : U_X ↦ (Subtype.val : U_X → X) ⁻¹' (chartAt H_X x.val).source)
    fun x ↦ continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds H_X x.val)
  have : ProperSpace E_X := FiniteDimensional.proper ℝ E_X
  have : SecondCountableTopology H_X := I_X.isClosedEmbedding.isEmbedding.secondCountableTopology
  have hcov_U₀ :
      (Set.univ : Set U₀) =
        ⋃ x ∈ c, {p : U₀ | p.val.1 ∈ (chartAt H_X x.val).source} := by
    ext p
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, exists_prop, true_iff]
    have hp : (⟨p.val.1, p.property.1⟩ : U_X) ∈ ⋃ x ∈ c,
        (Subtype.val : U_X → X) ⁻¹' (chartAt H_X x.val).source :=
      hcov.ge (mem_univ _)
    simpa only [mem_iUnion, mem_preimage, exists_prop] using hp
  change LindelofSpace U₀
  rw [← isLindelof_univ_iff, hcov_U₀]
  refine hc.isLindelof_biUnion fun x _ ↦ ?_
  let W_x : Set (X × E_A) := (chartAt H_X x.val).source ×ˢ Set.univ
  have hsc_W : SecondCountableTopology W_x := by
    have hsc_chart : SecondCountableTopology (chartAt H_X x.val).source := by
      let φ : (chartAt H_X x.val).source ≃ₜ (chartAt H_X x.val).target :=
        { toFun := fun z ↦ ⟨chartAt H_X x.val z.val, (chartAt H_X x.val).map_source z.property⟩
          invFun := fun w ↦ ⟨(chartAt H_X x.val).symm w.val,
              (chartAt H_X x.val).map_target w.property⟩
          left_inv := fun z ↦ Subtype.ext ((chartAt H_X x.val).left_inv z.property)
          right_inv := fun w ↦ Subtype.ext ((chartAt H_X x.val).right_inv w.property)
          continuous_toFun :=
            ((chartAt H_X x.val).continuousOn.comp_continuous continuous_subtypeVal
              (fun z ↦ z.property)).subtype_mk _
          continuous_invFun :=
            ((chartAt H_X x.val).continuousOn_symm.comp_continuous continuous_subtypeVal
              (fun w ↦ w.property)).subtype_mk _ }
      exact φ.secondCountableTopology
    let ψ : W_x ≃ₜ ((chartAt H_X x.val).source × E_A) :=
      { toFun := fun p ↦ (⟨p.val.1, p.property.1⟩, p.val.2)
        invFun := fun q ↦ ⟨(q.1.val, q.2), q.1.property, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtypeVal)
        continuous_invFun :=
          (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).subtype_mk _ }
    exact ψ.secondCountableTopology
  have hsub_W :
      Subtype.val '' {p : U₀ | p.val.1 ∈ (chartAt H_X x.val).source} ⊆ W_x := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp, trivial⟩
  rw [Subtype.isLindelof_iff]
  let S_W : Set W_x :=
    Subtype.val ⁻¹' (Subtype.val '' {p : U₀ | p.val.1 ∈ (chartAt H_X x.val).source})
  have himg_S : (Subtype.val : W_x → X × E_A) '' S_W =
      Subtype.val '' {p : U₀ | p.val.1 ∈ (chartAt H_X x.val).source} :=
    (Subtype.image_preimage_val _ _).trans (inter_eq_right.2 hsub_W)
  rw [← himg_S]
  exact (HereditarilyLindelofSpace.isLindelof S_W).image continuous_subtypeVal

end Helpers

/-! ### Open-inclusion transversality transfer and product slice domains -/

section OpensTransfer

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]

/-- Restricting a map from an open subset `V` to a smaller open subset `U ≤ V` preserves
transversality at every point of `U`. -/
theorem isTransverseToSubmanifoldAt_comp_inclusion_iff
    {U V : TopologicalSpace.Opens M} (hUV : U ≤ V) {g : V → N} {Z : Set N} (x : U) :
    IsTransverseToSubmanifoldAt I J (fun y : U ↦ g ⟨y.val, hUV y.property⟩) Z x ↔
      IsTransverseToSubmanifoldAt I J g Z ⟨x.val, hUV x.property⟩ := by
  have hrange :
      LinearMap.range (mfderiv I J (fun y : U ↦ g ⟨y.val, hUV y.property⟩) x).toLinearMap =
        LinearMap.range (mfderiv I J g ⟨x.val, hUV x.property⟩).toLinearMap := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, (mfderiv_comp_inclusion_apply (I := I) (J := J) hUV x v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, mfderiv_comp_inclusion_apply (I := I) (J := J) hUV x v⟩
  rw [isTransverseToSubmanifoldAt_def, isTransverseToSubmanifoldAt_def, hrange]

/-- Restricting a transverse map from an open subset `V` to a smaller open subset `U ≤ V` yields
a transverse map. -/
theorem IsTransverseToSubmanifold.comp_inclusion
    {U V : TopologicalSpace.Opens M} (hUV : U ≤ V) {g : V → N} {Z : Set N}
    (hg : IsTransverseToSubmanifold I J g Z) :
    IsTransverseToSubmanifold I J (fun y : U ↦ g ⟨y.val, hUV y.property⟩) Z :=
  (isTransverseToSubmanifold_def I J _ Z).2 fun x ↦
    (isTransverseToSubmanifoldAt_comp_inclusion_iff hUV x).2
      ((isTransverseToSubmanifold_def I J g Z).1 hg ⟨x.val, hUV x.property⟩)

end OpensTransfer

section ProductOpens

/-- The slice domain of a product open set `U_X ×ˢ W` at a parameter `a ∈ W` coincides with
`U_X`. -/
@[simp]
theorem parametricSliceOpens_prod {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (U_X : TopologicalSpace.Opens X) (W : TopologicalSpace.Opens A) {a : A} (ha : a ∈ W) :
    parametricSliceOpens ⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ a = U_X := by
  ext x
  simp [ha]

/-- On a product open set `U_X ×ˢ W`, transversality of the slice map `parametricSliceMap F a` at
a parameter `a ∈ W` is equivalent to transversality of `x ↦ F (x, a)` on `U_X`. -/
theorem isTransverseToSubmanifold_parametricSliceMap_prod_iff
    {E_X H_X X A E_Y H_Y Y : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
    [TopologicalSpace X] [ChartedSpace H_X X] [TopologicalSpace A]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y}
    [TopologicalSpace Y] [ChartedSpace H_Y Y]
    {U_X : TopologicalSpace.Opens X} {W : TopologicalSpace.Opens A}
    {F : (⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩ :
      TopologicalSpace.Opens (X × A)) → Y}
    {a : A} (ha : a ∈ W) {Z : Set Y} :
    IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z ↔
      IsTransverseToSubmanifold I_X J
        (fun x : U_X ↦ F ⟨(x.val, a), x.property, ha⟩) Z := by
  let U : TopologicalSpace.Opens (X × A) :=
      ⟨(U_X : Set X) ×ˢ (W : Set A), U_X.is_open'.prod W.is_open'⟩
  have hU_eq : parametricSliceOpens U a = U_X := parametricSliceOpens_prod U_X W ha
  have hle₁ : U_X ≤ parametricSliceOpens U a := by rw [hU_eq]
  have hle₂ : parametricSliceOpens U a ≤ U_X := by rw [hU_eq]
  constructor
  · intro h
    refine (isTransverseToSubmanifold_def I_X J _ Z).2 fun x ↦ ?_
    exact (isTransverseToSubmanifoldAt_comp_inclusion_iff (I := I_X) (J := J) hle₁ x).2
      ((isTransverseToSubmanifold_def I_X J
          (parametricSliceMap F a) Z).1 h ⟨x.val, hle₁ x.property⟩)
  · intro h
    refine (isTransverseToSubmanifold_def I_X J _ Z).2 fun x ↦ ?_
    exact (isTransverseToSubmanifoldAt_comp_inclusion_iff (I := I_X) (J := J) hle₂ x).2
      ((isTransverseToSubmanifold_def I_X J _ Z).1 h ⟨x.val, hle₂ x.property⟩)

end ProductOpens

/-! ### Thom Parametric Transversality Theorem -/

section ThomParametric

variable {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H_X X] [IsManifold I_X ∞ X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
  [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A} [I_A.Boundaryless]
  [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y]

/-- **Thom Parametric Transversality Theorem (meagre form).** Let `X`, `A`, `Y` be
finite-dimensional boundaryless `C^∞` real manifolds, `U ⊆ X × A` a Lindelöf open set (for
instance when `X` and `A` are second-countable), `F : U → Y` a `C^∞` map, and `Z ⊆ Y` a
`d`-dimensional `C^∞` embedded submanifold. If `F` is transverse to `Z`, then the set of
parameters `a : A` for which the slice map `parametricSliceMap F a` fails to be transverse to `Z`
is meagre in `A`. -/
theorem isMeagre_not_isTransverseToSubmanifold_parametricSliceMap
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    IsMeagre {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} := by
  by_cases hne : (F ⁻¹' Z).Nonempty
  · let U' : TopologicalSpace.Opens U := ⊤
    let F' : U' → Y := fun v ↦ F v.val
    let B : Set U' := F' ⁻¹' Z
    have hF' : ContMDiff (I_X.prod I_A) J ∞ F' := hF.comp contMDiff_subtypeVal
    have htrans' : IsTransverseToSubmanifold (I_X.prod I_A) J F' Z := htrans.comp_subtypeVal
    obtain ⟨u₀, hu₀⟩ := hne
    have hne' : B.Nonempty := ⟨⟨u₀, trivial⟩, hu₀⟩
    have hr1 : (1 : ℕ∞ω) ≤ ∞ := by simp
    have hB_sub : IsEmbeddedSubmanifold (I_X.prod I_A) ∞
        (Module.finrank ℝ (E_X × E_A) + d - Module.finrank ℝ E_Y) B :=
      hZ.preimage_of_isTransverseToSubmanifold_of_nonempty hr1 hF' htrans' hne'
    obtain ⟨C, hB_man, hEmb⟩ := hB_sub.exists_inducedManifold_isSmoothEmbedding hr1
    let _ := C
    let _ := hB_man
    let dim_B := Module.finrank ℝ (E_X × E_A) + d - Module.finrank ℝ E_Y
    let π_B : B → A := fun q ↦ q.val.val.val.2
    have hπ_cont : ContMDiff 𝓘(ℝ, Fin dim_B → ℝ) I_A ∞ π_B :=
      contMDiff_snd.comp (contMDiff_subtypeVal.comp (contMDiff_subtypeVal.comp hEmb.contMDiff))
    have hU_hered : HereditarilyLindelofSpace U :=
      hereditarilyLindelofSpace_of_chartedSpace_lindelof (I_X.prod I_A)
    have hB_lin : LindelofSpace B := inferInstance
    have hmeagre_crit :
        IsMeagre (π_B '' {b : B | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin dim_B → ℝ) I_A π_B b}) :=
      hπ_cont.isMeagre_image_criticalPoints le_rfl
    refine hmeagre_crit.mono ?_
    intro a ha
    rw [mem_ofPred_eq, isTransverseToSubmanifold_def] at ha
    push Not at ha
    obtain ⟨x, hx⟩ := ha
    have hxZ : parametricSliceMap F a x ∈ Z := by
      by_contra hnot
      exact hx (isTransverseToSubmanifoldAt_of_notMem hnot)
    have hFxZ : F ⟨(x.val, a), x.property⟩ ∈ Z := by
      simpa only [parametricSliceMap_apply] using hxZ
    let b : B := ⟨⟨⟨(x.val, a), x.property⟩, trivial⟩, hFxZ⟩
    have hb_crit : ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin dim_B → ℝ) I_A π_B b :=
      (not_isRegularPoint_snd_on_preimage_iff hr1 hF hZ htrans' hEmb
        (by simp) b).2 hx
    exact ⟨b, hb_crit, rfl⟩
  · have hempty :
        {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not,
        isTransverseToSubmanifold_def]
      intro x
      refine isTransverseToSubmanifoldAt_of_notMem ?_
      rw [parametricSliceMap_apply]
      intro hmem
      exact hne ⟨⟨(x.val, a), x.property⟩, hmem⟩
    rw [hempty]
    exact IsMeagre.empty

/-- **Thom Parametric Transversality Theorem (residual form).** Under the hypotheses of
`Manifold.isMeagre_not_isTransverseToSubmanifold_parametricSliceMap`, the set of parameters
`a : A` for which `Manifold.parametricSliceMap F a` is transverse to `Z` belongs to
`residual A`. -/
theorem mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap
    {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    {a : A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} ∈ residual A := by
  have hm := isMeagre_not_isTransverseToSubmanifold_parametricSliceMap hF hZ htrans
  have hcompl :
      {a : A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} =
        {a : A | ¬ IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z}ᶜ := by
    ext a
    simp
  rw [hcompl]
  exact hm

/-- **Thom Parametric Transversality Theorem (dense form, Baire space).** When `A` is a Baire
space, under the hypotheses of `Manifold.isMeagre_not_isTransverseToSubmanifold_parametricSliceMap`,
the set of parameters `a : A` for which `Manifold.parametricSliceMap F a` is transverse to `Z` is
dense in `A`. -/
theorem dense_setOf_isTransverseToSubmanifold_parametricSliceMap
    [BaireSpace A] {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    Dense {a : A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} :=
  dense_of_mem_residual (mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap
    hF hZ htrans)

/-- **Thom Parametric Transversality Theorem (dense form, Hausdorff manifold).** When `A` is a
Hausdorff finite-dimensional boundaryless `C^∞` manifold, `A` is locally compact and hence Baire,
so the set of parameters `a : A` for which `Manifold.parametricSliceMap F a` is transverse to `Z`
is dense in `A`. -/
theorem dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_t2Space
    [T2Space A] {U : TopologicalSpace.Opens (X × A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod I_A) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod I_A) J F Z) :
    Dense {a : A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} := by
  have : LocallyCompactSpace A := Manifold.locallyCompact_of_finiteDimensional I_A
  have : BaireSpace A := BaireSpace.of_t2Space_locallyCompactSpace
  exact dense_setOf_isTransverseToSubmanifold_parametricSliceMap hF hZ htrans

end ThomParametric

/-! ### Open-ball perturbation corollaries -/

section BallPerturbation

variable {E_X H_X X E_A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X} [I_X.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H_X X] [IsManifold I_X ∞ X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y]

/-- Given a `C^∞` parametric family `F : U → Y` on a Lindelöf open set `U ⊆ X × E_A` that is
transverse to a `C^∞` embedded submanifold `Z ⊆ Y`, every open ball `Metric.ball a₀ ε` in `E_A`
(`ε > 0`) contains a parameter `a` for which `Manifold.parametricSliceMap F a` is transverse to
`Z`. -/
theorem exists_mem_ball_isTransverseToSubmanifold_parametricSliceMap
    {U : TopologicalSpace.Opens (X × E_A)} [LindelofSpace U]
    {F : U → Y} (hF : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod 𝓘(ℝ, E_A)) J F Z)
    (a₀ : E_A) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Metric.ball a₀ ε,
      IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z := by
  have hd :
      Dense {a : E_A | IsTransverseToSubmanifold I_X J (parametricSliceMap F a) Z} :=
    dense_setOf_isTransverseToSubmanifold_parametricSliceMap_of_t2Space hF hZ htrans
  exact hd.inter_open_nonempty (Metric.ball a₀ ε) Metric.isOpen_ball
    (Metric.nonempty_ball.2 hε)

/-- Perturbation corollary on a Lindelöf open subset `U_X ⊆ X`: if `U ⊆ X × E_A` contains
`U_X ×ˢ Metric.ball a₀ ε` (`ε > 0`) and `F : U → Y` is `C^∞` and transverse to `Z`, then there
exists `a ∈ Metric.ball a₀ ε` such that the slice restriction `x ↦ F (x, a)` on `U_X` is
transverse to `Z`. -/
theorem exists_mem_ball_isTransverseToSubmanifold_on_opens
    {U_X : TopologicalSpace.Opens X} [LindelofSpace U_X]
    {U : TopologicalSpace.Opens (X × E_A)}
    {F : U → Y} (hF : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) J ∞ F)
    {d : ℕ} {Z : Set Y} (hZ : IsEmbeddedSubmanifold J ∞ d Z)
    (htrans : IsTransverseToSubmanifold (I_X.prod 𝓘(ℝ, E_A)) J F Z)
    {a₀ : E_A} {ε : ℝ} (hε : 0 < ε)
    (hsub : (U_X : Set X) ×ˢ Metric.ball a₀ ε ⊆ (U : Set (X × E_A))) :
    ∃ (a : E_A) (ha : a ∈ Metric.ball a₀ ε),
      IsTransverseToSubmanifold I_X J
        (fun x : U_X ↦ F ⟨(x.val, a), hsub ⟨x.property, ha⟩⟩) Z := by
  let U₀ : TopologicalSpace.Opens (X × E_A) :=
    ⟨(U_X : Set X) ×ˢ Metric.ball a₀ ε, U_X.is_open'.prod Metric.isOpen_ball⟩
  have hU₀_lin : LindelofSpace U₀ :=
    lindelofSpace_opens_prod_normedSpace I_X U_X ⟨Metric.ball a₀ ε, Metric.isOpen_ball⟩
  have hle_U : U₀ ≤ U := hsub
  let F₀ : U₀ → Y := fun v ↦ F ⟨v.val, hsub v.property⟩
  have hι : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) (I_X.prod 𝓘(ℝ, E_A)) ∞
      (TopologicalSpace.Opens.inclusion hle_U) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U (TopologicalSpace.Opens.inclusion hle_U)).1
      contMDiff_subtypeVal
  have hF₀ : ContMDiff (I_X.prod 𝓘(ℝ, E_A)) J ∞ F₀ := hF.comp hι
  have htrans₀ : IsTransverseToSubmanifold (I_X.prod 𝓘(ℝ, E_A)) J F₀ Z :=
    htrans.comp_inclusion hle_U
  obtain ⟨a, ha, hslice⟩ :=
    exists_mem_ball_isTransverseToSubmanifold_parametricSliceMap hF₀ hZ htrans₀ a₀ hε
  refine ⟨a, ha, ?_⟩
  exact (isTransverseToSubmanifold_parametricSliceMap_prod_iff
    (U_X := U_X) (W := ⟨Metric.ball a₀ ε, Metric.isOpen_ball⟩) ha).1 hslice

end BallPerturbation

/-! ### Nontrivial witnesses on `ℝ × ℝ → ℝ` -/

section Witnesses

private theorem contMDiff_add_sq_real :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) := by
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) :=
    (contDiff_fst.pow 2).add contDiff_snd
  have hm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hcd.contMDiff
  exact hm.comp contMDiff_subtypeVal

private theorem isTransverseToSubmanifold_add_sq_real :
    IsTransverseToSubmanifold (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) ({0} : Set ℝ) := by
  rw [isTransverseToSubmanifold_def]
  intro u
  rw [isTransverseToSubmanifoldAt_comp_subtypeVal_iff (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) u,
    isTransverseToSubmanifoldAt_singleton_iff, TauCeti.isRegularPoint_iff]
  intro _
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2
  let γ : ℝ → ℝ × ℝ := fun t ↦ (u.val.1, t)
  have hf_mdiff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) f u.val := by
    have hcd : ContDiff ℝ 1 f := (contDiff_fst.pow 2).add contDiff_snd
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hcd.contMDiff.mdifferentiable one_ne_zero u.val
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ u.val.2 :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiable one_ne_zero u.val.2
  have hfg : HasFDerivAt (f ∘ γ) (ContinuousLinearMap.id ℝ ℝ) u.val.2 := by
    have heq : (f ∘ γ) = fun t : ℝ ↦ u.val.1 ^ 2 + t := rfl
    rw [heq]
    exact (hasFDerivAt_id u.val.2).const_add (u.val.1 ^ 2)
  have hmf_comp : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ γ) u.val.2 = ContinuousLinearMap.id ℝ ℝ :=
    hfg.hasMFDerivAt.mfderiv
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod 𝓘(ℝ)) (I'' := 𝓘(ℝ))
    u.val.2 hf_mdiff hγ_mdiff
  rw [hmf_comp] at hcomp
  intro y
  refine ⟨mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) γ u.val.2 y, ?_⟩
  exact (DFunLike.congr_fun hcomp y).symm

/-- Witness for Thom Parametric Transversality (meagre form): for `F (x, a) = x ^ 2 + a` on
`ℝ × ℝ`, the set of parameters `a : ℝ` where the slice map fails to be transverse to `{0}` is
meagre in `ℝ`. -/
theorem isMeagre_not_isTransverseToSubmanifold_add_sq :
    IsMeagre {a : ℝ | ¬ IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) a)
      ({0} : Set ℝ)} :=
  isMeagre_not_isTransverseToSubmanifold_parametricSliceMap
    contMDiff_add_sq_real (isEmbeddedSubmanifold_singleton_zero_real ∞)
    isTransverseToSubmanifold_add_sq_real

/-- Witness for Thom Parametric Transversality (dense form): for `F (x, a) = x ^ 2 + a` on
`ℝ × ℝ`, the set of parameters `a : ℝ` where the slice map is transverse to `{0}` is dense in
`ℝ`. -/
theorem dense_isTransverseToSubmanifold_add_sq :
    Dense {a : ℝ | IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) a)
      ({0} : Set ℝ)} :=
  dense_setOf_isTransverseToSubmanifold_parametricSliceMap
    contMDiff_add_sq_real (isEmbeddedSubmanifold_singleton_zero_real ∞)
    isTransverseToSubmanifold_add_sq_real

/-- Negative slice witness: for `F (x, a) = x ^ 2 + a` at `a = 0`, the slice map `x ↦ x ^ 2` is
not transverse to `{0}`. -/
theorem not_isTransverseToSubmanifold_add_sq_zero :
    ¬ IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (0 : ℝ))
      ({0} : Set ℝ) := by
  intro h
  have h0 : transversalityDefectAt 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (0 : ℝ))
      ({0} : Set ℝ) ⟨0, trivial⟩ = 0 :=
    transversalityDefectAt_eq_zero_iff.2 ((isTransverseToSubmanifold_def 𝓘(ℝ) 𝓘(ℝ) _ _).1 h
      ⟨0, trivial⟩)
  have h1 := transversalityDefectAt_add_sq_witness.2
  omega

/-- Positive slice witness: for `F (x, a) = x ^ 2 + a` at `a = 1`, the slice map `x ↦ x ^ 2 + 1`
avoids `{0}` and hence is transverse to `{0}`. -/
theorem isTransverseToSubmanifold_add_sq_one :
    IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (1 : ℝ))
      ({0} : Set ℝ) := by
  rw [isTransverseToSubmanifold_def]
  intro x
  refine isTransverseToSubmanifoldAt_of_notMem ?_
  rw [parametricSliceMap_apply, mem_singleton_iff]
  nlinarith [sq_nonneg x.val]

/-- Active positive slice witness: for `F (x, a) = x ^ 2 + a` at `a = -1`, the slice map
`x ↦ x ^ 2 - 1` hits `{0}` at `x = ±1` and is transverse to `{0}`. -/
theorem isTransverseToSubmanifold_add_sq_neg_one :
    IsTransverseToSubmanifold 𝓘(ℝ) 𝓘(ℝ)
      (parametricSliceMap
        (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (-1 : ℝ))
      ({0} : Set ℝ) := by
  rw [isTransverseToSubmanifold_def]
  intro x
  have hslice_eq :
      parametricSliceMap
          (fun u : (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ↦ u.val.1 ^ 2 + u.val.2) (-1 : ℝ) =
        fun y : parametricSliceOpens ⊤ (-1 : ℝ) ↦ y.val ^ 2 - 1 := by
    funext y
    rw [parametricSliceMap_apply]
    ring
  rw [hslice_eq, isTransverseToSubmanifoldAt_comp_subtypeVal_iff
    (f := fun y : ℝ ↦ y ^ 2 - 1) x, isTransverseToSubmanifoldAt_singleton_iff,
    TauCeti.isRegularPoint_iff_surjective_fderiv]
  intro hx0
  have hxne : x.val ≠ 0 := by
    intro h0
    rw [h0] at hx0
    norm_num at hx0
  have hfd : fderiv ℝ (fun y : ℝ ↦ y ^ 2 - 1) x.val =
      (2 * x.val) • ContinuousLinearMap.id ℝ ℝ := by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x.val) x.val := by
      simpa using ((hasDerivAt_pow 2 x.val).sub_const (1 : ℝ))
    ext
    simp [hd.hasFDerivAt.fderiv]
  rw [hfd]
  intro w
  refine ⟨w / (2 * x.val), ?_⟩
  simp [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hxne)]

end Witnesses

end Manifold
