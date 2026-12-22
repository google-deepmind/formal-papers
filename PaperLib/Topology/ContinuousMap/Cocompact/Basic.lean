module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Cocompact Maps, Properness Dictionary, and Pullbacks on $C_0$

This module develops the relationship between cocompact continuous maps and Bourbaki-proper maps,
together with contravariant pullbacks on $C_0$:

1. **Properness dictionary**: Every Bourbaki-proper map (in particular, every closed topological
   embedding) defines a cocompact continuous map. On Hausdorff compactly coherent codomains,
   cocompact maps coincide bijectively with Bourbaki-proper maps; the Hausdorff hypothesis is sharp
   on a two-point space (`CocompactMap.discreteToIndiscreteBool`).
2. **Contravariant pullbacks**: Precomposition with a cocompact map defines a contractive
   continuous linear map (`ZeroAtInftyContinuousMap.compCLM`) and a non-unital $^*$-algebra
   homomorphism (`ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom`) on $C_0$, which becomes a
   linear isometry (`ZeroAtInftyContinuousMap.compLinearIsometry`) whenever the cocompact map has
   dense range.

## Main declarations

- `IsProperMap.toCocompactMap`, `Topology.IsClosedEmbedding.toCocompactMap`
- `CocompactMap.isProperMap`, `CocompactMap.range_coe`, `CocompactMap.exists_coe_eq_iff`,
  `CocompactMap.equivProperMap`
- `CocompactMap.discreteToIndiscreteBool`,
  `CocompactMap.not_isClosedMap_discreteToIndiscreteBool`,
  `CocompactMap.not_isProperMap_discreteToIndiscreteBool`,
  `CocompactMap.exists_nontrivial_not_isProperMap`
- `ZeroAtInftyContinuousMap.norm_comp_le`, `ZeroAtInftyContinuousMap.norm_comp_of_denseRange`,
  `ZeroAtInftyContinuousMap.norm_comp_of_surjective`, `ZeroAtInftyContinuousMap.compCLM`,
  `ZeroAtInftyContinuousMap.compLinearIsometry`, `ZeroAtInftyContinuousMap.opNorm_compCLM_le`,
  `ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom`

## References

* Yongtao Wang, *Tangent measures of self-similar sets satisfying the strong separation
  condition*, arXiv:2603.16467 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ZeroAtInfty

/-! ### Properness dictionary for cocompact maps -/

section PropernessDictionary

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every Bourbaki-proper map defines a cocompact continuous map. -/
def IsProperMap.toCocompactMap {g : X → Y} (hg : IsProperMap g) : CocompactMap X Y where
  toFun := g
  continuous_toFun := hg.continuous
  cocompact_tendsto' := CocompactMap.tendsto_of_forall_preimage fun _ hK ↦ hg.isCompact_preimage hK

/-- Definitional unfolding of `IsProperMap.toCocompactMap`. -/
lemma IsProperMap.toCocompactMap_def {g : X → Y} (hg : IsProperMap g) :
    hg.toCocompactMap =
      ⟨⟨g, hg.continuous⟩,
        CocompactMap.tendsto_of_forall_preimage fun _ hK ↦ hg.isCompact_preimage hK⟩ :=
  rfl

/-- Coercing `hg.toCocompactMap` to a function recovers `g`. -/
@[simp, norm_cast, grind =]
theorem IsProperMap.coe_toCocompactMap {g : X → Y} (hg : IsProperMap g) :
    (hg.toCocompactMap : X → Y) = g :=
  rfl

/-- Pointwise evaluation of `hg.toCocompactMap` equals `g x`. -/
@[grind =]
theorem IsProperMap.toCocompactMap_apply {g : X → Y} (hg : IsProperMap g) (x : X) :
    hg.toCocompactMap x = g x :=
  rfl

/-- Every closed topological embedding defines a cocompact continuous map. -/
def Topology.IsClosedEmbedding.toCocompactMap {g : X → Y} (hg : Topology.IsClosedEmbedding g) :
    CocompactMap X Y :=
  hg.isProperMap.toCocompactMap

/-- Definitional unfolding of `Topology.IsClosedEmbedding.toCocompactMap`. -/
lemma Topology.IsClosedEmbedding.toCocompactMap_def {g : X → Y}
    (hg : Topology.IsClosedEmbedding g) :
    hg.toCocompactMap = hg.isProperMap.toCocompactMap :=
  rfl

/-- Coercing `hg.toCocompactMap` for a closed embedding to a function recovers `g`. -/
@[simp, norm_cast, grind =]
theorem Topology.IsClosedEmbedding.coe_toCocompactMap {g : X → Y}
    (hg : Topology.IsClosedEmbedding g) :
    (hg.toCocompactMap : X → Y) = g :=
  rfl

/-- Pointwise evaluation of `hg.toCocompactMap` for a closed embedding equals `g x`. -/
@[grind =]
theorem Topology.IsClosedEmbedding.toCocompactMap_apply {g : X → Y}
    (hg : Topology.IsClosedEmbedding g) (x : X) :
    hg.toCocompactMap x = g x :=
  rfl

end PropernessDictionary

namespace CocompactMap

section ProperEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space Y] [CompactlyCoherentSpace Y]

/-- When the codomain `Y` is Hausdorff and compactly coherent, every cocompact continuous map
`X → Y` is Bourbaki-proper. -/
theorem isProperMap (g : CocompactMap X Y) : IsProperMap g :=
  isProperMap_iff_tendsto_cocompact.mpr ⟨map_continuous g, cocompact_tendsto g⟩

/-- Round-trip property: converting a cocompact continuous map to a proper map and back gives the
original map. -/
@[simp, grind =]
theorem isProperMap_toCocompactMap (g : CocompactMap X Y) :
    g.isProperMap.toCocompactMap = g := by
  ext x
  rfl

/-- When `Y` is Hausdorff and compactly coherent, the underlying functions of cocompact continuous
maps `X → Y` are precisely the Bourbaki-proper maps `X → Y`. -/
@[simp, grind =]
theorem range_coe :
    Set.range (DFunLike.coe : CocompactMap X Y → X → Y) = {g : X → Y | IsProperMap g} := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨hg.toCocompactMap, rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact f.isProperMap

/-- When `Y` is Hausdorff and compactly coherent, a map `g : X → Y` arises from a cocompact
continuous map if and only if `g` is Bourbaki-proper. -/
theorem exists_coe_eq_iff {g : X → Y} :
    (∃ f : CocompactMap X Y, (f : X → Y) = g) ↔ IsProperMap g := by
  change g ∈ Set.range (DFunLike.coe : CocompactMap X Y → X → Y) ↔ IsProperMap g
  rw [range_coe]
  rfl

variable (X Y) in
/-- Canonical equivalence between cocompact continuous maps `X → Y` and Bourbaki-proper maps
`X → Y` when `Y` is Hausdorff and compactly coherent. -/
def equivProperMap : CocompactMap X Y ≃ {g : X → Y // IsProperMap g} where
  toFun g := ⟨g, g.isProperMap⟩
  invFun g := g.property.toCocompactMap
  left_inv g := g.isProperMap_toCocompactMap
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `CocompactMap.equivProperMap`. -/
lemma equivProperMap_def :
    equivProperMap X Y =
      { toFun := fun g ↦ ⟨g, g.isProperMap⟩
        invFun := fun g ↦ g.property.toCocompactMap
        left_inv := fun g ↦ g.isProperMap_toCocompactMap
        right_inv := fun _ ↦ Subtype.ext rfl } :=
  rfl

/-- Forward application of `equivProperMap X Y`. -/
@[simp, grind =]
theorem equivProperMap_apply (g : CocompactMap X Y) :
    equivProperMap X Y g = ⟨g, g.isProperMap⟩ :=
  rfl

/-- Underlying function of `equivProperMap X Y g`. -/
theorem coe_equivProperMap_apply (g : CocompactMap X Y) :
    ((equivProperMap X Y g : {g : X → Y // IsProperMap g}) : X → Y) = g :=
  rfl

/-- Inverse application of `equivProperMap X Y`. -/
@[simp, grind =]
theorem equivProperMap_symm_apply (g : {g : X → Y // IsProperMap g}) :
    (equivProperMap X Y).symm g = g.property.toCocompactMap :=
  rfl

end ProperEquiv

section Counterexample

/-- The identity map on `Bool` from the discrete topology `⊥` to the indiscrete topology `⊤` as a
cocompact continuous map. -/
def discreteToIndiscreteBool : @CocompactMap Bool Bool ⊥ ⊤ :=
  @CocompactMap.mk Bool Bool ⊥ ⊤
    (@ContinuousMap.mk Bool Bool ⊥ ⊤ id
      ((@continuous_def Bool Bool ⊥ ⊤ id).mpr fun _ _ ↦ trivial)) <| by
    have hcomp : @IsCompact Bool ⊥ univ := @Set.Finite.isCompact Bool ⊥ univ finite_univ
    have hbot : @cocompact Bool ⊥ = ⊥ :=
      Filter.empty_mem_iff_bot.mp ((@mem_cocompact Bool ⊥ ∅).mpr ⟨univ, hcomp, by simp⟩)
    rw [hbot]
    exact tendsto_bot (f := id) (l := @cocompact Bool ⊤)

/-- Definitional unfolding of `CocompactMap.discreteToIndiscreteBool`. -/
lemma discreteToIndiscreteBool_def :
    discreteToIndiscreteBool =
      @CocompactMap.mk Bool Bool ⊥ ⊤
        (@ContinuousMap.mk Bool Bool ⊥ ⊤ id
          ((@continuous_def Bool Bool ⊥ ⊤ id).mpr fun _ _ ↦ trivial))
        (@CocompactMap.cocompact_tendsto' Bool Bool ⊥ ⊤ discreteToIndiscreteBool) :=
  rfl

/-- The underlying function of `discreteToIndiscreteBool` is `id`. -/
@[simp, norm_cast, grind =]
theorem coe_discreteToIndiscreteBool :
    (@DFunLike.coe (@CocompactMap Bool Bool ⊥ ⊤) Bool (Function.const Bool Bool)
      (@CocompactMap.instFunLike Bool Bool ⊥ ⊤) discreteToIndiscreteBool) = id :=
  rfl

/-- Pointwise evaluation of `discreteToIndiscreteBool` is the identity on `Bool`. -/
@[grind =]
theorem discreteToIndiscreteBool_apply (b : Bool) :
    @DFunLike.coe (@CocompactMap Bool Bool ⊥ ⊤) Bool (Function.const Bool Bool)
      (@CocompactMap.instFunLike Bool Bool ⊥ ⊤) discreteToIndiscreteBool b = b :=
  rfl

/-- On `Bool` with discrete source `⊥` and indiscrete target `⊤`, the cocompact identity map
`discreteToIndiscreteBool` is not a closed map. -/
theorem not_isClosedMap_discreteToIndiscreteBool :
    ¬ @IsClosedMap Bool Bool ⊥ ⊤
        (@DFunLike.coe (@CocompactMap Bool Bool ⊥ ⊤) Bool (Function.const Bool Bool)
          (@CocompactMap.instFunLike Bool Bool ⊥ ⊤) discreteToIndiscreteBool) := by
  rw [coe_discreteToIndiscreteBool]
  intro hclosed
  have hcl_src : @IsClosed Bool ⊥ {true} := ⟨trivial⟩
  have hcl_dst : @IsClosed Bool ⊤ (id '' ({true} : Set Bool)) := hclosed {true} hcl_src
  rw [image_id] at hcl_dst
  have hop : @IsOpen Bool ⊤ ({true} : Set Bool)ᶜ := hcl_dst.isOpen_compl
  rw [TopologicalSpace.isOpen_top_iff] at hop
  rcases hop with hemp | huniv
  · have hmem : false ∈ ({true} : Set Bool)ᶜ := by simp
    rw [hemp] at hmem
    exact notMem_empty false hmem
  · have hmem : true ∈ ({true} : Set Bool)ᶜ := by
      rw [huniv]
      exact mem_univ true
    exact hmem (mem_singleton true)

/-- On `Bool` with discrete source `⊥` and indiscrete target `⊤`, the cocompact identity map
`discreteToIndiscreteBool` is not Bourbaki-proper, showing that the Hausdorff assumption on the
codomain cannot be dropped. -/
theorem not_isProperMap_discreteToIndiscreteBool :
    ¬ @IsProperMap Bool Bool ⊥ ⊤
        (@DFunLike.coe (@CocompactMap Bool Bool ⊥ ⊤) Bool (Function.const Bool Bool)
          (@CocompactMap.instFunLike Bool Bool ⊥ ⊤) discreteToIndiscreteBool) :=
  fun hprop ↦
    not_isClosedMap_discreteToIndiscreteBool (@IsProperMap.isClosedMap Bool Bool ⊥ ⊤ _ hprop)

/-- There exist two topologies on the nontrivial type `Bool` and a cocompact continuous map between
them that is neither closed nor Bourbaki-proper. -/
theorem exists_nontrivial_not_isProperMap :
    ∃ (τ₁ τ₂ : TopologicalSpace Bool) (g : @CocompactMap Bool Bool τ₁ τ₂),
      ¬ @IsClosedMap Bool Bool τ₁ τ₂
          (@DFunLike.coe (@CocompactMap Bool Bool τ₁ τ₂) Bool (Function.const Bool Bool)
            (@CocompactMap.instFunLike Bool Bool τ₁ τ₂) g) ∧
        ¬ @IsProperMap Bool Bool τ₁ τ₂
          (@DFunLike.coe (@CocompactMap Bool Bool τ₁ τ₂) Bool (Function.const Bool Bool)
            (@CocompactMap.instFunLike Bool Bool τ₁ τ₂) g) :=
  ⟨⊥, ⊤, discreteToIndiscreteBool,
    not_isClosedMap_discreteToIndiscreteBool, not_isProperMap_discreteToIndiscreteBool⟩

end Counterexample

end CocompactMap

/-! ### Contravariant norm and involutive algebra pullbacks on `C₀` -/

namespace ZeroAtInftyContinuousMap

section PullbackNorm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Precomposition of `f : C₀(Y, E)` with a cocompact continuous map `g` does not increase the
supremum norm. -/
theorem norm_comp_le (f : C₀(Y, E)) (g : CocompactMap X Y) : ‖f.comp g‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg f)).mpr fun x ↦ norm_coe_le_norm f (g x)

/-- If a cocompact continuous map `g : CocompactMap X Y` has dense range, precomposition with `g`
preserves the supremum norm on `C₀(Y, E)`. -/
theorem norm_comp_of_denseRange (f : C₀(Y, E)) {g : CocompactMap X Y} (hg : DenseRange g) :
    ‖f.comp g‖ = ‖f‖ := by
  refine le_antisymm (norm_comp_le f g) ((norm_le (norm_nonneg (f.comp g))).mpr fun y ↦ ?_)
  have hclosed : IsClosed {y' : Y | ‖f y'‖ ≤ ‖f.comp g‖} :=
    isClosed_le (map_continuous f).norm continuous_const
  have hsub : range g ⊆ {y' : Y | ‖f y'‖ ≤ ‖f.comp g‖} :=
    range_subset_iff.mpr fun x ↦ norm_coe_le_norm (f.comp g) x
  exact closure_minimal hsub hclosed (hg y)

/-- Precomposition with a surjective cocompact continuous map preserves the supremum norm on
`C₀(Y, E)`. -/
theorem norm_comp_of_surjective (f : C₀(Y, E)) {g : CocompactMap X Y}
    (hg : Function.Surjective g) :
    ‖f.comp g‖ = ‖f‖ :=
  norm_comp_of_denseRange f hg.denseRange

end Seminormed

section NormedSpace

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Contravariant pullback along a cocompact continuous map `g` as a continuous `𝕜`-linear map
`C₀(Y, E) →L[𝕜] C₀(X, E)`. -/
noncomputable def compCLM (g : CocompactMap X Y) : C₀(Y, E) →L[𝕜] C₀(X, E) :=
  (compLinearMap (R := 𝕜) (δ := E) g).mkContinuous 1 fun f ↦
    show ‖f.comp g‖ ≤ 1 * ‖f‖ by simpa only [one_mul] using norm_comp_le f g

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.compCLM`. -/
lemma compCLM_def (g : CocompactMap X Y) :
    compCLM 𝕜 E g =
      (compLinearMap (R := 𝕜) (δ := E) g).mkContinuous 1
        (fun f ↦ show ‖f.comp g‖ ≤ 1 * ‖f‖ by simpa only [one_mul] using norm_comp_le f g) :=
  rfl

/-- Application of `compCLM 𝕜 E g` to `f` equals `f.comp g`. -/
@[simp, grind =]
theorem compCLM_apply (g : CocompactMap X Y) (f : C₀(Y, E)) :
    compCLM 𝕜 E g f = f.comp g :=
  rfl

/-- When `g : CocompactMap X Y` has dense range, contravariant pullback along `g` is a `𝕜`-linear
isometry `C₀(Y, E) →ₗᵢ[𝕜] C₀(X, E)`. -/
noncomputable def compLinearIsometry (g : CocompactMap X Y) (hg : DenseRange g) :
    C₀(Y, E) →ₗᵢ[𝕜] C₀(X, E) where
  toLinearMap := compLinearMap g
  norm_map' f := norm_comp_of_denseRange f hg

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.compLinearIsometry`. -/
lemma compLinearIsometry_def (g : CocompactMap X Y) (hg : DenseRange g) :
    compLinearIsometry 𝕜 E g hg = ⟨compLinearMap g, fun f ↦ norm_comp_of_denseRange f hg⟩ :=
  rfl

/-- Application of `compLinearIsometry 𝕜 E g hg` to `f` equals `f.comp g`. -/
@[simp, grind =]
theorem compLinearIsometry_apply (g : CocompactMap X Y) (hg : DenseRange g) (f : C₀(Y, E)) :
    compLinearIsometry 𝕜 E g hg f = f.comp g :=
  rfl

end NormedSpace

section OpNorm

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The operator norm of `compCLM 𝕜 E g` is at most `1`. -/
theorem opNorm_compCLM_le (g : CocompactMap X Y) : ‖compCLM 𝕜 E g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [compCLM_apply, one_mul] using norm_comp_le f g

end OpNorm

section StarAlgHom

variable (S R : Type*) [Semiring S] [TopologicalSpace R] [NonUnitalNonAssocSemiring R]
  [IsTopologicalSemiring R] [Module S R] [ContinuousConstSMul S R]
  [StarAddMonoid R] [ContinuousStar R]

/-- Contravariant pullback along a cocompact continuous map `g` as a non-unital `⋆`-algebra
homomorphism `C₀(Y, R) →⋆ₙₐ[S] C₀(X, R)`. -/
def compNonUnitalStarAlgHom (g : CocompactMap X Y) : C₀(Y, R) →⋆ₙₐ[S] C₀(X, R) where
  toNonUnitalAlgHom := compNonUnitalAlgHom g
  map_star' f := by
    ext x
    rfl

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom`. -/
lemma compNonUnitalStarAlgHom_def (g : CocompactMap X Y) :
    compNonUnitalStarAlgHom S R g =
      { toNonUnitalAlgHom := compNonUnitalAlgHom g
        map_star' := fun f ↦ by
          ext x
          rfl } :=
  rfl

/-- Application of `compNonUnitalStarAlgHom S R g` to `f` equals `f.comp g`. -/
@[simp, grind =]
theorem compNonUnitalStarAlgHom_apply (g : CocompactMap X Y) (f : C₀(Y, R)) :
    compNonUnitalStarAlgHom S R g f = f.comp g :=
  rfl

end StarAlgHom

end PullbackNorm

end ZeroAtInftyContinuousMap
