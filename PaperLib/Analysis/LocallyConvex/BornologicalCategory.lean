module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Associated Bornological Topologies and the Category `BornLCSCat`

This module constructs the associated bornological locally convex topology
(`LocallyConvex.bornologifyTopology`) and coreflection (`LocallyConvex.Bornologify`) of a real
locally convex topological vector space, builds the bundled category `CategoryTheory.BornLCSCat`
($\mathbf{BOR}$) of (not necessarily Hausdorff) real bornological locally convex spaces and
continuous $\mathbb{R}$-linear maps, establishes its preadditive structure, finite biproducts,
kernels, cokernels, morphism characterizations, integrality (pullback stability of epimorphisms and
pushout stability of monomorphisms), and boundedness reflection for kernels (`NormalMono`), and
proves via an explicit Köthe locally convex direct-sum counterexample on
$\bigoplus_{m \in \mathbb{N}} \mathbb{R}^{\mathbb{N}}$ that kernels in $\mathbf{BOR}$ are not
stable under pushouts.

## Main declarations

- `LocallyConvex.bornologifySeminormFamily`, `LocallyConvex.bornologifyTopology`,
  `LocallyConvex.Bornologify`, `LocallyConvex.toBornologify`,
  `LocallyConvex.Bornologify.toOriginal`, `LocallyConvex.bornologifyTopology_le`,
  `LocallyConvex.isVonNBounded_bornologify_iff`,
  `LocallyConvex.Bornologify.instBornologicalSpace`, `LocallyConvex.Bornologify.lift`,
  `LocallyConvex.bornologifyTopology_eq_of_bornologicalSpace`: associated bornological topology and
  coreflection.
- `Prod.instBornologicalSpace`, `LocallyConvex.quotient_locallyConvexSpace`,
  `Submodule.Quotient.instBornologicalSpace`: permanence under binary products and quotients.
- `CategoryTheory.BornLCSCat`, `CategoryTheory.BornLCSCat.of`, `CategoryTheory.BornLCSCat.Hom`,
  `CategoryTheory.BornLCSCat.ofHom`, `CategoryTheory.BornLCSCat.instCategory`,
  `CategoryTheory.BornLCSCat.instPreadditive`, `CategoryTheory.BornLCSCat.instLinear`,
  `CategoryTheory.BornLCSCat.instHasZeroObject`,
  `CategoryTheory.BornLCSCat.instHasBinaryBiproducts`,
  `CategoryTheory.BornLCSCat.instHasFiniteBiproducts`,
  `CategoryTheory.BornLCSCat.instHasKernels`, `CategoryTheory.BornLCSCat.instHasCokernels`:
  the preabelian category $\mathbf{BOR}$ of real bornological locally convex spaces.
- `CategoryTheory.BornLCSCat.mono_iff_injective`, `CategoryTheory.BornLCSCat.epi_iff_surjective`,
  `CategoryTheory.BornLCSCat.epi_snd_of_isPullback`,
  `CategoryTheory.BornLCSCat.mono_inr_of_isPushout`,
  `CategoryTheory.BornLCSCat.normalMonoBornologifySubtype`,
  `CategoryTheory.BornLCSCat.isVonNBounded_of_normalMono_image`: morphism characterizations,
  integrality, and boundedness reflection for kernels in $\mathbf{BOR}$.
- `CategoryTheory.BornLCSCat.KotheDirectSum`, `CategoryTheory.BornLCSCat.kotheSingle`,
  `CategoryTheory.BornLCSCat.kotheDirectSumObj`,
  `CategoryTheory.BornLCSCat.KotheDirectSum.exists_support_bound_of_isVonNBounded`,
  `CategoryTheory.BornLCSCat.kotheGen`, `CategoryTheory.BornLCSCat.kotheSubspace`,
  `CategoryTheory.BornLCSCat.kotheFunc`, `CategoryTheory.BornLCSCat.kotheFuncCLM`,
  `CategoryTheory.BornLCSCat.KotheDirectSum.exists_kotheGen_mem_of_convex_nhds`,
  `CategoryTheory.BornLCSCat.exists_isPushout_normalMono_not_normalMono_bornLCSCat`:
  regularity of $\bigoplus_{m \in \mathbb{N}} \mathbb{R}^{\mathbb{N}}$ and the explicit pushout
  counterexample showing that `NormalMono` is not stable under pushouts in $\mathbf{BOR}$.

## References

* Yaroslav Kopylov, Max Zinchenko, *Some remarks about integral categories*, arXiv:2606.21248
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Set Topology
open scoped Pointwise

universe u

/-! ### Part 1: Associated Bornological Topology (`LocallyConvex.Bornologify`) -/

namespace LocallyConvex

section BornologifyDefinition

variable (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The family of all $\mathbb{R}$-bornivorous seminorms on a real topological vector space $E$. -/
def bornologifySeminormFamily :
    SeminormFamily ℝ E {p : Seminorm ℝ E // p.IsBornivorous} :=
  fun p ↦ p.val

/-- Definitional unfolding of `LocallyConvex.bornologifySeminormFamily`. -/
lemma bornologifySeminormFamily_def : bornologifySeminormFamily E = fun p ↦ p.val := by rfl

@[simp, grind =]
lemma bornologifySeminormFamily_apply
    (p : {p : Seminorm ℝ E // p.IsBornivorous}) (x : E) :
    bornologifySeminormFamily E p x = p.val x := by rfl

/-- The associated bornological locally convex topology on $E$, generated by the family of all
$\mathbb{R}$-bornivorous seminorms on $E$. -/
@[instance_reducible]
noncomputable def bornologifyTopology : TopologicalSpace E :=
  (bornologifySeminormFamily E).moduleFilterBasis.topology

/-- Definitional unfolding of `LocallyConvex.bornologifyTopology`. -/
lemma bornologifyTopology_def :
    bornologifyTopology E = (bornologifySeminormFamily E).moduleFilterBasis.topology := by rfl

end BornologifyDefinition

/-- Type synonym equipping a real topological vector space $E$ with its associated bornological
locally convex topology `LocallyConvex.bornologifyTopology E`. -/
@[expose] def Bornologify (E : Type u) : Type u := E

namespace Bornologify

/-- Additive commutative group structure on `Bornologify E`. -/
instance instAddCommGroup {E : Type u} [AddCommGroup E] :
    AddCommGroup (Bornologify E) :=
  inferInstanceAs (AddCommGroup E)

/-- Real module structure on `Bornologify E`. -/
instance instModule {E : Type u} [AddCommGroup E] [Module ℝ E] :
    Module ℝ (Bornologify E) :=
  inferInstanceAs (Module ℝ E)

/-- The associated bornological topology on `Bornologify E`. -/
noncomputable instance instTopologicalSpace {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : TopologicalSpace (Bornologify E) :=
  bornologifyTopology E

end Bornologify

/-- The canonical $\mathbb{R}$-linear equivalence identifying $E$ with `Bornologify E`. -/
@[expose] def toBornologify (E : Type u) [AddCommGroup E] [Module ℝ E] : E ≃ₗ[ℝ] Bornologify E :=
  LinearEquiv.refl ℝ E

/-- Definitional unfolding of `LocallyConvex.toBornologify`. -/
lemma toBornologify_def (E : Type u) [AddCommGroup E] [Module ℝ E] :
    toBornologify E = LinearEquiv.refl ℝ E := rfl

namespace Bornologify

section CarrierInstances

variable (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The family of all $\mathbb{R}$-bornivorous seminorms of $E$, viewed on `Bornologify E`. -/
def seminormFamily :
    SeminormFamily ℝ (Bornologify E) {p : Seminorm ℝ E // p.IsBornivorous} :=
  fun p ↦ p.val.comp (toBornologify E).symm.toLinearMap

/-- Definitional unfolding of `LocallyConvex.Bornologify.seminormFamily`. -/
lemma seminormFamily_def :
    seminormFamily E = fun p ↦ p.val.comp (toBornologify E).symm.toLinearMap := by rfl

@[simp, grind =]
lemma seminormFamily_apply (p : {p : Seminorm ℝ E // p.IsBornivorous}) (x : Bornologify E) :
    seminormFamily E p x = p.val ((toBornologify E).symm x) := by rfl

/-- The topology of `Bornologify E` is generated by `Bornologify.seminormFamily E`. -/
theorem withSeminorms : WithSeminorms (seminormFamily E) := ⟨rfl⟩

/-- `Bornologify E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Bornologify E) :=
  (withSeminorms E).isTopologicalAddGroup

/-- Scalar multiplication by $\mathbb{R}$ is continuous on `Bornologify E`. -/
instance instContinuousSMul : ContinuousSMul ℝ (Bornologify E) :=
  (withSeminorms E).continuousSMul

/-- `Bornologify E` is locally convex over $\mathbb{R}$. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (Bornologify E) :=
  (withSeminorms E).toLocallyConvexSpace

/-- Every von Neumann bounded subset of $E$ maps to a von Neumann bounded subset of
`Bornologify E`. -/
theorem isVonNBounded_toBornologify_image {S : Set E} (hS : IsVonNBounded ℝ S) :
    IsVonNBounded ℝ (toBornologify E '' S) := by
  rw [(withSeminorms E).isVonNBounded_iff_seminorm_bddAbove]
  intro p
  have himg : seminormFamily E p '' (toBornologify E '' S) = p.val '' S := by
    rw [← image_comp]
    rfl
  rw [himg]
  exact p.property S hS

/-- `Bornologify E` is a bornological space over $\mathbb{R}$. -/
instance instBornologicalSpace : BornologicalSpace ℝ (Bornologify E) where
  continuous_of_isBornivorous p hp := by
    let pE : Seminorm ℝ E := p.comp (toBornologify E).toLinearMap
    have hpE : pE.IsBornivorous := fun B hB ↦ by
      have hbdd := hp (toBornologify E '' B) (isVonNBounded_toBornologify_image E hB)
      rwa [← image_comp] at hbdd
    exact (withSeminorms E).continuous_seminorm ⟨pE, hpE⟩

end CarrierInstances

end Bornologify

section BornologifyCoreflection

variable (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- The associated bornological topology on a real locally convex space $E$ is finer than the
original topology of $E$. -/
theorem bornologifyTopology_le : bornologifyTopology E ≤ ‹TopologicalSpace E› := by
  have hcont : Continuous ((toBornologify E).symm.toLinearMap : Bornologify E →ₗ[ℝ] E) := by
    rw [(PolynormableSpace.withSeminorms ℝ E).continuous_iff_continuous_comp]
    rintro ⟨p, hp⟩
    exact (Bornologify.withSeminorms E).continuous_seminorm
      ⟨p, Seminorm.isBornivorous_of_continuous hp⟩
  exact continuous_id_iff_le.mp hcont

/-- The canonical continuous $\mathbb{R}$-linear identity map `Bornologify E →L[ℝ] E`. -/
def Bornologify.toOriginal : Bornologify E →L[ℝ] E where
  toLinearMap := (toBornologify E).symm.toLinearMap
  cont := continuous_id_iff_le.mpr (bornologifyTopology_le E)

/-- Definitional unfolding of `LocallyConvex.Bornologify.toOriginal`. -/
lemma Bornologify.toOriginal_def :
    Bornologify.toOriginal E =
      ⟨(toBornologify E).symm.toLinearMap, continuous_id_iff_le.mpr (bornologifyTopology_le E)⟩ :=
  by rfl

@[simp, grind =]
lemma Bornologify.toOriginal_apply (x : Bornologify E) :
    Bornologify.toOriginal E x = (toBornologify E).symm x := by rfl

variable {E}

/-- A subset of a real locally convex space $E$ is von Neumann bounded in `Bornologify E` if and
only if it is von Neumann bounded in the original topology of $E$. -/
theorem isVonNBounded_bornologify_iff (S : Set E) :
    IsVonNBounded ℝ (toBornologify E '' S) ↔ IsVonNBounded ℝ S := by
  refine ⟨fun hS ↦ ?_, Bornologify.isVonNBounded_toBornologify_image E⟩
  have h := hS.image (Bornologify.toOriginal E)
  rwa [image_image, show (fun x : E ↦ Bornologify.toOriginal E (toBornologify E x)) = id from rfl,
    image_id] at h

/-- Coreflection universal property of `Bornologify`: every continuous $\mathbb{R}$-linear map
from a bornological space $D$ into a real locally convex space $E$ lifts continuously to
`Bornologify E`. -/
def Bornologify.lift {D : Type*} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [IsTopologicalAddGroup D] [BornologicalSpace ℝ D] (f : D →L[ℝ] E) :
    D →L[ℝ] Bornologify E where
  toLinearMap := (toBornologify E).toLinearMap.comp f.toLinearMap
  cont := BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex
    ((toBornologify E).toLinearMap.comp f.toLinearMap) fun B hB ↦ by
      have himg : ((toBornologify E).toLinearMap.comp f.toLinearMap) '' B =
          toBornologify E '' (f '' B) := by
        rw [image_image]; rfl
      rw [himg]
      exact (isVonNBounded_bornologify_iff (f '' B)).mpr (hB.image f)

/-- Definitional unfolding of `LocallyConvex.Bornologify.lift`. -/
lemma Bornologify.lift_def {D : Type*} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [IsTopologicalAddGroup D] [BornologicalSpace ℝ D] (f : D →L[ℝ] E) :
    (Bornologify.lift f).toLinearMap = (toBornologify E).toLinearMap.comp f.toLinearMap := by rfl

@[simp, grind =]
lemma Bornologify.lift_apply {D : Type*} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [IsTopologicalAddGroup D] [BornologicalSpace ℝ D] (f : D →L[ℝ] E) (x : D) :
    Bornologify.lift f x = toBornologify E (f x) := by rfl

@[simp, grind =]
lemma Bornologify.toOriginal_comp_lift {D : Type*} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace D] [IsTopologicalAddGroup D] [BornologicalSpace ℝ D] (f : D →L[ℝ] E) :
    (Bornologify.toOriginal E).comp (Bornologify.lift f) = f := by
  ext x; rfl

/-- If a real locally convex space $E$ is already bornological, its associated bornological
topology coincides with its original topology. -/
theorem bornologifyTopology_eq_of_bornologicalSpace [BornologicalSpace ℝ E] :
    bornologifyTopology E = ‹TopologicalSpace E› := by
  refine le_antisymm (bornologifyTopology_le E) (continuous_id_iff_le.mp ?_)
  change Continuous ((toBornologify E).toLinearMap : E →ₗ[ℝ] Bornologify E)
  rw [(Bornologify.withSeminorms E).continuous_iff_continuous_comp]
  exact fun p ↦ Seminorm.continuous_of_isBornivorous p.property

end BornologifyCoreflection

/-- Every quotient of a real locally convex topological vector space by a submodule is locally
convex. -/
theorem quotient_locallyConvexSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (S : Submodule ℝ E) : LocallyConvexSpace ℝ (E ⧸ S) := by
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ S) (S.mkQ '' ·)
    (fun U ↦ U ∈ 𝓝 (0 : E) ∧ Convex ℝ U)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa using S.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hUc⟩ ↦ hUc.linear_image S.mkQ
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (S.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

end LocallyConvex

/-! ### Permanence of Bornologicity under Products and Quotients -/

section PermanenceProductsQuotients

/-- The binary product of two bornological topological vector spaces over a normed field
$\mathbb{K}$ is bornological. -/
instance Prod.instBornologicalSpace {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [BornologicalSpace 𝕜 F] : BornologicalSpace 𝕜 (E × F) where
  continuous_of_isBornivorous p hp := by
    have hp₁ : (p.comp (LinearMap.inl 𝕜 E F)).IsBornivorous := fun B hB ↦ by
      obtain ⟨M, hM⟩ := hp (ContinuousLinearMap.inl 𝕜 E F '' B)
        (hB.image (ContinuousLinearMap.inl 𝕜 E F))
      exact ⟨M, forall_mem_image.mpr fun x hx ↦
        hM (mem_image_of_mem p (mem_image_of_mem (ContinuousLinearMap.inl 𝕜 E F) hx))⟩
    have hp₂ : (p.comp (LinearMap.inr 𝕜 E F)).IsBornivorous := fun B hB ↦ by
      obtain ⟨M, hM⟩ := hp (ContinuousLinearMap.inr 𝕜 E F '' B)
        (hB.image (ContinuousLinearMap.inr 𝕜 E F))
      exact ⟨M, forall_mem_image.mpr fun y hy ↦
        hM (mem_image_of_mem p (mem_image_of_mem (ContinuousLinearMap.inr 𝕜 E F) hy))⟩
    refine Seminorm.continuous_of_le
      (q := (p.comp (LinearMap.inl 𝕜 E F)).comp (LinearMap.fst 𝕜 E F) +
            (p.comp (LinearMap.inr 𝕜 E F)).comp (LinearMap.snd 𝕜 E F))
      (((Seminorm.continuous_of_isBornivorous hp₁).comp continuous_fst).add
        ((Seminorm.continuous_of_isBornivorous hp₂).comp continuous_snd)) ?_
    intro ⟨x, y⟩
    have hxy : (x, y) = (x, (0 : F)) + ((0 : E), y) := by simp
    calc p (x, y) = p ((x, (0 : F)) + ((0 : E), y)) := by rw [← hxy]
      _ ≤ p (x, 0) + p (0, y) := map_add_le_add p _ _

/-- Every quotient of a bornological topological vector space over a normed field $\mathbb{K}$ by
a submodule is bornological. -/
instance Submodule.Quotient.instBornologicalSpace {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BornologicalSpace 𝕜 E] (S : Submodule 𝕜 E) : BornologicalSpace 𝕜 (E ⧸ S) :=
  BornologicalSpace.of_isOpenMap_surjective S.mkQ S.continuous_mkQ S.isOpenMap_mkQ S.mkQ_surjective

end PermanenceProductsQuotients

/-! ### Part 2: The Category `CategoryTheory.BornLCSCat` ($\mathbf{BOR}$) -/

namespace CategoryTheory

open CategoryTheory.Limits LocallyConvex

/-- The bundled category $\mathbf{BOR}$ of (not necessarily Hausdorff) real bornological locally
convex topological vector spaces and continuous $\mathbb{R}$-linear maps. -/
structure BornLCSCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The additive commutative group structure on the carrier. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The real vector space structure on the carrier. -/
  [module : Module ℝ carrier]
  /-- The topology on the carrier. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Continuity of addition and negation on the carrier. -/
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  /-- Joint continuity of real scalar multiplication on the carrier. -/
  [continuousSMul : ContinuousSMul ℝ carrier]
  /-- Local convexity of the topology on the carrier. -/
  [locallyConvexSpace : LocallyConvexSpace ℝ carrier]
  /-- Bornologicity of the topology on the carrier. -/
  [bornologicalSpace : BornologicalSpace ℝ carrier]

namespace BornLCSCat

attribute [instance] addCommGroup module topologicalSpace isTopologicalAddGroup
  continuousSMul locallyConvexSpace bornologicalSpace

/-- Objects of `BornLCSCat` coerce to their underlying carrier types. -/
instance instCoeSort : CoeSort BornLCSCat.{u} (Type u) := ⟨BornLCSCat.carrier⟩

/-- Construct an object of `BornLCSCat` from a type equipped with the required instances. -/
abbrev of (X : Type u) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [BornologicalSpace ℝ X] : BornLCSCat.{u} := ⟨X⟩

/-- Construct the quotient of a bornological locally convex space by a submodule as an object of
`BornLCSCat`, equipping the quotient with the quotient topology. -/
@[expose] def quotient {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [BornologicalSpace ℝ X] (S : Submodule ℝ X) : BornLCSCat.{u} :=
  @BornLCSCat.of (X ⧸ S) _ _ _ _ _ (quotient_locallyConvexSpace S) _

/-- Morphisms in `BornLCSCat` wrap continuous $\mathbb{R}$-linear maps between carriers. -/
@[ext]
structure Hom (X Y : BornLCSCat.{u}) where
  /-- The underlying continuous $\mathbb{R}$-linear map. -/
  hom : X →L[ℝ] Y

/-- Category structure on `BornLCSCat` with continuous $\mathbb{R}$-linear maps as morphisms. -/
instance instCategory : Category.{u} BornLCSCat.{u} where
  Hom := Hom
  id X := ⟨ContinuousLinearMap.id ℝ X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Morphisms in `BornLCSCat` coerce to functions between carrier types. -/
instance instFunLike (X Y : BornLCSCat.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

/-- Wrap a continuous $\mathbb{R}$-linear map as a morphism in `BornLCSCat`. -/
@[expose] def ofHom {X Y : BornLCSCat.{u}} (f : X →L[ℝ] Y) : X ⟶ Y := ⟨f⟩

/-- Definitional unfolding of `BornLCSCat.ofHom`. -/
lemma ofHom_def {X Y : BornLCSCat.{u}} (f : X →L[ℝ] Y) : ofHom f = ⟨f⟩ := rfl

@[simp, grind =]
lemma ofHom_hom {X Y : BornLCSCat.{u}} (f : X →L[ℝ] Y) : (ofHom f).hom = f := rfl

@[simp, grind =]
lemma ofHom_apply {X Y : BornLCSCat.{u}} (f : X →L[ℝ] Y) (x : X) : ofHom f x = f x := rfl

/-- Pointwise extensionality for morphisms in `BornLCSCat`. -/
@[ext]
lemma hom_ext {X Y : BornLCSCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
lemma id_apply (X : BornLCSCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp, grind =]
lemma comp_apply {X Y Z : BornLCSCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

lemma hom_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (x : X) : f.hom x = f x := rfl

/-- Equivalence identifying `X ⟶ Y` with `X →L[ℝ] Y`. -/
def homEquiv (X Y : BornLCSCat.{u}) : (X ⟶ Y) ≃ (X →L[ℝ] Y) where
  toFun := Hom.hom
  invFun := ofHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `BornLCSCat.homEquiv`. -/
lemma homEquiv_def (X Y : BornLCSCat.{u}) :
    homEquiv X Y = ⟨Hom.hom, ofHom, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
lemma homEquiv_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) : homEquiv X Y f = f.hom := by rfl

@[simp, grind =]
lemma homEquiv_symm_apply {X Y : BornLCSCat.{u}} (f : X →L[ℝ] Y) :
    (homEquiv X Y).symm f = ofHom f := by rfl

/-- Additive commutative group structure on morphism sets of `BornLCSCat`. -/
instance instAddCommGroupHom (X Y : BornLCSCat.{u}) : AddCommGroup (X ⟶ Y) where
  zero := ⟨0⟩
  add f g := ⟨f.hom + g.hom⟩
  neg f := ⟨-f.hom⟩
  sub f g := ⟨f.hom - g.hom⟩
  nsmul n f := ⟨n • f.hom⟩
  zsmul n f := ⟨n • f.hom⟩
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  nsmul_zero _ := Hom.ext (zero_nsmul _)
  nsmul_succ _ _ := Hom.ext (succ_nsmul _ _)
  zsmul_zero' _ := Hom.ext (zero_zsmul _)
  zsmul_succ' n f := Hom.ext (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := Hom.ext (SubNegMonoid.zsmul_neg' n f.hom)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  add_comm _ _ := Hom.ext (add_comm _ _)

/-- Preadditive structure on `BornLCSCat`. -/
instance instPreadditive : Preadditive BornLCSCat.{u} where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f₁ f₂ g := hom_ext fun x ↦ map_add g.hom (f₁ x) (f₂ x)
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ rfl

/-- Scalar multiplication by $\mathbb{R}$ on morphism sets of `BornLCSCat`. -/
instance instModuleHom (X Y : BornLCSCat.{u}) : Module ℝ (X ⟶ Y) where
  smul r f := ⟨r • f.hom⟩
  one_smul _ := Hom.ext (one_smul ℝ _)
  mul_smul _ _ _ := Hom.ext (mul_smul _ _ _)
  smul_zero _ := Hom.ext (smul_zero _)
  smul_add _ _ _ := Hom.ext (smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (add_smul _ _ _)
  zero_smul _ := Hom.ext (zero_smul ℝ _)

/-- $\mathbb{R}$-linear category structure on `BornLCSCat`. -/
instance instLinear : Linear ℝ BornLCSCat.{u} where
  homModule := instModuleHom
  smul_comp _ _ _ r f g := hom_ext fun x ↦ map_smul g.hom r (f x)
  comp_smul _ _ _ _ _ _ := hom_ext fun _ ↦ rfl

@[simp]
lemma zero_apply {X Y : BornLCSCat.{u}} (x : X) : (0 : X ⟶ Y) x = 0 := rfl

@[simp, grind =]
lemma add_apply {X Y : BornLCSCat.{u}} (f g : X ⟶ Y) (x : X) : (f + g) x = f x + g x := rfl

@[simp, grind =]
lemma neg_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (x : X) : (-f) x = -f x := rfl

@[simp, grind =]
lemma sub_apply {X Y : BornLCSCat.{u}} (f g : X ⟶ Y) (x : X) : (f - g) x = f x - g x := rfl

@[simp, grind =]
lemma smul_apply {X Y : BornLCSCat.{u}} (r : ℝ) (f : X ⟶ Y) (x : X) : (r • f) x = r • f x := rfl

@[simp, grind =]
lemma map_zero_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) : f 0 = 0 := map_zero f.hom

@[simp, grind =]
lemma map_add_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (x y : X) : f (x + y) = f x + f y :=
  map_add f.hom x y

@[simp, grind =]
lemma map_sub_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (x y : X) : f (x - y) = f x - f y :=
  map_sub f.hom x y

@[simp, grind =]
lemma map_neg_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (x : X) : f (-x) = -f x :=
  map_neg f.hom x

@[simp, grind =]
lemma map_smul_apply {X Y : BornLCSCat.{u}} (f : X ⟶ Y) (r : ℝ) (x : X) : f (r • x) = r • f x :=
  map_smul f.hom r x

/-- Every subsingleton object in `BornLCSCat` is a zero object. -/
theorem isZero_of_subsingleton (X : BornLCSCat.{u}) [Subsingleton X] : IsZero X where
  unique_to Y := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ by
    rw [Subsingleton.elim x (0 : X), map_zero_apply]
    rfl⟩⟩
  unique_from Y := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- `BornLCSCat` has a zero object, realized by `ULift.{u} PUnit`. -/
instance instHasZeroObject : HasZeroObject BornLCSCat.{u} :=
  (isZero_of_subsingleton (BornLCSCat.of (ULift.{u} PUnit))).hasZeroObject

/-- The canonical binary bicone on the product space `X × Y` in `BornLCSCat`. -/
def binaryBicone (X Y : BornLCSCat.{u}) : BinaryBicone X Y where
  pt := BornLCSCat.of (X × Y)
  fst := ofHom (ContinuousLinearMap.fst ℝ X Y)
  snd := ofHom (ContinuousLinearMap.snd ℝ X Y)
  inl := ofHom (ContinuousLinearMap.inl ℝ X Y)
  inr := ofHom (ContinuousLinearMap.inr ℝ X Y)
  inl_fst := hom_ext fun _ ↦ rfl
  inl_snd := hom_ext fun _ ↦ rfl
  inr_fst := hom_ext fun _ ↦ rfl
  inr_snd := hom_ext fun _ ↦ rfl

/-- `BornLCSCat` has all binary biproducts, given by Cartesian product spaces. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts BornLCSCat.{u} where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (binaryBicone X Y) (hom_ext fun p : X × Y ↦
      _root_.Prod.ext (add_zero p.1) (zero_add p.2))

/-- `BornLCSCat` has all finite biproducts (and hence all finite products). -/
instance instHasFiniteBiproducts : HasFiniteBiproducts BornLCSCat.{u} := by
  have : HasFiniteProducts BornLCSCat.{u} := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- For any morphism $f \colon X \to Y$ in `BornLCSCat`, the bornologification of $\ker(f)$
together with its inclusion into $X$ is a limiting kernel fork of $f$. -/
noncomputable def isLimitKernelFork {X Y : BornLCSCat.{u}} (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (f := f)
      (ofHom ((LinearMap.ker f.hom.toLinearMap).subtypeL.comp
        (Bornologify.toOriginal (LinearMap.ker f.hom.toLinearMap))) :
        BornLCSCat.of (Bornologify (LinearMap.ker f.hom.toLinearMap)) ⟶ X)
      (hom_ext fun x ↦ by exact ((toBornologify
          (LinearMap.ker f.hom.toLinearMap)).symm x).property)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} k hk ↦
      let l : W →L[ℝ] Bornologify (LinearMap.ker f.hom.toLinearMap) :=
        Bornologify.lift
          (k.hom.codRestrict (LinearMap.ker f.hom.toLinearMap) fun w ↦ DFunLike.congr_fun hk w)
      ⟨l⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun {_} _ _ _ hm ↦ hom_ext fun w ↦
      (toBornologify _).symm.injective (Subtype.ext (DFunLike.congr_fun hm w)))

/-- `BornLCSCat` has all kernels, given by the bornologification of the algebraic kernel endowed
with its subspace topology. -/
instance instHasKernels : HasKernels BornLCSCat.{u} where
  has_limit f := HasLimit.mk ⟨_, isLimitKernelFork f⟩

/-- For any morphism $f \colon X \to Y$ in `BornLCSCat`, the quotient $Y / \mathrm{im}(f)$
together with its quotient projection is a colimiting cokernel cofork of $f$. -/
def isColimitCokernelCofork {X Y : BornLCSCat.{u}} (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ
      (ofHom (LinearMap.range f.hom.toLinearMap).mkQL :
        Y ⟶ BornLCSCat.quotient (LinearMap.range f.hom.toLinearMap))
      (hom_ext fun x ↦ (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom.toLinearMap)).mpr
        ⟨x, rfl⟩)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} k hk ↦ ofHom ((LinearMap.range f.hom.toLinearMap).liftQL k.hom fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      exact DFunLike.congr_fun hk x))
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun {W} _ _ _ hm ↦ hom_ext fun q ↦ by
      obtain ⟨y, rfl⟩ := (LinearMap.range f.hom.toLinearMap).mkQ_surjective q
      exact DFunLike.congr_fun hm y)

/-- `BornLCSCat` has all cokernels, given by quotients modulo the range with the quotient
topology. -/
instance instHasCokernels : HasCokernels BornLCSCat.{u} where
  has_colimit f := HasColimit.mk ⟨_, isColimitCokernelCofork f⟩

/-- For any submodule $S \subseteq X$ of an object $X \in \mathbf{BOR}$, the inclusion
$\mathrm{Bornologify}(S) \hookrightarrow X$ is a normal monomorphism (namely the kernel of the
quotient projection $X \to X / S$). -/
@[instance_reducible]
noncomputable def normalMonoBornologifySubtype {X : BornLCSCat.{u}} (S : Submodule ℝ X) :
    NormalMono (ofHom (S.subtypeL.comp (Bornologify.toOriginal S)) :
      BornLCSCat.of (Bornologify S) ⟶ X) where
  Z := BornLCSCat.quotient S
  g := ofHom S.mkQL
  w := hom_ext fun x ↦ (Submodule.Quotient.mk_eq_zero S).mpr ((toBornologify S).symm x).property
  isLimit := KernelFork.IsLimit.ofι _ _
    (fun {W} k hk ↦
      let l : W →L[ℝ] Bornologify S :=
        Bornologify.lift (k.hom.codRestrict S fun w ↦
          (Submodule.Quotient.mk_eq_zero S).mp (DFunLike.congr_fun hk w))
      ⟨l⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun {_} _ _ _ hm ↦ hom_ext fun w ↦
      (toBornologify S).symm.injective (Subtype.ext (DFunLike.congr_fun hm w)))

/-- A morphism in `BornLCSCat` is a monomorphism if and only if its underlying function is
injective. -/
theorem mono_iff_injective {X Y : BornLCSCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Injective f := by
  refine ⟨fun hf x₁ x₂ h ↦ ?_, fun hf ↦
    ⟨fun {Z} g₁ g₂ h ↦ hom_ext fun z ↦ hf (DFunLike.congr_fun h z)⟩⟩
  let z : X := x₁ - x₂
  have hz : f z = 0 := by rw [map_sub_apply, h, sub_self]
  let gCLM : ULift.{u} ℝ →L[ℝ] X :=
    ⟨{ toFun := fun t ↦ t.down • z
       map_add' := fun a b ↦ add_smul a.down b.down z
       map_smul' := fun r a ↦ mul_smul r a.down z },
      continuous_uliftDown.smul continuous_const⟩
  let g : BornLCSCat.of (ULift.{u} ℝ) ⟶ X := ofHom gCLM
  have hgf : g ≫ f = 0 ≫ f := hom_ext fun t ↦ by
    rw [comp_apply, comp_apply, zero_apply, map_zero_apply]
    change f (t.down • z) = 0
    rw [map_smul_apply, hz, smul_zero]
  have hg0 : g = 0 := hf.right_cancellation g 0 hgf
  have hz0 : z = 0 := by
    have h1 : g (ULift.up (1 : ℝ)) = (0 : BornLCSCat.of (ULift.{u} ℝ) ⟶ X) (ULift.up (1 : ℝ)) :=
      DFunLike.congr_fun hg0 (ULift.up (1 : ℝ))
    rw [zero_apply, ofHom_apply] at h1
    simpa [gCLM] using h1
  exact sub_eq_zero.mp hz0

/-- A morphism in `BornLCSCat` is an epimorphism if and only if its underlying function is
surjective. -/
theorem epi_iff_surjective {X Y : BornLCSCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ Surjective f := by
  refine ⟨fun hf y ↦ ?_, fun hf ↦
    ⟨fun {Z} g₁ g₂ h ↦ hom_ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hf y
      exact DFunLike.congr_fun h x⟩⟩
  let R : Submodule ℝ Y := LinearMap.range f.hom.toLinearMap
  let π : Y ⟶ BornLCSCat.quotient R := ofHom R.mkQL
  have hcomp : f ≫ π = f ≫ 0 := hom_ext fun x ↦ (Submodule.Quotient.mk_eq_zero R).mpr ⟨x, rfl⟩
  have hπ0 : π = 0 := hf.left_cancellation π 0 hcomp
  exact (Submodule.Quotient.mk_eq_zero R).mp (DFunLike.congr_fun hπ0 y)

private def explicitPullbackSubmodule {X Y Z : BornLCSCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Submodule ℝ (X × Y) :=
  LinearMap.ker
    ((f.hom.comp (ContinuousLinearMap.fst ℝ X Y) -
      g.hom.comp (ContinuousLinearMap.snd ℝ X Y)).toLinearMap)

private lemma mem_explicitPullbackSubmodule {X Y Z : BornLCSCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : X × Y) : p ∈ explicitPullbackSubmodule f g ↔ f p.1 = g p.2 := by
  simp [explicitPullbackSubmodule, sub_eq_zero, hom_apply]

private lemma isPullback_explicit {X Y Z : BornLCSCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (ofHom ((ContinuousLinearMap.fst ℝ X Y).comp
        ((explicitPullbackSubmodule f g).subtypeL.comp
          (Bornologify.toOriginal (explicitPullbackSubmodule f g)))) :
        BornLCSCat.of (Bornologify (explicitPullbackSubmodule f g)) ⟶ X)
      (ofHom ((ContinuousLinearMap.snd ℝ X Y).comp
        ((explicitPullbackSubmodule f g).subtypeL.comp
          (Bornologify.toOriginal (explicitPullbackSubmodule f g)))) :
        BornLCSCat.of (Bornologify (explicitPullbackSubmodule f g)) ⟶ Y)
      f g := by
  let S := explicitPullbackSubmodule f g
  let fst₀ : BornLCSCat.of (Bornologify S) ⟶ X :=
    ofHom ((ContinuousLinearMap.fst ℝ X Y).comp (S.subtypeL.comp (Bornologify.toOriginal S)))
  let snd₀ : BornLCSCat.of (Bornologify S) ⟶ Y :=
    ofHom ((ContinuousLinearMap.snd ℝ X Y).comp (S.subtypeL.comp (Bornologify.toOriginal S)))
  have hw : fst₀ ≫ f = snd₀ ≫ g :=
    hom_ext fun p ↦ (mem_explicitPullbackSubmodule f g ((toBornologify S).symm p).val).mp
      ((toBornologify S).symm p).property
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦
      let l : s.pt →L[ℝ] Bornologify S :=
        Bornologify.lift ((s.fst.hom.prod s.snd.hom).codRestrict S fun w ↦
          (mem_explicitPullbackSubmodule f g _).mpr (DFunLike.congr_fun s.condition w))
      ⟨l⟩)
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun s m h₁ h₂ ↦ hom_ext fun w ↦ (toBornologify S).symm.injective (Subtype.ext (_root_.Prod.ext
      (DFunLike.congr_fun h₁ w) (DFunLike.congr_fun h₂ w)))))

/-- **Left integrality of $\mathbf{BOR}$**: in any pullback square in `BornLCSCat`, the pullback
of an epimorphism is an epimorphism. -/
theorem epi_snd_of_isPullback {P X Y Z : BornLCSCat.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hf : Epi f) : Epi snd := by
  have h₀ := isPullback_explicit f g
  have hsnd₀ : Epi h₀.cone.snd := by
    rw [epi_iff_surjective]
    intro y
    obtain ⟨x, hx⟩ := (epi_iff_surjective f).mp hf (g y)
    exact ⟨toBornologify _ ⟨(x, y), (mem_explicitPullbackSubmodule f g (x, y)).mpr hx⟩, rfl⟩
  let e : P ≅ h₀.cone.pt := IsLimit.conePointUniqueUpToIso h.isLimit h₀.isLimit
  have heq : e.hom ≫ h₀.cone.snd = snd :=
    IsLimit.conePointUniqueUpToIso_hom_comp h.isLimit h₀.isLimit WalkingCospan.right
  rw [← heq]
  exact epi_comp e.hom h₀.cone.snd

private def explicitPushoutSubmodule {X Y Z : BornLCSCat.{u}} (f : X ⟶ Y) (g : X ⟶ Z) :
    Submodule ℝ (Y × Z) :=
  LinearMap.range ((f.hom.prod (-g.hom)).toLinearMap)

private lemma isPushout_explicit {X Y Z : BornLCSCat.{u}} (f : X ⟶ Y) (g : X ⟶ Z) :
    IsPushout f g
      (ofHom ((explicitPushoutSubmodule f g).mkQL.comp (ContinuousLinearMap.inl ℝ Y Z)) :
        Y ⟶ BornLCSCat.quotient (explicitPushoutSubmodule f g))
      (ofHom ((explicitPushoutSubmodule f g).mkQL.comp (ContinuousLinearMap.inr ℝ Y Z)) :
        Z ⟶ BornLCSCat.quotient (explicitPushoutSubmodule f g)) := by
  let R := explicitPushoutSubmodule f g
  let inl₀ : Y ⟶ BornLCSCat.quotient R := ofHom (R.mkQL.comp (ContinuousLinearMap.inl ℝ Y Z))
  let inr₀ : Z ⟶ BornLCSCat.quotient R := ofHom (R.mkQL.comp (ContinuousLinearMap.inr ℝ Y Z))
  have hw : f ≫ inl₀ = g ≫ inr₀ := hom_ext fun x ↦ by
    change Submodule.Quotient.mk (f x, 0) = Submodule.Quotient.mk (0, g x)
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, by simp [hom_apply]⟩
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ ofHom (R.liftQL
      (s.inl.hom.comp (ContinuousLinearMap.fst ℝ Y Z) +
       s.inr.hom.comp (ContinuousLinearMap.snd ℝ Y Z)) fun p hp ↦ by
      obtain ⟨x, rfl⟩ := hp
      change s.inl (f x) + s.inr (-g x) = 0
      rw [map_neg_apply, ← sub_eq_add_neg, sub_eq_zero]
      exact DFunLike.congr_fun s.condition x))
    (fun s ↦ hom_ext fun y ↦ by change s.inl y + s.inr 0 = s.inl y; rw [map_zero_apply, add_zero])
    (fun s ↦ hom_ext fun z ↦ by change s.inl 0 + s.inr z = s.inr z; rw [map_zero_apply, zero_add])
    (fun s m h₁ h₂ ↦ hom_ext fun q ↦ by
      obtain ⟨⟨y, z⟩, rfl⟩ := R.mkQ_surjective q
      have hdecomp : R.mkQ (y, z) = inl₀ y + inr₀ z := by
        change R.mkQ (y, z) = R.mkQ (y, 0) + R.mkQ (0, z)
        rw [← map_add]; simp
      rw [hdecomp, map_add_apply, map_add_apply]
      have hm₁ : m (inl₀ y) = s.inl y := DFunLike.congr_fun h₁ y
      have hm₂ : m (inr₀ z) = s.inr z := DFunLike.congr_fun h₂ z
      change m (inl₀ y) + m (inr₀ z) = (s.inl y + s.inr 0) + (s.inl 0 + s.inr z)
      rw [hm₁, hm₂, map_zero_apply, map_zero_apply, add_zero, zero_add]))

/-- **Right integrality of $\mathbf{BOR}$**: in any pushout square in `BornLCSCat`, the pushout
of a monomorphism is a monomorphism. -/
theorem mono_inr_of_isPushout {X Y Z P : BornLCSCat.{u}} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl : Y ⟶ P} {inr : Z ⟶ P} (h : IsPushout f g inl inr) (hf : Mono f) : Mono inr := by
  have h₀ := isPushout_explicit f g
  have hinr₀ : Mono h₀.cocone.inr := by
    rw [mono_iff_injective]
    intro z₁ z₂ hz
    have hsub : h₀.cocone.inr (z₁ - z₂) = 0 := by rw [map_sub_apply, hz, sub_self]
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hsub
    have hfx : f x = 0 := by simpa [hom_apply] using congr_arg _root_.Prod.fst hx
    have hx0 : x = 0 := (mono_iff_injective f).mp hf (hfx.trans (map_zero_apply f).symm)
    have hgz : -(g x) = z₁ - z₂ := by simpa [hom_apply] using congr_arg _root_.Prod.snd hx
    rw [hx0, map_zero_apply, neg_zero] at hgz
    exact sub_eq_zero.mp hgz.symm
  let e : h₀.cocone.pt ≅ P := IsColimit.coconePointUniqueUpToIso h₀.isColimit h.isColimit
  have heq : h₀.cocone.inr ≫ e.hom = inr :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₀.isColimit h.isColimit WalkingSpan.right
  rw [← heq]
  exact mono_comp h₀.cocone.inr e.hom

/-- **Boundedness reflection of kernels in $\mathbf{BOR}$**: if $i \colon A \to B$ is a normal
monomorphism in `BornLCSCat`, then $i$ reflects von Neumann bounded subsets. -/
theorem isVonNBounded_of_normalMono_image {A B : BornLCSCat.{u}} {i : A ⟶ B}
    (hi : Nonempty (NormalMono i)) (S : Set A) (hS : IsVonNBounded ℝ (i '' S)) :
    IsVonNBounded ℝ S := by
  obtain ⟨hn⟩ := hi
  let K : Submodule ℝ B := LinearMap.ker hn.g.hom.toLinearMap
  let isLimK := isLimitKernelFork hn.g
  let e : A ≅ BornLCSCat.of (Bornologify K) := IsLimit.conePointUniqueUpToIso hn.isLimit isLimK
  have heι : e.hom ≫ ofHom (K.subtypeL.comp (Bornologify.toOriginal K)) = i :=
    IsLimit.conePointUniqueUpToIso_hom_comp hn.isLimit isLimK WalkingParallelPair.zero
  let T : Set K := (toBornologify K).symm '' (e.hom '' S)
  have hTK_img : Subtype.val '' T = i '' S := by
    ext b
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, (DFunLike.congr_fun heι a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(toBornologify K).symm (e.hom a), ⟨e.hom a, ⟨a, ha, rfl⟩, rfl⟩,
        DFunLike.congr_fun heι a⟩
  have hTK : IsVonNBounded ℝ T := fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have habs : Absorbs ℝ V (Subtype.val '' T) := hTK_img ▸ hS hV
    have habs' : Absorbs ℝ (Subtype.val ⁻¹' V) T := by
      refine habs.eventually.mono fun c hc x hx ↦ ?_
      obtain ⟨v, hv, hcv⟩ := hc (mem_image_of_mem Subtype.val hx)
      by_cases hc0 : c = 0
      · subst hc0
        simp only [zero_smul] at hcv
        have hx0 : x = (0 : K) := Subtype.ext hcv.symm
        exact ⟨0, by simpa using mem_of_mem_nhds hV, by simp [hx0]⟩
      · refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc0 x⟩
        change c⁻¹ • (x : B) ∈ V
        rwa [← hcv, inv_smul_smul₀ hc0]
    exact habs'.mono_left hVU
  have hT_born : IsVonNBounded ℝ (e.hom '' S) := by
    have h := (isVonNBounded_bornologify_iff T).mpr hTK
    rwa [show toBornologify K '' T = e.hom '' S by
      rw [image_image]; simp] at h
  have hS_eq : e.inv '' (e.hom '' S) = S := by
    ext a
    constructor
    · rintro ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      simpa using (DFunLike.congr_fun e.hom_inv_id a').symm ▸ ha'
    · intro ha
      exact ⟨e.hom a, ⟨a, ha, rfl⟩, DFunLike.congr_fun e.hom_inv_id a⟩
  rw [← hS_eq]
  exact hT_born.image e.inv.hom

/-! ### Part 3: Concrete Köthe Direct-Sum Counterexample -/

section KotheCounterexample

/-- The locally convex direct sum $\bigoplus_{m \in \mathbb{N}} \mathbb{R}^{\mathbb{N}}$, modeled
as `ULift.{u} (ℕ →₀ (ℕ → ℝ))` equipped with its final locally convex topology. -/
@[expose] def KotheDirectSum : Type u := ULift.{u} (ℕ →₀ (ℕ → ℝ))

namespace KotheDirectSum

/-- Additive commutative group structure on `KotheDirectSum`. -/
noncomputable instance instAddCommGroup : AddCommGroup KotheDirectSum.{u} :=
  inferInstanceAs (AddCommGroup (ULift.{u} (ℕ →₀ (ℕ → ℝ))))

/-- Real module structure on `KotheDirectSum`. -/
noncomputable instance instModule : Module ℝ KotheDirectSum.{u} :=
  inferInstanceAs (Module ℝ (ULift.{u} (ℕ →₀ (ℕ → ℝ))))

/-- Linear equivalence identifying `KotheDirectSum` with its underlying finitely supported
function `ℕ →₀ (ℕ → ℝ)`. -/
noncomputable def toFinsupp : KotheDirectSum.{u} ≃ₗ[ℝ] (ℕ →₀ (ℕ → ℝ)) :=
  ULift.moduleEquiv

/-- Definitional unfolding of `KotheDirectSum.toFinsupp`. -/
lemma toFinsupp_def : toFinsupp.{u} = ULift.moduleEquiv := by rfl

end KotheDirectSum

/-- The canonical inclusion of the $m$-th factor $\mathbb{R}^{\mathbb{N}}$ into
`KotheDirectSum`. -/
noncomputable def kotheSingle (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] KotheDirectSum.{u} :=
  KotheDirectSum.toFinsupp.symm.toLinearMap.comp (Finsupp.lsingle m)

/-- Definitional unfolding of `kotheSingle`. -/
lemma kotheSingle_def (m : ℕ) :
    kotheSingle.{u} m = KotheDirectSum.toFinsupp.symm.toLinearMap.comp (Finsupp.lsingle m) :=
  by rfl

@[simp, grind =]
lemma toFinsupp_kotheSingle (m : ℕ) (v : ℕ → ℝ) :
    KotheDirectSum.toFinsupp (kotheSingle.{u} m v) = Finsupp.single m v := by rfl

namespace KotheDirectSum

/-- Final locally convex direct-sum topology on `KotheDirectSum`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace KotheDirectSum.{u} :=
  TauCeti.finalLocallyConvexTopology kotheSingle.{u}

/-- `KotheDirectSum` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup KotheDirectSum.{u} :=
  inferInstanceAs (@IsTopologicalAddGroup KotheDirectSum.{u}
    (TauCeti.finalLocallyConvexTopology kotheSingle.{u}) _)

/-- Scalar multiplication by $\mathbb{R}$ is continuous on `KotheDirectSum`. -/
noncomputable instance instContinuousSMul : ContinuousSMul ℝ KotheDirectSum.{u} :=
  inferInstanceAs (@ContinuousSMul ℝ KotheDirectSum.{u} _ _
    (TauCeti.finalLocallyConvexTopology kotheSingle.{u}))

/-- `KotheDirectSum` is locally convex over $\mathbb{R}$. -/
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ KotheDirectSum.{u} :=
  inferInstanceAs (@LocallyConvexSpace ℝ KotheDirectSum.{u} _ _ _ _
    (TauCeti.finalLocallyConvexTopology kotheSingle.{u}))

/-- `KotheDirectSum` is bornological over $\mathbb{R}$, as a final locally convex inductive limit
of the metrizable (first-countable) Fréchet spaces $\mathbb{R}^{\mathbb{N}}$. -/
noncomputable instance instBornologicalSpace : BornologicalSpace ℝ KotheDirectSum.{u} :=
  TauCeti.FinalLocallyConvexTopology.bornologicalSpace kotheSingle.{u}

end KotheDirectSum

/-- `KotheDirectSum` as an object of `CategoryTheory.BornLCSCat.{u}`. -/
noncomputable def kotheDirectSumObj : BornLCSCat.{u} :=
  BornLCSCat.of KotheDirectSum.{u}

/-- Definitional unfolding of `kotheDirectSumObj`. -/
lemma kotheDirectSumObj_def :
    kotheDirectSumObj.{u} = BornLCSCat.of KotheDirectSum.{u} := by rfl

/-- Construct a continuous linear functional on `KotheDirectSum` from a family of continuous
linear functionals on $\mathbb{R}^{\mathbb{N}}$. -/
private noncomputable def kotheSumCLM (φ : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ n, Continuous (φ n)) : KotheDirectSum.{u} →L[ℝ] ℝ where
  toLinearMap := (Finsupp.lsum ℝ φ).comp KotheDirectSum.toFinsupp.toLinearMap
  cont := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp kotheSingle.{u}
      ((Finsupp.lsum ℝ φ).comp KotheDirectSum.toFinsupp.toLinearMap)).mpr fun n ↦ ?_
    have hcomp : ((Finsupp.lsum ℝ φ).comp KotheDirectSum.toFinsupp.toLinearMap) ∘
        kotheSingle.{u} n = fun v ↦ φ n v := by
      ext v
      simp [kotheSingle]
    rw [hcomp]
    exact hφ n

private lemma kotheSumCLM_apply (φ : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ n, Continuous (φ n))
    (x : KotheDirectSum.{u}) :
    kotheSumCLM φ hφ x = (KotheDirectSum.toFinsupp x).sum (fun n v ↦ φ n v) := rfl

private noncomputable def kotheEvalZeroCLM (m : ℕ) : KotheDirectSum.{u} →L[ℝ] ℝ :=
  kotheSumCLM (fun r ↦ if r = 0 then (LinearMap.proj m : (ℕ → ℝ) →ₗ[ℝ] ℝ) else 0) fun r ↦ by
    split_ifs
    · exact continuous_apply m
    · exact continuous_const

private lemma kotheEvalZeroCLM_apply (m : ℕ) (x : KotheDirectSum.{u}) :
    kotheEvalZeroCLM m x = KotheDirectSum.toFinsupp x 0 m := by
  classical
  rw [kotheEvalZeroCLM, kotheSumCLM_apply, Finsupp.sum]
  by_cases h0 : (0 : ℕ) ∈ (KotheDirectSum.toFinsupp x).support
  · rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd h0 h)]
    simp
  · rw [Finset.sum_eq_zero fun r hr ↦ by simp [show r ≠ 0 from fun h ↦ h0 (h ▸ hr)]]
    simp [Finsupp.notMem_support_iff.mp h0]

/-- **Regularity of $\bigoplus_{m \in \mathbb{N}} \mathbb{R}^{\mathbb{N}}$**: every von Neumann
bounded subset of `KotheDirectSum` is supported in uniformly finitely many summands. -/
theorem KotheDirectSum.exists_support_bound_of_isVonNBounded {S : Set KotheDirectSum.{u}}
    (hS : IsVonNBounded ℝ S) :
    ∃ M : ℕ, ∀ x ∈ S, ∀ m ≥ M, KotheDirectSum.toFinsupp x m = 0 := by
  classical
  by_contra h
  push Not at h
  have hpick : ∀ M : ℕ, ∃ p : KotheDirectSum.{u} × ℕ × ℕ,
      p.1 ∈ S ∧ M ≤ p.2.1 ∧ KotheDirectSum.toFinsupp p.1 p.2.1 p.2.2 ≠ 0 := fun M ↦ by
    obtain ⟨x, hxS, m, hm, hxm⟩ := h M
    have hne : ∃ j : ℕ, KotheDirectSum.toFinsupp x m j ≠ 0 := by
      by_contra hall; push Not at hall; exact hxm (funext hall)
    obtain ⟨j, hj⟩ := hne
    exact ⟨(x, m, j), hxS, hm, hj⟩
  choose f hfS hfm hfv using hpick
  let bound : ℕ → ℕ := Nat.rec 0 fun _ b ↦
    max ((f b).2.1 + 1) ((KotheDirectSum.toFinsupp (f b).1).support.sup id + 1)
  let x : ℕ → KotheDirectSum.{u} := fun k ↦ (f (bound k)).1
  let m : ℕ → ℕ := fun k ↦ (f (bound k)).2.1
  let j : ℕ → ℕ := fun k ↦ (f (bound k)).2.2
  have hxS : ∀ k, x k ∈ S := fun k ↦ hfS (bound k)
  have hm_ge : ∀ k, bound k ≤ m k := fun k ↦ hfm (bound k)
  have hval_ne : ∀ k, KotheDirectSum.toFinsupp (x k) (m k) (j k) ≠ 0 := fun k ↦ hfv (bound k)
  have hbound_step : ∀ k, m k + 1 ≤ bound (k + 1) := fun k ↦ le_max_left _ _
  have hsupp_step : ∀ k, (KotheDirectSum.toFinsupp (x k)).support.sup id + 1 ≤ bound (k + 1) :=
    fun k ↦ le_max_right _ _
  have hbound_sm : StrictMono bound :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (hm_ge k) (Nat.lt_of_succ_le (hbound_step k))
  have hm_sm : StrictMono m := fun a b hab ↦
    lt_of_lt_of_le (Nat.lt_of_succ_le (hbound_step a)) ((hbound_sm.monotone hab).trans (hm_ge b))
  have hx_zero_above : ∀ k i, k < i → KotheDirectSum.toFinsupp (x k) (m i) = 0 := fun k i hki ↦ by
    have h2 : (KotheDirectSum.toFinsupp (x k)).support.sup id < m i :=
      Nat.lt_of_succ_le ((hsupp_step k).trans ((hbound_sm.monotone hki).trans (hm_ge i)))
    by_contra hne
    exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr h2)
  let coeff : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf fun k ih ↦
    ((k : ℝ) - ∑ i ∈ (Finset.range k).attach,
      ih i.val (Finset.mem_range.mp i.property) * KotheDirectSum.toFinsupp (x k) (m i.val)
          (j i.val)) /
      KotheDirectSum.toFinsupp (x k) (m k) (j k)
  have hcoeff_eq : ∀ k,
      coeff k = ((k : ℝ) - ∑ i ∈ Finset.range k,
        coeff i * KotheDirectSum.toFinsupp (x k) (m i) (j i)) /
        KotheDirectSum.toFinsupp (x k) (m k) (j k) := fun k ↦ by
    dsimp only [coeff]
    rw [WellFounded.fix_eq]
    congr 2
    rw [← Finset.sum_attach (Finset.range k)]
  let φ : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun n ↦
    if h : ∃ k, m k = n then
      coeff h.choose • (LinearMap.proj (j h.choose) : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    else 0
  have hφ_m : ∀ k v, φ (m k) v = coeff k * v (j k) := fun k v ↦ by
    have hex : ∃ l, m l = m k := ⟨k, rfl⟩
    have hch : hex.choose = k := hm_sm.injective hex.choose_spec
    simp only [φ, hex, ↓reduceDIte, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hch]
  let ψ : KotheDirectSum.{u} →L[ℝ] ℝ := kotheSumCLM φ fun n ↦ by
    dsimp only [φ]
    split_ifs with hex
    · exact continuous_const.mul (continuous_apply (j hex.choose))
    · exact continuous_const
  have hψ_eval : ∀ k, ψ (x k) = (k : ℝ) := fun k ↦ by
    rw [kotheSumCLM_apply, Finsupp.sum]
    let img := (Finset.range (k + 1)).image m
    have hsum_eq : ∑ n ∈ (KotheDirectSum.toFinsupp (x k)).support,
          φ n (KotheDirectSum.toFinsupp (x k) n) =
        ∑ n ∈ img, φ n (KotheDirectSum.toFinsupp (x k) n) := by
      refine (Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
        (fun n hn ↦ by
          rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hn).2, map_zero])
        (fun _ _ ↦ rfl)).trans (Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
        (fun n hn ↦ by
          have hnimg : n ∉ img := (Finset.mem_sdiff.mp hn).2
          by_cases hex : ∃ i, m i = n
          · obtain ⟨i, rfl⟩ := hex
            have hki : k < i := by
              by_contra hle; push Not at hle
              exact hnimg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
                rfl⟩)
            rw [hx_zero_above k i hki, map_zero]
          · simp [φ, hex]) (fun _ _ ↦ rfl)).symm
    rw [hsum_eq, Finset.sum_image (fun a _ b _ hab ↦ hm_sm.injective hab)]
    simp_rw [hφ_m]
    rw [Finset.sum_range_succ, hcoeff_eq k, div_mul_cancel₀ _ (hval_ne k), add_sub_cancel]
  have hbdd : IsBounded (ψ '' S) := (NormedSpace.isVonNBounded_iff ℝ).mp (hS.image ψ)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hle : ‖ψ (x k)‖ ≤ C := hC (ψ (x k)) (mem_image_of_mem ψ (hxS k))
  rw [hψ_eval k, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hle
  linarith

/-- The $(m, j)$-th Köthe generator $e_{0, m} + e_{m, j} \in \bigoplus_{n \in \mathbb{N}}
\mathbb{R}^{\mathbb{N}}$. -/
noncomputable def kotheGen (m j : ℕ) : KotheDirectSum.{u} :=
  kotheSingle.{u} 0 (Pi.single m (1 : ℝ)) + kotheSingle.{u} m (Pi.single j (1 : ℝ))

/-- Definitional unfolding of `kotheGen`. -/
lemma kotheGen_def (m j : ℕ) :
    kotheGen.{u} m j =
      kotheSingle.{u} 0 (Pi.single m (1 : ℝ)) + kotheSingle.{u} m (Pi.single j (1 : ℝ)) := by
  rfl

/-- The Köthe subspace $A \subseteq \bigoplus_{m \in \mathbb{N}} \mathbb{R}^{\mathbb{N}}$ spanned
by the generators $e_{0, m} + e_{m, j}$ for $m \ge 1$ and $j \in \mathbb{N}$. -/
noncomputable def kotheSubspace : Submodule ℝ KotheDirectSum.{u} :=
  Submodule.span ℝ (Set.range fun p : ℕ × ℕ ↦ kotheGen.{u} (p.1 + 1) p.2)

/-- Definitional unfolding of `kotheSubspace`. -/
lemma kotheSubspace_def :
    kotheSubspace.{u} =
      Submodule.span ℝ (Set.range fun p : ℕ × ℕ ↦ kotheGen.{u} (p.1 + 1) p.2) := by rfl

/-- Every generator `kotheGen m j` with $1 \le m$ belongs to `kotheSubspace`. -/
lemma kotheGen_mem_kotheSubspace {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    kotheGen.{u} m j ∈ kotheSubspace.{u} := by
  refine Submodule.subset_span ⟨(m - 1, j), ?_⟩
  simp [Nat.sub_add_cancel hm]

private lemma kotheSubspace_invariant {x : KotheDirectSum.{u}} (hx : x ∈ kotheSubspace.{u}) :
    KotheDirectSum.toFinsupp x 0 0 = 0 ∧
      (∀ m, (Function.support (KotheDirectSum.toFinsupp x m)).Finite) ∧
      (∀ m, 1 ≤ m → KotheDirectSum.toFinsupp x 0 m = ∑' j, KotheDirectSum.toFinsupp x m j) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨m₀, j₀⟩, rfl⟩
    have hm₀ : m₀ + 1 ≠ 0 := Nat.succ_ne_zero m₀
    have hgen : KotheDirectSum.toFinsupp (kotheGen.{u} (m₀ + 1) j₀) =
        Finsupp.single 0 (Pi.single (m₀ + 1) (1 : ℝ)) +
        Finsupp.single (m₀ + 1) (Pi.single j₀ (1 : ℝ)) := by
      simp [kotheGen]
    refine ⟨?_, ?_, ?_⟩
    · rw [hgen]; simp [Finsupp.single_eq_of_ne hm₀.symm]
    · intro m
      rw [hgen]
      refine ((Set.finite_singleton (m₀ + 1)).union (Set.finite_singleton j₀)).subset fun i hi ↦ ?_
      simp only [Function.mem_support, FunLike.coe_add, Pi.add_apply] at hi
      by_cases hm : m = 0
      · subst hm
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hm₀.symm, Pi.zero_apply,
          add_zero] at hi
        left; by_contra hne; exact hi (Pi.single_eq_of_ne hne _)
      · by_cases hm2 : m = m₀ + 1
        · subst hm2
          simp only [Finsupp.single_eq_of_ne hm, Finsupp.single_eq_same, Pi.zero_apply,
            zero_add] at hi
          right; by_contra hne; exact hi (Pi.single_eq_of_ne hne _)
        · simp [Finsupp.single_eq_of_ne hm, Finsupp.single_eq_of_ne hm2] at hi
    · intro m hm
      rw [hgen]
      have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hm₀.symm, Finsupp.single_eq_of_ne hm_ne, Pi.zero_apply,
        add_zero, zero_add]
      by_cases hmeq : m = m₀ + 1
      · subst hmeq
        simp only [Pi.single_eq_same, Finsupp.single_eq_same]
        rw [tsum_eq_single j₀ (fun j hj ↦ Pi.single_eq_of_ne hj _), Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hmeq, Finsupp.single_eq_of_ne hmeq]
  · refine ⟨by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  · intro x y _ _ ⟨hx0, hxfin, hxsum⟩ ⟨hy0, hyfin, hysum⟩
    refine ⟨by simp [hx0, hy0], fun m ↦ ((hxfin m).union (hyfin m)).subset fun i hi ↦ ?_,
      fun m hm ↦ ?_⟩
    · simp only [Function.mem_support, map_add, FunLike.coe_add, Pi.add_apply] at hi
      by_contra hmem
      simp only [mem_union, Function.mem_support, not_or, not_not] at hmem
      exact hi (by simp [hmem.1, hmem.2])
    · have hxs : Summable (KotheDirectSum.toFinsupp x m) :=
        summable_of_ne_finset_zero (s := (hxfin m).toFinset) fun j hj ↦
          notMem_support.mp fun h ↦ hj ((hxfin m).mem_toFinset.mpr h)
      have hys : Summable (KotheDirectSum.toFinsupp y m) :=
        summable_of_ne_finset_zero (s := (hyfin m).toFinset) fun j hj ↦
          notMem_support.mp fun h ↦ hj ((hyfin m).mem_toFinset.mpr h)
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      rw [hxs.tsum_add hys, hxsum m hm, hysum m hm]
  · intro c x _ ⟨hx0, hxfin, hxsum⟩
    refine ⟨by simp [hx0], fun m ↦ (hxfin m).subset fun i hi ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [Function.mem_support, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_ne_zero_iff] at hi ⊢
      exact hi.2
    · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [tsum_mul_left, hxsum m hm]

/-- The bornivorous discontinuous linear functional $\varphi \colon A \to \mathbb{R}$ sending
$x \in A$ to $\sum_{m=0}^{\infty} x_0(m)$. -/
noncomputable def kotheFunc : kotheSubspace.{u} →ₗ[ℝ] ℝ where
  toFun x := ∑' m, KotheDirectSum.toFinsupp x.val 0 m
  map_add' x y := by
    classical
    have hxf := (kotheSubspace_invariant x.property).2.1 0
    have hyf := (kotheSubspace_invariant y.property).2.1 0
    have hxs : Summable (KotheDirectSum.toFinsupp x.val 0) :=
      summable_of_ne_finset_zero (s := hxf.toFinset) fun m hm ↦
        notMem_support.mp fun h ↦ hm (hxf.mem_toFinset.mpr h)
    have hys : Summable (KotheDirectSum.toFinsupp y.val 0) :=
      summable_of_ne_finset_zero (s := hyf.toFinset) fun m hm ↦
        notMem_support.mp fun h ↦ hm (hyf.mem_toFinset.mpr h)
    simpa [map_add] using hxs.tsum_add hys
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul, SetLike.val_smul, map_smul, FunLike.coe_smul,
      Pi.smul_apply]
    exact tsum_mul_left

/-- Definitional unfolding of `kotheFunc`. -/
lemma kotheFunc_def (x : kotheSubspace.{u}) :
    kotheFunc x = ∑' m, KotheDirectSum.toFinsupp x.val 0 m := by rfl

@[simp, grind =]
lemma kotheFunc_apply (x : kotheSubspace.{u}) :
    kotheFunc x = ∑' m, KotheDirectSum.toFinsupp x.val 0 m := by rfl

/-- The functional `kotheFunc` evaluates to $1$ on every generator `kotheGen m j` with
$1 \le m$. -/
lemma kotheFunc_kotheGen {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    kotheFunc ⟨kotheGen.{u} m j, kotheGen_mem_kotheSubspace hm j⟩ = 1 := by
  classical
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [kotheFunc_apply]
  have heq : KotheDirectSum.toFinsupp (kotheGen.{u} m j) 0 = Pi.single m (1 : ℝ) := by
    simp [kotheGen, Finsupp.single_eq_of_ne hm0.symm]
  rw [heq, tsum_eq_single m (fun r hr ↦ Pi.single_eq_of_ne hr _), Pi.single_eq_same]

/-- `kotheFunc` is continuous on `Bornologify kotheSubspace`, because every von Neumann bounded
subset of `kotheSubspace` has uniformly bounded support in `KotheDirectSum`. -/
noncomputable def kotheFuncCLM : Bornologify kotheSubspace.{u} →L[ℝ] ℝ where
  toLinearMap := kotheFunc.comp (toBornologify kotheSubspace.{u}).symm.toLinearMap
  cont := by
    refine BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex
      (kotheFunc.comp (toBornologify kotheSubspace.{u}).symm.toLinearMap) fun S hS ↦ ?_
    let S₀ : Set kotheSubspace.{u} := (toBornologify kotheSubspace.{u}).symm '' S
    have hS₀ : IsVonNBounded ℝ S₀ := by
      rw [← isVonNBounded_bornologify_iff S₀]
      simpa [S₀, image_image] using hS
    have hS_B : IsVonNBounded ℝ (kotheSubspace.{u}.subtypeL '' S₀) :=
      hS₀.image kotheSubspace.{u}.subtypeL
    obtain ⟨M, hM⟩ := KotheDirectSum.exists_support_bound_of_isVonNBounded hS_B
    let ψM : KotheDirectSum.{u} →L[ℝ] ℝ := ∑ m ∈ Finset.range M, kotheEvalZeroCLM m
    have hagree : ∀ x ∈ S₀, kotheFunc x = ψM x.val := fun x hx ↦ by
      have hxM : ∀ m ≥ M, KotheDirectSum.toFinsupp x.val m = 0 :=
        hM x.val (mem_image_of_mem kotheSubspace.{u}.subtypeL hx)
      have hinv := kotheSubspace_invariant x.property
      have hzero : ∀ m ∉ Finset.range M, KotheDirectSum.toFinsupp x.val 0 m = 0 := fun m hm ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact hinv.1
        · rw [hinv.2.2 m hpos, hxM m (not_lt.mp (by simpa using hm))]; simp
      rw [kotheFunc_apply, tsum_eq_sum hzero]
      simp only [ψM, FunLike.coe_sum, Finset.sum_apply, kotheEvalZeroCLM_apply]
    have himg : (kotheFunc.comp (toBornologify kotheSubspace.{u}).symm.toLinearMap) '' S =
        ψM '' (kotheSubspace.{u}.subtypeL '' S₀) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨((toBornologify kotheSubspace.{u}).symm x).val,
          ⟨(toBornologify kotheSubspace.{u}).symm x, ⟨x, hx, rfl⟩, rfl⟩,
          (hagree _ ⟨x, hx, rfl⟩).symm⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, hagree _ ⟨x, hx, rfl⟩⟩
    rw [himg]
    exact hS_B.image ψM

/-- Definitional unfolding of `kotheFuncCLM`. -/
lemma kotheFuncCLM_def :
    kotheFuncCLM.{u}.toLinearMap =
      kotheFunc.comp (toBornologify kotheSubspace.{u}).symm.toLinearMap := by rfl

@[simp, grind =]
lemma kotheFuncCLM_apply (x : Bornologify kotheSubspace.{u}) :
    kotheFuncCLM x = kotheFunc ((toBornologify kotheSubspace.{u}).symm x) := by rfl

/-- **Convex-neighborhood hitting lemma**: every convex $0$-neighborhood in `KotheDirectSum`
contains some generator `kotheGen m j` with $1 \le m$. -/
theorem KotheDirectSum.exists_kotheGen_mem_of_convex_nhds {W : Set KotheDirectSum.{u}}
    (hW_nhds : W ∈ 𝓝 (0 : KotheDirectSum.{u})) (hW_conv : Convex ℝ W) :
    ∃ m ≥ 1, ∃ j : ℕ, kotheGen.{u} m j ∈ W := by
  classical
  have hcont_two : ∀ r : ℕ, Continuous (fun v : ℕ → ℝ ↦ (2 : ℝ) • kotheSingle.{u} r v) :=
    fun r ↦ (continuous_const_smul (2 : ℝ)).comp
      (TauCeti.FinalLocallyConvexTopology.continuous kotheSingle.{u} r)
  have hpre0 : (fun v : ℕ → ℝ ↦ (2 : ℝ) • kotheSingle.{u} 0 v) ⁻¹' W ∈ 𝓝 (0 : ℕ → ℝ) :=
    (hcont_two 0).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
  rw [nhds_pi, Filter.mem_pi] at hpre0
  obtain ⟨I, hI_fin, t, ht, hIt⟩ := hpre0
  let m : ℕ := hI_fin.toFinset.sup id + 1
  have hm_ge : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hv₀ : (2 : ℝ) • kotheSingle.{u} 0 (Pi.single m (1 : ℝ)) ∈ W := hIt fun i hi ↦ by
    have him : i ≠ m := fun h ↦ by
      have hle : i ≤ hI_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hi)
      omega
    rw [Pi.single_eq_of_ne him]; exact mem_of_mem_nhds (ht i)
  have hprem : (fun v : ℕ → ℝ ↦ (2 : ℝ) • kotheSingle.{u} m v) ⁻¹' W ∈ 𝓝 (0 : ℕ → ℝ) :=
    (hcont_two m).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
  rw [nhds_pi, Filter.mem_pi] at hprem
  obtain ⟨J, hJ_fin, u, hu, hJu⟩ := hprem
  let j : ℕ := hJ_fin.toFinset.sup id + 1
  have hw₀ : (2 : ℝ) • kotheSingle.{u} m (Pi.single j (1 : ℝ)) ∈ W := hJu fun i hi ↦ by
    have hij : i ≠ j := fun h ↦ by
      have hle : i ≤ hJ_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hJ_fin.mem_toFinset.mpr hi)
      omega
    rw [Pi.single_eq_of_ne hij]; exact mem_of_mem_nhds (hu i)
  refine ⟨m, hm_ge, j, ?_⟩
  have hmid := hW_conv hv₀ hw₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa [kotheGen, smul_smul] using hmid

end KotheCounterexample

/-- **Failure of pushout stability of kernels in $\mathbf{BOR}$**: there exists a pushout square
in `CategoryTheory.BornLCSCat.{u}` whose top morphism is a normal monomorphism (`NormalMono`)
while its bottom pushout morphism is not a normal monomorphism. In particular, $\mathbf{BOR}$ is
not right quasi-abelian. -/
theorem exists_isPushout_normalMono_not_normalMono_bornLCSCat :
    ∃ (A B C D : BornLCSCat.{u}) (i : A ⟶ B) (q : A ⟶ C) (qB : B ⟶ D) (j : C ⟶ D),
      IsPushout i q qB j ∧ Nonempty (NormalMono i) ∧ ¬ Nonempty (NormalMono j) := by
  let A : BornLCSCat.{u} := BornLCSCat.of (Bornologify kotheSubspace.{u})
  let B : BornLCSCat.{u} := kotheDirectSumObj.{u}
  let i : A ⟶ B :=
    ofHom (kotheSubspace.{u}.subtypeL.comp (Bornologify.toOriginal kotheSubspace.{u}))
  let M : Submodule ℝ (Bornologify kotheSubspace.{u}) := LinearMap.ker kotheFuncCLM.{u}.toLinearMap
  let C : BornLCSCat.{u} := BornLCSCat.quotient M
  let q : A ⟶ C := ofHom M.mkQL
  let MB : Submodule ℝ KotheDirectSum.{u} := M.map i.hom.toLinearMap
  let D : BornLCSCat.{u} := BornLCSCat.quotient MB
  let qB : B ⟶ D := ofHom MB.mkQL
  have hM_le : M ≤ LinearMap.ker (MB.mkQL.comp i.hom).toLinearMap := fun x hx ↦
    (Submodule.Quotient.mk_eq_zero MB).mpr ⟨x, hx, rfl⟩
  let j : C ⟶ D := ofHom (M.liftQL (MB.mkQL.comp i.hom) hM_le)
  have hcomm : i ≫ qB = q ≫ j := hom_ext fun _ ↦ rfl
  have hpo : IsPushout i q qB j := by
    refine IsPushout.of_isColimit (Limits.PushoutCocone.IsColimit.mk hcomm ?_ ?_ ?_ ?_)
    · intro s
      have hMB_le : MB ≤ LinearMap.ker s.inl.hom.toLinearMap := by
        rintro _ ⟨x, hxM, rfl⟩
        have hcond : s.inl (i x) = s.inr (q x) := DFunLike.congr_fun s.condition x
        have hqx : q x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hxM
        change s.inl (i x) = 0
        rw [hcond, hqx, map_zero_apply]
      exact ofHom (MB.liftQL s.inl.hom hMB_le)
    · intro _; exact hom_ext fun _ ↦ rfl
    · intro s
      refine hom_ext fun c ↦ ?_
      obtain ⟨a, rfl⟩ := M.mkQ_surjective c
      exact DFunLike.congr_fun s.condition a
    · intro _ _ h₁ _
      refine hom_ext fun d ↦ ?_
      obtain ⟨b, rfl⟩ := MB.mkQ_surjective d
      exact DFunLike.congr_fun h₁ b
  have hi_norm : Nonempty (NormalMono i) :=
    ⟨normalMonoBornologifySubtype (X := kotheDirectSumObj.{u}) kotheSubspace.{u}⟩
  refine ⟨A, B, C, D, i, q, qB, j, hpo, hi_norm, fun hj_norm ↦ ?_⟩
  let a : Bornologify kotheSubspace.{u} :=
    toBornologify kotheSubspace.{u} ⟨kotheGen.{u} 1 0, kotheGen_mem_kotheSubspace le_rfl 0⟩
  have ha_val : kotheFuncCLM a = 1 := kotheFunc_kotheGen.{u} le_rfl 0
  let S : Set C := Set.range fun n : ℕ ↦ (n : ℝ) • q a
  have hS_not_bdd : ¬ IsVonNBounded ℝ S := by
    intro hS_bdd
    let φC : C →L[ℝ] ℝ := M.liftQL kotheFuncCLM.{u} le_rfl
    have hbdd : IsBounded (φC '' S) := (NormedSpace.isVonNBounded_iff ℝ).mp (hS_bdd.image φC)
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hle : ‖φC ((n : ℝ) • q a)‖ ≤ R := hR _ (mem_image_of_mem φC ⟨n, rfl⟩)
    have hval : φC ((n : ℝ) • q a) = (n : ℝ) := by
      rw [map_smul, smul_eq_mul]; change (n : ℝ) * kotheFuncCLM a = (n : ℝ); rw [ha_val, mul_one]
    rw [hval, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    linarith
  have hjS_subset : ∀ U ∈ 𝓝 (0 : D), j '' S ⊆ U := by
    rintro U hU _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hj_eq : j ((n : ℝ) • q a) = qB ((n : ℝ) • i a) := by
      rw [map_smul_apply, map_smul_apply]
      have hqa : j (q a) = qB (i a) := (DFunLike.congr_fun hcomm a).symm
      rw [hqa]
    rw [hj_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using mem_of_mem_nhds hU
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hpre : qB ⁻¹' U ∈ 𝓝 (0 : KotheDirectSum.{u}) := by
        have h0 : qB.hom (0 : KotheDirectSum.{u}) = (0 : D) := map_zero qB.hom
        exact qB.hom.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)
      obtain ⟨W, hW_nhds, hW_conv, hWU⟩ :=
        (locallyConvexSpace_iff_exists_convex_subset ℝ KotheDirectSum.{u}).mp inferInstance 0 _ hpre
      obtain ⟨m, hm, j', w, hwW, hwu⟩ :=
        KotheDirectSum.exists_kotheGen_mem_of_convex_nhds
          ((set_smul_mem_nhds_zero_iff (inv_ne_zero hn_ne)).mpr hW_nhds) (hW_conv.smul (n : ℝ)⁻¹)
      let u : Bornologify kotheSubspace.{u} :=
        toBornologify kotheSubspace.{u} ⟨kotheGen.{u} m j', kotheGen_mem_kotheSubspace hm j'⟩
      have hnu : (n : ℝ) • i u = w := by
        change (n : ℝ) • kotheGen.{u} m j' = w
        rw [← hwu, smul_inv_smul₀ hn_ne]
      have hdiff_M : (n : ℝ) • a - (n : ℝ) • u ∈ M := by
        change kotheFuncCLM ((n : ℝ) • a - (n : ℝ) • u) = 0
        rw [map_sub, map_smul, map_smul, ha_val, kotheFuncCLM_apply]
        change (n : ℝ) • (1 : ℝ) - (n : ℝ) • kotheFunc ⟨kotheGen.{u} m j', _⟩ = 0
        rw [kotheFunc_kotheGen hm j', sub_self]
      have hdiff_MB : (n : ℝ) • i a - (n : ℝ) • i u ∈ MB := by
        refine ⟨(n : ℝ) • a - (n : ℝ) • u, hdiff_M, ?_⟩
        change i ((n : ℝ) • a - (n : ℝ) • u) = (n : ℝ) • i a - (n : ℝ) • i u
        rw [map_sub_apply, map_smul_apply, map_smul_apply]
      have hqB_eq : qB ((n : ℝ) • i a) = qB ((n : ℝ) • i u) := by
        rw [← sub_eq_zero, ← map_sub_apply]
        exact (Submodule.Quotient.mk_eq_zero MB).mpr hdiff_MB
      rw [hqB_eq, hnu]
      exact hWU hwW
  have hjS_bdd : IsVonNBounded ℝ (j '' S) := fun V hV ↦ by
    refine Absorbs.of_norm ⟨1, fun c hc ↦ ?_⟩
    exact hjS_subset (c • V)
      ((set_smul_mem_nhds_zero_iff (norm_pos_iff.mp (lt_of_lt_of_le one_pos hc))).mpr hV)
  exact hS_not_bdd (isVonNBounded_of_normalMono_image hj_norm S hjS_bdd)

end BornLCSCat

end CategoryTheory
