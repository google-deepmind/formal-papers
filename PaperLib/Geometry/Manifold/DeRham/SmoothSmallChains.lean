/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.SmoothSingular.Subdivision
import TauCeti.AlgebraicTopology.Singular.Basic
import all TauCeti.Geometry.Manifold.ContMDiff.OnSubset

/-!
# Smooth Singular Small-Chain Theorem and Smooth Mayer–Vietoris

This module establishes functoriality, diffeomorphism invariance, empty-manifold invariance, the
smooth small-chain homotopy equivalence, and the smooth Mayer–Vietoris pushout square and connecting
morphisms for smooth singular homology and cohomology on manifolds (possibly with boundary or
corners).

## Main declarations

* `Manifold.DeRham.smoothSingularSubcomplexIsoOfDiffeomorph`: `C^∞` diffeomorphisms induce
  isomorphisms of smooth singular subcomplexes, preserving comparison maps with singular homology
  and cohomology.
* `Manifold.DeRham.isIso_smoothSingularSubcomplex_ι_of_isEmpty`: on an empty manifold, the
  inclusion of smooth singular simplices into singular simplices is an isomorphism.
* `Manifold.DeRham.smoothSmallSingularSubcomplex`: smooth singular simplices subordinate to a
  family of subsets, together with its `SSet.Subcomplex.IsAffineStable` instance.
* `Manifold.DeRham.smoothSmallSingularChainHomotopyEquiv`,
  `Manifold.DeRham.smoothSmallSingularHomologyIso`,
  `Manifold.DeRham.smoothSmallSingularCohomologyIso`: for an open cover, the inclusion of smooth
  small chains is a chain homotopy equivalence, inducing natural homology and cohomology
  isomorphisms.
* `Manifold.DeRham.mem_range_smoothSingularSubcomplexMap_subtypeVal_iff` and
  `Manifold.DeRham.isPushout_smoothSingularSubcomplex_inter_small`: characterization of smooth
  simplices landing in an open subset and the resulting smooth Mayer–Vietoris pushout square
  compatible with `TopCat.isPushout_toSSet_inter_smallSingularSubcomplex`.

## Formalization notes

None.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Convexity Set Topology TopologicalSpace Simplicial Opposite
open scoped Manifold ContDiff

universe w v u

namespace Manifold.DeRham

open TauCeti

section FunctorialityAndEmpty

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- A `C^∞` diffeomorphism `e : M ≃ₘ⟮I, J⟯ N` induces an isomorphism between the smooth singular
subcomplexes of `M` and `N`. -/
def smoothSingularSubcomplexIsoOfDiffeomorph {M N : Type w} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N) :
    (smoothSingularSubcomplex I M : SSet.{w}) ≅ (smoothSingularSubcomplex J N : SSet.{w}) where
  hom := smoothSingularSubcomplexMap e e.contMDiff
  inv := smoothSingularSubcomplexMap e.symm e.symm.contMDiff
  hom_inv_id := by
    rw [← smoothSingularSubcomplexMap_comp]
    convert smoothSingularSubcomplexMap_id (I := I) (M := M)
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    rw [← smoothSingularSubcomplexMap_comp]
    convert smoothSingularSubcomplexMap_id (I := J) (M := N)
    ext y
    exact e.apply_symm_apply y

@[simp]
lemma smoothSingularSubcomplexIsoOfDiffeomorph_hom {M N : Type w} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N) :
    (smoothSingularSubcomplexIsoOfDiffeomorph e).hom =
      smoothSingularSubcomplexMap e e.contMDiff := by
  simp [smoothSingularSubcomplexIsoOfDiffeomorph]

@[simp]
lemma smoothSingularSubcomplexIsoOfDiffeomorph_inv {M N : Type w} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N) :
    (smoothSingularSubcomplexIsoOfDiffeomorph e).inv =
      smoothSingularSubcomplexMap e.symm e.symm.contMDiff := by
  simp [smoothSingularSubcomplexIsoOfDiffeomorph]

@[reassoc]
lemma smoothSingularSubcomplexIsoOfDiffeomorph_hom_ι {M N : Type w} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N) :
    (smoothSingularSubcomplexIsoOfDiffeomorph e).hom ≫ (smoothSingularSubcomplex J N).ι =
      (smoothSingularSubcomplex I M).ι ≫
        TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N)
          e.toHomeomorph).hom := by
  exact smoothSingularSubcomplexMap_ι e.contMDiff

/-- Quasi-isomorphism of the smooth-to-singular chain map is invariant under `C^∞`
diffeomorphisms. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N)
    (hN : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  have hsq :
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R ≫
          SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom) R =
        SSet.chainComplexMap (smoothSingularSubcomplexIsoOfDiffeomorph e).hom R ≫
          SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R := by
    simp only [← Functor.map_comp, smoothSingularSubcomplexIsoOfDiffeomorph_hom_ι]
  have : IsIso (SSet.chainComplexMap (smoothSingularSubcomplexIsoOfDiffeomorph e).hom R) :=
    ((SSet.chainComplexFunctor.{w} C).obj R).map_isIso _
  have : IsIso (SSet.chainComplexMap
      (TopCat.toSSet.map
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom) R) :=
    ((SSet.chainComplexFunctor.{w} C).obj R).map_isIso _
  have : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplexIsoOfDiffeomorph e).hom R ≫
      SSet.chainComplexMap (smoothSingularSubcomplex J N).ι R) :=
    quasiIso_comp _ _
  rw [← hsq] at this
  exact quasiIso_of_comp_right (φ := SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)
    (φ' := SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom) R)

/-- Quasi-isomorphism of the singular-to-smooth cochain map is invariant under `C^∞`
diffeomorphisms. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (N_coeff : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (e : M ≃ₘ⟮I, J⟯ N)
    (hN : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex J N).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex I M).ι) := by
  have hsq :
      SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
          (TopCat.toSSet.map
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom) ≫
          SSet.cochainComplexMap (smoothSingularSubcomplex I M).ι =
        SSet.cochainComplexMap (smoothSingularSubcomplex J N).ι ≫
          SSet.cochainComplexMap (smoothSingularSubcomplexIsoOfDiffeomorph e).hom := by
    simp only [← SSet.cochainComplexMap_comp, smoothSingularSubcomplexIsoOfDiffeomorph_hom_ι]
  have : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplexIsoOfDiffeomorph e).hom) :=
    (TauCeti.ChainComplex.linearYonedaFunctor k N_coeff).map_isIso _
  have : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (TopCat.toSSet.map
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom)) :=
    (TauCeti.ChainComplex.linearYonedaFunctor k N_coeff).map_isIso _
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex J N).ι ≫
      SSet.cochainComplexMap (smoothSingularSubcomplexIsoOfDiffeomorph e).hom) :=
    quasiIso_comp _ _
  rw [← hsq] at this
  exact quasiIso_of_comp_left
    (φ := SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (TopCat.toSSet.map
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e.toHomeomorph).hom))
    (φ' := SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex I M).ι)

/-- On an empty manifold, the inclusion of smooth singular simplices into singular simplices is an
isomorphism of simplicial sets. -/
theorem isIso_smoothSingularSubcomplex_ι_of_isEmpty (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsEmpty M] :
    IsIso (smoothSingularSubcomplex I M).ι := by
  have hEmpty : ∀ k : SimplexCategoryᵒᵖ,
      IsEmpty ((TopCat.toSSet.obj (TopCat.of M)).obj k) := fun k ↦
    ⟨fun σ ↦ isEmptyElim (((TopCat.of M).toSSetObjEquiv k σ) (StdSimplex.single 0))⟩
  have hApp : ∀ k : SimplexCategoryᵒᵖ,
      IsIso ((smoothSingularSubcomplex I M).ι.app k) := fun k ↦ by
    have : IsEmpty ((TopCat.toSSet.obj (TopCat.of M)).obj k) := hEmpty k
    have : IsEmpty (((smoothSingularSubcomplex I M : SSet.{w})).obj k) :=
      ⟨fun σ ↦ IsEmpty.false σ.val⟩
    rw [isIso_iff_bijective]
    exact ⟨Function.injective_of_subsingleton _, fun y ↦ isEmptyElim y⟩
  exact NatIso.isIso_of_isIso_app _

/-- On an empty manifold, the smooth-to-singular chain map is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  have := isIso_smoothSingularSubcomplex_ι_of_isEmpty I M
  have : IsIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) :=
    ((SSet.chainComplexFunctor.{w} C).obj R).map_isIso _
  infer_instance

/-- On an empty manifold, the singular-to-smooth cochain map is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (N_coeff : C)
    (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex I M).ι) := by
  have := isIso_smoothSingularSubcomplex_ι_of_isEmpty I M
  have : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSingularSubcomplex I M).ι) :=
    (TauCeti.ChainComplex.linearYonedaFunctor k N_coeff).map_isIso _
  infer_instance

end FunctorialityAndEmpty

/-! ### Smooth simplices subordinate to a cover and the smooth small-chain theorem -/

section SmoothSmallChains

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M] [ChartedSpace H M]

/-- The subcomplex of smooth singular simplices of `M` whose image is contained in one member of
the family `U`. -/
@[expose] def smoothSmallSingularSubcomplex {ι : Type*} (U : ι → Set M) :
    (TopCat.toSSet.obj (TopCat.of M)).Subcomplex :=
  smoothSingularSubcomplex I M ⊓ (TopCat.of M).smallSingularSubcomplex U

variable {I M}

@[simp]
lemma mem_smoothSmallSingularSubcomplex_iff {ι : Type*} (U : ι → Set M)
    {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of M)).obj n) :
    σ ∈ (smoothSmallSingularSubcomplex I M U).obj n ↔
      σ ∈ (smoothSingularSubcomplex I M).obj n ∧
        σ ∈ ((TopCat.of M).smallSingularSubcomplex U).obj n :=
  Iff.rfl

instance instIsAffineStableSmoothSmallSingularSubcomplex {ι : Type*} (U : ι → Set M) :
    (smoothSmallSingularSubcomplex I M U).IsAffineStable where
  comp_affineMapMk_mem hσ v :=
    ⟨SSet.Subcomplex.IsAffineStable.comp_affineMapMk_mem hσ.1 v,
      SSet.Subcomplex.IsAffineStable.comp_affineMapMk_mem hσ.2 v⟩

/-- The canonical inclusion of `U`-small smooth simplices into all smooth simplices of `M`. -/
abbrev smoothSmallSingularSubcomplexι {ι : Type*} (U : ι → Set M) :
    (smoothSmallSingularSubcomplex I M U : SSet.{w}) ⟶
      (smoothSingularSubcomplex I M : SSet.{w}) :=
  SSet.Subcomplex.homOfLE
    (inf_le_left : smoothSmallSingularSubcomplex I M U ≤ smoothSingularSubcomplex I M)

/-- The canonical inclusion of `U`-small smooth simplices into `U`-small singular simplices of
`M`. -/
abbrev smoothSmallSingularToSmallSingular {ι : Type*} (U : ι → Set M) :
    (smoothSmallSingularSubcomplex I M U : SSet.{w}) ⟶
      ((TopCat.of M).smallSingularSubcomplex U : SSet.{w}) :=
  SSet.Subcomplex.homOfLE
    (inf_le_right : smoothSmallSingularSubcomplex I M U ≤ (TopCat.of M).smallSingularSubcomplex U)

/-- A map of manifolds carrying each member of `U` into a member of `V` restricts to a map of
smooth small singular subcomplexes. -/
def smoothSmallSingularSubcomplexMap {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type w} [TopologicalSpace N]
    [ChartedSpace H' N] {ι κ : Type*} (U : ι → Set M) (V : κ → Set N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (r : ι → κ) (hUV : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (smoothSmallSingularSubcomplex I M U : SSet.{w}) ⟶
      (smoothSmallSingularSubcomplex J N V : SSet.{w}) :=
  SSet.Subcomplex.lift
    ((smoothSmallSingularSubcomplex I M U).ι ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) (by
        rintro n _ ⟨σ, rfl⟩
        refine ⟨smoothSingularSubcomplex_le_preimage hf n σ.property.1, ?_⟩
        rw [TopCat.mem_smallSingularSubcomplex_iff]
        have hmem := (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of M) U σ.val).mp σ.property.2
        obtain ⟨i, hi⟩ := hmem
        refine ⟨r i, ?_⟩
        rintro _ ⟨z, rfl⟩
        have hz : ((TopCat.of M).toSSetObjEquiv n σ.val) z ∈ U i := hi ⟨z, rfl⟩
        exact hUV i (by
          change ((TopCat.of M).toSSetObjEquiv n σ.val) z ∈ U i
          exact hz))

@[reassoc (attr := simp)]
lemma smoothSmallSingularSubcomplexMap_homOfLE {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type w}
    [TopologicalSpace N] [ChartedSpace H' N] {ι κ : Type*} (U : ι → Set M) (V : κ → Set N)
    (f : M → N) (hf : ContMDiff I J ∞ f) (r : ι → κ) (hUV : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    smoothSmallSingularSubcomplexMap U V f hf r hUV ≫ smoothSmallSingularSubcomplexι V =
      smoothSmallSingularSubcomplexι U ≫ smoothSingularSubcomplexMap f hf := by
  rw [← cancel_mono (smoothSingularSubcomplex J N).ι, Category.assoc, Category.assoc]
  have h1 : smoothSmallSingularSubcomplexι (I := J) (M := N) V ≫ (smoothSingularSubcomplex J N).ι =
      (smoothSmallSingularSubcomplex J N V).ι :=
    SSet.Subcomplex.homOfLE_ι _
  have h2 : smoothSmallSingularSubcomplexι (I := I) (M := M) U ≫ (smoothSingularSubcomplex I M).ι =
      (smoothSmallSingularSubcomplex I M U).ι :=
    SSet.Subcomplex.homOfLE_ι _
  rw [h1, smoothSingularSubcomplexMap_ι, ← Category.assoc, h2]
  exact SSet.Subcomplex.lift_ι _ _

section SmallChainEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {ι : Type*} (U : ι → Set M)

local instance instMonoChainComplexMapSmoothSingular (n : ℕ) :
    Mono ((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map
    ((smoothSingularSubcomplex I M).ι.app (op ⦋n⦌))))

local instance instMonoChainComplexMapSmoothSmallSingular (n : ℕ) :
    Mono ((SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n) :=
  have : Mono (smoothSmallSingularSubcomplexι (I := I) (M := M) U) :=
    SSet.Subcomplex.mono_homOfLE _
  have : Mono ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋n⦌)) :=
    inferInstance
  let : IsSplitMono ((SSet.chainComplexMap
      (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n) :=
    TauCeti.isSplitMono_sigmaMap' (fun _ ↦ R)
      ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋n⦌))
      ((CategoryTheory.mono_iff_injective _).mp inferInstance)
  inferInstance

/-- The subgroup of smooth `n`-chains factoring through `U`-small smooth chains. -/
def smoothSmallSingularChains (n : ℕ) :
    AddSubgroup (R ⟶ ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n) :=
  (Preadditive.rightComp R
    ((SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n)).range

variable {R U}

lemma mem_smoothSmallSingularChains_iff {n : ℕ}
    (f : R ⟶ ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n) :
    f ∈ smoothSmallSingularChains R U n ↔
      ∃ g : R ⟶ ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X n,
        g ≫ (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f n = f :=
  AddMonoidHom.mem_range

lemma ιChainComplex_mem_smoothSmallSingularChains {n : ℕ}
    (σ : (smoothSmallSingularSubcomplex I M U : SSet.{w}) _⦋n⦌) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex ⟨σ.val, σ.property.1⟩ ∈
      smoothSmallSingularChains R U n :=
  (mem_smoothSmallSingularChains_iff _).2
    ⟨(smoothSmallSingularSubcomplex I M U : SSet.{w}).ιChainComplex σ, by
      rw [SSet.ι_chainComplexMap_f]
      rfl⟩

private lemma subcomplexPrismX_smoothSmall_comm (n : ℕ) :
    (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n ≫
        subcomplexPrismX R (smoothSingularSubcomplex I M) n =
      subcomplexPrismX R (smoothSmallSingularSubcomplex I M U) n ≫
        (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f
          (n + 1) :=
  subcomplexPrismX_naturality R (smoothSmallSingularSubcomplex I M U)
    (smoothSingularSubcomplex I M) (𝟙 (TopCat.of M))
    (smoothSmallSingularSubcomplexι U)
    (by
      rw [TopCat.toSSet.map_id, Category.comp_id]
      exact SSet.Subcomplex.homOfLE_ι _) n

private lemma subcomplexSubdivisionX_smoothSmall_comm (n : ℕ) :
    (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n ≫
        subcomplexSubdivisionX R (smoothSingularSubcomplex I M) n =
      subcomplexSubdivisionX R (smoothSmallSingularSubcomplex I M U) n ≫
        (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n := by
  have hn := congrArg (fun φ ↦ φ.f n)
    (subcomplexSubdivisionChainMap_naturality R (smoothSmallSingularSubcomplex I M U)
      (smoothSingularSubcomplex I M) (𝟙 (TopCat.of M))
      (smoothSmallSingularSubcomplexι U)
      (by
        rw [TopCat.toSSet.map_id, Category.comp_id]
        exact SSet.Subcomplex.homOfLE_ι _))
  simpa only [HomologicalComplex.comp_f, subcomplexSubdivisionChainMap_f] using hn

lemma smoothSmallSingularChains.comp_subcomplexPrismX {n : ℕ}
    {f : R ⟶ ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n}
    (hf : f ∈ smoothSmallSingularChains R U n) :
    f ≫ subcomplexPrismX R (smoothSingularSubcomplex I M) n ∈
      smoothSmallSingularChains R U (n + 1) := by
  obtain ⟨g, rfl⟩ := (mem_smoothSmallSingularChains_iff _).1 hf
  exact (mem_smoothSmallSingularChains_iff _).2
    ⟨g ≫ subcomplexPrismX R (smoothSmallSingularSubcomplex I M U) n, by
      rw [Category.assoc, ← subcomplexPrismX_smoothSmall_comm, ← Category.assoc]⟩

lemma smoothSmallSingularChains.comp_subcomplexSubdivisionX {n : ℕ}
    {f : R ⟶ ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n}
    (hf : f ∈ smoothSmallSingularChains R U n) :
    f ≫ subcomplexSubdivisionX R (smoothSingularSubcomplex I M) n ∈
      smoothSmallSingularChains R U n := by
  obtain ⟨g, rfl⟩ := (mem_smoothSmallSingularChains_iff _).1 hf
  exact (mem_smoothSmallSingularChains_iff _).2
    ⟨g ≫ subcomplexSubdivisionX R (smoothSmallSingularSubcomplex I M U) n, by
      rw [Category.assoc, ← subcomplexSubdivisionX_smoothSmall_comm, ← Category.assoc]⟩

lemma smoothSmallSingularChains.comp_subcomplexSubdivisionChainMap_pow_of_le {n m m' : ℕ}
    (hm : m ≤ m')
    {f : R ⟶ ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n}
    (hf : f ≫ (CategoryTheory.End.of
        (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ∈
      smoothSmallSingularChains R U n) :
    f ≫ (CategoryTheory.End.of
        (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m').asHom.f n ∈
      smoothSmallSingularChains R U n := by
  induction m', hm using Nat.le_induction with
  | base => exact hf
  | succ m' _ ih =>
    rw [HomologicalComplex.pow_f_succ, subcomplexSubdivisionChainMap_f, ← Category.assoc]
    exact smoothSmallSingularChains.comp_subcomplexSubdivisionX ih

private lemma ι_comp_subcomplexSubdivisionChainMap_pow (m n : ℕ) :
    (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ≫
        (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R).f n =
      (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R).f n ≫
        (End.of (singularSubdivisionChainMap R (TopCat.of M)) ^ m).asHom.f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [HomologicalComplex.pow_f_succ, HomologicalComplex.pow_f_succ,
      subcomplexSubdivisionChainMap_f, singularSubdivisionChainMap_f,
      Category.assoc, subcomplexSubdivisionX_ι, ← Category.assoc, ih, Category.assoc]

private lemma subcomplexChain_eq_smoothSmall_of_small {m k : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋m⦌)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ i, Set.range
      (((TopCat.of M).toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)) ⊆ U i) :
    ∃ f : R ⟶ ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X k,
      f ≫ (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f k =
        AffineChain.subcomplexChain R (smoothSingularSubcomplex I M) σ k c := by
  classical
  have hs : ∀ t : Finset (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))),
      (∀ v ∈ t, ∃ i, Set.range (((TopCat.of M).toSSetObjEquiv _ σ.val).comp
        (StdSimplex.continuousAffineMapMk v)) ⊆ U i) →
      ∃ f : R ⟶ ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f k =
          ∑ v ∈ t, c v • (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex
            ⟨((TopCat.of M).toSSetObjEquiv _).symm
                (((TopCat.of M).toSSetObjEquiv _ σ.val).comp
                  (StdSimplex.continuousAffineMapMk v)),
              SSet.Subcomplex.IsAffineStable.comp_affineMapMk_mem σ.property v⟩ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a t ha ih =>
      obtain ⟨f_t, hf_t⟩ := ih (fun v hv ↦ ht v (Finset.mem_insert_of_mem hv))
      have ha_small : ∃ i, Set.range (((TopCat.of M).toSSetObjEquiv _ σ.val).comp
          (StdSimplex.continuousAffineMapMk a)) ⊆ U i :=
        ht a (Finset.mem_insert_self a t)
      let τa : (smoothSmallSingularSubcomplex I M U : SSet.{w}) _⦋k⦌ :=
        ⟨((TopCat.of M).toSSetObjEquiv _).symm
            (((TopCat.of M).toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk a)),
          SSet.Subcomplex.IsAffineStable.comp_affineMapMk_mem σ.property a, by
            rw [TopCat.mem_smallSingularSubcomplex_iff, Equiv.apply_symm_apply]
            exact ha_small⟩
      refine ⟨c a • (smoothSmallSingularSubcomplex I M U : SSet.{w}).ιChainComplex τa + f_t, ?_⟩
      rw [Preadditive.add_comp, Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, hf_t,
        Finset.sum_insert ha]
      rfl
  obtain ⟨f, hf⟩ := hs c.support hc
  refine ⟨f, hf.trans ?_⟩
  conv_rhs => rw [← c.sum_single, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦
    (AffineChain.subcomplexChain_single R (smoothSingularSubcomplex I M) σ v (c v)).symm

private lemma exists_iterate_smoothSubdivision_factor_small (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {k : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋k⦌) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ f : R ⟶ ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f k =
          (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
            (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ n).asHom.f
              k := by
  obtain ⟨n₀, hn₀⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
    ((TopCat.of M).toSSetObjEquiv _ σ.val) hU hcov k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := subcomplexChain_eq_smoothSmall_of_small (R := R) (U := U) σ
    ((AffineChain.subdivision _ k)^[n] (AffineChain.simplex k))
    (hn₀ n hn (AffineChain.simplex k))
  refine ⟨f, hf.trans ?_⟩
  apply (cancel_mono ((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R).f k)).1
  rw [AffineChain.subcomplexChain_ι, Category.assoc, ι_comp_subcomplexSubdivisionChainMap_pow,
    SSet.ι_chainComplexMap_f_assoc, AffineChain.singularChain_subdivision_iterate,
    AffineChain.singularChain_simplex]
  rfl

variable (R U)

/-- The least number of barycentric subdivisions after which a smooth singular simplex becomes a
smooth chain subordinate to `U`. -/
def smoothSubdivisionOrder {n : ℕ} (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) : ℕ :=
  sInf {m | (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
    (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ∈
      smoothSmallSingularChains R U n}

lemma smoothSubdivisionOrder_le {n m : ℕ}
    {σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌}
    (hσ : (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
      (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ∈
        smoothSmallSingularChains R U n) :
    smoothSubdivisionOrder R U σ ≤ m :=
  Nat.sInf_le hσ

theorem mem_smoothSmallSingularChains_ιChainComplex_comp_pow (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {n : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) {m : ℕ}
    (hm : smoothSubdivisionOrder R U σ ≤ m) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
      (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ∈
        smoothSmallSingularChains R U n := by
  obtain ⟨n₀, hn₀⟩ := exists_iterate_smoothSubdivision_factor_small (R := R) (U := U) hU hcov σ
  exact smoothSmallSingularChains.comp_subcomplexSubdivisionChainMap_pow_of_le hm
    (Nat.sInf_mem (s := {m | (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n ∈
          smoothSmallSingularChains R U n})
      ⟨n₀, (mem_smoothSmallSingularChains_iff _).2 (hn₀ n₀ le_rfl)⟩)

@[simp]
lemma smoothSubdivisionOrder_eq_zero {n : ℕ}
    {σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌}
    (hσ : σ.val ∈ (smoothSmallSingularSubcomplex I M U).obj (op ⦋n⦌)) :
    smoothSubdivisionOrder R U σ = 0 :=
  Nat.le_zero.1 (Nat.sInf_le (by
    simpa using ιChainComplex_mem_smoothSmallSingularChains (R := R) ⟨σ.val, hσ⟩))

/-- The subdivision depth of a smooth singular simplex: a number of barycentric subdivisions after
which the simplex and all of its iterated faces are subordinate to `U`. -/
def smoothSubdivisionDepth (n : ℕ)
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) : ℕ :=
  match n, σ with
  | 0, σ => smoothSubdivisionOrder R U σ
  | n + 1, σ => max (smoothSubdivisionOrder R U σ)
      (Finset.univ.sup fun j : Fin (n + 2) ↦
        smoothSubdivisionDepth n ((smoothSingularSubcomplex I M : SSet.{w}).δ j σ))

lemma smoothSubdivisionOrder_le_smoothSubdivisionDepth (n : ℕ)
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) :
    smoothSubdivisionOrder R U σ ≤ smoothSubdivisionDepth R U n σ := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

lemma smoothSubdivisionDepth_δ_le (n : ℕ)
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n + 1⦌) (j : Fin (n + 2)) :
    smoothSubdivisionDepth R U n ((smoothSingularSubcomplex I M : SSet.{w}).δ j σ) ≤
      smoothSubdivisionDepth R U (n + 1) σ := by
  rw [smoothSubdivisionDepth]
  exact le_max_of_le_right (Finset.le_sup (f := fun j : Fin (n + 2) ↦
    smoothSubdivisionDepth R U n ((smoothSingularSubcomplex I M : SSet.{w}).δ j σ))
    (Finset.mem_univ j))

@[simp]
lemma smoothSubdivisionDepth_eq_zero :
    ∀ (n : ℕ) (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌),
      σ.val ∈ (smoothSmallSingularSubcomplex I M U).obj (op ⦋n⦌) →
        smoothSubdivisionDepth R U n σ = 0 := by
  intro n
  induction n with
  | zero => exact fun σ hσ ↦ smoothSubdivisionOrder_eq_zero R U hσ
  | succ n ih =>
    intro σ hσ
    rw [smoothSubdivisionDepth, smoothSubdivisionOrder_eq_zero R U hσ,
      Nat.max_eq_right (Nat.zero_le _)]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ ↦ by
      have hj : ((smoothSingularSubcomplex I M : SSet.{w}).δ j σ).val ∈
          (smoothSmallSingularSubcomplex I M U).obj (op ⦋n⦌) :=
        (smoothSmallSingularSubcomplex I M U).map (SimplexCategory.δ j).op hσ
      exact (ih _ hj).le)

/-- The chain-homotopy operator of the smooth small-chain approximation. -/
def smoothSmallApproxHom (i j : ℕ) :
    ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X i ⟶
      ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X j :=
  Cofan.IsColimit.desc
    ((smoothSingularSubcomplex I M : SSet.{w}).isColimitChainComplexXCofan R i) fun σ ↦
      (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow
          (smoothSubdivisionDepth R U i σ)).hom i j

@[reassoc (attr := simp)]
lemma ιChainComplex_smoothSmallApproxHom {i j : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋i⦌) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        smoothSmallApproxHom R U i j =
      (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow
          (smoothSubdivisionDepth R U i σ)).hom i j :=
  Cofan.IsColimit.fac _ _ σ

lemma smoothSmallApproxHom_eq_zero (i j : ℕ) (hij : ¬ (ComplexShape.down ℕ).Rel j i) :
    smoothSmallApproxHom (I := I) (M := M) R U i j = 0 := by
  ext σ
  rw [ιChainComplex_smoothSmallApproxHom,
    ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow
      (smoothSubdivisionDepth R U i σ)).zero i j hij]

/-- The small-chain approximation endomorphism of smooth singular chains. -/
def smoothSmallApprox :
    (smoothSingularSubcomplex I M : SSet.{w}).chainComplex R ⟶
      (smoothSingularSubcomplex I M : SSet.{w}).chainComplex R :=
  𝟙 _ - Homotopy.nullHomotopicMap (smoothSmallApproxHom (I := I) (M := M) R U)

lemma smoothSmallApprox_f (n : ℕ) :
    (smoothSmallApprox (I := I) (M := M) R U).f n = 𝟙 _ -
      (dNext n (smoothSmallApproxHom (I := I) (M := M) R U) +
        prevD n (smoothSmallApproxHom (I := I) (M := M) R U)) := by
  rw [smoothSmallApprox, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    (Homotopy.nullHomotopy _ (smoothSmallApproxHom_eq_zero (I := I) (M := M) R U)).comm n]
  simp [Homotopy.nullHomotopy]

/-- The smooth small-chain approximation is chain homotopic to the identity. -/
def smoothSmallApproxHomotopy :
    Homotopy (𝟙 _) (smoothSmallApprox (I := I) (M := M) R U) where
  hom := smoothSmallApproxHom (I := I) (M := M) R U
  zero := smoothSmallApproxHom_eq_zero (I := I) (M := M) R U
  comm n := by
    rw [smoothSmallApprox_f]
    abel

lemma ι_comp_smoothSmallApproxHom (i j : ℕ) :
    (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f i ≫
      smoothSmallApproxHom (I := I) (M := M) R U i j = 0 := by
  ext τ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  have h1 : ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋i⦌) τ).val = τ.val := rfl
  have h2 : (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex
        ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋i⦌) τ) ≫
      smoothSmallApproxHom (I := I) (M := M) R U i j =
      (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex
        ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋i⦌) τ) ≫
      ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow
        (smoothSubdivisionDepth R U i
          ((smoothSmallSingularSubcomplexι (I := I) (M := M) U).app (op ⦋i⦌) τ))).hom i j :=
    ιChainComplex_smoothSmallApproxHom R U _
  rw [h2, smoothSubdivisionDepth_eq_zero R U i _ (by simp [h1])]
  simp

@[reassoc (attr := simp)]
lemma ι_comp_smoothSmallApprox :
    SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R ≫
        smoothSmallApprox (I := I) (M := M) R U =
      SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R := by
  ext n : 1
  have hd : (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n ≫
      dNext n (smoothSmallApproxHom (I := I) (M := M) R U) = 0 := by
    rw [dNext, AddMonoidHom.mk'_apply, ← Category.assoc, HomologicalComplex.Hom.comm,
      Category.assoc, ι_comp_smoothSmallApproxHom, comp_zero]
  have hp : (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R).f n ≫
      prevD n (smoothSmallApproxHom (I := I) (M := M) R U) = 0 := by
    rw [prevD, AddMonoidHom.mk'_apply, ← Category.assoc, ι_comp_smoothSmallApproxHom, zero_comp]
  rw [HomologicalComplex.comp_f, smoothSmallApprox_f, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_add, hd, hp, add_zero, sub_zero]

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
include hU hcov

lemma mem_smoothSmallSingularChains_ιChainComplex_comp_idPow_hom_sub {n : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) {m m' : ℕ}
    (hm' : smoothSubdivisionOrder R U σ ≤ m') (hmm : m' ≤ m) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        (((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom
            n (n + 1) -
          ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m').hom
            n (n + 1)) ∈
      smoothSmallSingularChains R U (n + 1) := by
  have hsum :
      ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom n (n + 1) -
        ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m').hom n (n + 1) =
        ∑ k ∈ Finset.Ico m' m,
          (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ k).asHom.f n ≫
            subcomplexPrismX R (smoothSingularSubcomplex I M) n := by
    rw [Finset.sum_Ico_eq_sub _ hmm]
    simp
  rw [hsum, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun k hk ↦ ?_
  rw [← Category.assoc]
  exact smoothSmallSingularChains.comp_subcomplexPrismX
    (mem_smoothSmallSingularChains_ιChainComplex_comp_pow R U hU hcov σ
      (hm'.trans (Finset.mem_Ico.1 hk).1))

/-- **The smooth small-chain approximation lands in the smooth chains subordinate to `U`.** -/
theorem mem_smoothSmallSingularChains_ιChainComplex_comp_smoothSmallApprox {n : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        (smoothSmallApprox (I := I) (M := M) R U).f n ∈
      smoothSmallSingularChains R U n := by
  set m := smoothSubdivisionDepth R U n σ
  have hprev : (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
      (prevD n ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom -
        prevD n (smoothSmallApproxHom (I := I) (M := M) R U)) = 0 := by
    rw [Preadditive.comp_sub, Homotopy.prevD_chainComplex, Homotopy.prevD_chainComplex,
      ← Category.assoc, ← Category.assoc, ιChainComplex_smoothSmallApproxHom, sub_self]
  have hdnext : (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
      (dNext n ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom -
        dNext n (smoothSmallApproxHom (I := I) (M := M) R U)) ∈
      smoothSmallSingularChains R U n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.dNext_zero_chainComplex, sub_self, comp_zero]
      exact AddSubgroup.zero_mem _
    | succ k =>
      rw [Preadditive.comp_sub, Homotopy.dNext_succ_chainComplex,
        Homotopy.dNext_succ_chainComplex, ← Category.assoc, ← Category.assoc,
        SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp,
        ← Finset.sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ← smul_sub, ← Preadditive.comp_sub,
        Preadditive.comp_sub, ιChainComplex_smoothSmallApproxHom, ← Preadditive.comp_sub]
      exact AddSubgroup.zsmul_mem _
        (mem_smoothSmallSingularChains_ιChainComplex_comp_idPow_hom_sub R U hU hcov _
          (smoothSubdivisionOrder_le_smoothSubdivisionDepth R U k _)
          (smoothSubdivisionDepth_δ_le R U k σ j)) _
  have hf : (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        (smoothSmallApprox (I := I) (M := M) R U).f n =
      (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
          (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n +
        (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
          (dNext n ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom -
            dNext n (smoothSmallApproxHom (I := I) (M := M) R U)) := by
    have hsplit : (smoothSmallApprox (I := I) (M := M) R U).f n =
        (End.of (subcomplexSubdivisionChainMap R (smoothSingularSubcomplex I M)) ^ m).asHom.f n +
          (dNext n ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom -
            dNext n (smoothSmallApproxHom (I := I) (M := M) R U)) +
          (prevD n ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).hom -
            prevD n (smoothSmallApproxHom (I := I) (M := M) R U)) := by
      rw [smoothSmallApprox_f, ← HomologicalComplex.id_f,
        ((subcomplexSubdivisionHomotopy R (smoothSingularSubcomplex I M)).idPow m).comm n]
      abel
    rw [hsplit, Preadditive.comp_add, Preadditive.comp_add, hprev, add_zero]
  rw [hf]
  exact AddSubgroup.add_mem _ (mem_smoothSmallSingularChains_ιChainComplex_comp_pow R U hU hcov σ
    (smoothSubdivisionOrder_le_smoothSubdivisionDepth R U n σ)) hdnext

theorem exists_comp_eq_ιChainComplex_comp_smoothSmallApprox {n : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) :
    ∃ g : R ⟶ ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X n,
      g ≫ (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f n =
        (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
          (smoothSmallApprox (I := I) (M := M) R U).f n :=
  (mem_smoothSmallSingularChains_iff _).1
    (mem_smoothSmallSingularChains_ιChainComplex_comp_smoothSmallApprox R U hU hcov σ)

/-- Degree-`n` retraction from smooth singular chains to `U`-small smooth singular chains. -/
def smoothSmallSingularRetractionX (n : ℕ) :
    ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).X n ⟶
      ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).X n :=
  Cofan.IsColimit.desc
    ((smoothSingularSubcomplex I M : SSet.{w}).isColimitChainComplexXCofan R n) fun σ ↦
      (exists_comp_eq_ιChainComplex_comp_smoothSmallApprox
        (I := I) (M := M) R U hU hcov σ).choose

@[reassoc]
lemma ιChainComplex_smoothSmallSingularRetractionX {n : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}) _⦋n⦌) :
    (smoothSingularSubcomplex I M : SSet.{w}).ιChainComplex σ ≫
        smoothSmallSingularRetractionX (I := I) (M := M) R U hU hcov n =
      (exists_comp_eq_ιChainComplex_comp_smoothSmallApprox
        (I := I) (M := M) R U hU hcov σ).choose :=
  Cofan.IsColimit.fac _ _ σ

@[reassoc (attr := simp)]
lemma smoothSmallSingularRetractionX_comp_ι (n : ℕ) :
    smoothSmallSingularRetractionX (I := I) (M := M) R U hU hcov n ≫
        (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f n =
      (smoothSmallApprox (I := I) (M := M) R U).f n := by
  ext σ
  rw [← Category.assoc, ιChainComplex_smoothSmallSingularRetractionX]
  exact (exists_comp_eq_ιChainComplex_comp_smoothSmallApprox
    (I := I) (M := M) R U hU hcov σ).choose_spec

/-- **The retraction of smooth singular chains onto smooth chains subordinate to `U`.** -/
def smoothSmallSingularRetraction :
    (smoothSingularSubcomplex I M : SSet.{w}).chainComplex R ⟶
      (smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R where
  f := smoothSmallSingularRetractionX (I := I) (M := M) R U hU hcov
  comm' i j _ := by
    apply (cancel_mono ((SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R).f j)).1
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc,
      smoothSmallSingularRetractionX_comp_ι, Category.assoc, smoothSmallSingularRetractionX_comp_ι,
      HomologicalComplex.Hom.comm]

@[reassoc (attr := simp)]
lemma smoothSmallSingularRetraction_comp_ι :
    smoothSmallSingularRetraction (I := I) (M := M) R U hU hcov ≫
        SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R =
      smoothSmallApprox (I := I) (M := M) R U := by
  ext n : 1
  exact smoothSmallSingularRetractionX_comp_ι (I := I) (M := M) R U hU hcov n

@[reassoc (attr := simp)]
lemma ι_comp_smoothSmallSingularRetraction :
    SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R ≫
        smoothSmallSingularRetraction (I := I) (M := M) R U hU hcov =
      𝟙 _ := by
  have : Mono (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R) :=
    HomologicalComplex.mono_of_mono_f _ inferInstance
  apply (cancel_mono (SSet.chainComplexMap
    (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R)).1
  rw [Category.assoc, smoothSmallSingularRetraction_comp_ι, ι_comp_smoothSmallApprox,
    Category.id_comp]

/-- **Smooth small-chain theorem.** For an open cover `U` of `M`, the inclusion of smooth singular
chains subordinate to `U` into all smooth singular chains is a chain homotopy equivalence. -/
def smoothSmallSingularChainHomotopyEquiv :
    HomotopyEquiv ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R)
      ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R) where
  hom := SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R
  inv := smoothSmallSingularRetraction (I := I) (M := M) R U hU hcov
  homotopyHomInvId := Homotopy.ofEq (ι_comp_smoothSmallSingularRetraction
    (I := I) (M := M) R U hU hcov)
  homotopyInvHomId := (Homotopy.ofEq (smoothSmallSingularRetraction_comp_ι
    (I := I) (M := M) R U hU hcov)).trans
    (smoothSmallApproxHomotopy (I := I) (M := M) R U).symm

@[simp]
lemma smoothSmallSingularChainHomotopyEquiv_hom :
    (smoothSmallSingularChainHomotopyEquiv (I := I) (M := M) R U hU hcov).hom =
      SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R := by
  simp [smoothSmallSingularChainHomotopyEquiv]

/-- Restricting to smooth chains subordinate to an open cover is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSmallSingularSubcomplexι [CategoryWithHomology C] :
    QuasiIso (SSet.chainComplexMap (smoothSmallSingularSubcomplexι (I := I) (M := M) U) R) := by
  have := (smoothSmallSingularChainHomotopyEquiv (I := I) (M := M) R U hU hcov).quasiIso_hom
  rwa [smoothSmallSingularChainHomotopyEquiv_hom] at this

end SmallChainEquiv

section HomologyCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
include hU hcov

/-- Isomorphism on smooth singular homology induced by the smooth small-chain inclusion. -/
def smoothSmallSingularHomologyIso (n : ℕ) :
    ((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).homology n ≅
      ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).homology n :=
  (smoothSmallSingularChainHomotopyEquiv (I := I) (M := M) R U hU hcov).toHomologyIso n

@[simp]
lemma smoothSmallSingularHomologyIso_hom (n : ℕ) :
    (smoothSmallSingularHomologyIso (I := I) (M := M) R U hU hcov n).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (smoothSmallSingularSubcomplexι U) R) n := by
  simp [smoothSmallSingularHomologyIso, HomotopyEquiv.toHomologyIso]

/-- Restricting smooth singular cochains to smooth chains subordinate to an open cover is a
chain homotopy equivalence, hence a quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_smoothSmallSingularSubcomplexι (k : Type*) [Ring k]
    [Linear k C] (N_coeff : C) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
      (smoothSmallSingularSubcomplexι (I := I) (M := M) U)) := by
  have := ((smoothSmallSingularChainHomotopyEquiv
    (I := I) (M := M) R U hU hcov).linearYonedaFunctorMap k N_coeff).quasiIso_hom
  rwa [HomotopyEquiv.linearYonedaFunctorMap_hom, smoothSmallSingularChainHomotopyEquiv_hom] at this

/-- Isomorphism on smooth singular cohomology induced by the smooth small-chain inclusion. -/
def smoothSmallSingularCohomologyIso (k : Type*) [Ring k] [Linear k C] (N_coeff : C) (n : ℕ) :
    (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj
        k N_coeff).homology n ≅
      (((smoothSmallSingularSubcomplex I M U : SSet.{w}).chainComplex R).linearYonedaObj
        k N_coeff).homology n :=
  ((smoothSmallSingularChainHomotopyEquiv (I := I) (M := M) R U hU hcov).linearYonedaFunctorMap
    k N_coeff).toHomologyIso n

@[simp]
lemma smoothSmallSingularCohomologyIso_hom (k : Type*) [Ring k] [Linear k C] (N_coeff : C)
    (n : ℕ) :
    (smoothSmallSingularCohomologyIso (I := I) (M := M) R U hU hcov k N_coeff n).hom =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
          (smoothSmallSingularSubcomplexι U)) n := by
  simp [smoothSmallSingularCohomologyIso, HomotopyEquiv.toHomologyIso, SSet.cochainComplexMap]

end HomologyCohomology

end SmoothSmallChains

/-! ### Smooth simplices in open subsets and the smooth Mayer–Vietoris pushout square -/

section SmoothOpensAndPushout

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth simplex of `M` whose continuous map lands in an open subset `W : Opens M` gives a
smooth simplex of `W`. -/
lemma mem_smoothSingularSubcomplex_opens_of_coe {W : Opens M} {n : SimplexCategoryᵒᵖ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}).obj n)
    (h : Set.range ((TopCat.of M).toSSetObjEquiv n σ.val) ⊆ (W : Set M))
    (fW : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), ↥W))
    (hfW : ∀ z, (fW z : M) = ((TopCat.of M).toSSetObjEquiv n σ.val) z) :
    ((TopCat.of ↥W).toSSetObjEquiv n).symm fW ∈ (smoothSingularSubcomplex I ↥W).obj n := by
  rw [mem_smoothSingularSubcomplex_iff, ContMDiffOnSubset]
  intro x
  have hσ := (mem_smoothSingularSubcomplex_iff σ.val).mp σ.property
  rw [ContMDiffOnSubset] at hσ
  obtain ⟨U_x, hUx, g, hg, hgf⟩ := hσ x
  have hg_x : g x ∈ (W : Set M) := by
    have hxe := hgf x (mem_of_mem_nhds hUx)
    change g x = (TopCat.of M).toSSetObjEquiv n σ.val (fullSimplexEquivStdSimplex _ x) at hxe
    rw [hxe]
    exact h ⟨_, rfl⟩
  have hgcont : ContinuousAt g x := hg.continuousOn.continuousAt hUx
  have hU' : U_x ∩ g ⁻¹' (W : Set M) ∈ 𝓝 (x : EuclideanSpace ℝ (Fin n.unop.len)) :=
    Filter.inter_mem hUx (hgcont.preimage_mem_nhds (W.isOpen.mem_nhds hg_x))
  classical
  let w₀ : W := ⟨g x, hg_x⟩
  let g' : EuclideanSpace ℝ (Fin n.unop.len) → W :=
    fun u ↦ if hu : g u ∈ (W : Set M) then ⟨g u, hu⟩ else w₀
  refine ⟨U_x ∩ g ⁻¹' (W : Set M), hU', g', ?_, fun y hy ↦ ?_⟩
  · refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff W g' (U_x ∩ g ⁻¹' (W : Set M))).mp ?_
    refine (hg.mono Set.inter_subset_left).congr fun u hu ↦ ?_
    dsimp only [Function.comp_apply, g']
    split_ifs with hmem
    · rfl
    · exact absurd hu.2 hmem
  · apply Subtype.ext
    dsimp only [Function.comp_apply, g']
    split_ifs with hmem
    · change g y = _
      rw [hgf y hy.1]
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact (hfW _).symm
    · exact absurd hy.2 hmem

/-- A smooth simplex of `M` whose image lies in an open subset `W : Opens M` corestricts to a
smooth simplex of `W`. -/
def smoothToOpensCodRestrict (W : Opens M) {n : SimplexCategoryᵒᵖ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}).obj n)
    (h : Set.range ((TopCat.of M).toSSetObjEquiv n σ.val) ⊆ (W : Set M)) :
    (smoothSingularSubcomplex I ↥W : SSet.{w}).obj n :=
  let fW : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), ↥W) :=
    ⟨fun z ↦ ⟨((TopCat.of M).toSSetObjEquiv n σ.val) z, h ⟨z, rfl⟩⟩,
      continuous_induced_rng.mpr ((TopCat.of M).toSSetObjEquiv n σ.val).continuous⟩
  ⟨((TopCat.of ↥W).toSSetObjEquiv n).symm fW,
    mem_smoothSingularSubcomplex_opens_of_coe σ h fW fun _ ↦ rfl⟩

lemma smoothToOpensCodRestrict_coe (W : Opens M) {n : SimplexCategoryᵒᵖ}
    (σ : (smoothSingularSubcomplex I M : SSet.{w}).obj n)
    (h : Set.range ((TopCat.of M).toSSetObjEquiv n σ.val) ⊆ (W : Set M)) :
    (smoothSingularSubcomplexMap (Subtype.val : W → M) contMDiff_subtypeVal).app n
        (smoothToOpensCodRestrict W σ h) = σ := by
  apply Subtype.ext
  apply ((TopCat.of M).toSSetObjEquiv n).injective
  ext z
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (smoothSingularSubcomplexMap_ι (I := I) (J := I) (M := ↥W) (N := M)
      (φ := Subtype.val) contMDiff_subtypeVal) n) (smoothToOpensCodRestrict W σ h)
  have h2 :
      ((TopCat.of M).toSSetObjEquiv n
          (((smoothSingularSubcomplexMap (Subtype.val : W → M) contMDiff_subtypeVal) ≫
            (smoothSingularSubcomplex I M).ι).app n (smoothToOpensCodRestrict W σ h))) z =
        ((TopCat.of M).toSSetObjEquiv n
          ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app n
            (smoothToOpensCodRestrict W σ h).val)) z := by
    rw [h1]
    rfl
  change ((TopCat.of M).toSSetObjEquiv n
      (((smoothSingularSubcomplexMap (Subtype.val : W → M) contMDiff_subtypeVal) ≫
        (smoothSingularSubcomplex I M).ι).app n (smoothToOpensCodRestrict W σ h))) z = _
  rw [h2, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  change ((((TopCat.of ↥W).toSSetObjEquiv n) (smoothToOpensCodRestrict W σ h).val) z).val = _
  have h3 : ((TopCat.of ↥W).toSSetObjEquiv n) (smoothToOpensCodRestrict W σ h).val =
      ⟨fun z ↦ ⟨((TopCat.of M).toSSetObjEquiv n σ.val) z, h ⟨z, rfl⟩⟩,
        continuous_induced_rng.mpr ((TopCat.of M).toSSetObjEquiv n σ.val).continuous⟩ := by
    change ((TopCat.of ↥W).toSSetObjEquiv n) (((TopCat.of ↥W).toSSetObjEquiv n).symm _) = _
    rw [Equiv.apply_symm_apply]
  rw [h3]
  rfl

/-- A smooth simplex of `M` lies in the range of the smooth simplex map induced by an open
inclusion `W → M` if and only if its underlying continuous map has range contained in `W`. -/
lemma mem_range_smoothSingularSubcomplexMap_subtypeVal_iff (W : Opens M)
    (n : SimplexCategoryᵒᵖ) (σ : (smoothSingularSubcomplex I M : SSet.{w}).obj n) :
    σ ∈ (SSet.Subcomplex.range
        (smoothSingularSubcomplexMap (I := I) (Subtype.val : W → M)
          contMDiff_subtypeVal)).obj n ↔
      Set.range ((TopCat.of M).toSSetObjEquiv n σ.val) ⊆ (W : Set M) := by
  constructor
  · rintro ⟨τ, rfl⟩ _ ⟨z, rfl⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (smoothSingularSubcomplexMap_ι (I := I) (J := I) (M := ↥W) (N := M)
        (φ := Subtype.val) contMDiff_subtypeVal) n) τ
    change ((TopCat.of M).toSSetObjEquiv n
        (((smoothSingularSubcomplexMap (Subtype.val : W → M) contMDiff_subtypeVal) ≫
          (smoothSingularSubcomplex I M).ι).app n τ)) z ∈ (W : Set M)
    rw [h1]
    change ((TopCat.of M).toSSetObjEquiv n
        ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app n
          τ.val)) z ∈ (W : Set M)
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    exact (((TopCat.of ↥W).toSSetObjEquiv n τ.val) z).property
  · intro h
    exact ⟨smoothToOpensCodRestrict W σ h, smoothToOpensCodRestrict_coe W σ h⟩

lemma mono_smoothSingularSubcomplexMap_of_injective {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type w} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f) :
    Mono (smoothSingularSubcomplexMap f hf) := by
  have hcomp :
      smoothSingularSubcomplexMap f hf ≫ (smoothSingularSubcomplex J N).ι =
        (smoothSingularSubcomplex I M).ι ≫ TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩) :=
    smoothSingularSubcomplexMap_ι hf
  have : Mono (TopCat.ofHom ⟨f, hf.continuous⟩) := (TopCat.mono_iff_injective _).mpr hinj
  have : Mono (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) := Functor.map_mono _ _
  have : Mono ((smoothSingularSubcomplex I M).ι ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) := mono_comp _ _
  exact mono_of_mono_fac hcomp

/-- Inclusion of smooth simplices of an open subset `A ⊆ U i` into `U`-small smooth simplices. -/
def toSmoothSmallSingularSubcomplex {ι : Type*} (U : ι → Set M) {A : Opens M} {i : ι}
    (hA : (A : Set M) ⊆ U i) :
    (smoothSingularSubcomplex I ↥A : SSet.{w}) ⟶
      (smoothSmallSingularSubcomplex I M U : SSet.{w}) :=
  SSet.Subcomplex.lift
    ((smoothSingularSubcomplexMap (Subtype.val : A → M) contMDiff_subtypeVal) ≫
      (smoothSingularSubcomplex I M).ι) (by
        rintro n _ ⟨σ, rfl⟩
        rw [mem_smoothSmallSingularSubcomplex_iff]
        refine ⟨((smoothSingularSubcomplexMap (I := I) (Subtype.val : A → M)
            contMDiff_subtypeVal).app n σ).property, ?_⟩
        rw [TopCat.mem_smallSingularSubcomplex_iff]
        refine ⟨i, ?_⟩
        rintro _ ⟨z, rfl⟩
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (smoothSingularSubcomplexMap_ι (I := I) (J := I) (M := ↥A) (N := M)
            (φ := Subtype.val) contMDiff_subtypeVal) n) σ
        change ((TopCat.of M).toSSetObjEquiv n
            (((smoothSingularSubcomplexMap (Subtype.val : A → M) contMDiff_subtypeVal) ≫
              (smoothSingularSubcomplex I M).ι).app n σ)) z ∈ U i
        rw [h1]
        change ((TopCat.of M).toSSetObjEquiv n
            ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app n
              σ.val)) z ∈ U i
        rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        exact hA (((TopCat.of ↥A).toSSetObjEquiv n σ.val) z).property)

@[reassoc (attr := simp)]
lemma toSmoothSmallSingularSubcomplex_homOfLE {ι : Type*} (U : ι → Set M) {A : Opens M} {i : ι}
    (hA : (A : Set M) ⊆ U i) :
    toSmoothSmallSingularSubcomplex (I := I) U hA ≫ smoothSmallSingularSubcomplexι U =
      smoothSingularSubcomplexMap (Subtype.val : A → M) contMDiff_subtypeVal := by
  rw [← cancel_mono (smoothSingularSubcomplex I M).ι, Category.assoc]
  have h1 : smoothSmallSingularSubcomplexι (I := I) (M := M) U ≫ (smoothSingularSubcomplex I M).ι =
      (smoothSmallSingularSubcomplex I M U).ι :=
    SSet.Subcomplex.homOfLE_ι _
  rw [h1]
  exact SSet.Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma toSmoothSmallSingularSubcomplex_comp_toSmall {ι : Type*} (U : ι → Set M) {A : Opens M}
    {i : ι} (hA : (A : Set M) ⊆ U i) :
    toSmoothSmallSingularSubcomplex (I := I) U hA ≫ smoothSmallSingularToSmallSingular U =
      (smoothSingularSubcomplex I ↥A).ι ≫
        TopCat.toSmallSingularSubcomplex (X := TopCat.of M) (S := (A : Set M)) U hA := by
  rw [← cancel_mono ((TopCat.of M).smallSingularSubcomplex U).ι, Category.assoc, Category.assoc,
    TopCat.toSmallSingularSubcomplex_ι]
  have h1 : smoothSmallSingularToSmallSingular (I := I) (M := M) U ≫
      ((TopCat.of M).smallSingularSubcomplex U).ι =
      (smoothSmallSingularSubcomplex I M U).ι :=
    SSet.Subcomplex.homOfLE_ι _
  rw [h1]
  refine (SSet.Subcomplex.lift_ι _ _).trans ?_
  rw [smoothSingularSubcomplexMap_ι]
  rfl

/-- **Smooth Mayer–Vietoris pushout square.** For open subsets `U, V : Opens M`, the smooth
singular simplicial sets of `U ⊓ V`, `U`, `V` form a pushout square with the `![U, V]`-small
smooth singular subcomplex of `M`. -/
theorem isPushout_smoothSingularSubcomplex_inter_small (U V : Opens M) :
    IsPushout
      (smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)))
      (smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)))
      (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset)
      (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
          (Matrix.cons_val_zero (V : Set M) ![])).superset) := by
  let fI := smoothSingularSubcomplexMap (I := I) (J := I)
    (Subtype.val : (U ⊓ V : Opens M) → M) contMDiff_subtypeVal
  let fU := smoothSingularSubcomplexMap (I := I) (J := I)
    (Subtype.val : U → M) contMDiff_subtypeVal
  let fV := smoothSingularSubcomplexMap (I := I) (J := I)
    (Subtype.val : V → M) contMDiff_subtypeVal
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D : (smoothSingularSubcomplex I M : SSet.{w}).Subcomplex :=
    SSet.Subcomplex.preimage (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)])
      (smoothSingularSubcomplex I M).ι
  have h_inf : B ⊓ C = A := by
    ext n σ
    change (σ ∈ B.obj n ∧ σ ∈ C.obj n) ↔ σ ∈ A.obj n
    rw [mem_range_smoothSingularSubcomplexMap_subtypeVal_iff U,
      mem_range_smoothSingularSubcomplexMap_subtypeVal_iff V,
      mem_range_smoothSingularSubcomplexMap_subtypeVal_iff (U ⊓ V)]
    exact Set.subset_inter_iff.symm
  have h_sup : B ⊔ C = D := by
    ext n σ
    change (σ ∈ B.obj n ∨ σ ∈ C.obj n) ↔ _
    rw [mem_range_smoothSingularSubcomplexMap_subtypeVal_iff U,
      mem_range_smoothSingularSubcomplexMap_subtypeVal_iff V]
    simp only [D, SSet.Subcomplex.preimage_obj, Set.mem_preimage, Subfunctor.ι_app,
      mem_smoothSmallSingularSubcomplex_iff, TopCat.mem_smallSingularSubcomplex_iff,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ ⟨σ.property, h⟩, fun h ↦ h.2⟩
  have sq : SSet.Subcomplex.BicartSq A B C D := ⟨h_sup, h_inf⟩
  have hi : Mono fI := mono_smoothSingularSubcomplexMap_of_injective contMDiff_subtypeVal
    Subtype.val_injective
  have hu : Mono fU := mono_smoothSingularSubcomplexMap_of_injective contMDiff_subtypeVal
    Subtype.val_injective
  have hv : Mono fV := mono_smoothSingularSubcomplexMap_of_injective contMDiff_subtypeVal
    Subtype.val_injective
  let eD₁ : (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)] : SSet.{w}) ⟶
      (smoothSingularSubcomplex I M : SSet.{w}) :=
    SSet.Subcomplex.homOfLE inf_le_left
  let eD : (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)] : SSet.{w}) ⟶
      (D : SSet.{w}) :=
    SSet.Subcomplex.lift eD₁ (by
      rintro n _ ⟨σ, rfl⟩
      exact σ.property)
  let eD_inv : (D : SSet.{w}) ⟶
      (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)] : SSet.{w}) :=
    SSet.Subcomplex.lift (D.ι ≫ (smoothSingularSubcomplex I M).ι) (by
      rintro n _ ⟨σ, rfl⟩
      exact σ.property)
  have heD_ι : eD ≫ D.ι ≫ (smoothSingularSubcomplex I M).ι =
      (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)]).ι := by
    rw [← Category.assoc]
    have h1 : eD ≫ D.ι = eD₁ := SSet.Subcomplex.lift_ι _ _
    rw [h1]
    exact SSet.Subcomplex.homOfLE_ι _
  have heD_inv_ι : eD_inv ≫
      (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)]).ι =
      D.ι ≫ (smoothSingularSubcomplex I M).ι :=
    SSet.Subcomplex.lift_ι _ _
  let hD_iso : (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)] : SSet.{w}) ≅
      (D : SSet.{w}) :=
    { hom := eD
      inv := eD_inv
      hom_inv_id := by
        rw [← cancel_mono (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)]).ι,
          Category.assoc, heD_inv_ι, heD_ι, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono D.ι, ← cancel_mono (smoothSingularSubcomplex I M).ι,
          Category.assoc, Category.assoc, heD_ι, heD_inv_ι, Category.id_comp] }
  have hl_aux : (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset) ≫
      (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)]).ι =
      fU ≫ (smoothSingularSubcomplex I M).ι :=
    SSet.Subcomplex.lift_ι _ _
  have hr_aux : (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
          (Matrix.cons_val_zero (V : Set M) ![])).superset) ≫
      (smoothSmallSingularSubcomplex I M ![(U : Set M), (V : Set M)]).ι =
      fV ≫ (smoothSingularSubcomplex I M).ι :=
    SSet.Subcomplex.lift_ι _ _
  refine sq.isPushout.of_iso'
    (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU))
    (asIso (SSet.Subcomplex.toRange fV)) hD_iso ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    change fI = smoothSingularSubcomplexMap _ _ ≫ fU
    rw [← smoothSingularSubcomplexMap_comp]
    rfl
  · rw [← cancel_mono C.ι]
    change fI = smoothSingularSubcomplexMap _ _ ≫ fV
    rw [← smoothSingularSubcomplexMap_comp]
    rfl
  · rw [← cancel_mono D.ι, ← cancel_mono (smoothSingularSubcomplex I M).ι]
    have hlhs : ((asIso (SSet.Subcomplex.toRange fU)).hom ≫ SSet.Subcomplex.homOfLE sq.le₂₄) ≫
        D.ι ≫ (smoothSingularSubcomplex I M).ι = fU ≫ (smoothSingularSubcomplex I M).ι := by
      simp only [Category.assoc]
      rfl
    have hrhs : (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset ≫ hD_iso.hom) ≫
        D.ι ≫ (smoothSingularSubcomplex I M).ι = fU ≫ (smoothSingularSubcomplex I M).ι := by
      rw [Category.assoc]
      exact (congrArg (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset ≫ ·) heD_ι).trans hl_aux
    exact hlhs.trans hrhs.symm
  · rw [← cancel_mono D.ι, ← cancel_mono (smoothSingularSubcomplex I M).ι]
    have hlhs : ((asIso (SSet.Subcomplex.toRange fV)).hom ≫ SSet.Subcomplex.homOfLE sq.le₃₄) ≫
        D.ι ≫ (smoothSingularSubcomplex I M).ι = fV ≫ (smoothSingularSubcomplex I M).ι := by
      simp only [Category.assoc]
      rfl
    have hrhs : (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset ≫ hD_iso.hom) ≫
        D.ι ≫ (smoothSingularSubcomplex I M).ι = fV ≫ (smoothSingularSubcomplex I M).ι := by
      rw [Category.assoc]
      exact (congrArg (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset ≫ ·) heD_ι).trans hr_aux
    exact hlhs.trans hrhs.symm

section MayerVietorisConnecting

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {U V : Opens M} (hUV : (U : Set M) ∪ (V : Set M) = Set.univ)

include hUV in
/-- The Mayer–Vietoris connecting morphism `Hₙ^∞(M) ⟶ Hₘ^∞(U ∩ V)` (`m + 1 = n`) on smooth
singular homology. -/
def smoothSingularMayerVietorisδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (smoothSingularSubcomplex I M : SSet.{w}).homology R n ⟶
      (smoothSingularSubcomplex I ↥(U ⊓ V) : SSet.{w}).homology R m :=
  (smoothSmallSingularHomologyIso (I := I) (M := M) R ![(U : Set M), (V : Set M)]
    (U.isOpen.vecCons V.isOpen) (((U : Set M).iUnion_vecCons_pair V).trans hUV) n).inv ≫
    have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
      mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
    SSet.mayerVietorisδ R (isPushout_smoothSingularSubcomplex_inter_small U V) n m h

/-- The smooth and singular Mayer–Vietoris connecting morphisms in homology commute with the
inclusion of smooth chains into singular chains. -/
@[reassoc]
lemma smoothSingularMayerVietorisδ_comp_homologyMap (n m : ℕ) (h : m + 1 = n := by lia) :
    smoothSingularMayerVietorisδ (I := I) R hUV n m h ≫
        SSet.homologyMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R m =
      SSet.homologyMap (smoothSingularSubcomplex I M).ι R n ≫
        TopCat.mayerVietorisδ R U.isOpen V.isOpen hUV n m h := by
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  have hsmall_s :
      smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)] ≫
          (smoothSingularSubcomplex I M).ι =
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] ≫
          ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι := by
    rw [smoothSmallSingularSubcomplexι, smoothSmallSingularToSmallSingular]
    exact (SSet.Subcomplex.homOfLE_ι _).trans (SSet.Subcomplex.homOfLE_ι _).symm
  have hsmall_c := congrArg (fun φ ↦ SSet.homologyMap φ R n) hsmall_s
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp] at hsmall_c
  have hsq1 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) ≫
        (smoothSingularSubcomplex I ↥U).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq2 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) ≫
        (smoothSingularSubcomplex I ↥V).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq3 :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset ≫
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] =
      (smoothSingularSubcomplex I ↥U).ι ≫
        TopCat.toSmallSingularSubcomplex (X := TopCat.of M) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset :=
    toSmoothSmallSingularSubcomplex_comp_toSmall _ _
  have hsq4 :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset ≫
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] =
      (smoothSingularSubcomplex I ↥V).ι ≫
        TopCat.toSmallSingularSubcomplex (X := TopCat.of M) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset :=
    toSmoothSmallSingularSubcomplex_comp_toSmall _ _
  have hnat := SSet.mayerVietorisδ_naturality R
    (smoothSingularSubcomplex I ↥(U ⊓ V)).ι
    (smoothSingularSubcomplex I ↥U).ι
    (smoothSingularSubcomplex I ↥V).ι
    (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)])
    (isPushout_smoothSingularSubcomplex_inter_small U V)
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
      (X := TopCat.of M) (U : Set M) (V : Set M))
    hsq1 hsq2 hsq3 hsq4 n m h
  let e := smoothSmallSingularHomologyIso (I := I) (M := M) R ![(U : Set M), (V : Set M)]
    (U.isOpen.vecCons V.isOpen) (((U : Set M).iUnion_vecCons_pair V).trans hUV) n
  rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc]
  have he : e.hom = SSet.homologyMap
      (smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]) R n :=
    smoothSmallSingularHomologyIso_hom _ _ _ _ _
  have hlhs :
      e.hom ≫ (smoothSingularMayerVietorisδ (I := I) R hUV n m h ≫
        SSet.homologyMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R m) =
      SSet.mayerVietorisδ R (isPushout_smoothSingularSubcomplex_inter_small U V) n m h ≫
        SSet.homologyMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R m := by
    rw [← Category.assoc, smoothSingularMayerVietorisδ, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp]
  have hrhs :
      (e.hom ≫ SSet.homologyMap (smoothSingularSubcomplex I M).ι R n) ≫
        TopCat.mayerVietorisδ R U.isOpen V.isOpen hUV n m h =
      SSet.homologyMap (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)]) R n ≫
        SSet.mayerVietorisδ R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
          (X := TopCat.of M) (U : Set M) (V : Set M)) n m h := by
    rw [he, hsmall_c, Category.assoc,
      TopCat.homologyMap_ι_comp_mayerVietorisδ R U.isOpen V.isOpen hUV n m h]
  rw [Category.assoc]
  exact hlhs.trans (hnat.trans hrhs.symm)

include hUV in
/-- The Mayer–Vietoris connecting morphism `Hⁿ_∞(U ∩ V) ⟶ Hᵐ_∞(M)` (`n + 1 = m`) on smooth
singular cohomology. -/
def smoothSingularCohomologyMayerVietorisδ (k : Type*) [Ring k] [Linear k C] (N_coeff : C)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (((smoothSingularSubcomplex I ↥(U ⊓ V) : SSet.{w}).chainComplex R).linearYonedaObj
        k N_coeff).homology n ⟶
      (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj
        k N_coeff).homology m :=
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  SSet.mayerVietorisCochainδ R k N_coeff (isPushout_smoothSingularSubcomplex_inter_small U V)
    n m h ≫
    (smoothSmallSingularCohomologyIso (I := I) (M := M) R ![(U : Set M), (V : Set M)]
      (U.isOpen.vecCons V.isOpen) (((U : Set M).iUnion_vecCons_pair V).trans hUV) k N_coeff m).inv

/-- The singular and smooth Mayer–Vietoris connecting morphisms in cohomology commute with the
restriction from singular cochains to smooth cochains. -/
@[reassoc]
lemma singularCohomologyMayerVietorisδ_comp_homologyMap (k : Type*) [Ring k] [Linear k C]
    (N_coeff : C) (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.singularCohomologyMayerVietorisδ R k N_coeff U.isOpen V.isOpen hUV n m h ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSingularSubcomplex I M).ι) m =
      HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSingularSubcomplex I ↥(U ⊓ V)).ι) n ≫
        smoothSingularCohomologyMayerVietorisδ (I := I) R hUV k N_coeff n m h := by
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  have hsmall_s :
      smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)] ≫
          (smoothSingularSubcomplex I M).ι =
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] ≫
          ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι := by
    rw [smoothSmallSingularSubcomplexι, smoothSmallSingularToSmallSingular]
    exact (SSet.Subcomplex.homOfLE_ι _).trans (SSet.Subcomplex.homOfLE_ι _).symm
  have hsmall_c := congrArg
    (fun φ ↦ HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R) (k := k)
      (M := N_coeff) φ) m) hsmall_s
  rw [SSet.cochainComplexMap_comp, SSet.cochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hsmall_c
  have hsq1 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) ≫
        (smoothSingularSubcomplex I ↥U).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq2 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) ≫
        (smoothSingularSubcomplex I ↥V).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq3 :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset ≫
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] =
      (smoothSingularSubcomplex I ↥U).ι ≫
        TopCat.toSmallSingularSubcomplex (X := TopCat.of M) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset :=
    toSmoothSmallSingularSubcomplex_comp_toSmall _ _
  have hsq4 :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset ≫
        smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)] =
      (smoothSingularSubcomplex I ↥V).ι ≫
        TopCat.toSmallSingularSubcomplex (X := TopCat.of M) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset :=
    toSmoothSmallSingularSubcomplex_comp_toSmall _ _
  have hnat := SSet.mayerVietorisCochainδ_naturality R k N_coeff
    (smoothSingularSubcomplex I ↥(U ⊓ V)).ι
    (smoothSingularSubcomplex I ↥U).ι
    (smoothSingularSubcomplex I ↥V).ι
    (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)])
    (isPushout_smoothSingularSubcomplex_inter_small U V)
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
      (X := TopCat.of M) (U : Set M) (V : Set M))
    hsq1 hsq2 hsq3 hsq4 n m h
  let e := smoothSmallSingularCohomologyIso (I := I) (M := M) R ![(U : Set M), (V : Set M)]
    (U.isOpen.vecCons V.isOpen) (((U : Set M).iUnion_vecCons_pair V).trans hUV) k N_coeff m
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc]
  have he : e.hom = HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
        (smoothSmallSingularSubcomplexι ![(U : Set M), (V : Set M)])) m :=
    smoothSmallSingularCohomologyIso_hom _ _ _ _ _ _ _
  have hlhs :
      (TopCat.singularCohomologyMayerVietorisδ R k N_coeff U.isOpen V.isOpen hUV n m h ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSingularSubcomplex I M).ι) m) ≫ e.hom =
      SSet.mayerVietorisCochainδ R k N_coeff
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
          (X := TopCat.of M) (U : Set M) (V : Set M)) n m h ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)])) m := by
    rw [he, Category.assoc, hsmall_c, ← Category.assoc,
      TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap R k N_coeff U.isOpen V.isOpen hUV
        n m h]
  have hrhs :
      (HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSingularSubcomplex I ↥(U ⊓ V)).ι) n ≫
        smoothSingularCohomologyMayerVietorisδ (I := I) R hUV k N_coeff n m h) ≫ e.hom =
      HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := N_coeff)
            (smoothSingularSubcomplex I ↥(U ⊓ V)).ι) n ≫
        SSet.mayerVietorisCochainδ R k N_coeff
          (isPushout_smoothSingularSubcomplex_inter_small U V) n m h := by
    rw [Category.assoc, smoothSingularCohomologyMayerVietorisδ, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact hlhs.trans (hnat.trans hrhs.symm)

end MayerVietorisConnecting

end SmoothOpensAndPushout

end Manifold.DeRham


