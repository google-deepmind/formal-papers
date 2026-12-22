/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic

import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Exact

/-!
# Compactly supported Euler characteristic

This file defines cohomological tameness (`PaperLib.TopCat.IsCohomologicallyTame`) and the
compactly supported Euler characteristic (`PaperLib.TopCat.compactSupportEulerChar`) using rational
singular cohomology with compact supports `H^k_c(X; ℚ)` (`TopCat.compactSupportCohomology`).

For a topological space `X`, `PaperLib.TopCat.IsCohomologicallyTame X` asserts that `H^k_c(X; ℚ)` is
finite-dimensional in every degree `k` and vanishes for all sufficiently large `k`. In that case,
`PaperLib.TopCat.compactSupportEulerChar X` is the alternating sum

`χ_c(X) = ∑ᶠ k : ℕ, (-1)^k * dim_ℚ H^k_c(X; ℚ)`.

We establish invariance under homeomorphism (`PaperLib.Homeomorph.isCohomologicallyTame_iff`,
`PaperLib.Homeomorph.compactSupportEulerChar_eq`), agreement with the cellular Euler characteristic
`TauCeti.eulerChar` on compact spaces of finite CW type
(`PaperLib.TopCat.compactSupportEulerChar_eq_eulerChar`), additivity under disjoint unions
(`PaperLib.TopCat.IsCohomologicallyTame.sum`, `PaperLib.TopCat.compactSupportEulerChar_sum`) via
the product decomposition `PaperLib.TopCat.compactSupportCohomologySumEquiv`, and multiplicativity
on compact spaces of finite CW type
(`PaperLib.TopCat.compactSupportEulerChar_prod_of_compactSpace`).

## Main definitions

* `PaperLib.TopCat.IsCohomologicallyTame`: predicate asserting that `H^k_c(X; ℚ)` is
  finite-dimensional in every degree and eventually zero.
* `PaperLib.TopCat.compactSupportEulerChar`: alternating sum of rational compactly supported Betti
  numbers.
* `PaperLib.Homeomorph.compactSupportCohomologyIso`: isomorphism on compactly supported cohomology
  induced by a homeomorphism.
* `PaperLib.TopCat.compactSupportCohomologySumEquiv`: product decomposition of compactly supported
  cohomology on disjoint unions `X ⊕ Y`.

## Main results

* `PaperLib.TopCat.isCohomologicallyTame_def` and `PaperLib.TopCat.compactSupportEulerChar_def`:
  unfolding lemmas.
* `PaperLib.TopCat.isCohomologicallyTame_of_isEmpty`,
  `PaperLib.TopCat.compactSupportEulerChar_of_isEmpty`,
  `PaperLib.TopCat.isCohomologicallyTame_of_unique`,
  `PaperLib.TopCat.compactSupportEulerChar_of_unique`: base cases for empty and one-point spaces.
* `PaperLib.Homeomorph.isCohomologicallyTame_iff` and
  `PaperLib.Homeomorph.compactSupportEulerChar_eq`: invariance under homeomorphisms.
* `PaperLib.TopCat.isCohomologicallyTame_of_compactSpace_of_finiteCWType` and
  `PaperLib.TopCat.compactSupportEulerChar_eq_eulerChar`: comparison with `TauCeti.eulerChar` on
  compact spaces of finite CW type.
* `PaperLib.TopCat.compactSupportCohomologySumEquiv_apply`,
  `PaperLib.TopCat.IsCohomologicallyTame.sum`, and `PaperLib.TopCat.compactSupportEulerChar_sum`:
  additivity for disjoint unions `X ⊕ Y`.
* `PaperLib.TopCat.compactSupportEulerChar_prod_of_compactSpace`: multiplicativity on compact spaces
  of finite CW type.

## References

* B. Iversen, *Cohomology of Sheaves*, Springer, 1986, DOI `10.1007/978-3-642-82783-9`.
* W. Fulton, *Introduction to Toric Varieties*, Princeton University Press, 1993,
  DOI `10.1515/9781400882526`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Module TopologicalSpace Topology

namespace PaperLib

open _root_.TopCat

namespace TopCat

section Definitions

/-- A topological space `X` is **cohomologically tame** if its rational singular cohomology with
compact supports `H^k_c(X; ℚ)` is finite-dimensional in every degree `k` and vanishes for all
sufficiently large `k`. -/
@[expose]
def IsCohomologicallyTame (X : Type) [TopologicalSpace X] : Prop :=
  (∀ k : ℕ, Module.Finite ℚ
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) ∧
    ∀ᶠ k in Filter.atTop, Limits.IsZero
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)

/-- The **compactly supported Euler characteristic** `χ_c(X)` of a topological space `X`, defined as
the alternating sum `∑ᶠ k : ℕ, (-1)^k * dim_ℚ H^k_c(X; ℚ)` of its rational compactly supported
Betti numbers. -/
@[expose]
noncomputable def compactSupportEulerChar (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * Module.finrank ℚ
    ((_root_.TopCat.of X).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)

/-- Unfolding characterization of `PaperLib.TopCat.IsCohomologicallyTame`. -/
theorem isCohomologicallyTame_def (X : Type) [TopologicalSpace X] :
    IsCohomologicallyTame X ↔
      (∀ k : ℕ, Module.Finite ℚ
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) ∧
      ∀ᶠ k in Filter.atTop, Limits.IsZero
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.TopCat.compactSupportEulerChar`. -/
theorem compactSupportEulerChar_def (X : Type) [TopologicalSpace X] :
    compactSupportEulerChar X =
      ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * Module.finrank ℚ
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  rfl

private theorem IsCohomologicallyTame.hasFiniteSupport {X : Type} [TopologicalSpace X]
    (hX : IsCohomologicallyTame X) :
    Function.HasFiniteSupport (fun k : ℕ ↦ (-1 : ℤ) ^ k * Module.finrank ℚ
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hX.2
  refine (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  have hz := hN k (not_lt.1 hlt)
  exact hk (by simp [ModuleCat.finrank_eq_zero_of_isZero hz])

end Definitions

section BaseCases

/-- The empty topological space is cohomologically tame. -/
theorem isCohomologicallyTame_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    IsCohomologicallyTame X := by
  have hz (k : ℕ) : Limits.IsZero
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (_root_.TopCat.of X) k).of_iso (compactSupportCohomologyIsoOfCompactSpace k)
  refine ⟨fun k ↦ ?_, Filter.Eventually.of_forall hz⟩
  have : Subsingleton
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    ModuleCat.subsingleton_of_isZero (hz k)
  have : Finite
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    Finite.of_subsingleton
  exact Module.Finite.of_finite

/-- The compactly supported Euler characteristic of an empty space is `0`. -/
@[simp]
theorem compactSupportEulerChar_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    compactSupportEulerChar X = 0 := by
  rw [compactSupportEulerChar_def]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  have hz : Limits.IsZero
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (_root_.TopCat.of X) k).of_iso (compactSupportCohomologyIsoOfCompactSpace k)
  simp [ModuleCat.finrank_eq_zero_of_isZero hz]

private def pointCompactSupportZeroEquiv (X : Type) [TopologicalSpace X] [Unique X] :
    ((_root_.TopCat.of X).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) ≃ₗ[ℚ] ℚ :=
  ((compactSupportCohomologyIsoOfCompactSpace 0 ≪≫
    TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (_root_.TopCat.of X)).toLinearEquiv).trans
    (ModuleCat.homLinearEquiv.trans
      { toFun := fun f ↦ f (1 : ℚ)
        invFun := fun r ↦ r • LinearMap.id
        left_inv := fun f ↦ LinearMap.ext fun x ↦ by
          change f (1 : ℚ) • x = f x
          have hx : x = x • (1 : ℚ) := by simp
          conv_rhs => rw [hx, map_smul]
          rw [smul_eq_mul, smul_eq_mul, mul_comm]
        right_inv := fun r ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })

/-- A one-point topological space is cohomologically tame. -/
theorem isCohomologicallyTame_of_unique (X : Type) [TopologicalSpace X] [Unique X] :
    IsCohomologicallyTame X := by
  have hpos {k : ℕ} (hk : k ≠ 0) : Limits.IsZero
      ((_root_.TopCat.of X).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    (TauCeti.isZero_singularCohomology_point (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (_root_.TopCat.of X) hk).of_iso (compactSupportCohomologyIsoOfCompactSpace k)
  refine ⟨fun k ↦ ?_, Filter.eventually_atTop.2 ⟨1, fun k hk ↦ hpos (by omega)⟩⟩
  rcases k with _ | k
  · exact Module.Finite.equiv (pointCompactSupportZeroEquiv X).symm
  · have : Subsingleton
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) :=
      ModuleCat.subsingleton_of_isZero (hpos (Nat.succ_ne_zero k))
    have : Finite
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) :=
      Finite.of_subsingleton
    exact Module.Finite.of_finite

/-- The compactly supported Euler characteristic of a one-point space is `1`. -/
@[simp]
theorem compactSupportEulerChar_of_unique (X : Type) [TopologicalSpace X] [Unique X] :
    compactSupportEulerChar X = 1 := by
  rw [compactSupportEulerChar_def, finsum_eq_single _ 0 fun k hk ↦ ?_]
  · simp [(pointCompactSupportZeroEquiv X).finrank_eq]
  · have hz : Limits.IsZero
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
      (TauCeti.isZero_singularCohomology_point (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
        (_root_.TopCat.of X) hk).of_iso (compactSupportCohomologyIsoOfCompactSpace k)
    simp [ModuleCat.finrank_eq_zero_of_isZero hz]

end BaseCases

section CompactFiniteCW

/-- Every compact space of finite CW type is cohomologically tame. -/
theorem isCohomologicallyTame_of_compactSpace_of_finiteCWType (X : Type) [TopologicalSpace X]
    [CompactSpace X] [TauCeti.FiniteCWType X] :
    IsCohomologicallyTame X := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have := TauCeti.finite_singularCohomology_of_finiteCWType X ℚ k
    exact Module.Finite.equiv (compactSupportCohomologyIsoOfCompactSpace k).symm.toLinearEquiv
  · filter_upwards [TauCeti.eventually_isZero_singularCohomology_of_finiteCWType X ℚ] with k hk
    exact hk.of_iso (compactSupportCohomologyIsoOfCompactSpace k)

/-- On a compact space of finite CW type, the compactly supported Euler characteristic agrees with
the cellular Euler characteristic `TauCeti.eulerChar`. -/
theorem compactSupportEulerChar_eq_eulerChar (X : Type) [TopologicalSpace X] [CompactSpace X]
    [TauCeti.FiniteCWType X] :
    compactSupportEulerChar X = TauCeti.eulerChar X := by
  rw [compactSupportEulerChar_def, TauCeti.eulerChar_eq_finsum_finrank_singularCohomology X ℚ]
  exact finsum_congr fun k ↦ by
    rw [(compactSupportCohomologyIsoOfCompactSpace
      (X := _root_.TopCat.of X) k).toLinearEquiv.finrank_eq]

end CompactFiniteCW

section DisjointUnion

private def sumInlHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    _root_.TopCat.of X ⟶ _root_.TopCat.of (X ⊕ Y) :=
  _root_.TopCat.ofHom ⟨Sum.inl, continuous_inl⟩

private def sumInrHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    _root_.TopCat.of Y ⟶ _root_.TopCat.of (X ⊕ Y) :=
  _root_.TopCat.ofHom ⟨Sum.inr, continuous_inr⟩

private theorem isOpenEmbedding_sumInlHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsOpenEmbedding (sumInlHom X Y) :=
  IsOpenEmbedding.inl

private theorem isOpenEmbedding_sumInrHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsOpenEmbedding (sumInrHom X Y) :=
  IsOpenEmbedding.inr

private theorem isProperMap_sumInlHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsProperMap (sumInlHom X Y) :=
  IsClosedEmbedding.inl.isProperMap

private theorem isProperMap_sumInrHom (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsProperMap (sumInrHom X Y) :=
  IsClosedEmbedding.inr.isProperMap

private theorem isZero_singularCohomology_ofSubset_univ (Z : _root_.TopCat.{0}) (n : ℕ) :
    Limits.IsZero ((TopPair.ofSubset (Set.univ : Set Z)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) := by
  let P := TopPair.ofSubset (Set.univ : Set Z)
  let r : P.fst ⟶ P.snd :=
    _root_.TopCat.ofHom ⟨fun z ↦ (⟨z, Set.mem_univ z⟩ : (Set.univ : Set Z)), by fun_prop⟩
  have hr : P.map ≫ r = 𝟙 P.snd := _root_.TopCat.ext fun ⟨_, _⟩ ↦ rfl
  have hpi_zero : P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n = 0 :=
    TopPair.singularCohomologyπ_ofSubset_univ Z n
  have hmono : Mono (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) := by
    rcases n with _ | m
    · infer_instance
    · have hsec : _root_.TopCat.singularCohomologyMap r m ≫
          _root_.TopCat.singularCohomologyMap
            (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) P.map m = 𝟙 _ := by
        rw [← _root_.TopCat.singularCohomologyMap_comp, hr, _root_.TopCat.singularCohomologyMap_id]
      have hepi_prev : Epi (_root_.TopCat.singularCohomologyMap
          (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) P.map m) :=
        SplitEpi.epi ⟨_root_.TopCat.singularCohomologyMap r m, hsec⟩
      have hδ_zero : P.singularCohomologyδ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m (m + 1)
          rfl = 0 := by
        rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
              (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) P.map m),
          P.singularCohomologyMap_comp_singularCohomologyδ (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) m (m + 1) rfl,
          Limits.comp_zero]
      exact (P.singularCohomology_exact_relative (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m
        (m + 1) rfl).mono_g hδ_zero
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ
    (ModuleCat.of ℚ ℚ) n), hpi_zero, Category.id_comp, Limits.zero_comp]

private theorem extend_inl_comp_map_inl (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (n : ℕ) :
    compactSupportCohomologyExtend (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_sumInlHom X Y) n ≫
      compactSupportCohomologyMap (sumInlHom X Y) (isProperMap_sumInlHom X Y) n = 𝟙 _ := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_compactSupportCohomologyMap, Category.comp_id]
  have hcomap : Compacts.properPreimage (isProperMap_sumInlHom X Y)
      (K.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous) = K := by
    ext x
    simp [sumInlHom]
  have hp : TopPair.ofSubsetMap (sumInlHom X Y)
      (mapsTo_compl_compacts_properPreimage (sumInlHom X Y) (isProperMap_sumInlHom X Y)
        (K.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous)) =
      TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of X)) (mapsTo_id_compl_compacts hcomap.ge) ≫
      TopPair.ofSubsetMap (sumInlHom X Y)
        (mapsTo_compl_compacts_map (isOpenEmbedding_sumInlHom X Y).injective K) :=
    TopPair.hom_ext_of_fst _
      (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
  rw [hp, TopPair.singularCohomologyMap_comp_assoc,
    ← singularCohomologyComplCompactsMapIso_hom (isOpenEmbedding_sumInlHom X Y) K n,
    Iso.inv_hom_id_assoc, singularCohomologyMap_comp_compactSupportCohomologyι n hcomap.symm.le]

private theorem extend_inr_comp_map_inr (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (n : ℕ) :
    compactSupportCohomologyExtend (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_sumInrHom X Y) n ≫
      compactSupportCohomologyMap (sumInrHom X Y) (isProperMap_sumInrHom X Y) n = 𝟙 _ := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_compactSupportCohomologyMap, Category.comp_id]
  have hcomap : Compacts.properPreimage (isProperMap_sumInrHom X Y)
      (K.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous) = K := by
    ext y
    simp [sumInrHom]
  have hp : TopPair.ofSubsetMap (sumInrHom X Y)
      (mapsTo_compl_compacts_properPreimage (sumInrHom X Y) (isProperMap_sumInrHom X Y)
        (K.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous)) =
      TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of Y)) (mapsTo_id_compl_compacts hcomap.ge) ≫
      TopPair.ofSubsetMap (sumInrHom X Y)
        (mapsTo_compl_compacts_map (isOpenEmbedding_sumInrHom X Y).injective K) :=
    TopPair.hom_ext_of_fst _
      (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
  rw [hp, TopPair.singularCohomologyMap_comp_assoc,
    ← singularCohomologyComplCompactsMapIso_hom (isOpenEmbedding_sumInrHom X Y) K n,
    Iso.inv_hom_id_assoc, singularCohomologyMap_comp_compactSupportCohomologyι n hcomap.symm.le]

private theorem extend_inl_comp_map_inr (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (n : ℕ) :
    compactSupportCohomologyExtend (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_sumInlHom X Y) n ≫
      compactSupportCohomologyMap (sumInrHom X Y) (isProperMap_sumInrHom X Y) n = 0 := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_compactSupportCohomologyMap, Limits.comp_zero]
  have huniv : ((Compacts.properPreimage (isProperMap_sumInrHom X Y)
      (K.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous) : Compacts (_root_.TopCat.of Y)) :
      Set Y)ᶜ = Set.univ := by
    ext y
    simp [sumInlHom, sumInrHom]
  have hz : Limits.IsZero ((TopPair.ofSubset (X := _root_.TopCat.of Y)
      ((Compacts.properPreimage (isProperMap_sumInrHom X Y)
        (K.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous) :
          Compacts (_root_.TopCat.of Y)) : Set Y)ᶜ).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) := by
    rw [huniv]
    exact isZero_singularCohomology_ofSubset_univ (_root_.TopCat.of Y) n
  rw [hz.eq_of_src (compactSupportCohomologyι n _) 0, Limits.comp_zero, Limits.comp_zero]

private theorem extend_inr_comp_map_inl (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (n : ℕ) :
    compactSupportCohomologyExtend (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_sumInrHom X Y) n ≫
      compactSupportCohomologyMap (sumInlHom X Y) (isProperMap_sumInlHom X Y) n = 0 := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_compactSupportCohomologyMap, Limits.comp_zero]
  have huniv : ((Compacts.properPreimage (isProperMap_sumInlHom X Y)
      (K.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous) : Compacts (_root_.TopCat.of X)) :
      Set X)ᶜ = Set.univ := by
    ext x
    simp [sumInlHom, sumInrHom]
  have hz : Limits.IsZero ((TopPair.ofSubset (X := _root_.TopCat.of X)
      ((Compacts.properPreimage (isProperMap_sumInlHom X Y)
        (K.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous) :
          Compacts (_root_.TopCat.of X)) : Set X)ᶜ).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) := by
    rw [huniv]
    exact isZero_singularCohomology_ofSubset_univ (_root_.TopCat.of X) n
  rw [hz.eq_of_src (compactSupportCohomologyι n _) 0, Limits.comp_zero, Limits.comp_zero]

private abbrev sumPairFamily (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (L₁ : Compacts (_root_.TopCat.of X)) (L₂ : Compacts (_root_.TopCat.of Y)) :
    Bool → TopPair.{0}
  | true => TopPair.ofSubset (X := _root_.TopCat.of X) (L₁ : Set X)ᶜ
  | false => TopPair.ofSubset (X := _root_.TopCat.of Y) (L₂ : Set Y)ᶜ

private def sumPairMor (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (L₁ : Compacts (_root_.TopCat.of X)) (L₂ : Compacts (_root_.TopCat.of Y)) :
    TopPair.sigma (sumPairFamily X Y L₁ L₂) ⟶
      TopPair.ofSubset (X := _root_.TopCat.of (X ⊕ Y))
        (((L₁.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous) ⊔
          (L₂.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous) :
            Compacts (_root_.TopCat.of (X ⊕ Y))) : Set (X ⊕ Y))ᶜ :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun | ⟨true, x⟩ => Sum.inl x | ⟨false, y⟩ => Sum.inr y,
      continuous_sigma fun | true => continuous_inl | false => continuous_inr⟩)
    (_root_.TopCat.ofHom ⟨fun
      | ⟨true, x⟩ => ⟨Sum.inl x.val, by
          rintro (⟨x', hx', h⟩ | ⟨y', _, h⟩)
          · exact x.property (Sum.inl.inj h ▸ hx')
          · cases h⟩
      | ⟨false, y⟩ => ⟨Sum.inr y.val, by
          rintro (⟨x', _, h⟩ | ⟨y', hy', h⟩)
          · cases h
          · exact y.property (Sum.inr.inj h ▸ hy')⟩,
      continuous_sigma fun | true => by fun_prop | false => by fun_prop⟩)
    (_root_.TopCat.ext fun ⟨b, x⟩ ↦ by cases b <;> rfl)

private instance isIso_sumPairMor (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (L₁ : Compacts (_root_.TopCat.of X)) (L₂ : Compacts (_root_.TopCat.of Y)) :
    IsIso (sumPairMor X Y L₁ L₂) := by
  have hfst : IsIso (TopPair.Hom.fst (sumPairMor X Y L₁ L₂)) := by
    let σ := fun b : Bool ↦ ((sumPairFamily X Y L₁ L₂ b).fst : Type)
    refine ⟨_root_.TopCat.ofHom
      ⟨Sum.elim (Sigma.mk (β := σ) true) (Sigma.mk (β := σ) false),
        continuous_sum_dom.mpr
          ⟨continuous_sigmaMk (σ := σ) (i := true),
           continuous_sigmaMk (σ := σ) (i := false)⟩⟩,
      ?_, ?_⟩
    · ext ⟨b, x⟩
      cases b <;> rfl
    · ext (x | y) <;> rfl
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd (sumPairMor X Y L₁ L₂) ?_
  rintro ⟨(x | y), hxy⟩
  · refine ⟨⟨true, ⟨x, fun hx ↦ hxy (Or.inl ⟨x, hx, rfl⟩)⟩⟩, rfl⟩
  · refine ⟨⟨false, ⟨y, fun hy ↦ hxy (Or.inr ⟨y, hy, rfl⟩)⟩⟩, rfl⟩

private theorem singularCohomologyMap_sumPairMor_injective
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (L₁ : Compacts (_root_.TopCat.of X)) (L₂ : Compacts (_root_.TopCat.of Y)) (n : ℕ) :
    Function.Injective
      (TopPair.singularCohomologyMap (sumPairMor X Y L₁ L₂) n (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ)) := by
  have hiso : IsIso (TopPair.singularCohomologyMap (sumPairMor X Y L₁ L₂) n
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)) :=
    (TopPair.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map_isIso
      (sumPairMor X Y L₁ L₂).op
  exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.injective

private theorem eq_zero_of_singularCohomologyMap_sigmaι_eq_zero
    {ι : Type} [Small.{0} ι] (P : ι → TopPair.{0}) (n : ℕ)
    (w : (TopPair.sigma P).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (hw : ∀ i : ι, TopPair.singularCohomologyMap (TopPair.sigmaι P i) n w = 0) :
    w = 0 := by
  let fan := TauCeti.TopPair.isLimitFanSingularCohomology
    P (ModuleCat ℚ) (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
  let z : ModuleCat.of ℚ ℚ ⟶
      (TopPair.sigma P).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ w)
  have hz_eq : z = 0 := by
    refine Fan.IsLimit.hom_ext fan z 0 fun j ↦ ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    have hr : r = r • (1 : ℚ) := by simp
    rw [hr, map_smul, map_smul]
    simp only [Fan.mk_pt, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    have hz1 : (ModuleCat.Hom.hom z) (1 : ℚ) = w := one_smul ℚ w
    have hproj : (Fan.mk ((TopPair.sigma P).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) fun i ↦ TopPair.singularCohomologyMap (TopPair.sigmaι P i) n).proj j =
        TopPair.singularCohomologyMap (TopPair.sigmaι P j) n := rfl
    rw [hz1, hproj, map_zero]
    exact congrArg (r • ·) (hw j)
  have h1 : (LinearMap.toSpanSingleton ℚ _ w) (1 : ℚ) = 0 :=
    ConcreteCategory.congr_hom hz_eq (1 : ℚ)
  simpa using h1

private theorem sum_map_eq_zero_imp_eq_zero (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (c : (_root_.TopCat.of (X ⊕ Y)).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n)
    (hc₁ : compactSupportCohomologyMap (sumInlHom X Y) (isProperMap_sumInlHom X Y) n c = 0)
    (hc₂ : compactSupportCohomologyMap (sumInrHom X Y) (isProperMap_sumInrHom X Y) n c = 0) :
    c = 0 := by
  obtain ⟨K, -, y, rfl⟩ := exists_compactSupportCohomologyι_eq c ⊥
  rw [← ConcreteCategory.comp_apply, compactSupportCohomologyι_compactSupportCohomologyMap,
    ConcreteCategory.comp_apply, compactSupportCohomologyι_eq_zero_iff] at hc₁ hc₂
  obtain ⟨L₁, hKL₁, hL₁⟩ := hc₁
  obtain ⟨L₂, hKL₂, hL₂⟩ := hc₂
  let L : Compacts (_root_.TopCat.of (X ⊕ Y)) :=
    (L₁.map (sumInlHom X Y) (sumInlHom X Y).hom.continuous) ⊔
      (L₂.map (sumInrHom X Y) (sumInrHom X Y).hom.continuous)
  have hKL : K ≤ L := by
    rintro (x | y) hxy
    · exact Or.inl ⟨x, hKL₁ (Compacts.mem_properPreimage.mpr hxy), rfl⟩
    · exact Or.inr ⟨y, hKL₂ (Compacts.mem_properPreimage.mpr hxy), rfl⟩
  have hLcomap₁ : L.properPreimage (isProperMap_sumInlHom X Y) = L₁ := by
    ext x
    simp [L, sumInlHom, sumInrHom]
  have hLcomap₂ : L.properPreimage (isProperMap_sumInrHom X Y) = L₂ := by
    ext y
    simp [L, sumInlHom, sumInrHom]
  have hproj₁ : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (sumInlHom X Y)
      (mapsTo_compl_compacts_properPreimage (sumInlHom X Y) (isProperMap_sumInlHom X Y) L)) n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of (X ⊕ Y)))
        (mapsTo_id_compl_compacts hKL)) n y) = 0 := by
    have hpair : TopPair.ofSubsetMap (sumInlHom X Y)
        (mapsTo_compl_compacts_properPreimage (sumInlHom X Y) (isProperMap_sumInlHom X Y) L) ≫
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of (X ⊕ Y))) (mapsTo_id_compl_compacts hKL) =
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of X)) (mapsTo_id_compl_compacts hLcomap₁.ge) ≫
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of X)) (mapsTo_id_compl_compacts hKL₁) ≫
        TopPair.ofSubsetMap (sumInlHom X Y)
          (mapsTo_compl_compacts_properPreimage (sumInlHom X Y) (isProperMap_sumInlHom X Y) K) :=
      TopPair.hom_ext_of_fst _
        (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
    rw [← TopPair.singularCohomologyMap_comp_apply, hpair,
      TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
      hL₁, map_zero]
  have hproj₂ : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (sumInrHom X Y)
      (mapsTo_compl_compacts_properPreimage (sumInrHom X Y) (isProperMap_sumInrHom X Y) L)) n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of (X ⊕ Y)))
        (mapsTo_id_compl_compacts hKL)) n y) = 0 := by
    have hpair : TopPair.ofSubsetMap (sumInrHom X Y)
        (mapsTo_compl_compacts_properPreimage (sumInrHom X Y) (isProperMap_sumInrHom X Y) L) ≫
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of (X ⊕ Y))) (mapsTo_id_compl_compacts hKL) =
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of Y)) (mapsTo_id_compl_compacts hLcomap₂.ge) ≫
        TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of Y)) (mapsTo_id_compl_compacts hKL₂) ≫
        TopPair.ofSubsetMap (sumInrHom X Y)
          (mapsTo_compl_compacts_properPreimage (sumInrHom X Y) (isProperMap_sumInrHom X Y) K) :=
      TopPair.hom_ext_of_fst _
        (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
    rw [← TopPair.singularCohomologyMap_comp_apply, hpair,
      TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
      hL₂, map_zero]
  have hw_zero : TopPair.singularCohomologyMap (sumPairMor X Y L₁ L₂) n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of (X ⊕ Y)))
        (mapsTo_id_compl_compacts hKL)) n y) = 0 := by
    refine eq_zero_of_singularCohomologyMap_sigmaι_eq_zero (sumPairFamily X Y L₁ L₂) n _ fun b ↦ ?_
    cases b
    · have hcomm : TopPair.sigmaι (sumPairFamily X Y L₁ L₂) false ≫ sumPairMor X Y L₁ L₂ =
          TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of Y)) (mapsTo_id_compl_compacts hLcomap₂.le) ≫
          TopPair.ofSubsetMap (sumInrHom X Y)
            (mapsTo_compl_compacts_properPreimage (sumInrHom X Y) (isProperMap_sumInrHom X Y) L) :=
        TopPair.hom_ext_of_fst _
          (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
      rw [← TopPair.singularCohomologyMap_comp_apply, hcomm,
        TopPair.singularCohomologyMap_comp_apply, hproj₂, map_zero]
    · have hcomm : TopPair.sigmaι (sumPairFamily X Y L₁ L₂) true ≫ sumPairMor X Y L₁ L₂ =
          TopPair.ofSubsetMap (𝟙 (_root_.TopCat.of X)) (mapsTo_id_compl_compacts hLcomap₁.le) ≫
          TopPair.ofSubsetMap (sumInlHom X Y)
            (mapsTo_compl_compacts_properPreimage (sumInlHom X Y) (isProperMap_sumInlHom X Y) L) :=
        TopPair.hom_ext_of_fst _
          (by simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]; ext; rfl)
      rw [← TopPair.singularCohomologyMap_comp_apply, hcomm,
        TopPair.singularCohomologyMap_comp_apply, hproj₁, map_zero]
  have hy'_zero : TopPair.singularCohomologyMap (TopPair.ofSubsetMap
      (𝟙 (_root_.TopCat.of (X ⊕ Y))) (mapsTo_id_compl_compacts hKL)) n y = 0 :=
    singularCohomologyMap_sumPairMor_injective X Y L₁ L₂ n (hw_zero.trans (map_zero _).symm)
  rw [← singularCohomologyMap_comp_compactSupportCohomologyι_apply n hKL, hy'_zero, map_zero]

/-- Rational singular cohomology with compact supports of a disjoint union `X ⊕ Y` of Hausdorff
spaces splits as the direct product `H^k_c(X; ℚ) × H^k_c(Y; ℚ)` in every degree `k`. -/
def compactSupportCohomologySumEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (k : ℕ) :
    ((_root_.TopCat.of (X ⊕ Y)).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ≃ₗ[ℚ]
      ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ×
        ((_root_.TopCat.of Y).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  LinearEquiv.ofBijective
    ((compactSupportCohomologyMap (sumInlHom X Y) (isProperMap_sumInlHom X Y) k).hom.prod
      (compactSupportCohomologyMap (sumInrHom X Y) (isProperMap_sumInrHom X Y) k).hom)
    ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ sum_map_eq_zero_imp_eq_zero X Y k c
        (congrArg Prod.fst hc) (congrArg Prod.snd hc),
      fun ⟨a, b⟩ ↦ ⟨compactSupportCohomologyExtend (isOpenEmbedding_sumInlHom X Y) k a +
        compactSupportCohomologyExtend (isOpenEmbedding_sumInrHom X Y) k b, by
        ext
        · change (compactSupportCohomologyMap (sumInlHom X Y) (isProperMap_sumInlHom X Y) k)
              (compactSupportCohomologyExtend (isOpenEmbedding_sumInlHom X Y) k a +
                compactSupportCohomologyExtend (isOpenEmbedding_sumInrHom X Y) k b) = a
          rw [map_add, ← ConcreteCategory.comp_apply, extend_inl_comp_map_inl,
            ← ConcreteCategory.comp_apply, extend_inr_comp_map_inl]
          simp
        · change (compactSupportCohomologyMap (sumInrHom X Y) (isProperMap_sumInrHom X Y) k)
              (compactSupportCohomologyExtend (isOpenEmbedding_sumInlHom X Y) k a +
                compactSupportCohomologyExtend (isOpenEmbedding_sumInrHom X Y) k b) = b
          rw [map_add, ← ConcreteCategory.comp_apply, extend_inl_comp_map_inr,
            ← ConcreteCategory.comp_apply, extend_inr_comp_map_inr]
          simp⟩⟩

/-- Componentwise evaluation of `PaperLib.TopCat.compactSupportCohomologySumEquiv`. -/
theorem compactSupportCohomologySumEquiv_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (k : ℕ)
    (c : (_root_.TopCat.of (X ⊕ Y)).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :
    compactSupportCohomologySumEquiv X Y k c =
      (compactSupportCohomologyMap (_root_.TopCat.ofHom ⟨Sum.inl, continuous_inl⟩)
          IsClosedEmbedding.inl.isProperMap k c,
        compactSupportCohomologyMap (_root_.TopCat.ofHom ⟨Sum.inr, continuous_inr⟩)
          IsClosedEmbedding.inr.isProperMap k c) := by
  rfl

/-- The disjoint union of two Hausdorff cohomologically tame spaces is cohomologically tame. -/
theorem IsCohomologicallyTame.sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (hX : IsCohomologicallyTame X) (hY : IsCohomologicallyTame Y) :
    IsCohomologicallyTame (X ⊕ Y) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have := hX.1 k
    have := hY.1 k
    exact Module.Finite.equiv (compactSupportCohomologySumEquiv X Y k).symm
  · filter_upwards [hX.2, hY.2] with k hkX hkY
    have := ModuleCat.subsingleton_of_isZero hkX
    have := ModuleCat.subsingleton_of_isZero hkY
    have := (compactSupportCohomologySumEquiv X Y k).subsingleton
    exact ModuleCat.isZero_of_subsingleton _

/-- The compactly supported Euler characteristic is additive on disjoint unions of Hausdorff
cohomologically tame spaces. -/
theorem compactSupportEulerChar_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (hX : IsCohomologicallyTame X) (hY : IsCohomologicallyTame Y) :
    compactSupportEulerChar (X ⊕ Y) = compactSupportEulerChar X + compactSupportEulerChar Y := by
  have hfin (k : ℕ) : Module.finrank ℚ
      ((_root_.TopCat.of (X ⊕ Y)).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) =
      Module.finrank ℚ
        ((_root_.TopCat.of X).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) +
      Module.finrank ℚ
        ((_root_.TopCat.of Y).compactSupportCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) := by
    have := hX.1 k
    have := hY.1 k
    exact (compactSupportCohomologySumEquiv X Y k).finrank_eq.trans Module.finrank_prod
  rw [compactSupportEulerChar_def, compactSupportEulerChar_def, compactSupportEulerChar_def,
    ← finsum_add_distrib hX.hasFiniteSupport hY.hasFiniteSupport]
  refine finsum_congr fun k ↦ ?_
  rw [hfin k, Nat.cast_add, mul_add]

end DisjointUnion

section Product

/-- On compact spaces of finite CW type, the compactly supported Euler characteristic is
multiplicative. -/
theorem compactSupportEulerChar_prod_of_compactSpace (X Y : Type) [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [TauCeti.FiniteCWType X] [CompactSpace Y]
    [TauCeti.FiniteCWType Y] :
    compactSupportEulerChar (X × Y) = compactSupportEulerChar X * compactSupportEulerChar Y := by
  rw [compactSupportEulerChar_eq_eulerChar, TauCeti.eulerChar_prod,
    compactSupportEulerChar_eq_eulerChar, compactSupportEulerChar_eq_eulerChar]

end Product

end TopCat

namespace Homeomorph

section Homeomorphism

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism `H^k_c(Y) ≅ H^k_c(X)` on singular
cohomology with compact supports in every degree `k`. -/
@[expose]
def compactSupportCohomologyIso {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ) :
    ((_root_.TopCat.of Y).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ≅
      ((_root_.TopCat.of X).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    where
  hom := compactSupportCohomologyMap (_root_.TopCat.ofHom ⟨e, e.continuous⟩) e.isProperMap k
  inv := compactSupportCohomologyMap (_root_.TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
    e.symm.isProperMap k
  hom_inv_id := by
    have hcomp : _root_.TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ ≫
        _root_.TopCat.ofHom ⟨e, e.continuous⟩ = 𝟙 (_root_.TopCat.of Y) :=
      _root_.TopCat.ext fun y ↦ e.apply_symm_apply y
    rw [← compactSupportCohomologyMap_comp]
    have hcongr : ∀ {f g : _root_.TopCat.of Y ⟶ _root_.TopCat.of Y} (_h : f = g)
        (hf : IsProperMap f) (hg : IsProperMap g),
        compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) f hf k = compactSupportCohomologyMap g hg k := by
      rintro _ _ rfl _ _; rfl
    have hid : IsProperMap ⇑(ConcreteCategory.hom (𝟙 (_root_.TopCat.of Y))) := by simp
    rw [hcongr hcomp _ hid]
    exact compactSupportCohomologyMap_id k (h := hid)
  inv_hom_id := by
    have hcomp : _root_.TopCat.ofHom ⟨e, e.continuous⟩ ≫
        _root_.TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ = 𝟙 (_root_.TopCat.of X) :=
      _root_.TopCat.ext fun x ↦ e.symm_apply_apply x
    rw [← compactSupportCohomologyMap_comp]
    have hcongr : ∀ {f g : _root_.TopCat.of X ⟶ _root_.TopCat.of X} (_h : f = g)
        (hf : IsProperMap f) (hg : IsProperMap g),
        compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) f hf k = compactSupportCohomologyMap g hg k := by
      rintro _ _ rfl _ _; rfl
    have hid : IsProperMap ⇑(ConcreteCategory.hom (𝟙 (_root_.TopCat.of X))) := by simp
    rw [hcongr hcomp _ hid]
    exact compactSupportCohomologyMap_id k (h := hid)

/-- Cohomological tameness is invariant under homeomorphism. -/
theorem isCohomologicallyTame_iff {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopCat.IsCohomologicallyTame X ↔ TopCat.IsCohomologicallyTame Y := by
  refine ⟨fun hX ↦ ⟨fun k ↦ ?_, ?_⟩, fun hY ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · have := hX.1 k
    exact Module.Finite.equiv (compactSupportCohomologyIso e k).symm.toLinearEquiv
  · exact hX.2.mono fun k hk ↦ hk.of_iso (compactSupportCohomologyIso e k)
  · have := hY.1 k
    exact Module.Finite.equiv (compactSupportCohomologyIso e k).toLinearEquiv
  · exact hY.2.mono fun k hk ↦ hk.of_iso (compactSupportCohomologyIso e k).symm

/-- Homeomorphic spaces have the same compactly supported Euler characteristic. -/
theorem compactSupportEulerChar_eq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopCat.compactSupportEulerChar X = TopCat.compactSupportEulerChar Y := by
  rw [TopCat.compactSupportEulerChar_def, TopCat.compactSupportEulerChar_def]
  exact finsum_congr fun k ↦ by
    rw [(compactSupportCohomologyIso e k).toLinearEquiv.finrank_eq]

end Homeomorphism

end Homeomorph

end PaperLib
