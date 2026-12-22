/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import Mathlib.LinearAlgebra.AffineSpace.Homogenization

/-!
# Affine Geometry Matroids, Projective Hyperplane Complements, and Parallel Partitions

This module develops affine geometry matroids $\mathrm{AG}_K(P)$ (`Matroid.affGeomMatroid`) over
arbitrary division rings `K` on any affine space `P` modeled on a left `K`-module `V` via vector
homogenization `Homogenization K P`, the canonical order isomorphism between
`(affGeomMatroid K P).Flat` and `AffineSubspace K P`, finite-dimensional rank and cardinality
formulas, projective hyperplane-complement realizations $\mathrm{AG}_K(P) \cong
\mathrm{PG}_K(\mathcal{H}_K(P)) \setminus H_\infty$ and $\mathrm{PG}_K(W) \setminus H \cong
\mathrm{AG}_K(U)$ with projective-affine flat correspondence, and parallel hyperplane partitions
with the hyperplane intersection dichotomy.

## Main declarations

- **Affine geometry matroid $\mathrm{AG}_K(P)$**: `Matroid.affGeomMatroid`, `affGeomMatroid_def`,
  `affGeomMatroid_ground`, `instFinitaryAffGeomMatroid`, `affGeomMatroid_isRepresentableOver`,
  `affGeomMatroid_indep_iff`, `affGeomMatroid_indep_iff_affineIndependent`,
  `affGeomMatroid_mapEquiv`, `affGeomMatroidIsoOfAffineEquiv`,
  `affGeomMatroid_isIso_of_affineEquiv`.
- **Simplicity, flat lattice, rank, and cardinality**: `instSimpleAffGeomMatroid`,
  `mem_affGeomMatroid_closure_iff`, `affGeomMatroid_closure_eq`, `affGeomMatroid_isFlat_iff`,
  `affGeomMatroidFlatOrderIso`, `affGeomMatroidRestrictAffineSubspaceIso`,
  `affGeomMatroid_restrict_affineSubspace_isIso`, `instRankFiniteAffGeomMatroid`,
  `affGeomMatroid_isRkFinite`, `affGeomMatroid_rank_eq_finrank_add_one`,
  `affGeomMatroid_rk_affineSubspace`, `affGeomMatroid_rk_empty`, `affGeomMatroid_isHyperplane_iff`,
  `instFiniteAffGeomMatroid`, `affGeomMatroid_ncard_ground`,
  `affGeomMatroid_ncard_affineSubspace`.
- **Projective hyperplane complements and flat correspondence**: `projGeomMatroid_isFlat_iff`,
  `projGeomMatroidFlatOrderIso`, `projGeomMatroid_isHyperplane_iff`, `affGeomInftyHyperplane`,
  `mk_mem_affGeomInftyHyperplane_iff`, `mem_affGeomInftyHyperplane_iff_of_mk`,
  `affGeomInftyHyperplane_isFlat`, `affGeomInftyHyperplane_isHyperplane`,
  `affGeomInftyHyperplane_nonempty_iff`, `affGeomMatroidIsoProjDeleteInfty`,
  `affGeomMatroid_isIso_proj_delete_infty`, `projGeomDeleteHyperplaneIsoAffGeom`,
  `exists_isCoatom_and_projGeomMatroid_delete_isIso_affGeomMatroid`,
  `projGeomMatroid_delete_isFlat_sdiff`, `projGeomMatroid_closure_sdiff_eq_of_delete_isFlat`,
  `projGeomMatroid_not_closure_subset_of_delete_isFlat`,
  `projGeomMatroid_rk_eq_delete_rk_of_delete_isFlat`,
  `projGeomMatroid_rk_closure_inter_hyperplane_add_one`.
- **Parallel hyperplane partitions and intersection dichotomy**:
  `exists_parallel_hyperplane_partition`, `exists_parallel_hyperplane_partition_of_one_le_finrank`,
  `affGeomMatroid_rank_eq_one_of_finrank_eq_zero`,
  `affGeomMatroid_isHyperplane_iff_eq_empty_of_finrank_eq_zero`,
  `affGeomMatroid_hyperplane_inter_dichotomy`.
- **Witnesses**: `affGeomMatroid_zmod_two_fin_two_eq_unifOn`, `affGeomMatroidZModTwoFinTwoIsoUnif`,
  `affGeomMatroid_zmod_two_fin_two_isIso_unif`, `affGeomMatroid_zmod_three_fin_two_witness`.

## References

* Matthew Mizell, James Oxley, *Matroids Arising From Nested Sequences of Flats In Projective
  And Affine Geometries*, arXiv:2307.02423 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule
open scoped Affine LinearAlgebra.Projectivization

namespace Matroid

/-! ### 1. Affine Geometry Matroids `AG_K(P)` -/

section AffGeom

variable (K : Type*) {V : Type*} (P : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddTorsor V P]

/-- The affine geometry matroid $\mathrm{AG}_K(P)$ over a division ring `K` on an affine space `P`
modeled on a left `K`-module `V`, defined via `Homogenization.ofPoint`. -/
noncomputable def affGeomMatroid : Matroid P :=
  vectorMatroid K (Homogenization.ofPoint (R := K) (V := V) (P := P)) Set.univ

/-- Definitional expansion of `Matroid.affGeomMatroid`. -/
theorem affGeomMatroid_def :
    affGeomMatroid K P =
      vectorMatroid K (Homogenization.ofPoint (R := K) (V := V) (P := P)) Set.univ := rfl

/-- The ground set of `affGeomMatroid K P` is `Set.univ`. -/
@[simp, grind =]
theorem affGeomMatroid_ground : (affGeomMatroid K P).E = Set.univ := rfl

/-- Every affine geometry matroid `affGeomMatroid K P` is finitary. -/
instance instFinitaryAffGeomMatroid : (affGeomMatroid K P).Finitary := by
  rw [affGeomMatroid_def]; infer_instance

/-- Every affine geometry matroid `affGeomMatroid K P` is linearly representable over `K`. -/
theorem affGeomMatroid_isRepresentableOver : (affGeomMatroid K P).IsRepresentableOver K :=
  vectorMatroid_isRepresentableOver K (Homogenization.ofPoint (R := K) (V := V) (P := P)) Set.univ

variable {K P}

/-- A subset `I` of `P` is independent in `affGeomMatroid K P` iff its homogenized images in
`Homogenization K P` are `K`-linearly independent. -/
@[simp, grind =]
theorem affGeomMatroid_indep_iff {I : Set P} :
    (affGeomMatroid K P).Indep I ↔
      LinearIndependent K (fun x : I ↦ Homogenization.ofPoint (R := K) x.val) := by
  rw [affGeomMatroid_def, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

private lemma linearIndependent_ofPoint_iff_affineIndependent {ι : Type*} (f : ι → P) :
    LinearIndependent K (fun i ↦ Homogenization.ofPoint (R := K) (f i)) ↔
      AffineIndependent K f := by
  rw [linearIndependent_iff', affineIndependent_def]
  let p₀ : P := Classical.arbitrary P
  have hdecomp (s : Finset ι) (w : ι → K) :
      ∑ i ∈ s, w i • Homogenization.ofPoint (R := K) (f i) =
        Homogenization.ofVector (R := K) (s.weightedVSubOfPoint f p₀ w) +
          (∑ i ∈ s, w i) • Homogenization.ofPoint (R := K) p₀ := by
    rw [Finset.weightedVSubOfPoint_apply, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Homogenization.ofVector_vsub, ← smul_add, sub_add_cancel]
  refine ⟨fun hli s w hw hv ↦ hli s w ?_, fun haff s w hsum ↦ ?_⟩
  · rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w f hw p₀] at hv
    rw [hdecomp, hv, hw, map_zero, zero_smul, add_zero]
  · have hw : ∑ i ∈ s, w i = 0 := by
      simpa [map_sum] using congr_arg (Homogenization.weight (R := K)) hsum
    refine haff s w hw ?_
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w f hw p₀]
    rw [hdecomp, hw, zero_smul, add_zero] at hsum
    exact Homogenization.ofVector_injective (hsum.trans (map_zero _).symm)

/-- Independence in `affGeomMatroid K P` coincides with affine independence over `K`. -/
theorem affGeomMatroid_indep_iff_affineIndependent {I : Set P} :
    (affGeomMatroid K P).Indep I ↔ AffineIndependent K (fun x : I ↦ (x : P)) :=
  affGeomMatroid_indep_iff.trans (linearIndependent_ofPoint_iff_affineIndependent _)

end AffGeom

section AffineEquiv

variable {K : Type*} [DivisionRing K]
  {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ P₂]

/-- Pushing `affGeomMatroid K P₁` forward along `e : P₁ ≃ᵃ[K] P₂` yields `affGeomMatroid K P₂`. -/
theorem affGeomMatroid_mapEquiv (e : P₁ ≃ᵃ[K] P₂) :
    (affGeomMatroid K P₁).mapEquiv e.toEquiv = affGeomMatroid K P₂ := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, affGeomMatroid_indep_iff, affGeomMatroid_indep_iff]
  let g : I ≃ ↑(e.toEquiv.symm '' I) := Equiv.Set.image e.toEquiv.symm I e.toEquiv.symm.injective
  have hcomp : ((fun x : ↑(e.toEquiv.symm '' I) ↦ Homogenization.ofPoint (R := K) x.val) ∘ g) =
      (Homogenization.congr e.symm).toLinearMap ∘
        fun x : I ↦ Homogenization.ofPoint (R := K) x.val := by
    ext x
    change Homogenization.ofPoint (R := K) (e.toEquiv.symm x.val) =
      (Homogenization.congr e.symm) (Homogenization.ofPoint (R := K) x.val)
    rw [Homogenization.coe_congr, Homogenization.map_apply_ofPoint]; rfl
  rw [← linearIndependent_equiv g, hcomp, LinearMap.linearIndependent_iff
    (Homogenization.congr e.symm).toLinearMap
    (LinearMap.ker_eq_bot.mpr (Homogenization.congr e.symm).injective)]

/-- Every `e : P₁ ≃ᵃ[K] P₂` induces `(affGeomMatroid K P₁).Iso (affGeomMatroid K P₂)`. -/
noncomputable def affGeomMatroidIsoOfAffineEquiv (e : P₁ ≃ᵃ[K] P₂) :
    (affGeomMatroid K P₁).Iso (affGeomMatroid K P₂) :=
  Iso.ofEquiv (affGeomMatroid_mapEquiv e)

/-- Action of `affGeomMatroidIsoOfAffineEquiv e` on ground-set elements. -/
theorem affGeomMatroidIsoOfAffineEquiv_apply_coe (e : P₁ ≃ᵃ[K] P₂) (x : (affGeomMatroid K P₁).E) :
    ((affGeomMatroidIsoOfAffineEquiv e).toEquiv x : P₂) = e x.val := rfl

/-- Subset image under `affGeomMatroidIsoOfAffineEquiv e` equals `e '' X`. -/
@[simp]
theorem affGeomMatroidIsoOfAffineEquiv_image (e : P₁ ≃ᵃ[K] P₂) (X : Set P₁) :
    (affGeomMatroidIsoOfAffineEquiv e).image X = e '' X := by
  ext y
  simp only [Iso.image_def, affGeomMatroid_ground, mem_image, Subtype.exists, mem_univ,
    exists_true_left]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, hy⟩⟩

/-- Affine-equivalent spaces have isomorphic affine geometry matroids. -/
theorem affGeomMatroid_isIso_of_affineEquiv (e : P₁ ≃ᵃ[K] P₂) :
    (affGeomMatroid K P₁).IsIso (affGeomMatroid K P₂) :=
  ⟨affGeomMatroidIsoOfAffineEquiv e⟩

end AffineEquiv

/-! ### 2. Simplicity, Affine-Subspace Flat Lattice, Rank, and Cardinality -/

section FlatLatticeAndRank

variable (K : Type*) {V : Type*} (P : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddTorsor V P]

private lemma ofPoint_ne_zero (p : P) : Homogenization.ofPoint (R := K) p ≠ 0 := fun h0 ↦
  one_ne_zero (α := K) (by simpa using congr_arg (Homogenization.weight (R := K)) h0)

/-- Every affine geometry matroid `affGeomMatroid K P` is simple. -/
instance instSimpleAffGeomMatroid : (affGeomMatroid K P).Simple := by
  refine simple_iff_loopless_and_forall_pair_indep.mpr ⟨?_, fun p q _ _ ↦ ?_⟩
  · rw [loopless_iff_forall_isNonloop]
    exact fun p _ ↦ indep_singleton.mp
      (affGeomMatroid_indep_iff.mpr (LinearIndepOn.singleton (ofPoint_ne_zero K P p)))
  · by_cases hpq : p = q
    · subst hpq; rw [pair_eq_singleton, affGeomMatroid_indep_iff]
      exact LinearIndepOn.singleton (ofPoint_ne_zero K P p)
    · rw [affGeomMatroid_indep_iff]
      change LinearIndepOn K (Homogenization.ofPoint (R := K)) {p, q}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hpq)]
      refine ⟨LinearIndepOn.singleton (ofPoint_ne_zero K P q), fun hmem ↦ hpq ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
      have hw : c = 1 := by simpa using congr_arg (Homogenization.weight (R := K)) hc
      exact Homogenization.ofPoint_injective (by simpa [hw] using hc.symm)

variable {K P}

/-- Closure membership in `affGeomMatroid K P` coincides with membership in `affineSpan K X`. -/
@[simp, grind =]
theorem mem_affGeomMatroid_closure_iff {X : Set P} {p : P} :
    p ∈ (affGeomMatroid K P).closure X ↔ p ∈ affineSpan K X := by
  rw [affGeomMatroid_def, mem_vectorMatroid_closure_iff, inter_univ, and_iff_right (mem_univ p)]
  have hXrange : X = Set.range ((↑) : X → P) := Subtype.range_coe.symm
  refine ⟨fun hspan ↦ ?_, fun hp ↦ ?_⟩
  · have himg : Homogenization.ofPoint (R := K) '' X =
        Set.range (fun x : X ↦ Homogenization.ofPoint (R := K) (x : P)) := by ext z; simp
    rw [himg, Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    obtain ⟨c, hc⟩ := hspan
    have hw : ∑ i ∈ c.support, c i = 1 := by
      simpa [Finsupp.sum, map_sum] using congr_arg (Homogenization.weight (R := K)) hc
    have hmap : Homogenization.ofPoint (R := K)
        (c.support.affineCombination K ((↑) : X → P) c) =
        Homogenization.ofPoint (R := K) p := by
      rw [c.support.map_affineCombination ((↑) : X → P) c hw (Homogenization.ofPoint (R := K)),
        Finset.affineCombination_eq_linear_combination _ _ _ hw]
      exact hc
    have hmem : c.support.affineCombination K ((↑) : X → P) c ∈
        affineSpan K (Set.range ((↑) : X → P)) :=
      affineCombination_mem_affineSpan hw ((↑) : X → P)
    rwa [← hXrange, Homogenization.ofPoint_injective hmap] at hmem
  · rw [hXrange] at hp
    obtain ⟨s, w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan hp
    rw [s.map_affineCombination ((↑) : X → P) w hw (Homogenization.ofPoint (R := K)),
      Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, i.property, rfl⟩)

/-- Explicit affine-span formula for the closure operator of `affGeomMatroid K P`. -/
theorem affGeomMatroid_closure_eq (X : Set P) :
    (affGeomMatroid K P).closure X = (affineSpan K X : Set P) :=
  Set.ext fun _ ↦ mem_affGeomMatroid_closure_iff

/-- Flats of `affGeomMatroid K P` are the underlying point sets of `AffineSubspace K P`. -/
theorem affGeomMatroid_isFlat_iff {F : Set P} :
    (affGeomMatroid K P).IsFlat F ↔ ∃ S : AffineSubspace K P, (S : Set P) = F := by
  rw [isFlat_iff_closure_eq, affGeomMatroid_closure_eq]
  refine ⟨fun h ↦ ⟨affineSpan K F, h⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  rw [← hS]; exact congr_arg SetLike.coe ((AffineSubspace.gi K V P).l_u_eq S)

variable (K P)

/-- Canonical order isomorphism `(affGeomMatroid K P).Flat ≃o AffineSubspace K P`. -/
noncomputable def affGeomMatroidFlatOrderIso :
    (affGeomMatroid K P).Flat ≃o AffineSubspace K P where
  toFun F :=
    { carrier := F
      smul_vsub_vadd_mem' := fun c {p₁ p₂ p₃} h₁ h₂ h₃ ↦ by
        have hEq := (affGeomMatroid_closure_eq (F : Set P)).symm.trans F.closure_coe
        rw [← hEq] at h₁ h₂ h₃ ⊢
        exact (affineSpan K (F : Set P)).smul_vsub_vadd_mem c h₁ h₂ h₃ }
  invFun S := ⟨S, affGeomMatroid_isFlat_iff.mpr ⟨S, rfl⟩⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

/-- Underlying point set of `affGeomMatroidFlatOrderIso K P F`. -/
@[simp]
theorem coe_affGeomMatroidFlatOrderIso_apply (F : (affGeomMatroid K P).Flat) :
    ((affGeomMatroidFlatOrderIso K P F : AffineSubspace K P) : Set P) = F := rfl

/-- Applying `affGeomMatroidFlatOrderIso K P` to `F` yields `affineSpan K (F : Set P)`. -/
theorem affGeomMatroidFlatOrderIso_apply_eq_affineSpan (F : (affGeomMatroid K P).Flat) :
    affGeomMatroidFlatOrderIso K P F = affineSpan K (F : Set P) :=
  SetLike.coe_injective ((affGeomMatroid_closure_eq (F : Set P)).symm.trans F.closure_coe).symm

/-- Underlying point set of `(affGeomMatroidFlatOrderIso K P).symm S`. -/
@[simp]
theorem coe_affGeomMatroidFlatOrderIso_symm_apply (S : AffineSubspace K P) :
    (((affGeomMatroidFlatOrderIso K P).symm S : (affGeomMatroid K P).Flat) : Set P) = S := rfl

/-- Restricting `affGeomMatroid K P` to any nonempty `S : AffineSubspace K P` is canonically
isomorphic to `affGeomMatroid K S`. -/
noncomputable def affGeomMatroidRestrictAffineSubspaceIso (S : AffineSubspace K P) [Nonempty S] :
    ((affGeomMatroid K P) ↾ (S : Set P)).Iso (affGeomMatroid K S) := by
  have hSE : ((affGeomMatroid K P) ↾ (S : Set P)).E = (S : Set P) := restrict_ground_eq
  let e : ((affGeomMatroid K P) ↾ (S : Set P)).E ≃ (affGeomMatroid K S).E :=
    { toFun := fun x ↦ ⟨⟨x.val, hSE.subset x.property⟩, mem_univ _⟩
      invFun := fun y ↦ ⟨y.val.val, hSE.symm.subset y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Iso.ofForallIndep e fun I ↦ ?_
  have hIS : ((↑) '' I : Set P) ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact hSE.subset x.property
  rw [restrict_indep_iff, and_iff_left hIS, affGeomMatroid_indep_iff, affGeomMatroid_indep_iff]
  let g : I ≃ ↑((↑) '' I : Set P) := Equiv.Set.image Subtype.val I Subtype.val_injective
  let g' : I ≃ ↑((↑) '' (e '' I) : Set S) := (Equiv.Set.image e I e.injective).trans
    (Equiv.Set.image Subtype.val (e '' I) Subtype.val_injective)
  have hcomp : ((fun x : ↑((↑) '' I : Set P) ↦ Homogenization.ofPoint (R := K) x.val) ∘ g) =
      (Homogenization.map (R := K) S.subtype) ∘
        ((fun y : ↑((↑) '' (e '' I) : Set S) ↦ Homogenization.ofPoint (R := K) y.val) ∘ g') :=
    funext fun x ↦ (Homogenization.map_apply_ofPoint S.subtype _).symm
  rw [← linearIndependent_equiv g, ← linearIndependent_equiv g', hcomp,
    LinearMap.linearIndependent_iff (Homogenization.map (R := K) S.subtype)
      (LinearMap.ker_eq_bot.mpr (Homogenization.map_injective.mpr S.subtype_injective))]

/-- Propositional isomorphism `((affGeomMatroid K P) ↾ (S : Set P)).IsIso (affGeomMatroid K S)`. -/
theorem affGeomMatroid_restrict_affineSubspace_isIso (S : AffineSubspace K P) [Nonempty S] :
    ((affGeomMatroid K P) ↾ (S : Set P)).IsIso (affGeomMatroid K S) :=
  ⟨affGeomMatroidRestrictAffineSubspaceIso K P S⟩

/-- The rank of the empty set in `affGeomMatroid K P` is `0`. -/
theorem affGeomMatroid_rk_empty : (affGeomMatroid K P).rk (∅ : Set P) = 0 := rk_empty _

/-- Over a finite-dimensional left `K`-module `V`, `affGeomMatroid K P` has finite rank. -/
instance instRankFiniteAffGeomMatroid [FiniteDimensional K V] :
    (affGeomMatroid K P).RankFinite := by
  rw [affGeomMatroid_def]; infer_instance

/-- Over a finite-dimensional left `K`-module `V`, every `X ⊆ P` has finite rank. -/
theorem affGeomMatroid_isRkFinite [FiniteDimensional K V] (X : Set P) :
    (affGeomMatroid K P).IsRkFinite X := (affGeomMatroid K P).isRkFinite_set X

/-- Over finite-dimensional `V`, `(affGeomMatroid K P).rank = Module.finrank K V + 1`. -/
@[simp, grind =]
theorem affGeomMatroid_rank_eq_finrank_add_one [FiniteDimensional K V] :
    (affGeomMatroid K P).rank = Module.finrank K V + 1 := by
  rw [affGeomMatroid_def, vectorMatroid_rank_eq_finrank, image_univ,
    Homogenization.span_range_ofPoint, finrank_top]
  let e : Homogenization K P ≃ₗ[K] V × K :=
    (Homogenization.congr (AffineEquiv.vaddConst K (Classical.arbitrary P)).symm).trans
      Homogenization.toProd
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

variable {K P}

/-- For any nonempty `S : AffineSubspace K P` over finite-dimensional `V`,
`(affGeomMatroid K P).rk (S : Set P) = Module.finrank K S.direction + 1`. -/
theorem affGeomMatroid_rk_affineSubspace [FiniteDimensional K V] {S : AffineSubspace K P}
    (hS : (S : Set P).Nonempty) :
    (affGeomMatroid K P).rk (S : Set P) = Module.finrank K S.direction + 1 := by
  let _ : Nonempty S := hS.to_subtype
  have hrk := (affGeomMatroidRestrictAffineSubspaceIso K P S).rank_eq
  rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl,
    affGeomMatroid_rank_eq_finrank_add_one] at hrk

/-- Hyperplane characterization in `affGeomMatroid K P` over finite-dimensional `V`. -/
theorem affGeomMatroid_isHyperplane_iff [FiniteDimensional K V] {H : Set P} :
    (affGeomMatroid K P).IsHyperplane H ↔
      (∃ S : AffineSubspace K P, (S : Set P) = H) ∧
        (affGeomMatroid K P).rk H = Module.finrank K V := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, affGeomMatroid_isFlat_iff,
    affGeomMatroid_rank_eq_finrank_add_one]
  exact and_congr_right fun _ ↦ Nat.add_right_cancel_iff

variable (K P)

/-- Over a finite division ring `K` and finite-dimensional `V`, `affGeomMatroid K P` is finite. -/
instance instFiniteAffGeomMatroid [Finite K] [FiniteDimensional K V] :
    (affGeomMatroid K P).Finite := by
  have : Finite V := Module.finite_of_finite K
  have : Finite P := Finite.of_equiv V (Equiv.vaddConst (Classical.arbitrary P))
  exact ⟨Set.toFinite _⟩

/-- Over finite `K` and finite-dimensional `V`, `(affGeomMatroid K P).E.ncard` equals
`Fintype.card K ^ Module.finrank K V`. -/
theorem affGeomMatroid_ncard_ground [Fintype K] [FiniteDimensional K V] :
    (affGeomMatroid K P).E.ncard = Fintype.card K ^ Module.finrank K V := by
  classical
  let e : P ≃ (Fin (Module.finrank K V) → K) :=
    (Equiv.vaddConst (Classical.arbitrary P)).symm.trans (Module.finBasis K V).equivFun.toEquiv
  let _ : Fintype P := Fintype.ofEquiv _ e.symm
  rw [affGeomMatroid_ground, ncard_univ, ← Fintype.card_eq_nat_card, Fintype.card_congr e,
    Fintype.card_fun, Fintype.card_fin]

variable {K P}

/-- Every nonempty `S : AffineSubspace K P` over finite `K` and finite-dimensional `V` has
cardinality `Fintype.card K ^ Module.finrank K S.direction`. -/
theorem affGeomMatroid_ncard_affineSubspace [Fintype K] [FiniteDimensional K V]
    {S : AffineSubspace K P} (hS : (S : Set P).Nonempty) :
    (S : Set P).ncard = Fintype.card K ^ Module.finrank K S.direction := by
  let _ : Nonempty S := hS.to_subtype
  have hcard := affGeomMatroid_ncard_ground K S
  rw [affGeomMatroid_ground, ncard_univ] at hcard
  exact (Nat.card_coe_set_eq _).symm.trans hcard

end FlatLatticeAndRank

/-! ### 3. Projective Hyperplane-Complement Equivalence and Flat Correspondence -/

section ProjComplement

section ProjFlats

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- The `K`-span of projective representatives of `{x : ℙ K W | x.rep ∈ U}` recovers `U`. -/
lemma projGeomMatroid_span_rep_setOf_mem (U : Submodule K W) :
    Submodule.span K (Projectivization.rep '' {x : ℙ K W | x.rep ∈ U}) = U := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ hx) fun u hu ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; exact zero_mem _
  · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K u hu0
    have hxU : (Projectivization.mk K u hu0).rep ∈ U := hc ▸ U.smul_mem c.val hu
    rw [show u = (c⁻¹ : Kˣ) • (Projectivization.mk K u hu0).rep by rw [← hc, inv_smul_smul]]
    exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val (Submodule.subset_span ⟨_, hxU, rfl⟩)

/-- Flats of `projGeomMatroid K W` are `{x : ℙ K W | x.rep ∈ U}` for `U : Submodule K W`. -/
theorem projGeomMatroid_isFlat_iff {F : Set (ℙ K W)} :
    (projGeomMatroid K W).IsFlat F ↔ ∃ U : Submodule K W, F = {x : ℙ K W | x.rep ∈ U} := by
  rw [isFlat_iff_closure_eq]
  refine ⟨fun h ↦ ⟨Submodule.span K (Projectivization.rep '' F), ?_⟩, fun ⟨U, hU⟩ ↦ ?_⟩
  · rw [← h, projGeomMatroid_closure_eq, projGeomMatroid_span_rep_setOf_mem]
  · rw [hU, projGeomMatroid_closure_eq, projGeomMatroid_span_rep_setOf_mem]

variable (K W) in
/-- Canonical order isomorphism `(projGeomMatroid K W).Flat ≃o Submodule K W`. -/
noncomputable def projGeomMatroidFlatOrderIso :
    (projGeomMatroid K W).Flat ≃o Submodule K W where
  toFun F := Submodule.span K (Projectivization.rep '' (F : Set (ℙ K W)))
  invFun U := ⟨{x : ℙ K W | x.rep ∈ U}, projGeomMatroid_isFlat_iff.mpr ⟨U, rfl⟩⟩
  left_inv F := SetLike.coe_injective <| by
    change {x : ℙ K W | x.rep ∈ Submodule.span K (Projectivization.rep '' (F : Set (ℙ K W)))} = F
    rw [← projGeomMatroid_closure_eq, F.closure_coe]
  right_inv U := projGeomMatroid_span_rep_setOf_mem U
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Submodule.span_mono (image_mono h)⟩
    have hx' : x ∈ (projGeomMatroid K W).closure (F₁ : Set (ℙ K W)) := by
      rw [F₁.closure_coe]; exact hx
    have hx₂ : x ∈ (projGeomMatroid K W).closure (F₂ : Set (ℙ K W)) :=
      mem_projGeomMatroid_closure_iff.mpr (h (mem_projGeomMatroid_closure_iff.mp hx'))
    rwa [F₂.closure_coe] at hx₂

/-- Submodule associated to `F` by `projGeomMatroidFlatOrderIso K W`. -/
@[simp]
theorem projGeomMatroidFlatOrderIso_apply (F : (projGeomMatroid K W).Flat) :
    projGeomMatroidFlatOrderIso K W F =
      Submodule.span K (Projectivization.rep '' (F : Set (ℙ K W))) := rfl

/-- Underlying projective subset of `(projGeomMatroidFlatOrderIso K W).symm U`. -/
@[simp]
theorem coe_projGeomMatroidFlatOrderIso_symm_apply (U : Submodule K W) :
    (((projGeomMatroidFlatOrderIso K W).symm U : (projGeomMatroid K W).Flat) : Set (ℙ K W)) =
      {x : ℙ K W | x.rep ∈ U} := rfl

/-- Hyperplanes of `projGeomMatroid K W` correspond bijectively to coatoms `U : Submodule K W`. -/
theorem projGeomMatroid_isHyperplane_iff {H : Set (ℙ K W)} :
    (projGeomMatroid K W).IsHyperplane H ↔
      ∃ U : Submodule K W, IsCoatom U ∧ H = {x : ℙ K W | x.rep ∈ U} := by
  refine ⟨fun hH ↦ ?_, fun ⟨U, hU, hH⟩ ↦ ?_⟩
  · let HF : (projGeomMatroid K W).Flat := ⟨H, hH.isFlat⟩
    refine ⟨projGeomMatroidFlatOrderIso K W HF,
      ((projGeomMatroidFlatOrderIso K W).isCoatom_iff HF).mpr (Flat.isCoatom_iff.mpr hH), ?_⟩
    change H = ((projGeomMatroidFlatOrderIso K W).symm (projGeomMatroidFlatOrderIso K W HF) :
      Set (ℙ K W))
    rw [OrderIso.symm_apply_apply]; rfl
  · subst hH
    exact Flat.isCoatom_iff.mp (((projGeomMatroidFlatOrderIso K W).symm.isCoatom_iff U).mpr hU)

/-- Deleting the projective hyperplane `H = {x : ℙ K W | x.rep ∈ U}` of a coatom `U : Submodule K W`
from `projGeomMatroid K W` yields a matroid isomorphic to `affGeomMatroid K U`. -/
noncomputable def projGeomDeleteHyperplaneIsoAffGeom {U : Submodule K W} (hU : IsCoatom U)
    {H : Set (ℙ K W)} (hH : H = {x : ℙ K W | x.rep ∈ U}) :
    ((projGeomMatroid K W) ＼ H).Iso (affGeomMatroid K U) := by
  subst hH
  have hUne : ∃ w₀ : W, w₀ ∉ U := by
    by_contra hno; push Not at hno; exact hU.1 (eq_top_iff.mpr fun w _ ↦ hno w)
  let w₀ : W := hUne.choose
  have hw₀ : w₀ ∉ U := hUne.choose_spec
  have hsup : U ⊔ Submodule.span K {w₀} = ⊤ := hU.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦
    hw₀ (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₀)))
  let Φ : Homogenization K U →ₗ[K] W :=
    (U.subtype.comp (LinearMap.fst K U K) + (LinearMap.snd K U K).smulRight w₀).comp
      Homogenization.toProd.toLinearMap
  have hΦ_inj : Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun z hz ↦ by
    change ((Homogenization.toProd z).1 : W) + (Homogenization.toProd z).2 • w₀ = 0 at hz
    have hc0 : (Homogenization.toProd z).2 = 0 := by_contra fun hc ↦ hw₀ <|
      (inv_smul_smul₀ hc w₀) ▸ U.smul_mem _
        ((eq_neg_of_add_eq_zero_right hz) ▸ U.neg_mem (Homogenization.toProd z).1.property)
    exact Homogenization.toProd.injective
      ((Prod.ext (Subtype.ext (by simpa [hc0] using hz)) hc0).trans
        (map_zero Homogenization.toProd).symm)
  have hadd_notMem (u : U) : (u : W) + w₀ ∉ U :=
      fun hm ↦ hw₀ (by simpa using U.sub_mem hm u.property)
  have hadd_ne (u : U) : (u : W) + w₀ ≠ 0 := fun h0 ↦ hadd_notMem u (h0 ▸ U.zero_mem)
  let Mdel := (projGeomMatroid K W) ＼ {x : ℙ K W | x.rep ∈ U}
  let fwd : U → Mdel.E := fun u ↦
    ⟨Projectivization.mk K ((u : W) + w₀) (hadd_ne u), mem_univ _, fun hxH ↦ by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ((u : W) + w₀) (hadd_ne u)
      exact hadd_notMem u ((inv_smul_smul c ((u : W) + w₀)) ▸
        U.smul_mem (c⁻¹ : Kˣ).val (hc.symm ▸ hxH))⟩
  have hexists_u (x : Mdel.E) : ∃ u : U, fwd u = x := by
    have hxU : x.val.rep ∉ U := x.property.2
    obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : x.val.rep ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hc : c ≠ 0 := fun hc0 ↦ hxU (by rw [← huz, hc0, zero_smul, add_zero]; exact hu)
    refine ⟨⟨c⁻¹ • u, U.smul_mem c⁻¹ hu⟩, Subtype.ext <|
      ((Projectivization.mk_eq_mk_iff' K _ _ _ x.val.rep_ne_zero).mpr ⟨c⁻¹, ?_⟩).trans
        (Projectivization.mk_rep x.val)⟩
    rw [← huz, smul_add, inv_smul_smul₀ hc]
  have hfwd_inj : Injective fwd := fun u₁ u₂ h12 ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (congr_arg Subtype.val h12)
    have hc1 : c = 1 := by_contra fun hne1 ↦ by
      have hsub : (1 - c) • w₀ = c • (u₂ : W) - (u₁ : W) := by
        rw [sub_smul, one_smul]
        rw [smul_add] at hc
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm w₀, ← hc, add_comm])
      exact hw₀ ((inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hne1)) w₀) ▸
        U.smul_mem _ (hsub ▸ U.sub_mem (U.smul_mem c u₂.property) u₁.property))
    rw [hc1, one_smul] at hc
    exact Subtype.ext (add_right_cancel hc.symm)
  let e : (affGeomMatroid K U).E ≃ Mdel.E :=
    { toFun := fun u ↦ fwd u.val
      invFun := fun x ↦ ⟨(hexists_u x).choose, mem_univ _⟩
      left_inv := fun u ↦ Subtype.ext (hfwd_inj (hexists_u (fwd u.val)).choose_spec)
      right_inv := fun x ↦ (hexists_u x).choose_spec }
  refine (Iso.ofForallIndep e fun I ↦ ?_).symm
  have hdisj : Disjoint ((↑) '' (e '' I) : Set (ℙ K W)) {x : ℙ K W | x.rep ∈ U} :=
    Set.disjoint_left.mpr fun _ ⟨z, _, hzx⟩ hmem ↦ (hzx ▸ z.property.2) hmem
  rw [affGeomMatroid_indep_iff, delete_indep_iff, and_iff_left hdisj, projGeomMatroid_indep_iff]
  let g₁ : I ≃ ↑((↑) '' I : Set U) := Equiv.Set.image Subtype.val I Subtype.val_injective
  let g₂ : I ≃ ↑((↑) '' (e '' I) : Set (ℙ K W)) := (Equiv.Set.image e I e.injective).trans
    (Equiv.Set.image Subtype.val (e '' I) Subtype.val_injective)
  choose c hc using fun x : I ↦ Projectivization.exists_smul_eq_mk_rep K _ (hadd_ne x.val.val)
  have h1 : ((fun z : ↑((↑) '' I : Set U) ↦ Homogenization.ofPoint (R := K) z.val) ∘ g₁) =
      fun x : I ↦ Homogenization.ofPoint (R := K) x.val.val := rfl
  have h2 : ((fun q : ↑((↑) '' (e '' I) : Set (ℙ K W)) ↦ q.val.rep) ∘ g₂) =
      fun x : I ↦ c x • Φ (Homogenization.ofPoint (R := K) x.val.val) :=
    funext fun x ↦ by
      change (Projectivization.mk K ((x.val.val : W) + w₀) (hadd_ne x.val.val)).rep = _
      rw [← hc x]; simp [Φ]
  rw [← linearIndependent_equiv g₁, ← linearIndependent_equiv g₂, h1, h2,
    (LinearMap.linearIndependent_iff Φ (LinearMap.ker_eq_bot.mpr hΦ_inj)).symm]
  exact ⟨fun h ↦ h.units_smul c, fun h ↦ by
    convert h.units_smul c⁻¹ using 1
    ext x; dsimp only [Function.comp_apply]
    simp only [Pi.smul_apply', Pi.inv_apply, inv_smul_smul]⟩

/-- Deleting `H = {x : ℙ K W | x.rep ∈ U}` for a coatom `U` yields a matroid isomorphic (`IsIso`)
to `affGeomMatroid K U`. -/
theorem projGeomMatroid_delete_isIso_affGeomMatroid_of_isCoatom {U : Submodule K W}
    (hU : IsCoatom U) {H : Set (ℙ K W)} (hH : H = {x : ℙ K W | x.rep ∈ U}) :
    ((projGeomMatroid K W) ＼ H).IsIso (affGeomMatroid K U) :=
  ⟨projGeomDeleteHyperplaneIsoAffGeom hU hH⟩

/-- Every hyperplane `H` of `projGeomMatroid K W` arises from a coatom `U : Submodule K W` such
that `(projGeomMatroid K W) ＼ H` is isomorphic to `affGeomMatroid K U`. -/
theorem exists_isCoatom_and_projGeomMatroid_delete_isIso_affGeomMatroid {H : Set (ℙ K W)}
    (hH : (projGeomMatroid K W).IsHyperplane H) :
    ∃ U : Submodule K W, IsCoatom U ∧ H = {x : ℙ K W | x.rep ∈ U} ∧
      ((projGeomMatroid K W) ＼ H).IsIso (affGeomMatroid K U) := by
  obtain ⟨U, hU, hHEq⟩ := projGeomMatroid_isHyperplane_iff.mp hH
  exact ⟨U, hU, hHEq, projGeomMatroid_delete_isIso_affGeomMatroid_of_isCoatom hU hHEq⟩

/-- Intersecting any projective flat `X` of `projGeomMatroid K W` with the complement of `H`
produces a flat `X \ H` of `(projGeomMatroid K W) ＼ H`. -/
theorem projGeomMatroid_delete_isFlat_sdiff {X : Set (ℙ K W)}
    (hX : (projGeomMatroid K W).IsFlat X) (H : Set (ℙ K W)) :
    ((projGeomMatroid K W) ＼ H).IsFlat (X \ H) := by
  rw [isFlat_iff_closure_eq, delete_closure_eq_of_disjoint _ disjoint_sdiff_left]
  refine Subset.antisymm (fun x hx ↦ ⟨?_, hx.2⟩)
    (subset_sdiff.mpr ⟨(projGeomMatroid K W).subset_closure _ (subset_univ _), disjoint_sdiff_left⟩)
  exact hX.closure.subset ((projGeomMatroid K W).closure_subset_closure sdiff_subset hx.1)

/-- Every flat `F` of `(projGeomMatroid K W) ＼ H` satisfies `(projGeomMatroid K W).closure F \ H
= F`. -/
theorem projGeomMatroid_closure_sdiff_eq_of_delete_isFlat {H F : Set (ℙ K W)}
    (hF : ((projGeomMatroid K W) ＼ H).IsFlat F) :
    (projGeomMatroid K W).closure F \ H = F := by
  rw [← delete_closure_eq_of_disjoint _ (disjoint_sdiff_left.mono_left hF.subset_ground),
    hF.closure]

/-- For any nonempty flat `F` of `(projGeomMatroid K W) ＼ H`, `¬ (projGeomMatroid K W).closure F ⊆
H`. -/
theorem projGeomMatroid_not_closure_subset_of_delete_isFlat {H F : Set (ℙ K W)}
    (hF : ((projGeomMatroid K W) ＼ H).IsFlat F) (hFne : F.Nonempty) :
    ¬ (projGeomMatroid K W).closure F ⊆ H := fun hsub ↦ by
  have hEq := projGeomMatroid_closure_sdiff_eq_of_delete_isFlat hF
  rw [sdiff_eq_empty.mpr hsub] at hEq
  exact hFne.ne_empty hEq.symm

/-- For any flat `F` of `(projGeomMatroid K W) ＼ H`, `(projGeomMatroid K W).rk F =
((projGeomMatroid K W) ＼ H).rk F`. -/
theorem projGeomMatroid_rk_eq_delete_rk_of_delete_isFlat {H F : Set (ℙ K W)}
    (hF : ((projGeomMatroid K W) ＼ H).IsFlat F) :
    (projGeomMatroid K W).rk F = ((projGeomMatroid K W) ＼ H).rk F := by
  rw [delete_rk_eq, (disjoint_sdiff_left.mono_left hF.subset_ground).sdiff_eq_left]

/-- **Projective–Affine Flat Intersection Rank Formula**: over finite-dimensional `W`, for every
hyperplane `H` of `projGeomMatroid K W` and nonempty flat `F` of `(projGeomMatroid K W) ＼ H`,
`(projGeomMatroid K W).rk ((projGeomMatroid K W).closure F ∩ H) + 1 =
((projGeomMatroid K W) ＼ H).rk F`. -/
theorem projGeomMatroid_rk_closure_inter_hyperplane_add_one [FiniteDimensional K W]
    {H F : Set (ℙ K W)} (hH : (projGeomMatroid K W).IsHyperplane H)
    (hF : ((projGeomMatroid K W) ＼ H).IsFlat F) (hFne : F.Nonempty) :
    (projGeomMatroid K W).rk ((projGeomMatroid K W).closure F ∩ H) + 1 =
      ((projGeomMatroid K W) ＼ H).rk F := by
  obtain ⟨U, hU, rfl⟩ := projGeomMatroid_isHyperplane_iff.mp hH
  let S : Submodule K W := Submodule.span K (Projectivization.rep '' F)
  have hclF : (projGeomMatroid K W).closure F = {x : ℙ K W | x.rep ∈ S} :=
    projGeomMatroid_closure_eq F
  have hinter : (projGeomMatroid K W).closure F ∩ {x : ℙ K W | x.rep ∈ U} =
      {x : ℙ K W | x.rep ∈ S ⊓ U} := by rw [hclF]; rfl
  have hnot_le : ¬ S ≤ U := fun hSU ↦
    projGeomMatroid_not_closure_subset_of_delete_isFlat hF hFne (hclF ▸ fun _ hx ↦ hSU hx)
  have hsup_top : S ⊔ U = ⊤ :=
    hU.2 _ (lt_of_le_of_ne le_sup_right fun hEq ↦ hnot_le (le_sup_left.trans hEq.symm.le))
  have hU_rk : Module.finrank K U + 1 = Module.finrank K W := by
    have hHrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    rwa [projGeomMatroid_rk_eq_finrank, projGeomMatroid_span_rep_setOf_mem,
      projGeomMatroid_rank_eq_finrank] at hHrk
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S U
  rw [hsup_top, finrank_top] at hmod
  rw [← projGeomMatroid_rk_eq_delete_rk_of_delete_isFlat hF, hinter,
    projGeomMatroid_rk_eq_finrank, projGeomMatroid_span_rep_setOf_mem,
    projGeomMatroid_rk_eq_finrank]
  change Module.finrank K ↥(S ⊓ U) + 1 = Module.finrank K S
  omega

end ProjFlats

section InftyHyperplane

variable (K : Type*) {V : Type*} (P : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddTorsor V P]

/-- The projective hyperplane at infinity $H_\infty \subseteq \mathbb{P}_K(\mathcal{H}_K(P))$
cut out by `Homogenization.weight = 0`. -/
noncomputable def affGeomInftyHyperplane : Set (ℙ K (Homogenization K P)) :=
  {x | Homogenization.weight (R := K) x.rep = 0}

/-- Definitional expansion of `Matroid.affGeomInftyHyperplane`. -/
theorem affGeomInftyHyperplane_def :
    affGeomInftyHyperplane K P = {x | Homogenization.weight (R := K) x.rep = 0} := rfl

variable {K P}

/-- Membership in `affGeomInftyHyperplane K P` is `Homogenization.weight x.rep = 0`. -/
@[simp, grind =]
theorem mem_affGeomInftyHyperplane_iff {x : ℙ K (Homogenization K P)} :
    x ∈ affGeomInftyHyperplane K P ↔ Homogenization.weight (R := K) x.rep = 0 := Iff.rfl

/-- Representative-independent membership of `Projectivization.mk K v hv` in
`affGeomInftyHyperplane K P`. -/
@[simp high, grind =]
theorem mk_mem_affGeomInftyHyperplane_iff {v : Homogenization K P} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ affGeomInftyHyperplane K P ↔
      Homogenization.weight (R := K) v = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [mem_affGeomInftyHyperplane_iff, ← hc, Units.smul_def, map_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right c.ne_zero]

/-- Membership of `x` in `affGeomInftyHyperplane K P` is independent of any `v` with
`Projectivization.mk K v hv = x`. -/
theorem mem_affGeomInftyHyperplane_iff_of_mk {x : ℙ K (Homogenization K P)}
    {v : Homogenization K P} (hv : v ≠ 0) (hx : Projectivization.mk K v hv = x) :
    x ∈ affGeomInftyHyperplane K P ↔ Homogenization.weight (R := K) v = 0 := by
  subst hx; exact mk_mem_affGeomInftyHyperplane_iff hv

variable (K P)

/-- The kernel of `Homogenization.weight` is a coatom of `Homogenization K P`. -/
lemma affGeom_isCoatom_ker_weight :
    IsCoatom (LinearMap.ker (Homogenization.weight (R := K) (P := P))) := by
  let U := LinearMap.ker (Homogenization.weight (R := K) (P := P))
  have hp₀ : Homogenization.ofPoint (R := K) (Classical.arbitrary P) ∉ U := by
    rw [LinearMap.mem_ker, Homogenization.weight_ofPoint]; exact one_ne_zero
  refine ⟨fun htop ↦ hp₀ (by simp [U, htop]), fun W hUW ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
  obtain ⟨w, hwW, hwU⟩ := exists_mem_notMem_of_lt hUW
  let a := Homogenization.weight (R := K) z * (Homogenization.weight (R := K) w)⁻¹
  have huU : z - a • w ∈ U := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hwU,
      mul_one, sub_self]
  simpa using W.add_mem (hUW.le huU) (W.smul_mem a hwW)

/-- `affGeomInftyHyperplane K P` is a flat of `projGeomMatroid K (Homogenization K P)`. -/
theorem affGeomInftyHyperplane_isFlat :
    (projGeomMatroid K (Homogenization K P)).IsFlat (affGeomInftyHyperplane K P) :=
  projGeomMatroid_isFlat_iff.mpr ⟨LinearMap.ker (Homogenization.weight (R := K) (P := P)), rfl⟩

/-- `affGeomInftyHyperplane K P` is a hyperplane of `projGeomMatroid K (Homogenization K P)`. -/
theorem affGeomInftyHyperplane_isHyperplane :
    (projGeomMatroid K (Homogenization K P)).IsHyperplane (affGeomInftyHyperplane K P) :=
  projGeomMatroid_isHyperplane_iff.mpr
    ⟨LinearMap.ker (Homogenization.weight (R := K) (P := P)), affGeom_isCoatom_ker_weight K P, rfl⟩

/-- `affGeomInftyHyperplane K P` is nonempty if and only if `V` is nontrivial. -/
theorem affGeomInftyHyperplane_nonempty_iff :
    (affGeomInftyHyperplane K P).Nonempty ↔ Nontrivial V := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Homogenization.weight_eq_zero_iff.mp hx
    exact nontrivial_of_ne v 0 fun h0 ↦ x.rep_ne_zero (by rw [hv, h0, map_zero])
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvec : Homogenization.ofVector (R := K) (P := P) v ≠ 0 :=
      fun h0 ↦ hv (Homogenization.ofVector_injective (h0.trans (map_zero _).symm))
    exact ⟨Projectivization.mk K _ hvec, by
      rw [mk_mem_affGeomInftyHyperplane_iff, Homogenization.weight_ofVector]⟩

/-- When `V` is nontrivial, `affGeomInftyHyperplane K P` is nonempty. -/
theorem affGeomInftyHyperplane_nonempty [Nontrivial V] :
    (affGeomInftyHyperplane K P).Nonempty :=
  (affGeomInftyHyperplane_nonempty_iff K P).mpr ‹Nontrivial V›

/-- Canonical matroid isomorphism $\mathrm{AG}_K(P) \xrightarrow{\sim}
\mathrm{PG}_K(\mathcal{H}_K(P)) \setminus H_\infty$. -/
noncomputable def affGeomMatroidIsoProjDeleteInfty :
    (affGeomMatroid K P).Iso
      ((projGeomMatroid K (Homogenization K P)) ＼ affGeomInftyHyperplane K P) := by
  let U := LinearMap.ker (Homogenization.weight (R := K) (P := P))
  let f : V →ₗ[K] U := (Homogenization.ofVector (R := K) (P := P)).codRestrict U
    fun v ↦ Homogenization.weight_ofVector v
  have hf_inj : Injective f := fun v₁ v₂ h ↦
    Homogenization.ofVector_injective (congr_arg Subtype.val h)
  have hf_surj : Surjective f := fun u ↦ by
    obtain ⟨v, hv⟩ := Homogenization.weight_eq_zero_iff.mp u.property
    exact ⟨v, Subtype.ext hv.symm⟩
  let ePU : P ≃ᵃ[K] U := (AffineEquiv.vaddConst K (Classical.arbitrary P)).symm.trans
    (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).toAffineEquiv
  exact (affGeomMatroidIsoOfAffineEquiv ePU).trans
    (projGeomDeleteHyperplaneIsoAffGeom (affGeom_isCoatom_ker_weight K P) rfl).symm

/-- Propositional isomorphism $\mathrm{AG}_K(P) \cong \mathrm{PG}_K(\mathcal{H}_K(P)) \setminus
H_\infty$. -/
theorem affGeomMatroid_isIso_proj_delete_infty :
    (affGeomMatroid K P).IsIso
      ((projGeomMatroid K (Homogenization K P)) ＼ affGeomInftyHyperplane K P) :=
  ⟨affGeomMatroidIsoProjDeleteInfty K P⟩

end InftyHyperplane

end ProjComplement

/-! ### 4. Parallel Hyperplane Partitions and Hyperplane Intersection Dichotomy -/

section ParallelHyperplanes

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

private lemma iso_isHyperplane_image_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {H : Set α} (hH : H ⊆ M.E) :
    N.IsHyperplane (e.image H) ↔ M.IsHyperplane H := by
  let eFlat : M.Flat ≃o N.Flat :=
    { toFun := fun F ↦ ⟨e.image F, (e.isFlat_image_iff F.subset_ground).mpr F.isFlat⟩
      invFun := fun G ↦ ⟨e.symm.image G, (e.symm.isFlat_image_iff G.subset_ground).mpr G.isFlat⟩
      left_inv := fun F ↦ SetLike.coe_injective (e.symm_image_image F.subset_ground)
      right_inv := fun G ↦ SetLike.coe_injective (e.image_symm_image G.subset_ground)
      map_rel_iff' := fun {F₁ F₂} ↦
        ⟨fun h ↦ by
          simpa [e.symm_image_image F₁.subset_ground, e.symm_image_image F₂.subset_ground] using
            e.symm.image_mono h, fun h ↦ e.image_mono h⟩ }
  refine ⟨fun hN ↦ ?_, fun hM ↦ ?_⟩
  · have hMF : M.IsFlat H := (e.isFlat_image_iff hH).mp hN.isFlat
    exact Flat.isCoatom_iff.mp ((eFlat.isCoatom_iff ⟨H, hMF⟩).mp (Flat.isCoatom_iff.mpr hN))
  · exact Flat.isCoatom_iff.mp ((eFlat.isCoatom_iff ⟨H, hM.isFlat⟩).mpr
      (Flat.isCoatom_iff.mpr (hM : M.IsHyperplane (⟨H, hM.isFlat⟩ : M.Flat))))

/-- **Parallel Hyperplane Partition**: every nonempty hyperplane `H` of `affGeomMatroid K P`
extends to a `K`-indexed family `Hc : K → Set P` of pairwise disjoint hyperplanes of
`affGeomMatroid K P` with `Hc 0 = H` and `(⋃ c : K, Hc c) = Set.univ`. -/
theorem exists_parallel_hyperplane_partition {H : Set P}
    (hH : (affGeomMatroid K P).IsHyperplane H) (hHne : H.Nonempty) :
    ∃ Hc : K → Set P, Hc 0 = H ∧ (∀ c, (affGeomMatroid K P).IsHyperplane (Hc c)) ∧
      Pairwise (Disjoint on Hc) ∧ (⋃ c : K, Hc c) = Set.univ := by
  let S : AffineSubspace K P := affGeomMatroidFlatOrderIso K P ⟨H, hH.isFlat⟩
  have hS_coatom : IsCoatom S :=
    ((affGeomMatroidFlatOrderIso K P).isCoatom_iff ⟨H, hH.isFlat⟩).mpr (Flat.isCoatom_iff.mpr hH)
  obtain ⟨p₀, hp₀S : p₀ ∈ S⟩ := hHne
  let U : Submodule K V := S.direction
  have hU_coatom : IsCoatom U := by
    refine ⟨fun htop ↦ hS_coatom.1
      ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p₀, hp₀S⟩).mp htop), fun W hUW ↦ ?_⟩
    let T : AffineSubspace K P := AffineSubspace.mk' p₀ W
    have hST_lt : S < T := lt_of_le_of_ne
      (fun _ hq ↦ AffineSubspace.mem_mk'.mpr (hUW.le (AffineSubspace.vsub_mem_direction hq hp₀S)))
      fun hEq ↦ hUW.ne (by simpa [U, T] using congr_arg AffineSubspace.direction hEq)
    simpa [T] using congr_arg AffineSubspace.direction (hS_coatom.2 T hST_lt)
  have hUne : ∃ v₀ : V, v₀ ∉ U := by
    by_contra hno; push Not at hno; exact hU_coatom.1 (eq_top_iff.mpr fun v _ ↦ hno v)
  let v₀ : V := hUne.choose
  have hv₀ : v₀ ∉ U := hUne.choose_spec
  have hsup : U ⊔ Submodule.span K {v₀} = ⊤ := hU_coatom.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦
    hv₀ (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀)))
  let Hc : K → Set P := fun c ↦ (AffineEquiv.constVAdd K P (c • v₀)) '' H
  refine ⟨Hc, by ext p; simp [Hc], fun c ↦ ?_, fun c₁ c₂ hc12 ↦ Set.disjoint_left.mpr ?_, ?_⟩
  · let ec := affGeomMatroidIsoOfAffineEquiv (AffineEquiv.constVAdd K P (c • v₀))
    rw [show Hc c = ec.image H from (affGeomMatroidIsoOfAffineEquiv_image _ H).symm]
    exact (iso_isHyperplane_image_iff ec (subset_univ H)).mpr hH
  · rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    change c₂ • v₀ +ᵥ q₂ = c₁ • v₀ +ᵥ q₁ at hEq
    have hvsub : (c₂ - c₁) • v₀ = q₁ -ᵥ q₂ := by
      calc (c₂ - c₁) • v₀ = (c₂ • v₀ +ᵥ q₂) -ᵥ (c₁ • v₀ +ᵥ q₂) := by
            rw [vadd_vsub_vadd_cancel_right, sub_smul]
        _ = (c₁ • v₀ +ᵥ q₁) -ᵥ (c₁ • v₀ +ᵥ q₂) := by rw [hEq]
        _ = q₁ -ᵥ q₂ := vadd_vsub_vadd_cancel_left _ _ _
    have hmemU : (c₂ - c₁) • v₀ ∈ U := hvsub ▸ AffineSubspace.vsub_mem_direction hq₁ hq₂
    exact hv₀ ((inv_smul_smul₀ (sub_ne_zero.mpr hc12.symm) v₀) ▸ U.smul_mem _ hmemU)
  · refine eq_univ_of_forall fun p ↦ mem_iUnion.mpr ?_
    obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : p -ᵥ p₀ ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨c, u +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction hu hp₀S, ?_⟩
    change c • v₀ +ᵥ (u +ᵥ p₀) = p; rw [vadd_vadd, add_comm, huz, vsub_vadd]

variable (K P)

/-- Over any finite-dimensional `V` with `1 ≤ Module.finrank K V`, `P` partitions into `|K|`
pairwise disjoint nonempty hyperplanes of `affGeomMatroid K P`. -/
theorem exists_parallel_hyperplane_partition_of_one_le_finrank [FiniteDimensional K V]
    (hdim : 1 ≤ Module.finrank K V) :
    ∃ Hc : K → Set P,
      (∀ c, (affGeomMatroid K P).IsHyperplane (Hc c) ∧ (Hc c).Nonempty) ∧
        Pairwise (Disjoint on Hc) ∧ (⋃ c : K, Hc c) = Set.univ := by
  let b := Module.finBasis K V
  let i₀ : Fin (Module.finrank K V) := ⟨0, hdim⟩
  let φ : V →ₗ[K] K := (LinearMap.proj i₀).comp b.equivFun.toLinearMap
  have hsurj : Surjective φ := fun c ↦ ⟨c • b i₀, by simp [φ]⟩
  have hker_dim : Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K V := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h; omega
  let p₀ : P := Classical.arbitrary P
  let S : AffineSubspace K P := AffineSubspace.mk' p₀ (LinearMap.ker φ)
  have hSne : (S : Set P).Nonempty := ⟨p₀, AffineSubspace.self_mem_mk' p₀ _⟩
  have hSrk : (affGeomMatroid K P).rk (S : Set P) = Module.finrank K V := by
    rw [affGeomMatroid_rk_affineSubspace hSne, AffineSubspace.direction_mk', hker_dim]
  obtain ⟨Hc, -, hHc, hdisj, hunion⟩ := exists_parallel_hyperplane_partition
    (affGeomMatroid_isHyperplane_iff.mpr ⟨⟨S, rfl⟩, hSrk⟩) hSne
  refine ⟨Hc, fun c ↦ ⟨hHc c, ne_empty_iff_nonempty.mp fun hemp ↦ ?_⟩, hdisj, hunion⟩
  have hrk := (affGeomMatroid_isHyperplane_iff.mp (hHc c)).2
  rw [hemp, rk_empty] at hrk; omega

/-- Boundary case `Module.finrank K V = 0`: `affGeomMatroid K P` has rank `1`. -/
theorem affGeomMatroid_rank_eq_one_of_finrank_eq_zero [FiniteDimensional K V]
    (h0 : Module.finrank K V = 0) :
    (affGeomMatroid K P).rank = 1 := by
  rw [affGeomMatroid_rank_eq_finrank_add_one, h0]

variable {K P}

/-- Boundary case `Module.finrank K V = 0`: `∅` is the unique hyperplane of `affGeomMatroid K P`.
-/
theorem affGeomMatroid_isHyperplane_iff_eq_empty_of_finrank_eq_zero [FiniteDimensional K V]
    (h0 : Module.finrank K V = 0) {H : Set P} :
    (affGeomMatroid K P).IsHyperplane H ↔ H = ∅ := by
  rw [affGeomMatroid_isHyperplane_iff, h0]
  refine ⟨fun ⟨_, hrk⟩ ↦ ?_, fun hEq ↦ ⟨⟨⊥, by simp [hEq]⟩, by simp [hEq]⟩⟩
  by_contra hne
  obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp hne
  have hind : (affGeomMatroid K P).Indep {p} :=
    (affGeomMatroid K P).indep_of_encard_le_two (subset_univ _) (by simp)
  have h1 : 1 ≤ (affGeomMatroid K P).rk H := by
    calc 1 = ({p} : Set P).ncard := (ncard_singleton p).symm
      _ = (affGeomMatroid K P).rk {p} := hind.rk_eq_ncard.symm
      _ ≤ (affGeomMatroid K P).rk H := (affGeomMatroid K P).rk_mono (singleton_subset_iff.mpr hp)
  omega

/-- **Hyperplane Intersection Dichotomy**: in a finite-dimensional affine geometry matroid
`affGeomMatroid K P`, any two distinct hyperplanes `X ≠ Y` either are disjoint (`X ∩ Y = ∅` and
`rk (X ∩ Y) = 0`) or meet in a nonempty flat of codimension `2`. -/
theorem affGeomMatroid_hyperplane_inter_dichotomy [FiniteDimensional K V] {X Y : Set P}
    (hX : (affGeomMatroid K P).IsHyperplane X) (hY : (affGeomMatroid K P).IsHyperplane Y)
    (hXY : X ≠ Y) :
    (X ∩ Y = ∅ ∧ (affGeomMatroid K P).rk (X ∩ Y) = 0) ∨
      ((X ∩ Y).Nonempty ∧
        (affGeomMatroid K P).rk (X ∩ Y) + 2 = (affGeomMatroid K P).rank) := by
  rcases (X ∩ Y).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl ⟨hemp, by rw [hemp, rk_empty]⟩
  · refine Or.inr ⟨hne, ?_⟩
    obtain ⟨p, hpX, hpY⟩ := hne
    obtain ⟨⟨SX, rfl⟩, hrkX⟩ := affGeomMatroid_isHyperplane_iff.mp hX
    obtain ⟨⟨SY, rfl⟩, hrkY⟩ := affGeomMatroid_isHyperplane_iff.mp hY
    have hSXYne : ((SX ⊓ SY : AffineSubspace K P) : Set P).Nonempty := ⟨p, ⟨hpX, hpY⟩⟩
    rw [affGeomMatroid_rk_affineSubspace ⟨p, hpX⟩] at hrkX
    rw [affGeomMatroid_rk_affineSubspace ⟨p, hpY⟩] at hrkY
    have hdir_ne : SX.direction ≠ SY.direction := fun hd ↦ hXY <|
      congr_arg SetLike.coe (AffineSubspace.ext_of_direction_eq hd ⟨p, hpX, hpY⟩)
    have hnot_le : ¬ SY.direction ≤ SX.direction := fun hle ↦ hdir_ne <|
      (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_left fun hEq ↦ hnot_le (le_sup_right.trans hEq.symm.le))
    have hdim_le := Submodule.finrank_le (SX.direction ⊔ SY.direction)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq SX.direction SY.direction
    have hinf_coe : (SX : Set P) ∩ (SY : Set P) = ((SX ⊓ SY : AffineSubspace K P) : Set P) := rfl
    rw [hinf_coe, affGeomMatroid_rk_affineSubspace hSXYne,
      AffineSubspace.direction_inf_of_mem hpX hpY, affGeomMatroid_rank_eq_finrank_add_one]
    omega

end ParallelHyperplanes

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- The binary affine plane `affGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)` equals `unifOn Set.univ 3`.
-/
theorem affGeomMatroid_zmod_two_fin_two_eq_unifOn :
    affGeomMatroid (ZMod 2) (Fin 2 → ZMod 2) = unifOn Set.univ 3 := by
  let M := affGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)
  refine ext_indep rfl fun I _ ↦ ?_
  rw [unifOn_indep_iff, and_iff_right (subset_univ I)]
  have hfin : I.Finite := toFinite I
  refine ⟨fun hI ↦ ?_, fun hle ↦ ?_⟩
  · rw [← hfin.cast_ncard_eq, Nat.cast_le, ← hI.rk_eq_ncard]
    calc M.rk I ≤ M.rank := M.rk_le_rank I
      _ = 3 := by dsimp [M]; rw [affGeomMatroid_rank_eq_finrank_add_one, Module.finrank_fin_fun]
  · have hnc : I.ncard ≤ 3 := Nat.cast_le (α := ℕ∞).mp (hfin.cast_ncard_eq.trans_le hle)
    by_cases hle2 : I.ncard ≤ 2
    · exact M.indep_of_encard_le_two (subset_univ I)
        (hfin.cast_ncard_eq.symm.trans_le (Nat.cast_le.mpr hle2))
    have hnc3 : I.ncard = 3 := by omega
    have hIne : I.Nonempty := (ncard_pos hfin).mp (by omega)
    by_contra hdep
    obtain ⟨J, hJI⟩ := M.exists_isBasis I (subset_univ I)
    have hJneI : J ≠ I := fun hEq ↦ hdep (hEq ▸ hJI.indep)
    have hJlt : M.rk I < 3 := by
      rw [hJI.rk_eq_ncard, ← hnc3]
      exact ncard_lt_ncard (ssubset_of_subset_of_ne hJI.subset hJneI) hfin
    have hSne : (affineSpan (ZMod 2) I : Set (Fin 2 → ZMod 2)).Nonempty :=
      hIne.mono (subset_affineSpan _ I)
    have hSrk : M.rk (affineSpan (ZMod 2) I : Set (Fin 2 → ZMod 2)) < 3 := by
      rwa [← affGeomMatroid_closure_eq, M.rk_closure_eq]
    rw [affGeomMatroid_rk_affineSubspace hSne] at hSrk
    have hdir : Module.finrank (ZMod 2) (affineSpan (ZMod 2) I).direction ≤ 1 := by omega
    have hScard : (affineSpan (ZMod 2) I : Set (Fin 2 → ZMod 2)).ncard ≤ 2 := by
      rw [affGeomMatroid_ncard_affineSubspace hSne, ZMod.card]
      simpa using Nat.pow_le_pow_right (by omega) hdir
    have hIS := ncard_le_ncard (subset_affineSpan (ZMod 2) I) (toFinite _)
    omega

/-- Canonical bundled isomorphism $\mathrm{AG}_{\mathbb{F}_2}(\mathbb{F}_2^2) \xrightarrow{\sim}
U_{3, 4}$. -/
noncomputable def affGeomMatroidZModTwoFinTwoIsoUnif :
    (affGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).Iso (unif 3 4) := by
  let e4 : (Fin 2 → ZMod 2) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl)
  refine Iso.ofEquiv (f := e4) ?_
  rw [affGeomMatroid_zmod_two_fin_two_eq_unifOn, unif_def]
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, unifOn_indep_iff, unifOn_indep_iff, and_iff_right (subset_univ _),
    and_iff_right (subset_univ _), e4.symm.injective.encard_image]

/-- Non-vacuity witness: $\mathrm{AG}_{\mathbb{F}_2}(\mathbb{F}_2^2)$ is isomorphic to $U_{3, 4}$.
-/
theorem affGeomMatroid_zmod_two_fin_two_isIso_unif :
    (affGeomMatroid (ZMod 2) (Fin 2 → ZMod 2)).IsIso (unif 3 4) :=
  ⟨affGeomMatroidZModTwoFinTwoIsoUnif⟩

/-- Non-vacuity witness: $\mathrm{AG}_{\mathbb{F}_3}(\mathbb{F}_3^2)$ is simple of rank `3` and
cardinality `9`, and partitions into `3` pairwise disjoint hyperplanes of cardinality `3` each. -/
theorem affGeomMatroid_zmod_three_fin_two_witness :
    (affGeomMatroid (ZMod 3) (Fin 2 → ZMod 3)).Simple ∧
      (affGeomMatroid (ZMod 3) (Fin 2 → ZMod 3)).rank = 3 ∧
      (affGeomMatroid (ZMod 3) (Fin 2 → ZMod 3)).E.ncard = 9 ∧
      ∃ Hc : ZMod 3 → Set (Fin 2 → ZMod 3),
        (∀ c, (affGeomMatroid (ZMod 3) (Fin 2 → ZMod 3)).IsHyperplane (Hc c) ∧
          (Hc c).ncard = 3) ∧
        Pairwise (Disjoint on Hc) ∧
        (⋃ c : ZMod 3, Hc c) = Set.univ := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [affGeomMatroid_rank_eq_finrank_add_one, Module.finrank_fin_fun]
  · rw [affGeomMatroid_ncard_ground, ZMod.card, Module.finrank_fin_fun]; rfl
  · have hdim : 1 ≤ Module.finrank (ZMod 3) (Fin 2 → ZMod 3) := by
      rw [Module.finrank_fin_fun]; omega
    obtain ⟨Hc, hHc, hdisj, hunion⟩ :=
      exists_parallel_hyperplane_partition_of_one_le_finrank (ZMod 3) (Fin 2 → ZMod 3) hdim
    refine ⟨Hc, fun c ↦ ⟨(hHc c).1, ?_⟩, hdisj, hunion⟩
    obtain ⟨⟨S, hS⟩, hrk⟩ := affGeomMatroid_isHyperplane_iff.mp (hHc c).1
    have hSne : (S : Set (Fin 2 → ZMod 3)).Nonempty := hS.symm ▸ (hHc c).2
    rw [← hS, affGeomMatroid_rk_affineSubspace hSne, Module.finrank_fin_fun] at hrk
    have hdir_dim : Module.finrank (ZMod 3) S.direction = 1 := by omega
    rw [← hS, affGeomMatroid_ncard_affineSubspace hSne, ZMod.card, hdir_dim, pow_one]

end Witnesses

end Matroid

