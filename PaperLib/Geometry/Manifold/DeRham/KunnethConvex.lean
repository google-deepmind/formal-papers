/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.CompactFiniteDimensional
public import PaperLib.Geometry.Manifold.DeRham.KunnethMap
import PaperLib.Geometry.IndexTheory.BoxCover
import Mathlib.Algebra.DirectSum.Module
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Convex Base Case and Mayer–Vietoris Boundary Compatibility for the Künneth Map

This module provides the base cases and Mayer–Vietoris compatibility infrastructure for the de
Rham Künneth theorem on `C^∞` manifolds (possibly with boundary or corners): the binary
direct-sum product equivalence `directSumProdEquiv`, the cylinder open-subset functor
`prodUnivOpens` and its diffeomorphism `prodUnivOpensDiffeomorph`, invariance of degreewise
Künneth bijectivity under diffeomorphism, the empty and relatively convex base cases, and the
compatibility between the Mayer–Vietoris connecting homomorphism `mayerVietorisδ` and the
cross-wedge product `crossWedge`.

## Main declarations

* `Manifold.DeRham.directSumProdEquiv`: linear equivalence
  `(⨁ i, A i) × (⨁ i, B i) ≃ₗ[ℝ] ⨁ i, A i × B i`, with componentwise `simp` lemmas.
* `Manifold.DeRham.prodUnivOpens`, `Manifold.DeRham.prodUnivOpensDiffeomorph`,
  `Manifold.DeRham.prodUnivOpens_sup`, `Manifold.DeRham.prodUnivOpens_inf`,
  `Manifold.DeRham.prodUnivOpens_iSup`, `Manifold.DeRham.pairwise_disjoint_prodUnivOpens`:
  open cylinders `U ×ˢ Set.univ`, their diffeomorphism with `↥U × N`, lattice preservation,
  and pairwise disjointness preservation.
* `Manifold.DeRham.kunnethDegreeMap_bijective_of_diffeomorph`,
  `Manifold.DeRham.kunnethDegreeMap_bijective_of_isEmpty`,
  `Manifold.DeRham.kunnethDegreeMap_bijective_of_convex`:
  diffeomorphism invariance, empty base case, and relatively convex base case for bijectivity of
  `kunnethDegreeMap`.
* `Manifold.DeRham.mayerVietorisδ_prodUniv_crossWedge`: compatibility of `mayerVietorisδ` on
  open cylinders with `crossWedge`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum TensorProduct

namespace Manifold.DeRham

open TauCeti

/-! ### Direct-sum products and open-cylinder submanifolds -/

section DirectSumProd

/-- Linear equivalence identifying the binary product of direct sums with the direct sum of
binary products: `(⨁ i, A i) × (⨁ i, B i) ≃ₗ[ℝ] ⨁ i, A i × B i`. -/
def directSumProdEquiv {ι : Type*} {A B : ι → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module ℝ (A i)] [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)] :
    ((⨁ i, A i) × (⨁ i, B i)) ≃ₗ[ℝ] (⨁ i, A i × B i) :=
  LinearEquiv.ofLinearMap
    ((DirectSum.lmap fun i ↦ LinearMap.inl ℝ (A i) (B i)).coprod
      (DirectSum.lmap fun i ↦ LinearMap.inr ℝ (A i) (B i)))
    ((DirectSum.lmap fun i ↦ LinearMap.fst ℝ (A i) (B i)).prod
      (DirectSum.lmap fun i ↦ LinearMap.snd ℝ (A i) (B i)))
    (LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ Prod.ext (by simp [DirectSum.lmap_apply])
      (by simp [DirectSum.lmap_apply]))
    (LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (DFinsupp.ext fun i ↦ by simp [DirectSum.lmap_apply])
      (DFinsupp.ext fun i ↦ by simp [DirectSum.lmap_apply]))

/-- Componentwise evaluation of `directSumProdEquiv` at index `i`. -/
@[simp]
theorem directSumProdEquiv_apply_apply {ι : Type*} {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)]
    (p : (⨁ i, A i) × (⨁ i, B i)) (i : ι) :
    directSumProdEquiv p i = (p.1 i, p.2 i) := by
  change (DirectSum.lmap (fun j ↦ LinearMap.inl ℝ (A j) (B j)) p.1 +
    DirectSum.lmap (fun j ↦ LinearMap.inr ℝ (A j) (B j)) p.2) i = (p.1 i, p.2 i)
  simp [DirectSum.lmap_apply]

/-- First component of `directSumProdEquiv.symm` evaluated at index `i`. -/
@[simp]
theorem directSumProdEquiv_symm_fst_apply {ι : Type*} {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)]
    (z : ⨁ i, A i × B i) (i : ι) :
    (directSumProdEquiv.symm z).1 i = (z i).1 := by
  change (DirectSum.lmap (fun j ↦ LinearMap.fst ℝ (A j) (B j)) z) i = (z i).1
  simp [DirectSum.lmap_apply]

/-- Second component of `directSumProdEquiv.symm` evaluated at index `i`. -/
@[simp]
theorem directSumProdEquiv_symm_snd_apply {ι : Type*} {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module ℝ (B i)]
    (z : ⨁ i, A i × B i) (i : ι) :
    (directSumProdEquiv.symm z).2 i = (z i).2 := by
  change (DirectSum.lmap (fun j ↦ LinearMap.snd ℝ (A j) (B j)) z) i = (z i).2
  simp [DirectSum.lmap_apply]

end DirectSumProd

section ProdUnivOpens

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- Open cylinder `U ×ˢ Set.univ` in `M × N` associated to an open subset `U : Opens M`. -/
@[expose]
def prodUnivOpens {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (U : Opens M) :
    Opens (M × N) :=
  ⟨(U : Set M) ×ˢ Set.univ, U.isOpen.prod isOpen_univ⟩

/-- Membership in `prodUnivOpens U` holds iff the first coordinate belongs to `U`. -/
@[simp]
theorem mem_prodUnivOpens {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (U : Opens M) (p : M × N) : p ∈ prodUnivOpens (N := N) U ↔ p.1 ∈ U := by
  change p ∈ (U : Set M) ×ˢ Set.univ ↔ p.1 ∈ U
  simp

/-- Canonical diffeomorphism between `↥U × N` and the open cylinder `↥(prodUnivOpens U)`. -/
@[expose]
def prodUnivOpensDiffeomorph {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (U : Opens M) :
    (↥U × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(prodUnivOpens (N := N) U) where
  toFun p := ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
  invFun p := (⟨p.val.1, p.property.1⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    ((ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_fst.comp contMDiff_subtypeVal)).prodMk
      (contMDiff_snd.comp contMDiff_subtypeVal)

/-- Underlying point in `M × N` of `prodUnivOpensDiffeomorph U p`. -/
@[simp]
theorem prodUnivOpensDiffeomorph_apply_coe {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (U : Opens M) (p : ↥U × N) :
    ((prodUnivOpensDiffeomorph (I := I) (J := J) U p : ↥(prodUnivOpens (N := N) U)) : M × N) =
      (p.1.val, p.2) := rfl

/-- First coordinate in `M` of `(prodUnivOpensDiffeomorph U).symm q`. -/
@[simp]
theorem prodUnivOpensDiffeomorph_symm_apply_fst_coe {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (U : Opens M) (q : ↥(prodUnivOpens (N := N) U)) :
    (((prodUnivOpensDiffeomorph (I := I) (J := J) U).symm q).1 : M) = q.val.1 := rfl

/-- Second coordinate of `(prodUnivOpensDiffeomorph U).symm q`. -/
@[simp]
theorem prodUnivOpensDiffeomorph_symm_apply_snd {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] (U : Opens M) (q : ↥(prodUnivOpens (N := N) U)) :
    ((prodUnivOpensDiffeomorph (I := I) (J := J) U).symm q).2 = q.val.2 := rfl

/-- `prodUnivOpens` distributes over binary suprema (unions) of open subsets. -/
theorem prodUnivOpens_sup {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (U V : Opens M) : prodUnivOpens (N := N) (U ⊔ V) = prodUnivOpens U ⊔ prodUnivOpens V := by
  ext ⟨x, y⟩; simp [prodUnivOpens]

/-- `prodUnivOpens` distributes over binary infima (intersections) of open subsets. -/
theorem prodUnivOpens_inf {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (U V : Opens M) : prodUnivOpens (N := N) (U ⊓ V) = prodUnivOpens U ⊓ prodUnivOpens V := by
  ext ⟨x, y⟩; simp [prodUnivOpens]

/-- `prodUnivOpens` distributes over arbitrary suprema (unions) of open subsets. -/
theorem prodUnivOpens_iSup {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {ι : Type*}
    (U : ι → Opens M) : prodUnivOpens (N := N) (⨆ m, U m) = ⨆ m, prodUnivOpens (U m) := by
  ext ⟨x, y⟩; simp [prodUnivOpens]

/-- `prodUnivOpens` preserves pairwise disjointness of indexed families of open subsets. -/
theorem pairwise_disjoint_prodUnivOpens {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {ι : Type*} {U : ι → Opens M} (hU : Pairwise (Disjoint on U)) :
    Pairwise (Disjoint on fun m ↦ prodUnivOpens (N := N) (U m)) := fun i j hij ↦ by
  rw [Function.onFun, disjoint_iff, ← prodUnivOpens_inf, (hU hij).eq_bot]
  ext ⟨x, y⟩; simp [prodUnivOpens]

end ProdUnivOpens

/-! ### Künneth base cases: diffeomorphism invariance, empty, and convex open subsets -/

section KunnethBaseCases

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

private theorem linearEquiv_cast_trans' {R : Type*} [Semiring R] {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {a b c : ι} (h1 : a = b) (h2 : b = c)
    (x : M a) :
    LinearEquiv.cast (R := R) (M := M) h2 (LinearEquiv.cast (R := R) (M := M) h1 x) =
      LinearEquiv.cast (R := R) (M := M) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem subsingleton_tensor_of_left {A B : Type*} [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] [Subsingleton A] : Subsingleton (A ⊗[ℝ] B) :=
  ⟨fun x y ↦ by
    have h0 (z : A ⊗[ℝ] B) : z = 0 := z.inductionOn
      (fun a _ ↦ by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
      (fun _ _ hu hv ↦ by rw [hu, hv, add_zero])
    rw [h0 x, h0 y]⟩

/-- Bijectivity of the degree-`k` de Rham Künneth map is invariant under `C^∞` diffeomorphism
in the first manifold factor. -/
theorem kunnethDegreeMap_bijective_of_diffeomorph {E₁ H₁ E₂ H₂ M₁ M₂ N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (k : ℕ) (h : Function.Bijective (kunnethDegreeMap I₂ J M₂ N k)) :
    Function.Bijective (kunnethDegreeMap I₁ J M₁ N k) := by
  let eDom := DirectSum.congrLinearEquiv fun p : Fin (k + 1) ↦
    LinearEquiv.rTensor (deRhamCohomology J N (k - p.val))
      (deRhamCohomology.equivOfDiffeomorph Φ p.val)
  let eCod := deRhamCohomology.equivOfDiffeomorph (Φ.prodCongr (Diffeomorph.refl J N ∞)) k
  have hsq : kunnethDegreeMap I₁ J M₁ N k ∘ eDom = eCod ∘ kunnethDegreeMap I₂ J M₂ N k := by
    funext x
    have hl : eCod (kunnethDegreeMap I₂ J M₂ N k x) =
        deRhamCohomology.map (Prod.map Φ id) (Φ.contMDiff.prodMap contMDiff_id) k
          (kunnethDegreeMap I₂ J M₂ N k x) := by
      rw [deRhamCohomology.equivOfDiffeomorph_apply]
      exact LinearMap.congr_fun (deRhamCohomology_map_congr rfl _ _ k) _
    have hr : eDom x = DirectSum.lmap (fun p : Fin (k + 1) ↦
        TensorProduct.map (deRhamCohomology.map Φ Φ.contMDiff p.val)
          (deRhamCohomology.map id contMDiff_id (k - p.val))) x := by
      refine LinearMap.congr_fun
        (DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ ?_) x
      simp [eDom, DirectSum.coe_congrLinearEquiv, deRhamCohomology.equivOfDiffeomorph_apply,
        deRhamCohomology.map_id]
    rw [Function.comp_apply, Function.comp_apply, hl,
      map_prodMap_kunnethDegreeMap Φ Φ.contMDiff id contMDiff_id k x, ← hr]
  exact (Function.Bijective.of_comp_iff _ eDom.bijective).mp (hsq ▸ eCod.bijective.comp h)

/-- Bijectivity of `kunnethDegreeMap` when the first factor `M` is empty. -/
theorem kunnethDegreeMap_bijective_of_isEmpty {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    [IsEmpty M] (k : ℕ) : Function.Bijective (kunnethDegreeMap I J M N k) := by
  have : Subsingleton (⨁ p : Fin (k + 1),
      deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) :=
    ⟨fun _ _ ↦ DFinsupp.ext fun p ↦
      let _ := subsingleton_deRhamCohomology_of_isEmpty I (M := M) p.val
      let _ := subsingleton_tensor_of_left (A := deRhamCohomology I M p.val)
        (B := deRhamCohomology J N (k - p.val))
      Subsingleton.elim _ _⟩
  have := subsingleton_deRhamCohomology_of_isEmpty (I.prod J) (M := M × N) k
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- **Convex base case for the de Rham Künneth map.** For any open subset `V : Opens H` with
convex image `I '' (V : Set H)` in `E` and any `C^∞` manifold `N`, the degree-`k` Künneth map
`kunnethDegreeMap I J ↥V N k` is bijective. -/
theorem kunnethDegreeMap_bijective_of_convex {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (k : ℕ) :
    Function.Bijective (kunnethDegreeMap I J ↥V N k) := by
  by_cases hne : Nonempty ↥V
  · have : Nonempty ↥V := hne; obtain ⟨v₀⟩ := hne
    have := preconnectedSpace_of_convex V hV
    let A (p : Fin (k + 1)) := deRhamCohomology I ↥V p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)
    let toF : deRhamCohomology J N k → ⨁ p : Fin (k + 1), A p :=
      fun b ↦ DirectSum.lof ℝ (Fin (k + 1)) A 0 (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b)
    let e0 : ℝ ≃ₗ[ℝ] deRhamCohomology I ↥V 0 := LinearEquiv.ofBijective
      (deRhamCohomology.const I ↥V) ⟨deRhamCohomology.const_injective, fun c ↦
        let ⟨r, hr⟩ := deRhamCohomology.exists_eq_const c; ⟨r, hr.symm⟩⟩
    have he0 (r : ℝ) : e0.symm (deRhamCohomology.const I ↥V r) = r := e0.symm_apply_apply r
    let pr0 : deRhamCohomology I ↥V 0 ⊗[ℝ] deRhamCohomology J N k →ₗ[ℝ]
        deRhamCohomology J N k :=
      (TensorProduct.lid ℝ _).toLinearMap.comp (e0.symm.rTensor _).toLinearMap
    have hpr0 (r : ℝ) (b : deRhamCohomology J N k) :
        pr0 (deRhamCohomology.const I ↥V r ⊗ₜ[ℝ] b) = r • b := by
      change TensorProduct.lid ℝ _
        (e0.symm.rTensor _ (deRhamCohomology.const I ↥V r ⊗ₜ[ℝ] b)) = _
      rw [LinearEquiv.rTensor_tmul, he0 r, TensorProduct.lid_tmul]
    have htoF_bij : Function.Bijective toF :=
      ⟨fun b₁ b₂ h ↦ by
        have h0 : (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b₁ :
              deRhamCohomology I ↥V (0 : Fin (k + 1)).val ⊗[ℝ]
                deRhamCohomology J N (k - (0 : Fin (k + 1)).val)) =
            deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b₂ :=
          congrArg (fun x : ⨁ p, A p ↦ x 0) h
        have h1 : pr0 (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b₁) =
            pr0 (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b₂) := congrArg pr0 h0
        rw [hpr0, hpr0, one_smul, one_smul] at h1; exact h1,
       fun x ↦ ⟨pr0 (x 0), DFinsupp.ext fun p ↦ by
        by_cases hp : p = 0
        · subst hp
          change (DirectSum.lof ℝ (Fin (k + 1)) A 0
            (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] pr0 (x 0))) 0 = x 0
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          let z0 : deRhamCohomology I ↥V 0 ⊗[ℝ] deRhamCohomology J N k := x 0
          change deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] pr0 z0 = z0
          exact z0.inductionOn (fun a b ↦ by
            obtain ⟨r, rfl⟩ := deRhamCohomology.exists_eq_const a
            rw [hpr0, ← TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one])
            fun u v hu hv ↦ by rw [map_add, TensorProduct.tmul_add, hu, hv]
        · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hp
          have : Subsingleton (deRhamCohomology I ↥V j.succ.val) :=
            deRhamCohomology_convex_subsingleton_succ V hV j.val
          have : Subsingleton (A j.succ) := subsingleton_tensor_of_left
          exact Subsingleton.elim _ _⟩⟩
    have hcomp : kunnethDegreeMap I J ↥V N k ∘ toF =
        (deRhamCohomologyEquivProdOfConvex (J := J) V hV v₀ k).symm := funext fun b ↦ by
      have hlof := kunnethDegreeMap_lof_tmul I J ↥V N k 0 (deRhamCohomology.const I ↥V 1) b
      change kunnethDegreeMap I J ↥V N k
        (DirectSum.lof ℝ (Fin (k + 1)) _ 0 (deRhamCohomology.const I ↥V 1 ⊗ₜ[ℝ] b)) = _
      rw [hlof]
      change LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥V × N))
          (Nat.zero_add k)
          (crossWedge I J ↥V N 0 k (deRhamCohomology.const I ↥V 1) b) = _
      rw [crossWedge_apply, deRhamCohomology_map_const,
        deRhamCohomologyEquivProdOfConvex_symm_apply]
      have hcw := deRhamCohomology.const_wedge (1 : ℝ)
        (deRhamCohomology.map (I := I.prod J) (I' := J) (M := ↥V × N)
          Prod.snd contMDiff_snd k b)
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
          (u : deRhamCohomology (I.prod J) (↥V × N) n₁),
          HEq (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥V × N)) h u) u := by
        rintro _ _ rfl _; rfl
      have hcw_eq : deRhamCohomology.wedge (I.prod J) (↥V × N) 0 k
            (deRhamCohomology.const (I.prod J) (↥V × N) 1)
            (deRhamCohomology.map (I := I.prod J) (I' := J) (M := ↥V × N)
              Prod.snd contMDiff_snd k b) =
          LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥V × N))
            (Nat.zero_add k).symm
            (deRhamCohomology.map (I := I.prod J) (I' := J) (M := ↥V × N)
              Prod.snd contMDiff_snd k b) := by
        refine eq_of_heq (((Sigma.ext_iff.mp hcw).2).trans ?_)
        rw [one_smul]; exact (hcast (Nat.zero_add k).symm _).symm
      rw [hcw_eq, linearEquiv_cast_trans']; rfl
    exact (Function.Bijective.of_comp_iff _ htoF_bij).mp <|
      hcomp ▸ (deRhamCohomologyEquivProdOfConvex (J := J) V hV v₀ k).symm.bijective
  · have : IsEmpty ↥V := not_nonempty_iff.mp hne
    exact kunnethDegreeMap_bijective_of_isEmpty k

end KunnethBaseCases

/-! ### Mayer–Vietoris connecting-homomorphism compatibility with cross-wedge -/

section MayerVietorisCompatibility

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

private theorem smoothForm_mpullback_cast {E₁ H₁ E₂ H₂ X Y : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ 1 X]
    [TopologicalSpace Y] [ChartedSpace H₂ Y] [IsManifold I₂ 1 Y] (f : X → Y)
    (hf : ContMDiff I₁ I₂ ∞ f) {a b : ℕ} (h : a = b) (η : SmoothForm I₂ Y ℝ a) :
    SmoothForm.mpullback f hf (LinearEquiv.cast (R := ℝ) (M := SmoothForm I₂ Y ℝ) h η) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm I₁ X ℝ) h (SmoothForm.mpullback f hf η) := by
  subst h; rfl

private theorem smoothForm_mpullback_congr {E₁ H₁ E₂ H₂ X Y : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ 1 X]
    [TopologicalSpace Y] [ChartedSpace H₂ Y] [IsManifold I₂ 1 Y] {f g : X → Y} (h : f = g)
    (hf : ContMDiff I₁ I₂ ∞ f) (hg : ContMDiff I₁ I₂ ∞ g) {m : ℕ} (η : SmoothForm I₂ Y ℝ m) :
    SmoothForm.mpullback f hf η = SmoothForm.mpullback g hg η := by
  subst h; rfl

private theorem smoothForm_mpullback_apply_mpullback {E₁ H₁ E₂ H₂ E₃ H₃ X Y Z : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ 1 X] [TopologicalSpace Y]
    [ChartedSpace H₂ Y] [IsManifold I₂ 1 Y] [TopologicalSpace Z] [ChartedSpace H₃ Z]
    [IsManifold I₃ 1 Z] (f : X → Y) (hf : ContMDiff I₁ I₂ ∞ f) (g : Y → Z)
    (hg : ContMDiff I₂ I₃ ∞ g) {m : ℕ} (η : SmoothForm I₃ Z ℝ m) :
    SmoothForm.mpullback f hf (SmoothForm.mpullback g hg η) =
      SmoothForm.mpullback (g ∘ f) (hg.comp hf) η := by
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]

private theorem smoothForm_mextDeriv_wedge_closed_right {E₁ H₁ X : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace X]
    [ChartedSpace H₁ X] [IsManifold I₁ 2 X] {p q : ℕ} (α : SmoothForm I₁ X ℝ p)
    (β : SmoothForm I₁ X ℝ q) (hβ : mextDerivₗ I₁ q β = 0) :
    mextDerivₗ I₁ (p + q) (SmoothForm.wedge α β) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm I₁ X ℝ) (show p + 1 + q = p + q + 1 by omega)
        (SmoothForm.wedge (mextDerivₗ I₁ p α) β) := by
  rw [SmoothForm.mextDerivₗ_wedge, hβ, map_zero, map_zero, smul_zero, add_zero]

private theorem smoothForm_mpullback_wedge_eq_mextDeriv {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {A B : Opens M} {AN BN : Opens (M × N)} (hA : A ≤ B) (hAN : AN ≤ BN)
    (πA : ↥AN → ↥A) (hπA : ContMDiff (I.prod J) I ∞ πA)
    (πB : ↥BN → ↥B) (hπB : ContMDiff (I.prod J) I ∞ πB)
    (hπ : πB ∘ Opens.inclusion hAN = Opens.inclusion hA ∘ πA)
    {p q : ℕ} (σ : SmoothForm I ↥B ℝ (p + 1)) (γ : SmoothForm I ↥A ℝ p)
    (hσγ : SmoothForm.mpullback (Opens.inclusion hA) (contMDiff_inclusion hA) σ =
      mextDerivₗ I p γ)
    (ψ : closedForms J N q) :
    let ρ (W : Opens (M × N)) : ↥W → N := fun x ↦ x.val.2
    let hρ (W : Opens (M × N)) : ContMDiff (I.prod J) J ∞ (ρ W) :=
      contMDiff_snd.comp contMDiff_subtypeVal
    SmoothForm.mpullback (Opens.inclusion hAN) (contMDiff_inclusion hAN)
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥BN ℝ)
          (show p + 1 + q = p + q + 1 by omega)
          (SmoothForm.wedge (SmoothForm.mpullback πB hπB σ)
            (SmoothForm.mpullback (ρ BN) (hρ BN) ψ.val))) =
      mextDerivₗ (I.prod J) (p + q)
        (SmoothForm.wedge (SmoothForm.mpullback πA hπA γ)
          (SmoothForm.mpullback (ρ AN) (hρ AN) ψ.val)) := by
  intro ρ hρ
  have hclosed_ψ := (mem_closedForms_iff_mextDerivₗ_eq_zero J _).mp ψ.property
  rw [smoothForm_mextDeriv_wedge_closed_right _ _ (by
    rw [SmoothForm.mextDerivₗ_mpullback, hclosed_ψ, map_zero]),
    SmoothForm.mextDerivₗ_mpullback, smoothForm_mpullback_cast, SmoothForm.mpullback_wedge,
    smoothForm_mpullback_apply_mpullback, smoothForm_mpullback_apply_mpullback]
  refine congrArg (LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥AN ℝ) _) <|
    congrArg₂ (fun x y ↦ SmoothForm.wedge x y) ?_ (smoothForm_mpullback_congr rfl _ _ ψ.val)
  rw [← hσγ, smoothForm_mpullback_apply_mpullback]
  exact smoothForm_mpullback_congr hπ _ _ σ

private theorem smoothForm_mpullback_wedge_cylinder {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {B : Opens M} {AN BN : Opens (M × N)} (hAN : AN ≤ BN)
    (πB : ↥BN → ↥B) (hπB : ContMDiff (I.prod J) I ∞ πB)
    {p q : ℕ} (α : SmoothForm I ↥B ℝ p) (ψ : SmoothForm J N ℝ q) :
    let ρ (W : Opens (M × N)) : ↥W → N := fun x ↦ x.val.2
    let hρ (W : Opens (M × N)) : ContMDiff (I.prod J) J ∞ (ρ W) :=
      contMDiff_snd.comp contMDiff_subtypeVal
    SmoothForm.mpullback (Opens.inclusion hAN) (contMDiff_inclusion hAN)
        (SmoothForm.wedge (SmoothForm.mpullback πB hπB α) (SmoothForm.mpullback (ρ BN) (hρ BN) ψ)) =
      SmoothForm.wedge
        (SmoothForm.mpullback (πB ∘ Opens.inclusion hAN) (hπB.comp (contMDiff_inclusion hAN)) α)
        (SmoothForm.mpullback (ρ AN) (hρ AN) ψ) := by
  intro ρ hρ
  rw [SmoothForm.mpullback_wedge]
  refine congrArg₂ (fun x y ↦ SmoothForm.wedge x y) ?_ ?_
  · exact smoothForm_mpullback_apply_mpullback _ _ _ _ α
  · rw [smoothForm_mpullback_apply_mpullback]
    exact smoothForm_mpullback_congr rfl _ _ ψ

private theorem equivOfDiffeomorph_symm_crossWedge_prodUniv {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (W : Opens M) {WN : Opens (M × N)} (hW : prodUnivOpens (N := N) W = WN)
    (πW : ↥WN → ↥W) (hπW : ContMDiff (I.prod J) I ∞ πW)
    (hπ_eq : ∀ q : ↥WN, (πW q : M) = q.val.1) {p q : ℕ}
    (φ : closedForms I ↥W p) (ψ : closedForms J N q) :
    let Φ : (↥W × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥WN :=
      (prodUnivOpensDiffeomorph (N := N) W).trans (opensEqDiffeomorph (I := I.prod J) hW)
    let ρ : ↥WN → N := fun x ↦ x.val.2
    let hρ : ContMDiff (I.prod J) J ∞ ρ := contMDiff_snd.comp contMDiff_subtypeVal
    let φN : closedForms (I.prod J) ↥WN (p + q) :=
      ⟨SmoothForm.wedge (SmoothForm.mpullback πW hπW φ.val) (SmoothForm.mpullback ρ hρ ψ.val),
        SmoothForm.wedge_mem_closedForms
          (by rw [← closedForms.coe_mpullback]; exact (closedForms.mpullback πW hπW p φ).property)
          (by rw [← closedForms.coe_mpullback]; exact (closedForms.mpullback ρ hρ q ψ).property)⟩
    (deRhamCohomology.equivOfDiffeomorph Φ (p + q)).symm
        (crossWedge I J ↥W N p q (deRhamCohomology.mk I p φ) (deRhamCohomology.mk J q ψ)) =
      deRhamCohomology.mk (I.prod J) (p + q) φN := by
  intro Φ ρ hρ φN
  rw [deRhamCohomology.equivOfDiffeomorph_symm_apply, crossWedge_apply, deRhamCohomology.map_mk,
    deRhamCohomology.map_mk, deRhamCohomology.wedge_mk, deRhamCohomology.map_mk]
  congr 1; apply Subtype.ext
  rw [closedForms.coe_mpullback]; dsimp only
  rw [closedForms.coe_mpullback, closedForms.coe_mpullback, SmoothForm.mpullback_wedge]
  have h1 : Prod.fst ∘ Φ.symm = πW := funext fun y ↦ Subtype.ext (by
    simp [Φ, opensEqDiffeomorph_symm_apply_coe, prodUnivOpensDiffeomorph_symm_apply_fst_coe,
      hπ_eq])
  have h2 : Prod.snd ∘ Φ.symm = ρ := funext fun y ↦ by
    simp [Φ, ρ, opensEqDiffeomorph_symm_apply_coe, prodUnivOpensDiffeomorph_symm_apply_snd]
  refine congrArg₂ (fun x y ↦ SmoothForm.wedge x y) ?_ ?_
  · rw [smoothForm_mpullback_apply_mpullback]
    exact smoothForm_mpullback_congr h1 _ _ φ.val
  · rw [smoothForm_mpullback_apply_mpullback]
    exact smoothForm_mpullback_congr h2 _ _ ψ.val

private theorem equivOfDiffeomorph_cast_wedge_prodUniv {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (W : Opens M) {WN : Opens (M × N)} (hW : prodUnivOpens (N := N) W = WN)
    (πW : ↥WN → ↥W) (hπW : ContMDiff (I.prod J) I ∞ πW)
    (hπ_eq : ∀ p : ↥W × N, (πW ((prodUnivOpensDiffeomorph (N := N) W).trans
      (opensEqDiffeomorph (I := I.prod J) hW) p) : M) = p.1.val)
    {p q : ℕ} (σ : closedForms I ↥W (p + 1)) (ψ : closedForms J N q)
    (hdeg : p + 1 + q = p + q + 1) :
    let Φ : (↥W × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥WN :=
      (prodUnivOpensDiffeomorph (N := N) W).trans (opensEqDiffeomorph (I := I.prod J) hW)
    let ρ : ↥WN → N := fun x ↦ x.val.2
    let hρ : ContMDiff (I.prod J) J ∞ ρ := contMDiff_snd.comp contMDiff_subtypeVal
    let σN_raw : closedForms (I.prod J) ↥WN (p + 1 + q) :=
      ⟨SmoothForm.wedge (SmoothForm.mpullback πW hπW σ.val) (SmoothForm.mpullback ρ hρ ψ.val),
        SmoothForm.wedge_mem_closedForms
          (by rw [← closedForms.coe_mpullback]; exact (closedForms.mpullback πW hπW (p +
              1) σ).property)
          (by rw [← closedForms.coe_mpullback]; exact (closedForms.mpullback ρ hρ q ψ).property)⟩
    let σN : closedForms (I.prod J) ↥WN (p + q + 1) :=
      ⟨LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥WN ℝ) hdeg σN_raw.val,
        (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mpr <| by
          have hcast_d : ∀ {a b : ℕ} (h : a = b) (η : SmoothForm (I.prod J) ↥WN ℝ a),
              mextDerivₗ (I.prod J) a η = 0 → mextDerivₗ (I.prod J) b
                (LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥WN ℝ) h η) = 0 := by
            rintro _ _ rfl _ hη; exact hη
          exact hcast_d hdeg σN_raw.val
              ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp σN_raw.property)⟩
    deRhamCohomology.equivOfDiffeomorph Φ (p + q + 1)
        (deRhamCohomology.mk (I.prod J) (p + q + 1) σN) =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥W × N)) hdeg
        (crossWedge I J ↥W N (p + 1) q (deRhamCohomology.mk I (p + 1) σ)
          (deRhamCohomology.mk J q ψ)) := by
  intro Φ ρ hρ σN_raw σN
  rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk, crossWedge_apply,
    deRhamCohomology.map_mk, deRhamCohomology.map_mk, deRhamCohomology.wedge_mk]
  have hcast_mk : ∀ {a b : ℕ} (h : a = b) (η₁ : closedForms (I.prod J) (↥W × N) a)
      (η₂ : closedForms (I.prod J) (↥W × N) b),
      η₂.val = LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) (↥W × N) ℝ) h η₁.val →
      deRhamCohomology.mk (I.prod J) b η₂ =
        LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥W × N)) h
          (deRhamCohomology.mk (I.prod J) a η₁) := by
    rintro _ _ rfl η₁ η₂ hη
    have hη' : η₂ = η₁ := Subtype.ext hη
    subst hη'
    rfl
  refine hcast_mk hdeg _ _ ?_
  rw [closedForms.coe_mpullback]; dsimp only
  rw [closedForms.coe_mpullback, closedForms.coe_mpullback]
  dsimp only [σN, σN_raw]
  rw [smoothForm_mpullback_cast Φ Φ.contMDiff hdeg _, SmoothForm.mpullback_wedge]
  have h1 : πW ∘ Φ = Prod.fst := funext fun p ↦ Subtype.ext (hπ_eq p)
  have h2 : ρ ∘ Φ = Prod.snd := funext fun p ↦ by
    simp [Φ, ρ, opensEqDiffeomorph_apply_coe, prodUnivOpensDiffeomorph_apply_coe]
  refine congrArg
    (LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) (↥W × N) ℝ) hdeg) <|
    congrArg₂ (fun x y ↦ SmoothForm.wedge x y) ?_ ?_
  · rw [smoothForm_mpullback_apply_mpullback]
    exact smoothForm_mpullback_congr h1 _ _ σ.val
  · rw [smoothForm_mpullback_apply_mpullback]
    exact smoothForm_mpullback_congr h2 _ _ ψ.val

/-- **Mayer–Vietoris connecting-homomorphism compatibility with cross-wedge.** For open subsets
`U, V : Opens M` of a Hausdorff σ-compact finite-dimensional `C^∞` manifold `M` and a Hausdorff
σ-compact finite-dimensional `C^∞` manifold `N`, the Mayer–Vietoris connecting map `mayerVietorisδ`
on the cylinder pair `(U × N, V × N)` commutes with `crossWedge (-, b)` up to canonical degree
cast and cylinder diffeomorphisms. -/
theorem mayerVietorisδ_prodUniv_crossWedge {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    (U V : Opens M) (p q : ℕ) (a : deRhamCohomology I ↥(U ⊓ V) p)
    (b : deRhamCohomology J N q) :
    let UN := prodUnivOpens (N := N) U
    let VN := prodUnivOpens (N := N) V
    let Φsup : (↥(U ⊔ V) × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(UN ⊔ VN) :=
      (prodUnivOpensDiffeomorph (N := N) (U ⊔ V)).trans
        (opensEqDiffeomorph (I := I.prod J) (prodUnivOpens_sup U V))
    let Φinf : (↥(U ⊓ V) × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(UN ⊓ VN) :=
      (prodUnivOpensDiffeomorph (N := N) (U ⊓ V)).trans
        (opensEqDiffeomorph (I := I.prod J) (prodUnivOpens_inf U V))
    deRhamCohomology.equivOfDiffeomorph Φsup (p + q + 1)
        (deRhamCohomology.mayerVietorisδ (I.prod J) UN VN (p + q)
          ((deRhamCohomology.equivOfDiffeomorph Φinf (p + q)).symm
            (crossWedge I J ↥(U ⊓ V) N p q a b))) =
      LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥(U ⊔ V) × N))
        (show p + 1 + q = p + q + 1 by omega)
        (crossWedge I J ↥(U ⊔ V) N (p + 1) q (deRhamCohomology.mayerVietorisδ I U V p a) b) := by
  intro UN VN Φsup Φinf
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I p a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective J q b
  obtain ⟨⟨α, β⟩, hαβ⟩ := SmoothForm.surjective_mayerVietoris U V φ.val
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg] at hαβ
  obtain ⟨σ, hσU, hσV⟩ := exists_closedForms_mpullback_eq_mextDerivₗ α β (hαβ ▸ φ.property)
  rw [deRhamCohomology.mayerVietorisδ_mk U V φ α β hαβ σ hσU hσV]
  let π (W : Opens M) (WN : Opens (M × N)) (h : ∀ x : ↥WN, x.val.1 ∈ W) : ↥WN → ↥W :=
    fun x ↦ ⟨x.val.1, h x⟩
  have hπ (W : Opens M) (WN : Opens (M × N)) (h : ∀ x : ↥WN, x.val.1 ∈ W) :
      ContMDiff (I.prod J) I ∞ (π W WN h) :=
    (ContMDiff.subtypeVal_comp_iff W _).mp (contMDiff_fst.comp contMDiff_subtypeVal)
  let πU := π U UN (fun x ↦ x.property.1); let πV := π V VN (fun x ↦ x.property.1)
  let πSup := π (U ⊔ V) (UN ⊔ VN) (fun x ↦ x.property.imp And.left And.left)
  let πInf := π (U ⊓ V) (UN ⊓ VN) (fun x ↦ ⟨x.property.1.1, x.property.2.1⟩)
  let hπU := hπ U UN (fun x ↦ x.property.1); let hπV := hπ V VN (fun x ↦ x.property.1)
  let hπSup := hπ (U ⊔ V) (UN ⊔ VN) (fun x ↦ x.property.imp And.left And.left)
  let hπInf := hπ (U ⊓ V) (UN ⊓ VN) (fun x ↦ ⟨x.property.1.1, x.property.2.1⟩)
  let ρ (W : Opens (M × N)) : ↥W → N := fun x ↦ x.val.2
  have hρ (W : Opens (M × N)) : ContMDiff (I.prod J) J ∞ (ρ W) :=
    contMDiff_snd.comp contMDiff_subtypeVal
  let αN := SmoothForm.wedge
    (SmoothForm.mpullback πU hπU α) (SmoothForm.mpullback (ρ UN) (hρ UN) ψ.val)
  let βN := SmoothForm.wedge
    (SmoothForm.mpullback πV hπV β) (SmoothForm.mpullback (ρ VN) (hρ VN) ψ.val)
  let φN : closedForms (I.prod J) ↥(UN ⊓ VN) (p + q) :=
    ⟨SmoothForm.wedge (SmoothForm.mpullback πInf hπInf φ.val)
        (SmoothForm.mpullback (ρ (UN ⊓ VN)) (hρ (UN ⊓ VN)) ψ.val),
      SmoothForm.wedge_mem_closedForms
        (by rw [← closedForms.coe_mpullback]; exact (closedForms.mpullback πInf hπInf p φ).property)
        (by rw [← closedForms.coe_mpullback]
            exact (closedForms.mpullback (ρ (UN ⊓ VN)) (hρ (UN ⊓ VN)) q ψ).property)⟩
  let hdeg : p + 1 + q = p + q + 1 := by omega
  let σN_raw : closedForms (I.prod J) ↥(UN ⊔ VN) (p + 1 + q) :=
    ⟨SmoothForm.wedge (SmoothForm.mpullback πSup hπSup σ.val)
        (SmoothForm.mpullback (ρ (UN ⊔ VN)) (hρ (UN ⊔ VN)) ψ.val),
      SmoothForm.wedge_mem_closedForms
        (by rw [← closedForms.coe_mpullback]
            exact (closedForms.mpullback πSup hπSup (p + 1) σ).property)
        (by rw [← closedForms.coe_mpullback]
            exact (closedForms.mpullback (ρ (UN ⊔ VN)) (hρ (UN ⊔ VN)) q ψ).property)⟩
  let σN : closedForms (I.prod J) ↥(UN ⊔ VN) (p + q + 1) :=
    ⟨LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥(UN ⊔ VN) ℝ) hdeg σN_raw.val,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mpr <| by
        have hcast_d : ∀ {a b : ℕ} (h : a = b) (η : SmoothForm (I.prod J) ↥(UN ⊔ VN) ℝ a),
            mextDerivₗ (I.prod J) a η = 0 → mextDerivₗ (I.prod J) b
              (LinearEquiv.cast (R := ℝ) (M := SmoothForm (I.prod J) ↥(UN ⊔ VN) ℝ) h η) = 0 := by
          rintro _ _ rfl _ hη; exact hη
        exact hcast_d hdeg σN_raw.val
            ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp σN_raw.property)⟩
  have hφN_eq := equivOfDiffeomorph_symm_crossWedge_prodUniv (I := I) (J := J) (U ⊓ V)
    (prodUnivOpens_inf U V) πInf hπInf (fun _ ↦ rfl) φ ψ
  have hαβN : SmoothForm.mpullback (Opens.inclusion (inf_le_left : UN ⊓ VN ≤ UN))
        (contMDiff_inclusion (inf_le_left : UN ⊓ VN ≤ UN)) αN -
      SmoothForm.mpullback (Opens.inclusion (inf_le_right : UN ⊓ VN ≤ VN))
        (contMDiff_inclusion (inf_le_right : UN ⊓ VN ≤ VN)) βN = φN.val := by
    rw [smoothForm_mpullback_wedge_cylinder (inf_le_left : UN ⊓ VN ≤ UN) πU hπU α ψ.val,
      smoothForm_mpullback_wedge_cylinder (inf_le_right : UN ⊓ VN ≤ VN) πV hπV β ψ.val,
      ← LinearMap.sub_apply, ← map_sub]
    dsimp only [φN]
    refine congrArg (fun η ↦ SmoothForm.wedge η _) ?_
    rw [← hαβ, map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [smoothForm_mpullback_apply_mpullback]
      exact smoothForm_mpullback_congr rfl _ _ α
    · rw [smoothForm_mpullback_apply_mpullback]
      exact smoothForm_mpullback_congr rfl _ _ β
  rw [hφN_eq, deRhamCohomology.mayerVietorisδ_mk UN VN φN αN βN hαβN σN
      (smoothForm_mpullback_wedge_eq_mextDeriv le_sup_left le_sup_left
        πU hπU πSup hπSup rfl σ.val α hσU ψ)
      (smoothForm_mpullback_wedge_eq_mextDeriv le_sup_right le_sup_right
        πV hπV πSup hπSup rfl σ.val β hσV ψ)]
  exact equivOfDiffeomorph_cast_wedge_prodUniv (I := I) (J := J) (U ⊔ V)
    (prodUnivOpens_sup U V) πSup hπSup (fun p ↦ by
      simp [opensEqDiffeomorph_apply_coe, prodUnivOpensDiffeomorph_apply_coe, πSup, π])
    σ ψ hdeg

end MayerVietorisCompatibility

end Manifold.DeRham
