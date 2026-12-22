/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.KunnethConvex
import PaperLib.Geometry.IndexTheory.BoxCover
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Mayer–Vietoris Five-Lemma Gluing for the De Rham Künneth Map

This module establishes the binary union Mayer–Vietoris gluing step for the degree-`k` de Rham
Künneth map `kunnethDegreeMap` on Hausdorff σ-compact finite-dimensional `C^∞` manifolds (possibly
with boundary or corners): if `kunnethDegreeMap I J _ N k` is bijective on open subsets `U`, `V`,
and `U ⊓ V` in every degree `k`, then it is bijective on `U ⊔ V` in every degree `k`.

## Main declarations

* `Manifold.DeRham.kunnethDegreeMap_bijective_sup`: Mayer–Vietoris Five-Lemma gluing theorem for
  bijectivity of `kunnethDegreeMap I J ↥(U ⊔ V) N k` from `U`, `V`, and `U ⊓ V`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold DirectSum TensorProduct

namespace Manifold.DeRham

open TauCeti

section Helpers

private theorem linearEquiv_cast_trans {R : Type*} [Semiring R] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {a b c : ι} (h1 : a = b) (h2 : b = c) (x : M a) :
    LinearEquiv.cast (R := R) (M := M) h2 (LinearEquiv.cast (R := R) (M := M) h1 x) =
      LinearEquiv.cast (R := R) (M := M) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem exact_directSum_lmap {ι : Type*}
    {A B C : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    (f : ∀ i, A i →ₗ[ℝ] B i) (g : ∀ i, B i →ₗ[ℝ] C i) (hex : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := fun x ↦ by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ DFinsupp.ext fun i ↦ by
    rw [← hy, DirectSum.lmap_apply, DirectSum.lmap_apply, DFinsupp.zero_apply]
    exact (hex i).apply_apply_eq_zero (y i)⟩
  have hcomp (i : ι) : ∃ a : A i, f i a = x i :=
    (hex i (x i)).mp (by rw [← DirectSum.lmap_apply]; exact DFinsupp.ext_iff.mp hx i)
  choose a ha using hcomp
  refine ⟨∑ i ∈ x.support, DirectSum.lof ℝ ι A i (a i), DFinsupp.ext fun j ↦ ?_⟩
  rw [DirectSum.lmap_apply, DirectSum.sum_apply]
  by_cases hj : j ∈ x.support
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j (a i) (Ne.symm hij)])
      (fun h ↦ False.elim (h hj)), DirectSum.lof_eq_of, DirectSum.of_eq_same, ha j]
  · rw [Finset.sum_eq_zero (fun i hi ↦ by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j (a i) (fun h ↦ hj (h ▸ hi))]),
      map_zero, DFinsupp.notMem_support_iff.mp hj]

private theorem exact_conj {A B C A' B' C' : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup B'] [Module ℝ B'] [AddCommGroup C'] [Module ℝ C']
    {f : A →ₗ[ℝ] B} {g : B →ₗ[ℝ] C} (hex : Function.Exact f g)
    (eA : A ≃ₗ[ℝ] A') (eB : B ≃ₗ[ℝ] B') (eC : C ≃ₗ[ℝ] C') :
    Function.Exact ((eB.toLinearMap.comp f).comp eA.symm.toLinearMap)
      ((eC.toLinearMap.comp g).comp eB.symm.toLinearMap) := fun x ↦ by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun hx ↦ let ⟨a, ha⟩ := (hex _).mp hx
      ⟨eA a, by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eA.symm_apply_apply,
        ha, eB.apply_symm_apply]⟩,
    fun ⟨a', ha'⟩ ↦ by
      rw [← ha']; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eB.symm_apply_apply]
      exact hex.apply_apply_eq_zero _⟩

end Helpers

/-! ### Mayer–Vietoris gluing for the degree-`k` de Rham Künneth map -/

section MayerVietorisGluing

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

private abbrev kunnethSum (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (m : ℕ) :=
  ⨁ p : Fin (m + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (m - p.val)

private def kunnethMVRes (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    kunnethSum I J ↥(U ⊔ V) N m →ₗ[ℝ] kunnethSum I J ↥U N m × kunnethSum I J ↥V N m :=
  (DirectSum.lmap fun p : Fin (m + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _) p.val).rTensor _).prod
    (DirectSum.lmap fun p : Fin (m + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _) p.val).rTensor _)

private def kunnethMVDiff (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    kunnethSum I J ↥U N m × kunnethSum I J ↥V N m →ₗ[ℝ] kunnethSum I J ↥(U ⊓ V) N m :=
  (DirectSum.lmap fun p : Fin (m + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _) p.val).rTensor _).coprod
    (-(DirectSum.lmap fun p : Fin (m + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _) p.val).rTensor _))

private def kunnethMVDelta (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    kunnethSum I J ↥(U ⊓ V) N m →ₗ[ℝ] kunnethSum I J ↥(U ⊔ V) N (m + 1) :=
  DirectSum.toModule ℝ (Fin (m + 1)) _ fun p ↦
    (DirectSum.lof ℝ (Fin (m + 2)) _ p.succ).comp <|
      TensorProduct.map (deRhamCohomology.mayerVietorisδ I U V p.val)
        (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N)
          (show m - p.val = m + 1 - p.succ.val by simp)).toLinearMap

private def kunnethMVeProd (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    (kunnethSum I J ↥U N m × kunnethSum I J ↥V N m) ≃ₗ[ℝ]
      ⨁ p : Fin (m + 1), (deRhamCohomology I ↥U p.val × deRhamCohomology I ↥V p.val) ⊗[ℝ]
        deRhamCohomology J N (m - p.val) :=
  directSumProdEquiv.trans <|
    DirectSum.congrLinearEquiv fun _ ↦ (TensorProduct.prodLeft ℝ ℝ _ _ _).symm

private def kunnethMVg1 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M)
    (m : ℕ) (p : Fin (m + 1)) :=
  ((deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
      (contMDiff_inclusion _) p.val).prod
    (deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
      (contMDiff_inclusion _) p.val)).rTensor (deRhamCohomology J N (m - p.val))

private def kunnethMVg2 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M)
    (m : ℕ) (p : Fin (m + 1)) :=
  ((deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) p.val).coprod
    (-(deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _) p.val))).rTensor (deRhamCohomology J N (m - p.val))

private def kunnethMVg3 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) (p : Fin (m + 1)) :=
  (deRhamCohomology.mayerVietorisδ I U V p.val).rTensor (deRhamCohomology J N (m - p.val))

private def kunnethMVeCast (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} (N : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M)
    (m : ℕ) (p : Fin (m + 1)) :=
  LinearEquiv.lTensor (deRhamCohomology I ↥(U ⊔ V) (p.val + 1))
    (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N)
      (show m - p.val = m + 1 - p.succ.val by simp))

private theorem kunnethMVRes_conj {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    (kunnethMVeProd I J N U V m).toLinearMap.comp (kunnethMVRes I J N U V m) =
      DirectSum.lmap (kunnethMVg1 I J N U V m) :=
  DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ DFinsupp.ext fun q ↦ by
    let r {A B : Opens M} (h : A ≤ B) (k : ℕ) :=
      deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion h) (contMDiff_inclusion h) k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lmap_lof]
    have h1 : kunnethMVeProd I J N U V m
          (kunnethMVRes I J N U V m (DirectSum.lof ℝ (Fin (m + 1)) _ p (a ⊗ₜ[ℝ] b))) =
        DirectSum.lof ℝ (Fin (m + 1)) _ p
          ((r le_sup_left p.val a, r le_sup_right p.val a) ⊗ₜ[ℝ] b) := by
      refine DFinsupp.ext fun j ↦ ?_
      let lU : kunnethSum I J ↥U N m :=
        DirectSum.lof ℝ (Fin (m + 1)) _ p (r le_sup_left p.val a ⊗ₜ[ℝ] b)
      let lV : kunnethSum I J ↥V N m :=
        DirectSum.lof ℝ (Fin (m + 1)) _ p (r le_sup_right p.val a ⊗ₜ[ℝ] b)
      have hL : kunnethMVRes I J N U V m
            (DirectSum.lof ℝ (Fin (m + 1)) _ p (a ⊗ₜ[ℝ] b)) = (lU, lV) := by
        ext <;> simp [kunnethMVRes, lU, lV, r, DirectSum.lmap_lof]
      have hE : (kunnethMVeProd I J N U V m (lU, lV)) j =
          (TensorProduct.prodLeft ℝ ℝ _ _ _).symm (lU j, lV j) := by
        simp [kunnethMVeProd, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply]
      rw [hL, hE]
      by_cases hj : p = j
      · subst hj
        simp only [lU, lV, DirectSum.lof_eq_of, DirectSum.of_eq_same,
          TensorProduct.prodLeft_symm_tmul]
      · simp [lU, lV, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p j _ (Ne.symm hj),
          ← Prod.zero_eq_mk]
    rw [h1]
    by_cases h : p = q
    · subst h; simp [kunnethMVg1, r, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p q _ (Ne.symm h)]

private theorem kunnethMVDiff_conj {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ) :
    (kunnethMVDiff I J N U V m).comp (kunnethMVeProd I J N U V m).symm.toLinearMap =
      DirectSum.lmap (kunnethMVg2 I J N U V m) :=
  DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun ⟨a, a'⟩ b ↦ DFinsupp.ext fun q ↦ by
    let r {A B : Opens M} (h : A ≤ B) (k : ℕ) :=
      deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion h) (contMDiff_inclusion h) k
    have hsymm : (kunnethMVeProd I J N U V m).symm
          (DirectSum.lof ℝ (Fin (m + 1)) _ p ((a, a') ⊗ₜ[ℝ] b)) =
        (DirectSum.lof ℝ (Fin (m + 1)) _ p (a ⊗ₜ[ℝ] b),
         DirectSum.lof ℝ (Fin (m + 1)) _ p (a' ⊗ₜ[ℝ] b)) :=
      (kunnethMVeProd I J N U V m).symm_apply_eq.mpr <| DFinsupp.ext fun j ↦ by
        simp only [kunnethMVeProd, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
          DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap, directSumProdEquiv_apply_apply]
        by_cases hj : p = j
        · subst hj
          simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          rw [TensorProduct.prodLeft_symm_tmul]
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p j _ (Ne.symm hj), ← Prod.zero_eq_mk]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, DirectSum.lmap_lof]
    have hD : kunnethMVDiff I J N U V m
          (DirectSum.lof ℝ (Fin (m + 1)) _ p (a ⊗ₜ[ℝ] b),
           DirectSum.lof ℝ (Fin (m + 1)) _ p (a' ⊗ₜ[ℝ] b)) =
        DirectSum.lof ℝ (Fin (m + 1)) _ p (r inf_le_left p.val a ⊗ₜ[ℝ] b) -
          DirectSum.lof ℝ (Fin (m + 1)) _ p (r inf_le_right p.val a' ⊗ₜ[ℝ] b) := by
      simp only [kunnethMVDiff, LinearMap.coprod_apply, LinearMap.neg_apply, r,
        DirectSum.lmap_lof, LinearMap.rTensor_tmul, sub_eq_add_neg]
    rw [hD, DirectSum.sub_apply]
    by_cases h : p = q
    · subst h
      simp [kunnethMVg2, r, DirectSum.lof_eq_of, DirectSum.of_eq_same, sub_eq_add_neg,
        ← TensorProduct.neg_tmul, ← TensorProduct.add_tmul]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p q _ (Ne.symm h)]

private theorem kunnethMVDelta_apply {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (m : ℕ)
    (z : kunnethSum I J ↥(U ⊓ V) N m) (q : Fin (m + 2)) :
    kunnethMVDelta I J N U V m z q =
      Fin.cases 0 (fun p ↦ kunnethMVeCast I J N U V m p (kunnethMVg3 I J N U V m p (z p))) q := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero, DirectSum.zero_apply]; exact Fin.cases rfl (fun _ ↦ by simp) q
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy]
    exact Fin.cases (add_zero 0).symm (fun _ ↦ by simp [map_add]) q
  | of p t =>
    change (kunnethMVDelta I J N U V m (DirectSum.lof ℝ (Fin (m + 1)) _ p t)) q = _
    rw [kunnethMVDelta, DirectSum.toModule_lof]
    refine Fin.cases (by
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p.succ 0 _ (Fin.succ_ne_zero p).symm]; rfl)
      (fun q' ↦ ?_) q
    by_cases h : p = q'
    · subst h; simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
        Fin.cases_succ]
      exact t.inductionOn (fun _ _ ↦ by simp [kunnethMVeCast, kunnethMVg3])
        fun _ _ hu hv ↦ by simp [map_add, hu, hv]
    · have hne : q'.succ ≠ p.succ := fun hs ↦ h (Fin.succ_injective _ hs).symm
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p.succ q'.succ _ hne,
        DirectSum.of_eq_of_ne p q' _ (Ne.symm h)]

private theorem kunneth_top_mayerVietoris_exact {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] (U V : Opens M) (n : ℕ) :
    Function.Exact (kunnethMVRes I J N U V n) (kunnethMVDiff I J N U V n) ∧
      Function.Exact (kunnethMVDiff I J N U V n) (kunnethMVDelta I J N U V n) ∧
      Function.Exact (kunnethMVDelta I J N U V n) (kunnethMVRes I J N U V (n + 1)) ∧
      Function.Injective (kunnethMVRes I J N U V 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hex := exact_directSum_lmap (kunnethMVg1 I J N U V n) (kunnethMVg2 I J N U V n) fun p ↦
      Module.Flat.rTensor_exact _ (mayerVietoris_longExact I U V p.val).2.1
    have h1 : kunnethMVDiff I J N U V n x = 0 ↔
        DirectSum.lmap (kunnethMVg2 I J N U V n) (kunnethMVeProd I J N U V n x) = 0 := by
      rw [← kunnethMVDiff_conj U V n, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
    rw [h1, hex (kunnethMVeProd I J N U V n x)]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (kunnethMVeProd I J N U V n).injective <| by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
          (LinearMap.congr_fun (kunnethMVRes_conj U V n) y).trans hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by
        rw [← kunnethMVRes_conj U V n, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hy]⟩⟩
  · intro z
    have hex := exact_directSum_lmap (kunnethMVg2 I J N U V n) (kunnethMVg3 I J N U V n) fun p ↦
      Module.Flat.rTensor_exact _ (mayerVietoris_longExact I U V p.val).2.2
    have h0 : kunnethMVDelta I J N U V n z = 0 ↔
        DirectSum.lmap (kunnethMVg3 I J N U V n) z = 0 :=
      ⟨fun hz ↦ DFinsupp.ext fun p ↦ (kunnethMVeCast I J N U V n p).injective <| by
          have h1 := DFinsupp.ext_iff.mp hz p.succ
          rw [kunnethMVDelta_apply, Fin.cases_succ, DFinsupp.zero_apply] at h1
          simpa [DirectSum.lmap_apply] using h1,
       fun hz ↦ DFinsupp.ext fun q ↦ by
          rw [kunnethMVDelta_apply, DFinsupp.zero_apply]
          refine Fin.cases rfl (fun p ↦ ?_) q
          have h1 := DFinsupp.ext_iff.mp hz p
          rw [DirectSum.lmap_apply, DFinsupp.zero_apply] at h1
          rw [Fin.cases_succ, h1, map_zero]⟩
    rw [h0, hex z]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(kunnethMVeProd I J N U V n).symm y, by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
          (LinearMap.congr_fun (kunnethMVDiff_conj U V n) y).trans hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨kunnethMVeProd I J N U V n y, by
        rw [← kunnethMVDiff_conj U V n, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, hy]⟩⟩
  · intro x
    have hR0 : kunnethMVRes I J N U V (n + 1) x = 0 ↔
        ∀ q : Fin (n + 2), kunnethMVg1 I J N U V (n + 1) q (x q) = 0 := by
      have h1 : kunnethMVRes I J N U V (n + 1) x = 0 ↔
          DirectSum.lmap (kunnethMVg1 I J N U V (n + 1)) x = 0 := by
        rw [← (kunnethMVeProd I J N U V (n + 1)).map_eq_zero_iff]
        exact eq_iff_iff.mp
          (congrArg (· = 0) (LinearMap.congr_fun (kunnethMVRes_conj U V (n + 1)) x))
      rw [h1, DFinsupp.ext_iff]
      exact forall_congr' fun q ↦ by rw [DirectSum.lmap_apply, DFinsupp.zero_apply]
    rw [hR0]; refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ q ↦ ?_⟩
    · have h0 : x 0 = 0 := Module.Flat.rTensor_preserves_injective_linearMap _
        (mayerVietoris_injective_zero I U V) ((hx 0).trans (map_zero _).symm)
      have hsucc (p : Fin (n + 1)) :
          ∃ z, kunnethMVeCast I J N U V n p (kunnethMVg3 I J N U V n p z) = x p.succ := by
        obtain ⟨w, hw⟩ := (Module.Flat.rTensor_exact _ (mayerVietoris_longExact I U V p.val).1
          (x p.succ)).mp (hx p.succ)
        let eInf := LinearEquiv.lTensor (deRhamCohomology I ↥(U ⊓ V) p.val)
          (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N)
            (show n - p.val = n + 1 - p.succ.val by simp))
        refine ⟨eInf.symm w, ?_⟩
        have hcomm (u) :
            kunnethMVeCast I J N U V n p (kunnethMVg3 I J N U V n p (eInf.symm u)) =
              ((deRhamCohomology.mayerVietorisδ I U V p.val).rTensor _) u :=
          u.inductionOn (fun _ _ ↦ by simp [kunnethMVeCast, kunnethMVg3, eInf])
            fun _ _ hu hv ↦ by simp [map_add, hu, hv]
        rw [hcomm, hw]
      choose z hz using hsucc
      let w : kunnethSum I J ↥(U ⊓ V) N n :=
        ∑ p : Fin (n + 1), DirectSum.lof ℝ (Fin (n + 1)) _ p (z p)
      refine ⟨w, DFinsupp.ext fun q ↦ ?_⟩
      rw [kunnethMVDelta_apply]; refine Fin.cases h0.symm (fun p ↦ ?_) q
      have hsum : w p = z p := by
        simp only [w, DirectSum.sum_apply, DirectSum.lof_eq_of]
        rw [Finset.sum_eq_single p (fun i _ hip ↦ DirectSum.of_eq_of_ne i p _ (Ne.symm hip))
          (fun h ↦ False.elim (h (Finset.mem_univ p))), DirectSum.of_eq_same]
      rw [Fin.cases_succ, hsum]; exact hz p
    · rw [← hz, kunnethMVDelta_apply]
      refine Fin.cases (by rw [Fin.cases_zero, map_zero]) (fun p ↦ ?_) q
      rw [Fin.cases_succ]
      exact (z p).inductionOn (fun a b ↦ by
        simp only [kunnethMVg1, kunnethMVg3, kunnethMVeCast, LinearMap.rTensor_tmul,
          LinearEquiv.lTensor_tmul]
        change (((deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion le_sup_left)
              (contMDiff_inclusion _) (p.val + 1)).prod
            (deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion le_sup_right)
              (contMDiff_inclusion _) (p.val + 1)))
          (deRhamCohomology.mayerVietorisδ I U V p.val a)) ⊗ₜ[ℝ] _ = 0
        rw [(mayerVietoris_longExact I U V p.val).1.apply_apply_eq_zero a, TensorProduct.zero_tmul])
        fun u v hu hv ↦ by simp only [map_add, hu, hv, add_zero]
  · intro x y hxy; refine DFinsupp.ext fun p ↦ ?_
    have hp : p = 0 := Fin.ext (Nat.lt_one_iff.mp p.isLt); subst hp
    have h1 : DirectSum.lmap (kunnethMVg1 I J N U V 0) x =
        DirectSum.lmap (kunnethMVg1 I J N U V 0) y :=
      ((LinearMap.congr_fun (kunnethMVRes_conj U V 0) x).symm.trans
        (congrArg (kunnethMVeProd I J N U V 0) hxy)).trans
        (LinearMap.congr_fun (kunnethMVRes_conj U V 0) y)
    have h0 : kunnethMVg1 I J N U V 0 0 (x 0) = kunnethMVg1 I J N U V 0 0 (y 0) := by
      have h1' := DFinsupp.ext_iff.mp h1 0
      rwa [DirectSum.lmap_apply, DirectSum.lmap_apply] at h1'
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      (mayerVietoris_injective_zero I U V) h0

/-- **Mayer–Vietoris Five-Lemma gluing for the de Rham Künneth map.** If `U, V : Opens M` are
open subsets of a Hausdorff σ-compact finite-dimensional `C^∞` manifold `M` (possibly with
boundary or corners), `N` is a Hausdorff σ-compact finite-dimensional `C^∞` manifold, and
`kunnethDegreeMap I J _ N k` is bijective on `U`, `V`, and `U ⊓ V` for every `k`, then it is
bijective on `U ⊔ V` for every `k`. -/
theorem kunnethDegreeMap_bijective_sup {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    (U V : Opens M)
    (hU : ∀ k, Function.Bijective (kunnethDegreeMap I J ↥U N k))
    (hV : ∀ k, Function.Bijective (kunnethDegreeMap I J ↥V N k))
    (hUV : ∀ k, Function.Bijective (kunnethDegreeMap I J ↥(U ⊓ V) N k)) (k : ℕ) :
    Function.Bijective (kunnethDegreeMap I J ↥(U ⊔ V) N k) := by
  let UN := prodUnivOpens (N := N) U; let VN := prodUnivOpens (N := N) V
  let Φsup : (↥(U ⊔ V) × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(UN ⊔ VN) :=
    (prodUnivOpensDiffeomorph (N := N) (U ⊔ V)).trans
      (opensEqDiffeomorph (I := I.prod J) (prodUnivOpens_sup U V))
  let Φinf : (↥(U ⊓ V) × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(UN ⊓ VN) :=
    (prodUnivOpensDiffeomorph (N := N) (U ⊓ V)).trans
      (opensEqDiffeomorph (I := I.prod J) (prodUnivOpens_inf U V))
  let ΦU := prodUnivOpensDiffeomorph (I := I) (J := J) (N := N) U
  let ΦV := prodUnivOpensDiffeomorph (I := I) (J := J) (N := N) V
  let fR := kunnethMVRes I J N U V
  let fD := kunnethMVDiff I J N U V
  let fδ := kunnethMVDelta I J N U V
  let gR (n : ℕ) : deRhamCohomology (I.prod J) (↥(U ⊔ V) × N) n →ₗ[ℝ]
      deRhamCohomology (I.prod J) (↥U × N) n × deRhamCohomology (I.prod J) (↥V × N) n :=
    (deRhamCohomology.map (Prod.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) id)
      ((contMDiff_inclusion _).prodMap contMDiff_id) n).prod
    (deRhamCohomology.map (Prod.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) id)
      ((contMDiff_inclusion _).prodMap contMDiff_id) n)
  let gD (n : ℕ) : deRhamCohomology (I.prod J) (↥U × N) n ×
        deRhamCohomology (I.prod J) (↥V × N) n →ₗ[ℝ]
      deRhamCohomology (I.prod J) (↥(U ⊓ V) × N) n :=
    (deRhamCohomology.map (Prod.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) id)
      ((contMDiff_inclusion _).prodMap contMDiff_id) n).coprod
    (-(deRhamCohomology.map (Prod.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) id)
      ((contMDiff_inclusion _).prodMap contMDiff_id) n))
  let gδ (n : ℕ) :=
    ((deRhamCohomology.equivOfDiffeomorph Φsup (n + 1)).toLinearMap.comp
      (deRhamCohomology.mayerVietorisδ (I.prod J) UN VN n)).comp
      (deRhamCohomology.equivOfDiffeomorph Φinf n).symm.toLinearMap
  let αSup (n : ℕ) := kunnethDegreeMap I J ↥(U ⊔ V) N n
  let αProd (n : ℕ) := (kunnethDegreeMap I J ↥U N n).prodMap (kunnethDegreeMap I J ↥V N n)
  let αInf (n : ℕ) := kunnethDegreeMap I J ↥(U ⊓ V) N n
  have hnat_inc {A B : Opens M} (h : A ≤ B) (n : ℕ) (x : kunnethSum I J ↥B N n) :
      deRhamCohomology.map (Prod.map (Opens.inclusion h) (id : N → N))
        ((contMDiff_inclusion h).prodMap contMDiff_id) n (kunnethDegreeMap I J ↥B N n x) =
      kunnethDegreeMap I J ↥A N n (DirectSum.lmap (fun p : Fin (n + 1) ↦
        (deRhamCohomology.map (Opens.inclusion h) (contMDiff_inclusion h) p.val).rTensor _) x) := by
    rw [map_prodMap_kunnethDegreeMap (Opens.inclusion h) (contMDiff_inclusion h) id contMDiff_id]
    congr 1; refine LinearMap.congr_fun (DirectSum.linearMap_ext ℝ fun p ↦
      TensorProduct.ext' fun a b ↦ by simp [deRhamCohomology.map_id]) x
  have hsqR (n : ℕ) (x : kunnethSum I J ↥(U ⊔ V) N n) : gR n (αSup n x) = αProd n (fR n x) :=
    Prod.ext (hnat_inc le_sup_left n x) (hnat_inc le_sup_right n x)
  have hsqD (n : ℕ) (x : kunnethSum I J ↥U N n × kunnethSum I J ↥V N n) :
      gD n (αProd n x) = αInf n (fD n x) := by
    rcases x with ⟨x₁, x₂⟩
    have hfD_val : fD n (x₁, x₂) =
        DirectSum.lmap (fun p : Fin (n + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion inf_le_left) (contMDiff_inclusion _) p.val).rTensor _) x₁ -
        DirectSum.lmap (fun p : Fin (n + 1) ↦ (deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion inf_le_right) (contMDiff_inclusion _) p.val).rTensor _) x₂ := by
      simp [fD, kunnethMVDiff, sub_eq_add_neg]
    rw [hfD_val, map_sub, ← hnat_inc inf_le_left n x₁, ← hnat_inc inf_le_right n x₂]
    simp [gD, αProd, sub_eq_add_neg]
  have hsqδ (n : ℕ) (x : kunnethSum I J ↥(U ⊓ V) N n) :
      gδ n (αInf n x) = αSup (n + 1) (fδ n x) := by
    have hlin : (gδ n).comp (αInf n) = (αSup (n + 1)).comp (fδ n) :=
      DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ by
        simp only [LinearMap.comp_apply, αInf, αSup, fδ, kunnethMVDelta, gδ,
          kunnethDegreeMap_lof_tmul, DirectSum.toModule_lof, LinearEquiv.coe_toLinearMap,
          TensorProduct.map_tmul]
        have hcast_gδ : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
            (z : deRhamCohomology (I.prod J) (↥(U ⊓ V) × N) m₁),
            deRhamCohomology.equivOfDiffeomorph Φsup (m₂ + 1)
              (deRhamCohomology.mayerVietorisδ (I.prod J) UN VN m₂
                ((deRhamCohomology.equivOfDiffeomorph Φinf m₂).symm
                  (LinearEquiv.cast (R := ℝ)
                    (M := deRhamCohomology (I.prod J) (↥(U ⊓ V) × N)) hm z))) =
            LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥(U ⊔ V) × N))
              (congrArg (· + 1) hm) (deRhamCohomology.equivOfDiffeomorph Φsup (m₁ + 1)
                (deRhamCohomology.mayerVietorisδ (I.prod J) UN VN m₁
                  ((deRhamCohomology.equivOfDiffeomorph Φinf m₁).symm z))) := by
          rintro _ _ rfl _; rfl
        have hcw_cast : ∀ {a₁ q₁ q₂ : ℕ} (hq : q₁ = q₂) (c : deRhamCohomology I ↥(U ⊔ V) a₁)
            (d : deRhamCohomology J N q₁),
            crossWedge I J ↥(U ⊔ V) N a₁ q₂ c
              (LinearEquiv.cast (R := ℝ) (M := deRhamCohomology J N) hq d) =
            LinearEquiv.cast (R := ℝ) (M := deRhamCohomology (I.prod J) (↥(U ⊔ V) × N))
              (congrArg (a₁ + ·) hq) (crossWedge I J ↥(U ⊔ V) N a₁ q₁ c d) := by
          rintro _ _ _ rfl _ _; rfl
        rw [hcast_gδ (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)),
          mayerVietorisδ_prodUniv_crossWedge U V p.val (n - p.val) a b, linearEquiv_cast_trans,
          hcw_cast, linearEquiv_cast_trans]; rfl
    exact LinearMap.congr_fun hlin x
  have htr : ∀ {A B : Opens M} {AN BN : Opens (M × N)} (h : A ≤ B) (hN : AN ≤ BN)
      (ΦA : (↥A × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥AN) (ΦB : (↥B × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥BN)
      (_ : (ΦB.symm : ↥BN → ↥B × N) ∘ Opens.inclusion hN ∘ ΦA = Prod.map (Opens.inclusion h) id)
      (m : ℕ) (c : deRhamCohomology (I.prod J) (↥B × N) m),
      deRhamCohomology.map (Prod.map (Opens.inclusion h) id)
        ((contMDiff_inclusion h).prodMap contMDiff_id) m c =
      deRhamCohomology.equivOfDiffeomorph ΦA m
        (deRhamCohomology.map (Opens.inclusion hN) (contMDiff_inclusion hN) m
          ((deRhamCohomology.equivOfDiffeomorph ΦB m).symm c)) := by
    intro A B AN BN h hN ΦA ΦB hcomm m c
    rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.equivOfDiffeomorph_symm_apply,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamCohomology.map_comp,
      ← deRhamCohomology.map_comp]
    exact LinearMap.congr_fun (deRhamCohomology_map_congr hcomm.symm _ _ m) c
  have hR_eq (m : ℕ) : gR m = (((deRhamCohomology.equivOfDiffeomorph ΦU m).prodCongr
        (deRhamCohomology.equivOfDiffeomorph ΦV m)).toLinearMap.comp
      ((deRhamCohomology.map (Opens.inclusion (le_sup_left : UN ≤ UN ⊔ VN))
          (contMDiff_inclusion _) m).prod
        (deRhamCohomology.map (Opens.inclusion (le_sup_right : VN ≤ UN ⊔ VN))
          (contMDiff_inclusion _) m))).comp
        (deRhamCohomology.equivOfDiffeomorph Φsup m).symm.toLinearMap :=
    LinearMap.ext fun c ↦ Prod.ext (htr _ _ ΦU Φsup rfl m c) (htr _ _ ΦV Φsup rfl m c)
  have hD_eq (m : ℕ) : gD m = ((deRhamCohomology.equivOfDiffeomorph Φinf m).toLinearMap.comp
      ((deRhamCohomology.map (Opens.inclusion (inf_le_left : UN ⊓ VN ≤ UN))
          (contMDiff_inclusion _) m).coprod
        (-deRhamCohomology.map (Opens.inclusion (inf_le_right : UN ⊓ VN ≤ VN))
          (contMDiff_inclusion _) m))).comp
        ((deRhamCohomology.equivOfDiffeomorph ΦU m).prodCongr
          (deRhamCohomology.equivOfDiffeomorph ΦV m)).symm.toLinearMap :=
    LinearMap.ext fun ⟨a, b⟩ ↦ by
      simp only [gD, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.neg_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
        map_add, map_neg]
      rw [htr _ _ Φinf ΦU rfl m a, htr _ _ Φinf ΦV rfl m b]
  have hbot_ex (n : ℕ) :
      Function.Exact (gδ n) (gR (n + 1)) ∧ Function.Exact (gR n) (gD n) ∧
        Function.Exact (gD n) (gδ n) := by
    have hex := mayerVietoris_longExact (I.prod J) UN VN n
    refine ⟨?_, ?_, ?_⟩
    · rw [hR_eq (n + 1)]
      exact exact_conj hex.1 (deRhamCohomology.equivOfDiffeomorph Φinf n)
        (deRhamCohomology.equivOfDiffeomorph Φsup (n + 1))
        ((deRhamCohomology.equivOfDiffeomorph ΦU (n + 1)).prodCongr
          (deRhamCohomology.equivOfDiffeomorph ΦV (n + 1)))
    · rw [hR_eq n, hD_eq n]
      exact exact_conj hex.2.1 (deRhamCohomology.equivOfDiffeomorph Φsup n)
        ((deRhamCohomology.equivOfDiffeomorph ΦU n).prodCongr
          (deRhamCohomology.equivOfDiffeomorph ΦV n))
        (deRhamCohomology.equivOfDiffeomorph Φinf n)
    · rw [hD_eq n]
      exact exact_conj hex.2.2
        ((deRhamCohomology.equivOfDiffeomorph ΦU n).prodCongr
          (deRhamCohomology.equivOfDiffeomorph ΦV n))
        (deRhamCohomology.equivOfDiffeomorph Φinf n)
        (deRhamCohomology.equivOfDiffeomorph Φsup (n + 1))
  cases k with
  | zero =>
    have htop0 := kunneth_top_mayerVietoris_exact (I := I) (J := J) (N := N) U V 0
    have hg0 : Function.Injective (gR 0) := fun x y hxy ↦ by
      rw [hR_eq 0] at hxy
      exact (deRhamCohomology.equivOfDiffeomorph Φsup 0).symm.injective <|
        mayerVietoris_injective_zero (I.prod J) UN VN <|
          ((deRhamCohomology.equivOfDiffeomorph ΦU 0).prodCongr
            (deRhamCohomology.equivOfDiffeomorph ΦV 0)).injective hxy
    exact bijective_of_five_lemma_units
      (f₁ := (0 : PUnit →ₗ[ℝ] PUnit)) (f₂ := (0 : PUnit →ₗ[ℝ] kunnethSum I J ↥(U ⊔ V) N 0))
      (f₃ := fR 0) (f₄ := fD 0) (g₁ := (0 : PUnit →ₗ[ℝ] PUnit)) (g₂ := (0 : PUnit →ₗ[ℝ] _))
      (g₃ := gR 0) (g₄ := gD 0) (α₁ := (0 : PUnit →ₗ[ℝ] PUnit)) (α₂ := (0 : PUnit →ₗ[ℝ] PUnit))
      (α₃ := αSup 0) (α₄ := αProd 0) (α₅ := αInf 0)
      (fun _ ↦ ⟨fun _ ↦ ⟨(), rfl⟩, fun _ ↦ rfl⟩)
      (fun x ↦ ⟨fun hx ↦ ⟨(), (htop0.2.2.2 (hx.trans (map_zero _).symm)).symm⟩,
        fun ⟨_, h⟩ ↦ by rw [← h, map_zero, map_zero]⟩) htop0.1
      (fun _ ↦ ⟨fun _ ↦ ⟨(), rfl⟩, fun _ ↦ rfl⟩)
      (fun x ↦ ⟨fun hx ↦ ⟨(), (hg0 (hx.trans (map_zero _).symm)).symm⟩,
        fun ⟨_, h⟩ ↦ by rw [← h, map_zero, map_zero]⟩) (hbot_ex 0).2.1
      1 1 1 1 (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun x ↦ by simp [hsqR 0 x]) (fun x ↦ by simp [hsqD 0 x])
      (fun _ ↦ ⟨(), rfl⟩) ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨(), rfl⟩⟩
      ((hU 0).prodMap (hV 0)) (hUV 0).1
  | succ k =>
    have htop := kunneth_top_mayerVietoris_exact (I := I) (J := J) (N := N) U V k
    have htop' := kunneth_top_mayerVietoris_exact (I := I) (J := J) (N := N) U V (k + 1)
    exact bijective_of_five_lemma_units
      (f₁ := fD k) (f₂ := fδ k) (f₃ := fR (k + 1)) (f₄ := fD (k + 1))
      (g₁ := gD k) (g₂ := gδ k) (g₃ := gR (k + 1)) (g₄ := gD (k + 1))
      (α₁ := αProd k) (α₂ := αInf k) (α₃ := αSup (k + 1)) (α₄ := αProd (k + 1))
      (α₅ := αInf (k + 1))
      htop.2.1 htop.2.2.1 htop'.1 (hbot_ex k).2.2 (hbot_ex k).1 (hbot_ex (k + 1)).2.1
      1 1 1 1 (fun x ↦ by simp [hsqD k x]) (fun x ↦ by simp [hsqδ k x])
      (fun x ↦ by simp [hsqR (k + 1) x]) (fun x ↦ by simp [hsqD (k + 1) x])
      ((hU k).prodMap (hV k)).2 (hUV k) ((hU (k + 1)).prodMap (hV (k + 1))) (hUV (k + 1)).1

end MayerVietorisGluing

end Manifold.DeRham
