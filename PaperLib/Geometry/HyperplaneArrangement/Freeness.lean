/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.SaitoCriterion

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Product, Essentialization, Localization, and Low-Rank Freeness of Central Arrangements

Building on `PaperLib.Geometry.HyperplaneArrangement.SaitoCriterion`, establishes direct-product
and essentialization invariance of freeness and exponents, localization invariance over infinite
fields, low-rank freeness (`rank ≤ 2`), and positive/negative witnesses including the non-free
four-plane arrangement in `Fin 3 → K`.

## Main declarations

* **Product & essentialization**: `IsFreeCentral.prodCentral`, `exponents_prodCentral`,
  `isFreeCentral_essentialize_iff`, `exponents_eq_replicate_zero_add_essentialize`.
* **Localization**: `IsFreeCoord.localize`, `IsFreeCentral.localize`.
* **Low-rank & witnesses**: `isFreeCentral_singleton`, `exponents_singleton`,
  `isFreeCentral_of_rank_le_one`, `isFreeCentral_of_finrank_eq_two`, `exponents_of_finrank_eq_two`,
  `isFreeCentral_of_rank_le_two`, `isFreeCentral_coordPlanesCentral`,
  `exponents_coordPlanesCentral`, `genericFourPlanesCentral`, `card_genericFourPlanesCentral`,
  `not_isFreeCentral_genericFourPlanesCentral`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)

/-! ### 5. Direct product and essentialization -/

section ProductEssentialize
variable {K σ₁ σ₂ : Type*} [Field K]

private def prodPiEquivSumPi : ((σ₁ → K) × (σ₂ → K)) ≃ₗ[K] (σ₁ ⊕ σ₂ → K) where
  toFun p := Sum.elim p.1 p.2; invFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun s ↦ by cases s <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := funext fun s ↦ by cases s <;> rfl

private lemma fst_pull_ne_zero {α : Dual K (σ₁ → K)} (hα : α ≠ 0) :
    (α.comp (LinearMap.fst K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap ≠ 0 := fun h0 ↦
  hα (LinearMap.ext fun v₁ ↦ by
    have := LinearMap.congr_fun h0 (Sum.elim v₁ 0); simpa [prodPiEquivSumPi] using this)

private lemma snd_pull_ne_zero {β : Dual K (σ₂ → K)} (hβ : β ≠ 0) :
    (β.comp (LinearMap.snd K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap ≠ 0 := fun h0 ↦
  hβ (LinearMap.ext fun v₂ ↦ by
    have := LinearMap.congr_fun h0 (Sum.elim 0 v₂); simpa [prodPiEquivSumPi] using this)

private lemma mk_fst_pull_eq (H₁ : ℙ K (Dual K (σ₁ → K))) :
    Projectivization.mk K ((H₁.rep.comp (LinearMap.fst K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap) (fst_pull_ne_zero H₁.rep_ne_zero) =
      mapDual (prodPiEquivSumPi (K := K)) (inlDual H₁) := by
  apply hyperplane_injective; ext x
  rw [hyperplane_mk, hyperplane_mapDual, hyperplane_inlDual,
    Submodule.mem_map_equiv, Submodule.mem_prod, LinearMap.mem_ker,
    mem_hyperplane_iff_rep]; simp [prodPiEquivSumPi]

private lemma mk_snd_pull_eq (H₂ : ℙ K (Dual K (σ₂ → K))) :
    Projectivization.mk K ((H₂.rep.comp (LinearMap.snd K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap) (snd_pull_ne_zero H₂.rep_ne_zero) =
      mapDual (prodPiEquivSumPi (K := K)) (inrDual H₂) := by
  apply hyperplane_injective; ext x
  rw [hyperplane_mk, hyperplane_mapDual, hyperplane_inrDual,
    Submodule.mem_map_equiv, Submodule.mem_prod, LinearMap.mem_ker,
    mem_hyperplane_iff_rep]; simp [prodPiEquivSumPi]

variable [Fintype σ₁] [Fintype σ₂]

private noncomputable def liftInlDeriv
    (θ : Derivation K (MvPolynomial σ₁ K) (MvPolynomial σ₁ K)) :
    Derivation K (MvPolynomial (σ₁ ⊕ σ₂) K) (MvPolynomial (σ₁ ⊕ σ₂) K) :=
  coordDeriv (Sum.elim (fun i ↦ MvPolynomial.rename Sum.inl (θ (X i))) (fun _ ↦ 0))

private noncomputable def liftInrDeriv
    (θ : Derivation K (MvPolynomial σ₂ K) (MvPolynomial σ₂ K)) :
    Derivation K (MvPolynomial (σ₁ ⊕ σ₂) K) (MvPolynomial (σ₁ ⊕ σ₂) K) :=
  coordDeriv (Sum.elim (fun _ ↦ 0) (fun j ↦ MvPolynomial.rename Sum.inr (θ (X j))))

private lemma rename_linearPoly_inl (α : Dual K (σ₁ → K)) :
    MvPolynomial.rename Sum.inl (linearPoly α) =
      linearPoly ((α.comp (LinearMap.fst K (σ₁ → K) (σ₂ → K))).comp
        (prodPiEquivSumPi (K := K)).symm.toLinearMap) := by
  classical
  have h1 : ∀ i : σ₁, (Pi.single (Sum.inl (β := σ₂) i) (1 : K) ∘ Sum.inl : σ₁ → K) =
      Pi.single i 1 := fun i ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
  have h2 : ∀ j : σ₂, (Pi.single (Sum.inr (α := σ₁) j) (1 : K) ∘ Sum.inl : σ₁ → K) = 0 :=
    fun j ↦ funext fun i ↦ Pi.single_eq_of_ne (by simp) _
  rw [linearPoly_def, linearPoly_def, map_sum, Fintype.sum_sum_type]
  have hz : ∑ j : σ₂, C (((α.comp (LinearMap.fst K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap) (Pi.single (Sum.inr j) 1)) *
      X (Sum.inr (α := σ₁) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      change C (α (Pi.single (Sum.inr (α := σ₁) j) (1 : K) ∘ Sum.inl)) *
        X (Sum.inr (α := σ₁) j) = 0
      simp [h2 j]
  rw [hz, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change MvPolynomial.rename Sum.inl (C (α (Pi.single i 1)) * X i) =
    C (α (Pi.single (Sum.inl (β := σ₂) i) (1 : K) ∘ Sum.inl)) * X (Sum.inl i)
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, h1 i]

private lemma rename_linearPoly_inr (β : Dual K (σ₂ → K)) :
    MvPolynomial.rename Sum.inr (linearPoly β) =
      linearPoly ((β.comp (LinearMap.snd K (σ₁ → K) (σ₂ → K))).comp
        (prodPiEquivSumPi (K := K)).symm.toLinearMap) := by
  classical
  have h1 : ∀ j : σ₂, (Pi.single (Sum.inr (α := σ₁) j) (1 : K) ∘ Sum.inr : σ₂ → K) =
      Pi.single j 1 := fun j ↦ funext fun k ↦ by by_cases hk : k = j <;> simp [hk]
  have h2 : ∀ i : σ₁, (Pi.single (Sum.inl (β := σ₂) i) (1 : K) ∘ Sum.inr : σ₂ → K) = 0 :=
    fun i ↦ funext fun j ↦ Pi.single_eq_of_ne (by simp) _
  rw [linearPoly_def, linearPoly_def, map_sum, Fintype.sum_sum_type]
  have hz : ∑ i : σ₁, C (((β.comp (LinearMap.snd K (σ₁ → K) (σ₂ → K))).comp
      (prodPiEquivSumPi (K := K)).symm.toLinearMap) (Pi.single (Sum.inl i) 1)) *
      X (Sum.inl (β := σ₂) i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      change C (β (Pi.single (Sum.inl (β := σ₂) i) (1 : K) ∘ Sum.inr)) *
        X (Sum.inl (β := σ₂) i) = 0
      simp [h2 i]
  rw [hz, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change MvPolynomial.rename Sum.inr (C (β (Pi.single j 1)) * X j) =
    C (β (Pi.single (Sum.inr (α := σ₁) j) (1 : K) ∘ Sum.inr)) * X (Sum.inr j)
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, h1 j]

private lemma liftInlDeriv_rename_inl (θ : Derivation K (MvPolynomial σ₁ K) (MvPolynomial σ₁ K))
    (α : Dual K (σ₁ → K)) : liftInlDeriv (σ₂ := σ₂) θ (MvPolynomial.rename Sum.inl (linearPoly α)) =
      MvPolynomial.rename Sum.inl (θ (linearPoly α)) := by
  classical rw [deriv_apply_linearPoly, linearPoly_def, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [map_mul, Derivation.leibniz, liftInlDeriv]

private lemma liftInrDeriv_rename_inr (θ : Derivation K (MvPolynomial σ₂ K) (MvPolynomial σ₂ K))
    (β : Dual K (σ₂ → K)) : liftInrDeriv (σ₁ := σ₁) θ (MvPolynomial.rename Sum.inr (linearPoly β)) =
      MvPolynomial.rename Sum.inr (θ (linearPoly β)) := by
  classical rw [deriv_apply_linearPoly, linearPoly_def, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul, Derivation.leibniz, liftInrDeriv]

private lemma liftInlDeriv_rename_inr (θ : Derivation K (MvPolynomial σ₁ K) (MvPolynomial σ₁ K))
    (β : Dual K (σ₂ → K)) :
    liftInlDeriv (σ₂ := σ₂) θ (MvPolynomial.rename Sum.inr (linearPoly β)) = 0 := by
  classical rw [linearPoly_def, map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [map_mul, Derivation.leibniz, liftInlDeriv]

private lemma liftInrDeriv_rename_inl (θ : Derivation K (MvPolynomial σ₂ K) (MvPolynomial σ₂ K))
    (α : Dual K (σ₁ → K)) :
    liftInrDeriv (σ₁ := σ₁) θ (MvPolynomial.rename Sum.inl (linearPoly α)) = 0 := by
  classical rw [linearPoly_def, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [map_mul, Derivation.leibniz, liftInrDeriv]

private lemma associated_definingPoly_prod_sum
    (A₁ : Finset (ℙ K (Dual K (σ₁ → K)))) (A₂ : Finset (ℙ K (Dual K (σ₂ → K)))) :
    Associated (MvPolynomial.rename Sum.inl (definingPoly A₁) *
        MvPolynomial.rename Sum.inr (definingPoly A₂))
      (definingPoly (mapCentral (prodPiEquivSumPi (K := K)) (prodCentral A₁ A₂))) := by
  rw [definingPoly_def, definingPoly_def, definingPoly_def, mapCentral_def, prodCentral_def,
    Finset.map_disjUnion, Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map,
    Finset.prod_map, Finset.prod_map, map_prod, map_prod]
  refine Associated.mul_mul (associated_finset_prod A₁ fun H₁ _ ↦ ?_)
    (associated_finset_prod A₂ fun H₂ _ ↦ ?_)
  · rw [rename_linearPoly_inl]
    change Associated (linearPoly _) (linearPoly (mapDual (prodPiEquivSumPi (K := K))
      (inlDual H₁)).rep)
    rw [associated_linearPoly_iff (fst_pull_ne_zero H₁.rep_ne_zero)
      (mapDual prodPiEquivSumPi (inlDual H₁)).rep_ne_zero, Projectivization.mk_rep]
    exact mk_fst_pull_eq H₁
  · rw [rename_linearPoly_inr]
    change Associated (linearPoly _) (linearPoly (mapDual (prodPiEquivSumPi (K := K))
      (inrDual H₂)).rep)
    rw [associated_linearPoly_iff (snd_pull_ne_zero H₂.rep_ne_zero)
      (mapDual prodPiEquivSumPi (inrDual H₂)).rep_ne_zero, Projectivization.mk_rep]
    exact mk_snd_pull_eq H₂

private lemma isFreeCoord_prod_sum [DecidableEq σ₁] [DecidableEq σ₂]
    {A₁ : Finset (ℙ K (Dual K (σ₁ → K)))} {A₂ : Finset (ℙ K (Dual K (σ₂ → K)))}
    (h₁ : IsFreeCoord A₁) (h₂ : IsFreeCoord A₂) :
    let B := mapCentral (prodPiEquivSumPi (K := K)) (prodCentral A₁ A₂)
    IsFreeCoord B ∧ coordExponents B = coordExponents A₁ + coordExponents A₂ := by
  intro B
  obtain ⟨θ₁, d₁, hθ₁, hdet₁⟩ := (isFreeCoord_def _).mp h₁
  obtain ⟨θ₂, d₂, hθ₂, hdet₂⟩ := (isFreeCoord_def _).mp h₂
  let θ := Sum.elim (fun j ↦ liftInlDeriv (σ₂ := σ₂) (θ₁ j))
    (fun j ↦ liftInrDeriv (σ₁ := σ₁) (θ₂ j))
  let d : σ₁ ⊕ σ₂ → ℕ := Sum.elim d₁ d₂
  have hθd : ∀ j : σ₁ ⊕ σ₂, θ j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θ j) (d j) := by
    rintro (j | j)
    · refine ⟨mem_logDerSubmodule_iff.mpr fun H hH ↦ ?_, isHomogeneousDeriv_iff.mpr fun s ↦ ?_⟩
      · dsimp only [B] at hH; rw [mem_mapCentral_iff_exists] at hH
        obtain ⟨J, hJ, rfl⟩ := hH
        rcases mem_prodCentral_iff.mp hJ with ⟨H₁, hH₁, rfl⟩ | ⟨H₂, _, rfl⟩
        · rw [← dvd_deriv_linearPoly_iff_of_mk_eq (fst_pull_ne_zero H₁.rep_ne_zero)
            (mk_fst_pull_eq H₁), ← rename_linearPoly_inl]
          change MvPolynomial.rename Sum.inl (linearPoly H₁.rep) ∣ liftInlDeriv (θ₁ j) _
          rw [liftInlDeriv_rename_inl]
          exact map_dvd (MvPolynomial.rename Sum.inl)
            ((mem_logDerSubmodule_iff.mp (hθ₁ j).1) H₁ hH₁)
        · rw [← dvd_deriv_linearPoly_iff_of_mk_eq (snd_pull_ne_zero H₂.rep_ne_zero)
            (mk_snd_pull_eq H₂), ← rename_linearPoly_inr]
          change MvPolynomial.rename Sum.inr (linearPoly H₂.rep) ∣ liftInlDeriv (θ₁ j) _
          rw [liftInlDeriv_rename_inr]; exact dvd_zero _
      · cases s with
        | inl i => simpa [θ, d, liftInlDeriv] using
            MvPolynomial.IsHomogeneous.rename_isHomogeneous (isHomogeneousDeriv_iff.mp (hθ₁ j).2 i)
        | inr _ => simpa [θ, d, liftInlDeriv] using
            MvPolynomial.isHomogeneous_zero (σ₁ ⊕ σ₂) K (d₁ j)
    · refine ⟨mem_logDerSubmodule_iff.mpr fun H hH ↦ ?_, isHomogeneousDeriv_iff.mpr fun s ↦ ?_⟩
      · dsimp only [B] at hH; rw [mem_mapCentral_iff_exists] at hH
        obtain ⟨J, hJ, rfl⟩ := hH
        rcases mem_prodCentral_iff.mp hJ with ⟨H₁, _, rfl⟩ | ⟨H₂, hH₂, rfl⟩
        · rw [← dvd_deriv_linearPoly_iff_of_mk_eq (fst_pull_ne_zero H₁.rep_ne_zero)
            (mk_fst_pull_eq H₁), ← rename_linearPoly_inl]
          change MvPolynomial.rename Sum.inl (linearPoly H₁.rep) ∣ liftInrDeriv (θ₂ j) _
          rw [liftInrDeriv_rename_inl]; exact dvd_zero _
        · rw [← dvd_deriv_linearPoly_iff_of_mk_eq (snd_pull_ne_zero H₂.rep_ne_zero)
            (mk_snd_pull_eq H₂), ← rename_linearPoly_inr]
          change MvPolynomial.rename Sum.inr (linearPoly H₂.rep) ∣ liftInrDeriv (θ₂ j) _
          rw [liftInrDeriv_rename_inr]
          exact map_dvd (MvPolynomial.rename Sum.inr)
            ((mem_logDerSubmodule_iff.mp (hθ₂ j).1) H₂ hH₂)
      · cases s with
        | inl _ => simpa [θ, d, liftInrDeriv] using
            MvPolynomial.isHomogeneous_zero (σ₁ ⊕ σ₂) K (d₂ j)
        | inr i => simpa [θ, d, liftInrDeriv] using
            MvPolynomial.IsHomogeneous.rename_isHomogeneous (isHomogeneousDeriv_iff.mp (hθ₂ j).2 i)
  have hmat : saitoMatrix θ = Matrix.fromBlocks
      ((saitoMatrix θ₁).map (MvPolynomial.rename Sum.inl).toRingHom) 0 0
      ((saitoMatrix θ₂).map (MvPolynomial.rename Sum.inr).toRingHom) := Matrix.ext fun i j ↦ by
    cases i <;> cases j <;> simp [θ, liftInlDeriv, liftInrDeriv, saitoMatrix_apply]
  have hdet : Associated (saitoMatrix θ).det (definingPoly B) := by
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, ringHom_map_det_eq, ringHom_map_det_eq]
    exact ((hdet₁.map (MvPolynomial.rename Sum.inl).toMonoidHom).mul_mul
      (hdet₂.map (MvPolynomial.rename Sum.inr).toMonoidHom)).trans
      (associated_definingPoly_prod_sum A₁ A₂)
  refine ⟨(isFreeCoord_def _).mpr ⟨θ, d, hθd, hdet⟩, ?_⟩
  rw [coordExponents_eq_of_saito hθd hdet, coordExponents_eq_of_saito hθ₁ hdet₁,
    coordExponents_eq_of_saito hθ₂ hdet₂]
  have huniv : (Finset.univ : Finset (σ₁ ⊕ σ₂)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) (by simp [Finset.disjoint_left]) := by
    ext (a | b) <;> simp
  have hv := congrArg Finset.val huniv
  rw [Finset.disjUnion_val] at hv
  simp only [Finset.map_val, Function.Embedding.coeFn_mk] at hv
  rw [hv, Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl

private lemma isFreeCoord_of_prod_empty_essential [DecidableEq σ₁] [DecidableEq σ₂]
    {A₁ : Finset (ℙ K (Dual K (σ₁ → K)))} (hess : IsEssentialCentral A₁)
    (hfree : IsFreeCoord (mapCentral (prodPiEquivSumPi (K := K))
      (prodCentral A₁ (∅ : Finset (ℙ K (Dual K (σ₂ → K))))))) : IsFreeCoord A₁ := by
  let B := mapCentral (prodPiEquivSumPi (K := K))
    (prodCentral A₁ (∅ : Finset (ℙ K (Dual K (σ₂ → K)))))
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp hfree
  have hdeg0 : ∀ η ∈ logDerSubmodule B, IsHomogeneousDeriv η 0 →
      ∀ i : σ₁, η (X (Sum.inl i)) = 0 := fun η hη h0 i ↦ by
    let v : σ₁ ⊕ σ₂ → K := fun s ↦ (η (X s)).coeff 0
    have hX : ∀ s, η (X s) = C (v s) := fun s ↦ by
      have h := MvPolynomial.homogeneousComponent_of_mem (m := 0) (isHomogeneousDeriv_iff.mp h0 s)
      simp only [↓reduceIte, MvPolynomial.homogeneousComponent_zero] at h; exact h.symm
    have hv_center : v ∈ center B := mem_center_iff.mpr fun H hH ↦ by
      rw [mem_hyperplane_iff_rep]
      have hlin : η (linearPoly H.rep) = C (H.rep v) := by
        rw [deriv_apply_linearPoly, ← eval_linearPoly v H.rep, linearPoly_def, map_sum, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hX s, map_mul]; simp
      have hdvd := (mem_logDerSubmodule_iff.mp hη) H hH; rw [hlin] at hdvd; by_contra hnz
      exact (irreducible_linearPoly H.rep_ne_zero).not_isUnit
        (isUnit_of_dvd_unit hdvd ((Units.mk0 _ hnz).isUnit.map C))
    have hv1 : (v ∘ Sum.inl) ∈ center A₁ := by
      rw [center_mapCentral, center_prodCentral, Submodule.mem_map_equiv] at hv_center
      exact (Submodule.mem_prod.mp hv_center).1
    rw [(isEssentialCentral_def A₁).mp hess, Submodule.mem_bot] at hv1
    rw [hX (Sum.inl i), show v (Sum.inl i) = 0 from congrFun hv1 i, map_zero]
  let J₀ : Finset (σ₁ ⊕ σ₂) := Finset.univ.filter fun j ↦ d j = 0
  let Jp : Finset (σ₁ ⊕ σ₂) := Finset.univ.filter fun j ↦ d j ≠ 0
  have hJ₀_le : J₀.card ≤ Fintype.card σ₂ := by
    by_contra hgt; push Not at hgt
    have hdet0 : (saitoMatrix θ).det = 0 := by
      rw [Matrix.det_apply]; refine Finset.sum_eq_zero fun π _ ↦ ?_
      have hex_inl : ∃ j ∈ J₀, ∃ i : σ₁, π j = Sum.inl i := by
        by_contra hall; push Not at hall
        have himg : Finset.image π J₀ ⊆ Finset.univ.image Sum.inr := by
          intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          cases hπ : π j with
          | inl i => exact absurd hπ (hall j hj i)
          | inr k => exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
        have hle := (Finset.card_le_card himg).trans Finset.card_image_le
        rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ] at hle; omega
      obtain ⟨j, hj, i, hπj⟩ := hex_inl
      have hzero : saitoMatrix θ (π j) j = 0 := by
        rw [hπj, saitoMatrix_apply]
        exact hdeg0 (θ j) (hθd j).1 ((Finset.mem_filter.mp hj).2 ▸ (hθd j).2) i
      rw [Finset.prod_eq_zero (f := fun k ↦ saitoMatrix θ (π k) k) (Finset.mem_univ j) hzero,
        smul_zero]
    exact definingPoly_ne_zero B (by
      obtain ⟨u, hu⟩ := hdet; rw [hdet0, zero_mul] at hu; exact hu.symm)
  have hle_J₀ : Fintype.card σ₂ ≤ J₀.card := by
    have hinr_mem : ∀ k : σ₂, pderiv (R := K) (Sum.inr k) ∈ logDerSubmodule B := fun k ↦
      mem_logDerSubmodule_iff.mpr fun H hH ↦ by
        dsimp only [B] at hH; rw [mem_mapCentral_iff_exists] at hH
        obtain ⟨J, hJ, rfl⟩ := hH
        rcases mem_prodCentral_iff.mp hJ with ⟨H₁, _, rfl⟩ | ⟨_, h2, _⟩
        · rw [← dvd_deriv_linearPoly_iff_of_mk_eq (fst_pull_ne_zero H₁.rep_ne_zero)
            (mk_fst_pull_eq H₁), pderiv_linearPoly]
          have hv : (Pi.single (Sum.inr (α := σ₁) k) (1 : K) ∘ Sum.inl : σ₁ → K) = 0 :=
            funext fun i ↦ Pi.single_eq_of_ne (by simp) _
          simp [prodPiEquivSumPi, hv]
        · exact absurd h2 (Finset.notMem_empty _)
    have hspan := span_eq_logDerSubmodule_of_associated_det (fun j ↦ (hθd j).1) hdet
    have hex_c : ∀ k : σ₂, ∃ c : J₀ → K, ∀ l : σ₂,
        ∑ j : J₀, c j * MvPolynomial.eval (0 : σ₁ ⊕ σ₂ → K) (θ j.val (X (Sum.inr l))) =
          if l = k then 1 else 0 := fun k ↦ by
      obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun
        (MvPolynomial (σ₁ ⊕ σ₂) K)).mp (hspan.symm ▸ hinr_mem k)
      have hp0 := congrArg (homogComponentDeriv 0) hp
      rw [homogComponentDeriv_of_isHomogeneousDeriv (isHomogeneousDeriv_pderiv (Sum.inr k)),
        homogComponentDeriv_sum] at hp0
      refine ⟨fun j ↦ MvPolynomial.eval (0 : σ₁ ⊕ σ₂ → K) (p j.val), fun l ↦ ?_⟩
      have heval := congrArg (fun D ↦ MvPolynomial.eval (0 : σ₁ ⊕ σ₂ → K) (D (X (Sum.inr l)))) hp0
      rw [deriv_sum_apply, map_sum] at heval
      have hsub : ∑ j : σ₁ ⊕ σ₂, MvPolynomial.eval 0 (homogComponentDeriv 0 (p j • θ j)
          (X (Sum.inr l))) = ∑ j : J₀, MvPolynomial.eval 0 (p j.val) *
          MvPolynomial.eval 0 (θ j.val (X (Sum.inr l))) := by
        rw [← Finset.sum_subset (Finset.subset_univ J₀) (fun j _ hj ↦ by
          have hdpos : ¬ (d j ≤ 0) := fun h ↦
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
          rw [homogComponentDeriv_smul_of_isHomogeneousDeriv 0 (p j) (hθd j).2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hdpos]; simp)]
        rw [← Finset.sum_coe_sort J₀]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [homogComponentDeriv_smul_self (p j) ((Finset.mem_filter.mp j.property).2 ▸
            (hθd j.val).2)]; simp
      rw [hsub] at heval; simpa [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm] using heval
    choose Cmat hCmat using hex_c
    let Lmat : Matrix σ₂ J₀ K := Matrix.of fun l j ↦
      MvPolynomial.eval (0 : σ₁ ⊕ σ₂ → K) (θ j.val (X (Sum.inr l)))
    let Rmat : Matrix J₀ σ₂ K := Matrix.of fun j k ↦ Cmat k j
    have hLR : Lmat * Rmat = 1 := Matrix.ext fun l k ↦ by
      rw [Matrix.mul_apply, Matrix.one_apply, ← hCmat k l]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Lmat, Rmat, mul_comm]
    have hsurj : Function.Surjective Lmat.mulVecLin := fun w ↦
      ⟨Rmat.mulVec w, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]⟩
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_surjective hsurj
  have hJ₀_card : J₀.card = Fintype.card σ₂ := le_antisymm hJ₀_le hle_J₀
  have hJp_card : Jp.card = Fintype.card σ₁ := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (σ₁ ⊕ σ₂)))
      (fun j ↦ d j = 0)
    simp only [Finset.card_univ, Fintype.card_sum] at htot
    change J₀.card + Jp.card = Fintype.card σ₁ + Fintype.card σ₂ at htot; omega
  let e1 : σ₁ ≃ {j // j ∈ Jp} := Fintype.equivOfCardEq (by simp [hJp_card])
  let e2 : σ₂ ≃ {j // j ∈ J₀} := Fintype.equivOfCardEq (by simp [hJ₀_card])
  let ρ : (σ₁ ⊕ σ₂) ≃ (σ₁ ⊕ σ₂) := Equiv.ofBijective
    (Sum.elim (fun i ↦ (e1 i).val) (fun k ↦ (e2 k).val))
    ⟨by
        rintro (i₁ | k₁) (i₂ | k₂) h
        · exact congrArg Sum.inl (e1.injective (Subtype.ext h))
        · have heq : (e1 i₁).val = (e2 k₂).val := h
          exact absurd (heq.symm ▸ (Finset.mem_filter.mp (e2 k₂).property).2)
            (Finset.mem_filter.mp (e1 i₁).property).2
        · have heq : (e2 k₁).val = (e1 i₂).val := h
          exact absurd (heq ▸ (Finset.mem_filter.mp (e2 k₁).property).2)
            (Finset.mem_filter.mp (e1 i₂).property).2
        · exact congrArg Sum.inr (e2.injective (Subtype.ext h)),
      fun s ↦ by
        by_cases h : d s = 0
        · exact ⟨Sum.inr (e2.symm ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩⟩), by simp⟩
        · exact ⟨Sum.inl (e1.symm ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩⟩), by simp⟩⟩
  let Amat : Matrix σ₁ σ₁ _ := Matrix.of fun i j ↦ θ (ρ (Sum.inl j)) (X (Sum.inl i))
  let Cmat : Matrix σ₂ σ₁ _ := Matrix.of fun i j ↦ θ (ρ (Sum.inl j)) (X (Sum.inr i))
  let Dmat : Matrix σ₂ σ₂ _ := Matrix.of fun i j ↦ θ (ρ (Sum.inr j)) (X (Sum.inr i))
  have hblk : (saitoMatrix θ).submatrix id ρ = Matrix.fromBlocks Amat 0 Cmat Dmat :=
    Matrix.ext fun i j ↦ by
      cases i with
      | inl i => cases j with
        | inl j => simp [saitoMatrix_apply, Amat]
        | inr j =>
          simp only [Matrix.submatrix_apply, id_eq, saitoMatrix_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          exact hdeg0 _ (hθd _).1 ((Finset.mem_filter.mp (e2 j).property).2 ▸ (hθd _).2) i
      | inr i => cases j with
        | inl j => simp [saitoMatrix_apply, Cmat]
        | inr j => simp [saitoMatrix_apply, Dmat]
  have hdet_blk : Associated (saitoMatrix θ).det (Amat.det * Dmat.det) := by
    have h1 := Matrix.det_permute' ρ (saitoMatrix θ)
    rw [hblk, Matrix.det_fromBlocks_zero₁₂] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> rw [h] at h1
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1; rw [← h1]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
      exact ⟨-1, by simp [← h1]⟩
  have hD_hom0 : Dmat.det.IsHomogeneous 0 := by
    rw [Matrix.det_apply]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
    have hprod : (∏ j : σ₂, Dmat (π j) j).IsHomogeneous 0 := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ Dmat (π j) j) (fun _ ↦ 0)
        fun j _ ↦ isHomogeneousDeriv_iff.mp ((Finset.mem_filter.mp (e2 j).property).2 ▸ (hθd _).2)
          (Sum.inr (π j))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hprod
    · simpa using hprod.neg
  have hD_ne : Dmat.det ≠ 0 := fun h0 ↦ by
    obtain ⟨u, hu⟩ := hdet_blk.symm.trans hdet; rw [h0, mul_zero, zero_mul] at hu
    exact definingPoly_ne_zero B hu.symm
  have hA_assoc : Associated Amat.det (definingPoly B) :=
    ((associated_mul_unit_right Amat.det Dmat.det
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hD_ne).mpr
        (hD_hom0.totalDegree hD_ne))).trans hdet_blk.symm).trans hdet
  let φ : MvPolynomial (σ₁ ⊕ σ₂) K →ₐ[K] MvPolynomial σ₁ K :=
    MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0))
  have hφ_inl : ∀ p : MvPolynomial σ₁ K, φ (MvPolynomial.rename Sum.inl p) = p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => simp [φ, map_mul, hp]
  have hφ_hom : ∀ {p : MvPolynomial (σ₁ ⊕ σ₂) K} {m : ℕ}, p.IsHomogeneous m →
      (φ p).IsHomogeneous m := fun {p m} hp ↦ by
    have h := hp.aeval (Sum.elim X (fun _ ↦ 0)) fun s ↦ by
      cases s with
      | inl i => exact MvPolynomial.isHomogeneous_X K i
      | inr _ => exact MvPolynomial.isHomogeneous_zero σ₁ K 1
    simpa [φ, one_mul] using h
  let η : σ₁ → Derivation K (MvPolynomial σ₁ K) (MvPolynomial σ₁ K) := fun j ↦
    coordDeriv fun i ↦ φ (θ (ρ (Sum.inl j)) (X (Sum.inl i)))
  have hη_lin : ∀ (j : σ₁) (α : Dual K (σ₁ → K)),
      η j (linearPoly α) = φ (θ (ρ (Sum.inl j)) (MvPolynomial.rename Sum.inl (linearPoly α))) :=
    fun j α ↦ by
      rw [deriv_apply_linearPoly, linearPoly_def, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, Derivation.leibniz,
        MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul, map_mul]
      simp [φ, η]
  have hη_mem : ∀ j : σ₁, η j ∈ logDerSubmodule A₁ ∧
      IsHomogeneousDeriv (η j) (d (ρ (Sum.inl j))) := fun j ↦
    ⟨mem_logDerSubmodule_iff.mpr fun H₁ hH₁ ↦ by
      have hH₁B : mapDual (prodPiEquivSumPi (K := K)) (inlDual H₁) ∈ B := by
        dsimp only [B]; rw [mem_mapCentral_iff_exists]
        exact ⟨inlDual H₁, mem_prodCentral_iff.mpr (Or.inl ⟨H₁, hH₁, rfl⟩), rfl⟩
      have hdvd := (dvd_deriv_linearPoly_iff_of_mk_eq (fst_pull_ne_zero H₁.rep_ne_zero)
        (mk_fst_pull_eq H₁) _).mpr ((mem_logDerSubmodule_iff.mp (hθd (ρ (Sum.inl j))).1) _ hH₁B)
      rw [← rename_linearPoly_inl] at hdvd
      have hdvd' := map_dvd φ hdvd; rwa [hφ_inl, ← hη_lin] at hdvd',
    isHomogeneousDeriv_iff.mpr fun i ↦ by
      simp only [η, coordDeriv_X]; exact hφ_hom (isHomogeneousDeriv_iff.mp (hθd _).2 (Sum.inl i))⟩
  have hη_det : Associated (saitoMatrix η).det (definingPoly A₁) := by
    have hmat : saitoMatrix η = Amat.map φ.toRingHom := Matrix.ext fun i j ↦ by
      simp [η, Amat, saitoMatrix_apply]
    rw [hmat, ringHom_map_det_eq]
    have hQ : Associated (MvPolynomial.rename Sum.inl (definingPoly A₁)) (definingPoly B) := by
      simpa using associated_definingPoly_prod_sum A₁ (∅ : Finset (ℙ K (Dual K (σ₂ → K))))
    simpa [hφ_inl] using (hA_assoc.trans hQ.symm).map φ.toMonoidHom
  exact (isFreeCoord_def _).mpr ⟨η, fun j ↦ d (ρ (Sum.inl j)), hη_mem, hη_det⟩

end ProductEssentialize

section ProductEssentializeCoordFree
variable {K V V₁ V₂ W₁ W₂ : Type*} [Field K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]

private lemma mapCentral_prodCongr (e₁ : V₁ ≃ₗ[K] W₁) (e₂ : V₂ ≃ₗ[K] W₂)
    (A₁ : Finset (ℙ K (Dual K V₁))) (A₂ : Finset (ℙ K (Dual K V₂))) :
    mapCentral (e₁.prodCongr e₂) (prodCentral A₁ A₂) =
      prodCentral (mapCentral e₁ A₁) (mapCentral e₂ A₂) := by
  have hinl : ∀ H₁, mapDual (e₁.prodCongr e₂) (inlDual H₁) = inlDual (mapDual e₁ H₁) := fun H₁ ↦ by
    apply hyperplane_injective; ext ⟨w₁, w₂⟩
    rw [hyperplane_mapDual, hyperplane_inlDual, hyperplane_inlDual, hyperplane_mapDual,
      Submodule.mem_map_equiv, Submodule.mem_prod, Submodule.mem_prod, Submodule.mem_map_equiv]; rfl
  have hinr : ∀ H₂, mapDual (e₁.prodCongr e₂) (inrDual H₂) = inrDual (mapDual e₂ H₂) := fun H₂ ↦ by
    apply hyperplane_injective; ext ⟨w₁, w₂⟩
    rw [hyperplane_mapDual, hyperplane_inrDual, hyperplane_inrDual, hyperplane_mapDual,
      Submodule.mem_map_equiv, Submodule.mem_prod, Submodule.mem_prod, Submodule.mem_map_equiv]; rfl
  ext H; rw [mem_mapCentral_iff_exists, mem_prodCentral_iff]; constructor
  · rintro ⟨J, hJ, rfl⟩
    rcases mem_prodCentral_iff.mp hJ with ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, rfl⟩
    · exact Or.inl ⟨mapDual e₁ H₁, (mem_mapCentral_iff_exists e₁).mpr ⟨H₁, hH₁, rfl⟩,
        (hinl H₁).symm⟩
    · exact Or.inr ⟨mapDual e₂ H₂, (mem_mapCentral_iff_exists e₂).mpr ⟨H₂, hH₂, rfl⟩,
        (hinr H₂).symm⟩
  · rintro (⟨H₁', hH₁', rfl⟩ | ⟨H₂', hH₂', rfl⟩)
    · obtain ⟨H₁, hH₁, rfl⟩ := (mem_mapCentral_iff_exists e₁).mp hH₁'
      exact ⟨inlDual H₁, mem_prodCentral_iff.mpr (Or.inl ⟨H₁, hH₁, rfl⟩), hinl H₁⟩
    · obtain ⟨H₂, hH₂, rfl⟩ := (mem_mapCentral_iff_exists e₂).mp hH₂'
      exact ⟨inrDual H₂, mem_prodCentral_iff.mpr (Or.inr ⟨H₂, hH₂, rfl⟩), hinr H₂⟩

/-- Direct product of two free central arrangements is free. -/
theorem IsFreeCentral.prodCentral [Module.Finite K V₁] [Module.Finite K V₂]
    {A₁ : Finset (ℙ K (Dual K V₁))} {A₂ : Finset (ℙ K (Dual K V₂))}
    (h₁ : IsFreeCentral A₁) (h₂ : IsFreeCentral A₂) : IsFreeCentral (prodCentral A₁ A₂) := by
  let e₁ := (Module.finBasis K V₁).equivFun; let e₂ := (Module.finBasis K V₂).equivFun
  let e := (e₁.prodCongr e₂).trans prodPiEquivSumPi
  rw [isFreeCentral_iff_of_equiv e, mapCentral_trans, mapCentral_prodCongr]
  exact (isFreeCoord_prod_sum ((isFreeCentral_iff_of_equiv e₁ A₁).mp h₁)
    ((isFreeCentral_iff_of_equiv e₂ A₂).mp h₂)).1

/-- Exponents are additive under direct products of free central arrangements. -/
theorem exponents_prodCentral [Module.Finite K V₁] [Module.Finite K V₂]
    {A₁ : Finset (ℙ K (Dual K V₁))} {A₂ : Finset (ℙ K (Dual K V₂))}
    (h₁ : IsFreeCentral A₁) (h₂ : IsFreeCentral A₂) :
    exponents (prodCentral A₁ A₂) = exponents A₁ + exponents A₂ := by
  let e₁ := (Module.finBasis K V₁).equivFun; let e₂ := (Module.finBasis K V₂).equivFun
  let e := (e₁.prodCongr e₂).trans prodPiEquivSumPi
  rw [exponents_eq_coordExponents e, mapCentral_trans, mapCentral_prodCongr,
    (isFreeCoord_prod_sum ((isFreeCentral_iff_of_equiv e₁ A₁).mp h₁)
      ((isFreeCentral_iff_of_equiv e₂ A₂).mp h₂)).2,
    ← exponents_eq_coordExponents e₁, ← exponents_eq_coordExponents e₂]

/-- Over **every** field `K`, `A` is free iff its essentialization `essentialize A` is free. -/
theorem isFreeCentral_essentialize_iff (A : Finset (ℙ K (Dual K V))) :
    IsFreeCentral (essentialize A) ↔ IsFreeCentral A := by
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_essentialize A
  rw [← isFreeCentral_mapCentral_iff e, he]
  refine ⟨fun h ↦ h.prodCentral isFreeCentral_empty, fun h ↦ ?_⟩
  let e₁ := (Module.finBasis K (V ⧸ center A)).equivFun
  let e₂ := (Module.finBasis K ↥(center A)).equivFun
  let e₁₂ := (e₁.prodCongr e₂).trans prodPiEquivSumPi
  have hfree_sum : IsFreeCoord (mapCentral (prodPiEquivSumPi (K := K))
      (prodCentral (mapCentral e₁ (essentialize A))
        (∅ : Finset (ℙ K (Dual K (Fin (finrank K ↥(center A)) → K)))))) := by
    have h1 := (isFreeCentral_iff_of_equiv e₁₂ (prodCentral (essentialize A) ∅)).mp h
    have h2 : mapCentral e₁₂ (prodCentral (essentialize A) ∅) =
        mapCentral (prodPiEquivSumPi (K := K)) (prodCentral (mapCentral e₁ (essentialize A))
          (∅ : Finset (ℙ K (Dual K (Fin (finrank K ↥(center A)) → K))))) := by
      rw [show e₁₂ = (e₁.prodCongr e₂).trans prodPiEquivSumPi from rfl,
        mapCentral_trans, mapCentral_prodCongr, mapCentral_empty]
    rwa [h2] at h1
  rw [isFreeCentral_iff_of_equiv e₁]
  exact isFreeCoord_of_prod_empty_essential
    ((isEssentialCentral_mapCentral_iff e₁ _).mpr (isEssentialCentral_essentialize A)) hfree_sum

/-- For any free central arrangement `A`, `exponents A` splits off `dim (center A)` zeros from
`exponents (essentialize A)`. -/
theorem exponents_eq_replicate_zero_add_essentialize {A : Finset (ℙ K (Dual K V))}
    (hA : IsFreeCentral A) :
    exponents A = Multiset.replicate (finrank K (center A)) 0 + exponents (essentialize A) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_essentialize A
  rw [← exponents_mapCentral e A, he,
    exponents_prodCentral ((isFreeCentral_essentialize_iff A).mpr hA) isFreeCentral_empty,
    exponents_empty, add_comm]

end ProductEssentializeCoordFree

/-! ### 6. Localization preserves freeness (over infinite fields) -/

section LocalizationHelpers
variable {K σ : Type*} [Field K]

private lemma exists_mem_avoid_hyperplanes [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    (U : Submodule K V) (S : Finset (ℙ K (Dual K V)))
    (hS : ∀ H ∈ S, ¬ (U ≤ hyperplane H)) : ∃ v ∈ U, ∀ H ∈ S, H.rep v ≠ 0 := by
  classical induction S using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert H S _ ih =>
    obtain ⟨v, hvU, hvS⟩ := ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)
    obtain ⟨w, hwU, hwH⟩ : ∃ w ∈ U, H.rep w ≠ 0 := by
      have hle := hS H (Finset.mem_insert_self H S)
      by_contra hall; push Not at hall
      exact hle fun x hx ↦ mem_hyperplane_iff_rep.mpr (hall x hx)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert H S).image fun J ↦ -J.rep v / J.rep w)
    refine ⟨v + t • w, U.add_mem hvU (U.smul_mem t hwU), fun J hJ hzero ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hzero
    by_cases hwJ : J.rep w = 0
    · rw [hwJ, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hJ with rfl | hJS
      · exact hwH hwJ
      · exact hvS J hJS hzero
    · exact ht (Finset.mem_image.mpr ⟨J, hJ, by field_simp [hwJ]; linear_combination -hzero⟩)

private noncomputable def shiftAlgEquiv (v : σ → K) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i ↦ X i + C (v i))
    (MvPolynomial.aeval fun i ↦ X i - C (v i))
    (MvPolynomial.algHom_ext fun i ↦ by simp) (MvPolynomial.algHom_ext fun i ↦ by simp)

private lemma shiftAlgEquiv_X (v : σ → K) (i : σ) : shiftAlgEquiv v (X i) = X i + C (v i) :=
  MvPolynomial.aeval_X _ i

private lemma shiftAlgEquiv_symm_X (v : σ → K) (i : σ) :
    (shiftAlgEquiv v).symm (X i) = X i - C (v i) := MvPolynomial.aeval_X _ i

private lemma shiftAlgEquiv_linearPoly [Fintype σ] (v : σ → K) (α : Dual K (σ → K)) :
    shiftAlgEquiv v (linearPoly α) = linearPoly α + C (α v) := by
  classical
  rw [linearPoly_def, map_sum]
  have h1 : ∑ i : σ, C (α (Pi.single i 1)) * (X i + C (v i)) =
      (∑ i : σ, C (α (Pi.single i 1)) * X i) + C (∑ i : σ, α (Pi.single i 1) * v i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, map_mul]
  have h2 : ∑ i : σ, α (Pi.single i 1) * v i = α v := by
    rw [← eval_linearPoly v α, linearPoly_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  calc ∑ i : σ, shiftAlgEquiv v (C (α (Pi.single i 1)) * X i) =
        ∑ i : σ, C (α (Pi.single i 1)) * (X i + C (v i)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
              MvPolynomial.algebraMap_eq, shiftAlgEquiv_X]
    _ = (∑ i : σ, C (α (Pi.single i 1)) * X i) + C (α v) := by rw [h1, h2]

private noncomputable def shiftDeriv (v : σ → K)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) where
  toLinearMap := ((shiftAlgEquiv v).toLinearMap.comp θ.toLinearMap).comp
    (shiftAlgEquiv v).symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change shiftAlgEquiv v (θ ((shiftAlgEquiv v).symm (a * b))) =
      a • shiftAlgEquiv v (θ ((shiftAlgEquiv v).symm b)) +
        b • shiftAlgEquiv v (θ ((shiftAlgEquiv v).symm a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private lemma shiftDeriv_X (v : σ → K) (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (i : σ) : shiftDeriv v θ (X i) = shiftAlgEquiv v (θ (X i)) := by
  change shiftAlgEquiv v (θ ((shiftAlgEquiv v).symm (X i))) = _
  rw [shiftAlgEquiv_symm_X, map_sub, MvPolynomial.derivation_C, sub_zero]

private lemma shiftDeriv_apply_eq (v : σ → K)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    shiftDeriv v θ (shiftAlgEquiv v p) = shiftAlgEquiv v (θ p) := by
  change shiftAlgEquiv v (θ ((shiftAlgEquiv v).symm (shiftAlgEquiv v p))) = _
  rw [AlgEquiv.symm_apply_apply]

private lemma exists_homog_generating_set [Fintype σ] (A : Finset (ℙ K (Dual K (σ → K)))) :
    ∃ (m : ℕ) (η : Fin m → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : Fin m → ℕ),
      (∀ j, η j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (η j) (d j)) ∧
        Submodule.span (MvPolynomial σ K) (Set.range η) = logDerSubmodule A := by
  classical
  have : IsNoetherian (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :=
    isNoetherian_of_linearEquiv derivEquivFun.symm
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (logDerSubmodule A)
  let pairs : Finset (Derivation K (MvPolynomial σ K) (MvPolynomial σ K) × ℕ) :=
    G.biUnion fun g ↦ (Finset.range (Finset.univ.sup (fun i ↦ (g (X i)).totalDegree) + 1)).image
      fun k ↦ (g, k)
  let eqv := pairs.equivFin
  have hfst : ∀ j : Fin pairs.card, (eqv.symm j).val.1 ∈ G := fun j ↦ by
    have hp := (eqv.symm j).property; rw [Finset.mem_biUnion] at hp
    obtain ⟨g, hgG, hgk⟩ := hp; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hgk
    simpa [← heq] using hgG
  refine ⟨pairs.card, fun j ↦ homogComponentDeriv (eqv.symm j).val.2 (eqv.symm j).val.1,
    fun j ↦ (eqv.symm j).val.2, fun j ↦
      ⟨homogComponentDeriv_mem_logDerSubmodule (hG ▸ Submodule.subset_span (hfst j)) _,
        isHomogeneousDeriv_homogComponentDeriv _ _⟩,
    le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact homogComponentDeriv_mem_logDerSubmodule (hG ▸ Submodule.subset_span (hfst j)) _))
      (by
        rw [← hG, Submodule.span_le]; intro g hg; rw [← sum_homogComponentDeriv_sup g]
        refine Submodule.sum_mem _ fun k hk ↦ Submodule.subset_span ?_
        have hmem : (g, k) ∈ pairs :=
          Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
        exact ⟨eqv ⟨(g, k), hmem⟩, by simp⟩)⟩

end LocalizationHelpers

section Localization
variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- **Localization preserves freeness** (coordinate form, over any infinite field `K`). -/
theorem IsFreeCoord.localize [Infinite K] {A : Finset (ℙ K (Dual K (σ → K)))}
    (hA : IsFreeCoord A) (U : Submodule K (σ → K)) :
    IsFreeCoord (HyperplaneArrangement.localize A U) := by
  classical
  set AU := HyperplaneArrangement.localize A U
  obtain ⟨θ, _, hθd, hdet⟩ := (isFreeCoord_def _).mp hA
  obtain ⟨v, hvU, hv_avoid⟩ := exists_mem_avoid_hyperplanes U (A \ AU) fun H hH ↦ by
    have h1 := Finset.mem_sdiff.mp hH; intro hle; exact h1.2 (mem_localize_iff.mpr ⟨h1.1, hle⟩)
  let θ' := fun j ↦ shiftDeriv v (θ j)
  have hθ'_mem : ∀ j : σ, θ' j ∈ logDerSubmodule AU := fun j ↦
    mem_logDerSubmodule_iff.mpr fun H hH ↦ by
      obtain ⟨hHA, hHU⟩ := mem_localize_iff.mp hH
      have hfix : shiftAlgEquiv v (linearPoly H.rep) = linearPoly H.rep := by
        rw [shiftAlgEquiv_linearPoly, mem_hyperplane_iff_rep.mp (hHU hvU),
          map_zero, add_zero]
      rw [← hfix, shiftDeriv_apply_eq]
      exact map_dvd (shiftAlgEquiv v) ((mem_logDerSubmodule_iff.mp (hθd j).1) H hHA)
  let u : MvPolynomial σ K := ∏ H ∈ A \ AU, (linearPoly H.rep + C (H.rep v))
  have hu_eval : MvPolynomial.eval (0 : σ → K) u ≠ 0 := by
    rw [map_prod]; refine Finset.prod_ne_zero_iff.mpr fun H hH ↦ by
      rw [map_add, eval_linearPoly, map_zero, zero_add, MvPolynomial.eval_C]; exact hv_avoid H hH
  have hshift_Q : shiftAlgEquiv v (definingPoly A) = definingPoly AU * u := by
    have hunion : A = AU ∪ (A \ AU) := (Finset.union_sdiff_of_subset (localize_subset A U)).symm
    rw [definingPoly_def, hunion, Finset.prod_union disjoint_sdiff_self_right, map_mul, map_prod,
      map_prod]; congr 1
    · rw [definingPoly_def]; refine Finset.prod_congr rfl fun H hH ↦ by
        rw [shiftAlgEquiv_linearPoly,
          mem_hyperplane_iff_rep.mp ((mem_localize_iff.mp hH).2 hvU),
          map_zero, add_zero]
    · exact Finset.prod_congr rfl fun H _ ↦ shiftAlgEquiv_linearPoly v H.rep
  have hdet'_assoc : Associated (saitoMatrix θ').det (definingPoly AU * u) := by
    have hmat : saitoMatrix θ' = (saitoMatrix θ).map (shiftAlgEquiv v).toRingHom :=
      Matrix.ext fun i j ↦ by simp [θ', saitoMatrix_apply, shiftDeriv_X]
    rw [hmat, ringHom_map_det_eq, show (shiftAlgEquiv v).toRingHom (saitoMatrix θ).det =
      shiftAlgEquiv v (saitoMatrix θ).det from rfl, ← hshift_Q]
    exact hdet.map (shiftAlgEquiv v).toMonoidHom
  let P : ℕ → Prop := fun m ↦
    ∃ (η : Fin m → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : Fin m → ℕ),
      (∀ i, η i ∈ logDerSubmodule AU ∧ IsHomogeneousDeriv (η i) (d i)) ∧
        Submodule.span (MvPolynomial σ K) (Set.range η) = logDerSubmodule AU
  have hexP : ∃ m, P m := exists_homog_generating_set AU
  let m := Nat.find hexP; obtain ⟨η, d, hηd, hspan⟩ := Nat.find_spec hexP
  have hm_le : m ≤ Fintype.card σ := by
    by_contra hgt; push Not at hgt
    choose a ha using fun j : σ ↦
      (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp (hspan.symm ▸ hθ'_mem j)
    choose b hb using fun i : Fin m ↦ cramer_smul_mem_span hθ'_mem hdet'_assoc (hηd i).1
    let B : Matrix σ (Fin m) K := Matrix.of fun j i ↦ MvPolynomial.eval 0 (b i j)
    have hker : ∃ v₀ : Fin m → K, v₀ ≠ 0 ∧ B.mulVec v₀ = 0 := by
      by_contra h
      have hinj : Function.Injective B.mulVecLin := LinearMap.ker_eq_bot.mp (by
        ext x; simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
        exact ⟨fun hx ↦ by_contra fun hne ↦ h ⟨x, hne, hx⟩, fun hx ↦ by simp [hx]⟩)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v₀ i₀ ≠ 0 := Function.ne_iff.mp hv₀_ne
    let r : Fin m → MvPolynomial σ K := fun k ↦ ∑ i : Fin m, C (v₀ i) * ∑ j : σ, b i j * a j k
    have hcomb : ∑ i : Fin m, (C (v₀ i) * u) • η i = ∑ k : Fin m, r k • η k := calc
      ∑ i : Fin m, (C (v₀ i) * u) • η i = ∑ i : Fin m, C (v₀ i) • (u • η i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_smul ..
      _ = ∑ i : Fin m, ∑ j : σ, ∑ k : Fin m, (C (v₀ i) * (b i j * a j k)) • η k :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← hb i, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← ha j, Finset.smul_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, smul_smul, mul_assoc]
      _ = ∑ i : Fin m, ∑ k : Fin m, (C (v₀ i) * ∑ j : σ, b i j * a j k) • η k :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_smul]
      _ = ∑ k : Fin m, r k • η k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_smul ..).symm
    let clhs : MvPolynomial σ K := C (v₀ i₀) * u - r i₀
    let N := Submodule.span (MvPolynomial σ K) (Set.range fun k : {k : Fin m // k ≠ i₀} ↦ η k.val)
    have hN_mem : clhs • η i₀ ∈ N := by
      have h1 : (C (v₀ i₀) * u) • η i₀ + ∑ i ∈ Finset.univ.erase i₀, (C (v₀ i) * u) • η i =
          ∑ i : Fin m, (C (v₀ i) * u) • η i :=
        Finset.add_sum_erase Finset.univ (fun i ↦ (C (v₀ i) * u) • η i) (Finset.mem_univ i₀)
      have h2 : r i₀ • η i₀ + ∑ k ∈ Finset.univ.erase i₀, r k • η k = ∑ k : Fin m, r k • η k :=
        Finset.add_sum_erase Finset.univ (fun k ↦ r k • η k) (Finset.mem_univ i₀)
      have hsum : (C (v₀ i₀) * u) • η i₀ + ∑ i ∈ Finset.univ.erase i₀, (C (v₀ i) * u) • η i =
          r i₀ • η i₀ + ∑ k ∈ Finset.univ.erase i₀, r k • η k := by rw [h1, h2, hcomb]
      have heq : clhs • η i₀ = ∑ k ∈ Finset.univ.erase i₀, (r k - C (v₀ k) * u) • η k := by
        simp only [clhs, sub_smul, Finset.sum_sub_distrib]
        exact eq_sub_of_add_eq (by
          have := congrArg (fun z ↦ z - r i₀ • η i₀) hsum; simpa [add_sub_right_comm] using this)
      rw [heq]; exact Submodule.sum_mem N fun k hk ↦
        Submodule.smul_mem N _ (Submodule.subset_span ⟨⟨k, Finset.ne_of_mem_erase hk⟩, rfl⟩)
    have hri0 : MvPolynomial.eval (0 : σ → K) (r i₀) = 0 := by
      simp only [r, map_sum, map_mul, MvPolynomial.eval_C]
      have hrew : ∑ i : Fin m, v₀ i * ∑ j : σ, MvPolynomial.eval 0 (b i j) *
          MvPolynomial.eval 0 (a j i₀) =
          ∑ j : σ, (B.mulVec v₀ j) * MvPolynomial.eval 0 (a j i₀) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [B]; ring
      rw [hrew]; simp [hv₀_ker]
    have hclhs_ne : MvPolynomial.eval (0 : σ → K) clhs ≠ 0 := by
      simp only [clhs, map_sub, map_mul, MvPolynomial.eval_C, hri0, sub_zero]
      exact mul_ne_zero hi₀ hu_eval
    have hη_in_N : η i₀ ∈ N := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp hN_mem
      have hd := congrArg (homogComponentDeriv (d i₀)) hc
      rw [homogComponentDeriv_smul_self clhs (hηd i₀).2, homogComponentDeriv_sum] at hd
      have hmem : (C (MvPolynomial.eval (0 : σ → K) clhs) : MvPolynomial σ K) • η i₀ ∈ N := by
        rw [← hd]; refine Submodule.sum_mem N fun k _ ↦ ?_
        rw [homogComponentDeriv_smul_of_isHomogeneousDeriv (d i₀) (c k) (hηd k.val).2]
        split_ifs
        · exact Submodule.smul_mem N _ (Submodule.subset_span ⟨k, rfl⟩)
        · exact N.zero_mem
      have hsc := Submodule.smul_mem N (C (MvPolynomial.eval (0 : σ → K) clhs)⁻¹) hmem
      rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hclhs_ne, map_one, one_smul] at hsc
    have hN_eq : N = logDerSubmodule AU := le_antisymm
      (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (hηd k.val).1))
      (by rw [← hspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩
          by_cases hi : i = i₀
          · exact hi ▸ hη_in_N
          · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    let e_lt : Fin (m - 1) ≃ {k : Fin m // k ≠ i₀} := Fintype.equivOfCardEq (by
      simp [Fintype.card_subtype_compl, Fintype.card_fin])
    exact Nat.find_min hexP (show m - 1 < m by omega)
      ⟨fun j ↦ η (e_lt j).val, fun j ↦ d (e_lt j).val, fun j ↦ hηd (e_lt j).val, by
        rw [← hN_eq]; congr 1; ext ξ
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨e_lt j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e_lt.symm k, by simpa using hk⟩⟩⟩
  have hle_m : Fintype.card σ ≤ m := by
    obtain ⟨w, _, hw_avoid⟩ := exists_mem_avoid_hyperplanes (⊤ : Submodule K (σ → K)) AU
      fun H _ htop ↦ by
        have h1 := finrank_quotient_hyperplane H; rw [top_unique htop] at h1
        have : Subsingleton ((σ → K) ⧸ (⊤ : Submodule K (σ → K))) :=
          ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
        rw [Module.finrank_zero_of_subsingleton] at h1; omega
    have hQw : MvPolynomial.eval w (definingPoly AU) ≠ 0 := by
      rw [definingPoly_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun H hH ↦ by rw [eval_linearPoly]; exact hw_avoid H hH
    choose Pmat hPmat using fun k : σ ↦
      (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp
        (hspan.symm ▸ definingPoly_smul_pderiv_mem AU k)
    let E : Matrix σ (Fin m) K := Matrix.of fun l i ↦ MvPolynomial.eval w (η i (X l))
    let P₀ : Matrix (Fin m) σ K := Matrix.of fun i k ↦ MvPolynomial.eval w (Pmat k i)
    have hEP : E * P₀ = (MvPolynomial.eval w (definingPoly AU)) • (1 : Matrix σ σ K) :=
      Matrix.ext fun l k ↦ by
        have hk := congrArg (fun D ↦ MvPolynomial.eval w (D (X l))) (hPmat k)
        rw [deriv_sum_apply, map_sum] at hk
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        calc ∑ i : Fin m, E l i * P₀ i k =
              ∑ i : Fin m, MvPolynomial.eval w (Pmat k i) * MvPolynomial.eval w (η i (X l)) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [E, P₀, mul_comm]
          _ = MvPolynomial.eval w ((definingPoly AU • pderiv k) (X l)) := by
            simpa [map_mul] using hk
          _ = MvPolynomial.eval w (definingPoly AU) * if l = k then 1 else 0 := by
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.pderiv_X]
            by_cases hlk : l = k <;> simp [hlk]
    have hsurj : Function.Surjective E.mulVecLin := fun y ↦
      ⟨(MvPolynomial.eval w (definingPoly AU))⁻¹ • P₀.mulVec y, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hEP,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hQw, one_smul]⟩
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective hsurj
  let eqv : σ ≃ Fin m := Fintype.equivOfCardEq (by simp [le_antisymm hm_le hle_m])
  have hspan' : Submodule.span (MvPolynomial σ K) (Set.range fun j ↦ η (eqv j)) =
      logDerSubmodule AU := by
    rw [← hspan]; congr 1; ext ξ
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨eqv j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨eqv.symm i, by simpa using hi⟩⟩
  exact (isFreeCoord_def _).mpr ⟨fun j ↦ η (eqv j), fun j ↦ d (eqv j), fun j ↦ hηd (eqv j),
    associated_det_saitoMatrix_of_span hspan'⟩

/-- **Localization preserves freeness** (coordinate-free form, over any infinite field `K`). -/
theorem IsFreeCentral.localize [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A)
    (U : Submodule K V) : IsFreeCentral (HyperplaneArrangement.localize A U) := by
  let e := (Module.finBasis K V).equivFun
  rw [isFreeCentral_iff_of_equiv e, ← localize_mapCentral e A U]
  exact ((isFreeCentral_iff_of_equiv e A).mp hA).localize (U.map e.toLinearMap)

end Localization

/-! ### 7. Low-rank freeness and positive/negative witnesses -/

section LowRank
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma singleton_saito_aux (H : ℙ K (Dual K V)) :
    let hfin : finrank K (V ⧸ center ({H} : Finset _)) = 1 := by
      rw [center_singleton]; exact finrank_quotient_hyperplane H
    let e := (Module.finBasisOfFinrankEq K _ hfin).equivFun
    Associated (saitoMatrix fun _ : Fin 1 ↦ eulerDeriv K (Fin 1)).det
      (definingPoly (mapCentral e (essentialize ({H} : Finset _)))) := by
  intro hfin e
  rw [associated_det_saitoMatrix_iff_of_homogeneous (fun _ ↦ eulerDeriv_mem_logDerSubmodule _)
    (fun _ ↦ isHomogeneousDeriv_eulerDeriv)]
  have hdt : (saitoMatrix fun _ : Fin 1 ↦ eulerDeriv K (Fin 1)).det = X 0 := by
    simp [Matrix.det_unique, saitoMatrix_apply]
  exact ⟨hdt ▸ MvPolynomial.X_ne_zero 0, by simp⟩

variable [Module.Finite K V]

/-- Every singleton central arrangement `{H}` is free. -/
theorem isFreeCentral_singleton (H : ℙ K (Dual K V)) : IsFreeCentral ({H} : Finset _) := by
  have hfin : finrank K (V ⧸ center ({H} : Finset _)) = 1 := by
    rw [center_singleton]; exact finrank_quotient_hyperplane H
  rw [← isFreeCentral_essentialize_iff,
    isFreeCentral_iff_of_equiv (Module.finBasisOfFinrankEq K _ hfin).equivFun]
  exact (isFreeCoord_def _).mpr ⟨fun _ ↦ eulerDeriv K (Fin 1), fun _ ↦ 1,
    fun _ ↦ ⟨eulerDeriv_mem_logDerSubmodule _, isHomogeneousDeriv_eulerDeriv⟩,
    singleton_saito_aux H⟩

/-- A singleton arrangement `{H}` has exponents `replicate (finrank K V - 1) 0 + {1}`. -/
theorem exponents_singleton (H : ℙ K (Dual K V)) :
    exponents ({H} : Finset _) = Multiset.replicate (finrank K V - 1) 0 + {1} := by
  have hrk : finrank K (center ({H} : Finset _)) = finrank K V - 1 := by
    have hadd := rank_add_finrank_center ({H} : Finset (ℙ K (Dual K V)))
    rw [rank_singleton] at hadd; omega
  rw [exponents_eq_replicate_zero_add_essentialize (isFreeCentral_singleton H), hrk]; congr 1
  have hfin : finrank K (V ⧸ center ({H} : Finset _)) = 1 := by
    rw [center_singleton]; exact finrank_quotient_hyperplane H
  rw [exponents_eq_of_saitoBasis (Module.finBasisOfFinrankEq K _ hfin).equivFun
    (fun _ ↦ ⟨eulerDeriv_mem_logDerSubmodule _, isHomogeneousDeriv_eulerDeriv⟩)
    (singleton_saito_aux H)]; rfl

/-- Every central arrangement of rank `≤ 1` is free (`∅` or singleton). -/
theorem isFreeCentral_of_rank_le_one {A : Finset (ℙ K (Dual K V))} (hrk : rank A ≤ 1) :
    IsFreeCentral A := by
  by_cases hne : A.Nonempty
  · obtain ⟨H, hH⟩ := hne
    have hEq : A = {H} := by
      ext J; simp only [Finset.mem_singleton]; refine ⟨fun hJ ↦ ?_, fun h ↦ h ▸ hH⟩
      have hsub : center A ≤ hyperplane H := center_le_hyperplane hH
      have hge : 1 ≤ rank A := by
        simpa [rank_singleton] using rank_mono (Finset.singleton_subset_iff.mpr hH)
      have hfin_eq : finrank K (V ⧸ center A) = finrank K (V ⧸ hyperplane H) := by
        rw [← rank_def, le_antisymm hrk hge, finrank_quotient_hyperplane H]
      have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr
        (Submodule.factor_surjective hsub)
      have hcH : center A = hyperplane H := le_antisymm hsub fun v hv ↦
        (Submodule.Quotient.mk_eq_zero _).mp (hinj (by
          simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv))
      have hHJ : hyperplane H ≤ hyperplane J := hcH ▸ center_le_hyperplane hJ
      have hinj2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_quotient_hyperplane H).trans (finrank_quotient_hyperplane J).symm)).mpr
        (Submodule.factor_surjective hHJ)
      exact hyperplane_injective (le_antisymm hHJ fun v hv ↦
        (Submodule.Quotient.mk_eq_zero _).mp (hinj2 (by
          simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv))).symm
    rw [hEq]; exact isFreeCentral_singleton H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact isFreeCentral_empty

private lemma rank2_basis_aux (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))}
    (hne : A.Nonempty) : IsFreeCentral A ∧ exponents A = {1, A.card - 1} := by
  classical
  obtain ⟨H₀, hH₀⟩ := hne
  let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  set H₁ := mapDual e₀ H₀
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H₁.rep_ne_zero
  let e₁ := shearToCoordEquiv H₁.rep i₀ hi₀
  let e₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 0)
  let e := (e₀.trans e₁).trans e₂; set B := mapCentral e A; set H := mapDual e H₀
  have hHB : H ∈ B := (mem_mapCentral_iff_exists e).mpr ⟨H₀, hH₀, rfl⟩
  have hH_plane : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
    ext w
    rw [show H = mapDual e₂ (mapDual e₁ H₁) by simp [H, H₁, e, mapDual_trans],
      hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
      mem_hyperplane_iff_rep, LinearMap.mem_ker, LinearMap.proj_apply]
    have hd := LinearMap.congr_fun (shearToCoordEquiv_dual H₁.rep i₀ hi₀) (e₂.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
    rw [show H₁.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from hd]; simp [e₂]
  set R := definingPoly (B.erase H)
  let θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun j ↦ if j = 0 then eulerDeriv K (Fin 2) else R • pderiv (1 : Fin 2)
  let d : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else B.card - 1
  have hθ_mem : ∀ j : Fin 2, θ j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θ j) (d j) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; exact ⟨eulerDeriv_mem_logDerSubmodule B, isHomogeneousDeriv_eulerDeriv⟩
    · refine ⟨mem_logDerSubmodule_iff.mpr fun J hJ ↦ ?_, isHomogeneousDeriv_iff.mpr fun i ↦ ?_⟩
      · simp only [θ, hj, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hJH : J = H
        · subst hJH
          have hv : (Pi.single (1 : Fin 2) (1 : K)) ∈ hyperplane H := by
            rw [hH_plane, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_of_ne (by decide)]
          rw [pderiv_linearPoly, mem_hyperplane_iff_rep.mp hv, map_zero, mul_zero]
          exact dvd_zero _
        · rw [show R = ∏ L ∈ B.erase H, linearPoly L.rep from definingPoly_def _]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hJH, hJ⟩)) _
      · simp only [θ, d, hj, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X]
        have hR_hom : R.IsHomogeneous (B.card - 1) := by
          simpa [R, Finset.card_erase_of_mem hHB] using isHomogeneous_definingPoly (B.erase H)
        fin_cases i
        · simpa [Pi.single_eq_of_ne] using MvPolynomial.isHomogeneous_zero (Fin 2) K (B.card - 1)
        · simpa [Pi.single_eq_same] using hR_hom
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have h0 : saitoMatrix θ 0 0 = X 0 := by simp [θ, saitoMatrix_apply]
    have h01 : saitoMatrix θ 0 1 = 0 := by simp [θ, saitoMatrix_apply, MvPolynomial.pderiv_X]
    have h11 : saitoMatrix θ 1 1 = R := by simp [θ, saitoMatrix_apply, MvPolynomial.pderiv_X]
    rw [h0, h01, h11, zero_mul, sub_zero]
    exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (definingPoly_ne_zero (B.erase H))
  have hsum : ∑ j : Fin 2, d j = B.card := by
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨H, hHB⟩; simp [d, Fin.sum_univ_two]; omega
  have hdet := (associated_det_saitoMatrix_iff_of_homogeneous
    (fun j ↦ (hθ_mem j).1) (fun j ↦ (hθ_mem j).2)).mpr ⟨hdet_ne, hsum⟩
  refine ⟨(isFreeCentral_iff_of_equiv e A).mpr ((isFreeCoord_def _).mpr ⟨θ, d, hθ_mem, hdet⟩), ?_⟩
  rw [exponents_eq_of_saitoBasis e hθ_mem hdet]
  have hu : (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} := by decide
  rw [hu]; simp [d, show B.card = A.card from card_mapCentral e A]

/-- Over **every** field `K`, every central arrangement in a `2`-dimensional space is free. -/
theorem isFreeCentral_of_finrank_eq_two (hdim : finrank K V = 2)
    (A : Finset (ℙ K (Dual K V))) : IsFreeCentral A := by
  by_cases hne : A.Nonempty
  · exact (rank2_basis_aux hdim hne).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact isFreeCentral_empty

/-- Any nonempty central arrangement in a `2`-dimensional space has exponents `{1, A.card - 1}`. -/
theorem exponents_of_finrank_eq_two (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))}
    (hne : A.Nonempty) : exponents A = {1, A.card - 1} := (rank2_basis_aux hdim hne).2

/-- Every central arrangement of rank `≤ 2` is free over **every** field `K`. -/
theorem isFreeCentral_of_rank_le_two {A : Finset (ℙ K (Dual K V))} (hrk : rank A ≤ 2) :
    IsFreeCentral A := by
  by_cases h2 : rank A = 2
  · rw [← isFreeCentral_essentialize_iff]
    exact isFreeCentral_of_finrank_eq_two (by simpa [rank_def] using h2) (essentialize A)
  · exact isFreeCentral_of_rank_le_one (by omega)

end LowRank

section Witnesses
variable (K : Type*) [Field K]

/-- Positive witness: `coordPlanesCentral K` in `Fin 2 → K` is free with exponents `{1, 1}`. -/
theorem isFreeCentral_coordPlanesCentral : IsFreeCentral (coordPlanesCentral K) :=
  isFreeCentral_of_finrank_eq_two (by simp) (coordPlanesCentral K)

theorem exponents_coordPlanesCentral : exponents (coordPlanesCentral K) = {1, 1} := by
  have hne : (coordPlanesCentral K).Nonempty :=
    Finset.card_pos.mp (by rw [coordPlanesCentral_card]; omega)
  rw [exponents_of_finrank_eq_two (by simp) hne, coordPlanesCentral_card]

private lemma proj3_ne_zero (i : Fin 3) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) i : Dual K (Fin 3 → K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single i (1 : K)); simp at this

private def sumForm3 : Dual K (Fin 3 → K) :=
  LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) (0 : Fin 3) +
    LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) (1 : Fin 3) +
    LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) (2 : Fin 3)

private lemma sumForm3_apply (x : Fin 3 → K) : sumForm3 K x = x 0 + x 1 + x 2 := by simp [sumForm3]

private lemma sumForm3_ne_zero : sumForm3 K ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single (0 : Fin 3) (1 : K))
  rw [sumForm3_apply] at this; simp at this

/-- Four generic hyperplanes `{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in `Fin 3 → K`. -/
noncomputable def genericFourPlanesCentral : Finset (ℙ K (Dual K (Fin 3 → K))) := by
  classical
  exact {Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 3)) (proj3_ne_zero K 0),
    Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 3)) (proj3_ne_zero K 1),
    Projectivization.mk K (LinearMap.proj (R := K) (2 : Fin 3)) (proj3_ne_zero K 2),
    Projectivization.mk K (sumForm3 K) (sumForm3_ne_zero K)}

theorem card_genericFourPlanesCentral : (genericFourPlanesCentral K).card = 4 := by
  classical
  let H : Fin 3 → ℙ K (Dual K (Fin 3 → K)) := fun i ↦
    Projectivization.mk K (LinearMap.proj (R := K) i) (proj3_ne_zero K i)
  let Hs := Projectivization.mk K (sumForm3 K) (sumForm3_ne_zero K)
  have hne_proj : ∀ i j : Fin 3, i ≠ j → H i ≠ H j := fun i j hij heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h0 := LinearMap.congr_fun hc (Pi.single i (1 : K))
    have h1 := LinearMap.congr_fun hc (Pi.single j (1 : K)); simp [hij.symm] at h0 h1
  have hne_sum : ∀ i : Fin 3, H i ≠ Hs := fun i heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have hev : ∀ k : Fin 3, c = if i = k then 1 else 0 := fun k ↦ by
      have hk := LinearMap.congr_fun hc (Pi.single k (1 : K))
      simp only [LinearMap.smul_apply, smul_eq_mul, sumForm3_apply, LinearMap.proj_apply] at hk
      fin_cases k <;> simpa [Pi.single_apply] using hk
    fin_cases i
    · have h0 := hev 0; have h1 := hev 1; simp_all
    · have h0 := hev 0; have h1 := hev 1; simp_all
    · have h0 := hev 0; have h2 := hev 2; simp_all
  change ({H 0, H 1, H 2, Hs} : Finset _).card = 4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hne_sum 2]
  · simp [hne_proj 1 2 (by decide), hne_sum 1]
  · simp [hne_proj 0 1 (by decide), hne_proj 0 2 (by decide), hne_sum 0]

/-- Negative witness (sharpness): over **every** field `K`, the four generic planes
`{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in `Fin 3 → K` are NOT free. -/
theorem not_isFreeCentral_genericFourPlanesCentral :
    ¬ IsFreeCentral (genericFourPlanesCentral K) := by
  classical intro hfree
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp ((isFreeCentral_coord_iff _).mp hfree)
  have hli := ((saito_criterion (fun j ↦ (hθd j).1)).mpr hdet).2
  have hsum := ((associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hθd j).1)
    (fun j ↦ (hθd j).2)).mp hdet).2
  rw [card_genericFourPlanesCentral] at hsum
  have hmem_proj : ∀ i j : Fin 3, (X i : MvPolynomial (Fin 3) K) ∣ θ j (X i) := fun i j ↦ by
    have hHi : Projectivization.mk K (LinearMap.proj (R := K) i) (proj3_ne_zero K i) ∈
        genericFourPlanesCentral K := by fin_cases i <;> simp [genericFourPlanesCentral]
    simpa [linearPoly_proj] using (dvd_deriv_linearPoly_iff_of_mk_eq (proj3_ne_zero K i) rfl
      (θ j)).mpr ((mem_logDerSubmodule_iff.mp (hθd j).1) _ hHi)
  have hd_pos : ∀ j : Fin 3, 1 ≤ d j := fun j ↦ by
    by_contra h0; have hd0 : d j = 0 := by omega
    refine hli.ne_zero j (deriv_ext_X fun i ↦ by
      by_contra hnz; obtain ⟨q, hq⟩ := hmem_proj i j
      have hq0 : q ≠ 0 := fun h ↦ hnz (by simp [hq, h])
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [(isHomogeneousDeriv_iff.mp (hd0 ▸ (hθd j).2) i).totalDegree hnz,
        MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) hq0,
        MvPolynomial.totalDegree_X] at htd; omega)
  have htwo : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ d j₁ = 1 ∧ d j₂ = 1 := by
    have := hd_pos 0; have := hd_pos 1; have := hd_pos 2; rw [Fin.sum_univ_three] at hsum
    by_cases a0 : d 0 = 1 <;> by_cases a1 : d 1 = 1 <;> by_cases a2 : d 2 = 1 <;>
      first | exact ⟨0, 1, by decide, a0, a1⟩ | exact ⟨0, 2, by decide, a0, a2⟩
            | exact ⟨1, 2, by decide, a1, a2⟩ | omega
  have hdeg1 : ∀ j : Fin 3, d j = 1 → ∃ c : K,
      θ j = (C c : MvPolynomial (Fin 3) K) • eulerDeriv K (Fin 3) := fun j hdj ↦ by
    have hcoord : ∀ i : Fin 3, ∃ a : K, θ j (X i) = C a * X i := fun i ↦ by
      obtain ⟨q, hq⟩ := hmem_proj i j
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq, hq0]⟩
      · have htd := congrArg MvPolynomial.totalDegree hq
        rw [(isHomogeneousDeriv_iff.mp (hdj ▸ (hθd j).2) i).totalDegree (by
          rw [hq]; exact mul_ne_zero (MvPolynomial.X_ne_zero i) hq0),
          MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) hq0,
          MvPolynomial.totalDegree_X] at htd
        have hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
        refine ⟨q.coeff 0, ?_⟩
        rw [hq, mul_comm]; exact congrArg (· * X i) hqC
    choose a ha using hcoord
    have hHs : Projectivization.mk K (sumForm3 K) (sumForm3_ne_zero K) ∈
        genericFourPlanesCentral K := by simp [genericFourPlanesCentral]
    have hds := (dvd_deriv_linearPoly_iff_of_mk_eq (sumForm3_ne_zero K) rfl (θ j)).mpr
      ((mem_logDerSubmodule_iff.mp (hθd j).1) _ hHs)
    have hlin : linearPoly (sumForm3 K) = X 0 + X 1 + X 2 := by
      simp [sumForm3, linearPoly_add, linearPoly_proj]
    rw [hlin, map_add, map_add, ha 0, ha 1, ha 2] at hds
    obtain ⟨q, hq⟩ := hds
    have hqC : ∃ c : K, q = C c := by
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq0]⟩
      · have hhom1 : (C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 :
            MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
          ((MvPolynomial.isHomogeneous_C_mul_X _ 0).add
            (MvPolynomial.isHomogeneous_C_mul_X _ 1)).add (MvPolynomial.isHomogeneous_C_mul_X _ 2)
        have hsum_ne : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) K) ≠ 0 := by
          rw [← hlin]; exact mt linearPoly_eq_zero_iff.mp (sumForm3_ne_zero K)
        have htd := congrArg MvPolynomial.totalDegree hq
        rw [hhom1.totalDegree (hq ▸ mul_ne_zero hsum_ne hq0),
          MvPolynomial.totalDegree_mul_of_isDomain hsum_ne hq0,
          ← hlin, totalDegree_linearPoly_of_ne_zero (sumForm3_ne_zero K)] at htd
        exact ⟨q.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    obtain ⟨c, rfl⟩ := hqC
    have heq_a : ∀ i : Fin 3, a i = c := fun i ↦ by
      have hv := congrArg (MvPolynomial.eval (Pi.single i (1 : K))) hq
      fin_cases i <;> simpa [Pi.single_apply] using hv
    exact ⟨c, deriv_ext_X fun i ↦ by
      rw [ha i, heq_a i, smul_apply, smul_eq_mul, eulerDeriv_X]⟩
  obtain ⟨j₁, j₂, hne, hd1, hd2⟩ := htwo
  obtain ⟨c₁, hc₁⟩ := hdeg1 j₁ hd1; obtain ⟨c₂, hc₂⟩ := hdeg1 j₂ hd2
  have hc₁0 : c₁ ≠ 0 := fun h ↦ hli.ne_zero j₁ (by simp [hc₁, h])
  let coeff : Fin 3 → MvPolynomial (Fin 3) K :=
    fun j ↦ if j = j₁ then C c₂ else if j = j₂ then -C c₁ else 0
  have hdep : ∑ j : Fin 3, coeff j • θ j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase j₁).erase j₂, coeff x • θ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [coeff, Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)]
    rw [hrest, add_zero]
    simp [coeff, hne.symm, hc₁, hc₂, smul_smul, mul_comm]
  have := Fintype.linearIndependent_iff.mp hli coeff hdep j₂
  simp only [coeff, hne.symm, ↓reduceIte, neg_eq_zero, map_eq_zero] at this
  exact hc₁0 this

end Witnesses

end HyperplaneArrangement
