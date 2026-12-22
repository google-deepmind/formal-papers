/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Homology.ChainComplex

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Künneth Formula for Garland's Cover and Second Lie Homology

This module establishes the Künneth product decomposition for Garland's exterior-square cover
`LieAlgebra.GarlandCover R (H × K)` and second Lie algebra homology
`LieAlgebra.SecondHomology R (H × K)` of a binary product of Lie algebras over an arbitrary
commutative ring `R`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LieAlgebra.GarlandCover.prodEquiv`: canonical `R`-linear equivalence
  `GarlandCover R (H × K) ≃ₗ[R] GarlandCover R H × GarlandCover R K ×
  (Abelianization R H ⊗[R] Abelianization R K)`.
* `LieAlgebra.SecondHomology.prodEquiv`: Künneth formula for second Lie algebra homology
  `SecondHomology R (H × K) ≃ₗ[R] SecondHomology R H × SecondHomology R K ×
  (Abelianization R H ⊗[R] Abelianization R K)`.

## Main results

* `LieAlgebra.GarlandCover.prodEquiv_pair`: evaluation of `GarlandCover.prodEquiv` on a generator
  `GarlandCover.pair R (H × K) v`.
* `LieAlgebra.GarlandCover.prodEquiv_symm_inl`, `LieAlgebra.GarlandCover.prodEquiv_symm_inr`,
  `LieAlgebra.GarlandCover.prodEquiv_symm_tmul`: action of `(GarlandCover.prodEquiv R H K).symm`
  on the two factor summands and on pure tensors `Abelianization.mk h ⊗ₜ Abelianization.mk k`.
* `LieAlgebra.GarlandCover.projLinear_comp_prodEquiv`,
  `LieAlgebra.GarlandCover.projLinear_eq_prodEquiv`,
  `LieAlgebra.GarlandCover.projLinear_prodEquiv_symm`: compatibility of `GarlandCover.prodEquiv`
  with the canonical projection `GarlandCover.projLinear`.
* `LieAlgebra.SecondHomology.coe_prodEquiv_fst`, `LieAlgebra.SecondHomology.coe_prodEquiv_snd_fst`,
  `LieAlgebra.SecondHomology.prodEquiv_snd_snd`, `LieAlgebra.SecondHomology.coe_prodEquiv_symm`:
  component and inverse coercions relating `SecondHomology.prodEquiv` to
  `GarlandCover.prodEquiv`.

## References

* P. Batten, K. Moneyhun, and E. Stitzinger, *On characterizing nilpotent Lie algebras by their
  multipliers*, Communications in Algebra (1996), `doi:10.1080/00927879608825817`.
* G. J. Ellis, *A non-abelian tensor product of Lie algebras*, Glasgow Mathematical Journal (1991),
  `doi:10.1017/s0017089500008107`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).

## Tags

Lie algebra, Lie homology, Schur multiplier, Garland cover, Künneth formula
-/

public section

open TensorProduct

namespace LieAlgebra

section Kunneth

variable (R : Type*) [CommRing R]

section ProdExterior

variable (H : Type*) [AddCommGroup H] [Module R H]
  (K : Type*) [AddCommGroup K] [Module R K]

private noncomputable def mixAlt : (H × K) [⋀^Fin 2]→ₗ[R] (H ⊗[R] K) where
  toFun v := (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2
  map_update_add' v i a b := by
    simp only [Function.update_apply]; fin_cases i <;> simp [add_tmul, tmul_add] <;> abel
  map_update_smul' v i r a := by
    simp only [Function.update_apply]; fin_cases i <;> simp [smul_tmul, tmul_smul, smul_sub]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv, sub_self]
    · dsimp at hv; rw [hv, sub_self]
    · exact absurd rfl hij

private noncomputable def mixMap : ⋀[R]^2 (H × K) →ₗ[R] (H ⊗[R] K) :=
  exteriorPower.alternatingMapLinearEquiv (mixAlt R H K)

@[simp]
private theorem mixMap_ιMulti (v : Fin 2 → H × K) :
    mixMap R H K (exteriorPower.ιMulti R 2 v) =
      (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2 := by
  simp [mixMap, mixAlt]

private noncomputable def mixInj : (H ⊗[R] K) →ₗ[R] ⋀[R]^2 (H × K) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun h k ↦ exteriorPower.ιMulti R 2 ![(h, 0), (0, k)])
    (fun h₁ h₂ k ↦ by
      rw [show ![(h₁ + h₂, (0 : K)), (0, k)] = ![(h₁, 0) + (h₂, 0), (0, k)] from by
        funext i; fin_cases i <;> simp, exteriorPower.ιMulti_two_add_left])
    (fun r h k ↦ by
      rw [show (r • h, (0 : K)) = r • (h, 0) from by simp,
        exteriorPower.ιMulti_two_smul_left])
    (fun h k₁ k₂ ↦ by
      rw [show ((0 : H), k₁ + k₂) = (0, k₁) + (0, k₂) from by simp,
        exteriorPower.ιMulti_two_add_right])
    (fun r h k ↦ by
      rw [show ((0 : H), r • k) = r • (0, k) from by simp,
        exteriorPower.ιMulti_two_smul_right])

@[simp]
private theorem mixInj_tmul (h : H) (k : K) :
    mixInj R H K (h ⊗ₜ[R] k) = exteriorPower.ιMulti R 2 ![(h, 0), (0, k)] := by simp [mixInj]

private noncomputable def exteriorSquareProdFwd :
    ⋀[R]^2 (H × K) →ₗ[R] ⋀[R]^2 H × ⋀[R]^2 K × (H ⊗[R] K) :=
  (exteriorPower.map 2 (LinearMap.fst R H K)).prod
    ((exteriorPower.map 2 (LinearMap.snd R H K)).prod (mixMap R H K))

private noncomputable def exteriorSquareProdBwd :
    ⋀[R]^2 H × ⋀[R]^2 K × (H ⊗[R] K) →ₗ[R] ⋀[R]^2 (H × K) :=
  (exteriorPower.map 2 (LinearMap.inl R H K)).comp (LinearMap.fst _ _ _) +
    ((exteriorPower.map 2 (LinearMap.inr R H K)).comp (LinearMap.fst _ _ _)).comp
      (LinearMap.snd _ _ _) +
    (mixInj R H K).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

private theorem exteriorSquareProdFwd_inl (u : ⋀[R]^2 H) :
    exteriorSquareProdFwd R H K (exteriorPower.map 2 (LinearMap.inl R H K) u) =
      (u, 0, 0) := by
  have h1 : (exteriorPower.map 2 (LinearMap.fst R H K)).comp
      (exteriorPower.map 2 (LinearMap.inl R H K)) = LinearMap.id := by
    rw [← exteriorPower.map_comp, LinearMap.fst_comp_inl, exteriorPower.map_id]
  have h2 : (exteriorPower.map 2 (LinearMap.snd R H K)).comp
      (exteriorPower.map 2 (LinearMap.inl R H K)) = 0 :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, LinearMap.zero_compAlternatingMap, zero_apply]
      exact (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl
  have h3 : (mixMap R H K).comp (exteriorPower.map 2 (LinearMap.inl R H K)) = 0 :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by simp
  exact Prod.ext (LinearMap.congr_fun h1 u)
    (Prod.ext (LinearMap.congr_fun h2 u) (LinearMap.congr_fun h3 u))

private theorem exteriorSquareProdFwd_inr (v : ⋀[R]^2 K) :
    exteriorSquareProdFwd R H K (exteriorPower.map 2 (LinearMap.inr R H K) v) =
      (0, v, 0) := by
  have h1 : (exteriorPower.map 2 (LinearMap.fst R H K)).comp
      (exteriorPower.map 2 (LinearMap.inr R H K)) = 0 :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, LinearMap.zero_compAlternatingMap, zero_apply]
      exact (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl
  have h2 : (exteriorPower.map 2 (LinearMap.snd R H K)).comp
      (exteriorPower.map 2 (LinearMap.inr R H K)) = LinearMap.id := by
    rw [← exteriorPower.map_comp, LinearMap.snd_comp_inr, exteriorPower.map_id]
  have h3 : (mixMap R H K).comp (exteriorPower.map 2 (LinearMap.inr R H K)) = 0 :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by simp
  exact Prod.ext (LinearMap.congr_fun h1 v)
    (Prod.ext (LinearMap.congr_fun h2 v) (LinearMap.congr_fun h3 v))

private theorem exteriorSquareProdFwd_mixInj (t : H ⊗[R] K) :
    exteriorSquareProdFwd R H K (mixInj R H K t) = (0, 0, t) := by
  have h1 : (exteriorPower.map 2 (LinearMap.fst R H K)).comp (mixInj R H K) = 0 :=
    TensorProduct.ext' fun h k ↦ by
      simp only [LinearMap.comp_apply, mixInj_tmul, exteriorPower.map_apply_ιMulti,
        LinearMap.zero_apply]
      rw [show LinearMap.fst R H K ∘ ![(h, (0 : K)), (0, k)] = ![h, 0] from by
        funext i; fin_cases i <;> rfl]
      exact (exteriorPower.ιMulti R 2).map_coord_zero 1 rfl
  have h2 : (exteriorPower.map 2 (LinearMap.snd R H K)).comp (mixInj R H K) = 0 :=
    TensorProduct.ext' fun h k ↦ by
      simp only [LinearMap.comp_apply, mixInj_tmul, exteriorPower.map_apply_ιMulti,
        LinearMap.zero_apply]
      rw [show LinearMap.snd R H K ∘ ![(h, (0 : K)), (0, k)] = ![0, k] from by
        funext i; fin_cases i <;> rfl]
      exact (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl
  have h3 : (mixMap R H K).comp (mixInj R H K) = LinearMap.id :=
    TensorProduct.ext' fun h k ↦ by simp
  exact Prod.ext (LinearMap.congr_fun h1 t)
    (Prod.ext (LinearMap.congr_fun h2 t) (LinearMap.congr_fun h3 t))

private noncomputable def exteriorSquareProdSplitEquiv :
    ⋀[R]^2 (H × K) ≃ₗ[R] ⋀[R]^2 H × ⋀[R]^2 K × (H ⊗[R] K) := by
  refine LinearEquiv.ofLinearMap
    (exteriorSquareProdFwd R H K) (exteriorSquareProdBwd R H K) ?_ ?_
  · refine LinearMap.ext fun ⟨u, v, t⟩ ↦ ?_
    change exteriorSquareProdFwd R H K (exteriorPower.map 2 (LinearMap.inl R H K) u +
      exteriorPower.map 2 (LinearMap.inr R H K) v + mixInj R H K t) = (u, v, t)
    rw [map_add, map_add, exteriorSquareProdFwd_inl, exteriorSquareProdFwd_inr,
      exteriorSquareProdFwd_mixInj]
    ext <;> simp
  · refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    change exteriorPower.map 2 (LinearMap.inl R H K)
          (exteriorPower.map 2 (LinearMap.fst R H K)
            (exteriorPower.ιMulti R 2 ![v 0, v 1])) +
        exteriorPower.map 2 (LinearMap.inr R H K)
          (exteriorPower.map 2 (LinearMap.snd R H K)
            (exteriorPower.ιMulti R 2 ![v 0, v 1])) +
        mixInj R H K (mixMap R H K (exteriorPower.ιMulti R 2 ![v 0, v 1])) =
      exteriorPower.ιMulti R 2 ![v 0, v 1]
    simp only [exteriorPower.map_apply_ιMulti, mixMap_ιMulti, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, mixInj_tmul]
    rw [show LinearMap.inl R H K ∘ (LinearMap.fst R H K ∘ ![v 0, v 1]) =
        ![((v 0).1, (0 : K)), ((v 1).1, 0)] from by funext i; fin_cases i <;> rfl,
      show LinearMap.inr R H K ∘ (LinearMap.snd R H K ∘ ![v 0, v 1]) =
        ![((0 : H), (v 0).2), (0, (v 1).2)] from by funext i; fin_cases i <;> rfl,
      show exteriorPower.ιMulti R 2 ![((v 1).1, (0 : K)), (0, (v 0).2)] =
        -exteriorPower.ιMulti R 2 ![((0 : H), (v 0).2), ((v 1).1, 0)] from by
        rw [show ![((v 1).1, (0 : K)), (0, (v 0).2)] =
            ![((0 : H), (v 0).2), ((v 1).1, 0)] ∘ Equiv.swap 0 1 from by
          funext i; fin_cases i <;> rfl, AlternatingMap.map_swap _ _ (by decide)],
      sub_neg_eq_add]
    have hsplit : ![v 0, v 1] =
        ![((v 0).1, (0 : K)) + (0, (v 0).2), ((v 1).1, 0) + (0, (v 1).2)] := by
      funext i; fin_cases i <;> simp
    conv_rhs =>
      rw [hsplit, exteriorPower.ιMulti_two_add_right, exteriorPower.ιMulti_two_add_left,
        exteriorPower.ιMulti_two_add_left]
    abel

end ProdExterior

section KunnethEquiv

private theorem projLinear_eq_zero_iff_mem_secondHomology {L : Type*} [LieRing L]
    [LieAlgebra R L] (u : GarlandCover R L) :
    GarlandCover.projLinear R L u = 0 ↔ u ∈ SecondHomology R L := by
  rw [← GarlandCover.proj_apply, LieHom.mem_ker]

variable (H : Type*) [LieRing H] [LieAlgebra R H]
  (K : Type*) [LieRing K] [LieAlgebra R K]

private noncomputable def mixedJacobiSubmodule : Submodule R (H ⊗[R] K) :=
  LinearMap.range ((derivedSeries R H 1).toSubmodule.subtype.rTensor K) ⊔
    LinearMap.range ((derivedSeries R K 1).toSubmodule.subtype.lTensor H)

private theorem lie_mem_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra R L] (x y : L) :
    ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private theorem ιMulti_two_prod_zero_left {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (x : A × B) :
    exteriorPower.ιMulti R 2 ![((0 : A), (0 : B)), x] = 0 :=
  (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl

private theorem mixInj_tmul_left_mem {d : H} (hd : d ∈ derivedSeries R H 1) (k : K) :
    mixInj R H K (d ⊗ₜ[R] k) ∈ jacobiSubmodule R (H × K) := by
  have hd' : d ∈ Submodule.span R {x : H | ∃ h₁ h₂ : H, ⁅h₁, h₂⁆ = x} := by
    rw [← coe_derivedSeries_one_eq]; exact hd
  clear hd
  induction hd' using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨h₁, h₂, rfl⟩
    have hj : jacobiRelator R (h₁, (0 : K)) (h₂, (0 : K)) ((0 : H), k) =
        exteriorPower.ιMulti R 2 ![(⁅h₁, h₂⁆, (0 : K)), ((0 : H), k)] := by
      rw [jacobiRelator_def,
        show ⁅(h₂, (0 : K)), ((0 : H), k)⁆ = ((0 : H), (0 : K)) from by simp,
        show ⁅((0 : H), k), (h₁, (0 : K))⁆ = ((0 : H), (0 : K)) from by simp,
        ιMulti_two_prod_zero_left, ιMulti_two_prod_zero_left, add_zero, add_zero,
        show ⁅(h₁, (0 : K)), (h₂, (0 : K))⁆ = (⁅h₁, h₂⁆, (0 : K)) from by ext <;> simp]
    rw [mixInj_tmul, ← hj, jacobiSubmodule_def]
    exact Submodule.subset_span ⟨(h₁, 0), (h₂, 0), (0, k), rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ r hx

private theorem mixInj_tmul_right_mem (h : H) {d : K} (hd : d ∈ derivedSeries R K 1) :
    mixInj R H K (h ⊗ₜ[R] d) ∈ jacobiSubmodule R (H × K) := by
  have hd' : d ∈ Submodule.span R {x : K | ∃ k₁ k₂ : K, ⁅k₁, k₂⁆ = x} := by
    rw [← coe_derivedSeries_one_eq]; exact hd
  clear hd
  induction hd' using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨k₁, k₂, rfl⟩
    have hj : jacobiRelator R ((0 : H), k₁) ((0 : H), k₂) (h, (0 : K)) =
        -exteriorPower.ιMulti R 2 ![(h, (0 : K)), ((0 : H), ⁅k₁, k₂⁆)] := by
      rw [jacobiRelator_def,
        show ⁅((0 : H), k₂), (h, (0 : K))⁆ = ((0 : H), (0 : K)) from by simp,
        show ⁅(h, (0 : K)), ((0 : H), k₁)⁆ = ((0 : H), (0 : K)) from by simp,
        ιMulti_two_prod_zero_left, ιMulti_two_prod_zero_left, add_zero, add_zero,
        show ⁅((0 : H), k₁), ((0 : H), k₂)⁆ = ((0 : H), ⁅k₁, k₂⁆) from by ext <;> simp,
        show ![((0 : H), ⁅k₁, k₂⁆), (h, (0 : K))] =
          ![(h, (0 : K)), ((0 : H), ⁅k₁, k₂⁆)] ∘ Equiv.swap 0 1 from by
          funext i; fin_cases i <;> rfl,
        AlternatingMap.map_swap _ _ (by decide)]
    rw [mixInj_tmul, ← neg_eq_iff_eq_neg.mpr hj, jacobiSubmodule_def]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨(0, k₁), (0, k₂), (h, 0), rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ r hx

private theorem jacobiSubmodule_prod_eq_comap :
    jacobiSubmodule R (H × K) =
      ((jacobiSubmodule R H).prod
          ((jacobiSubmodule R K).prod (mixedJacobiSubmodule R H K))).comap
        (exteriorSquareProdSplitEquiv R H K).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rw [jacobiSubmodule_le_iff]
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ ⟨h₃, k₃⟩
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.mem_prod,
      Submodule.mem_prod]
    have hfst : exteriorPower.map 2 (LinearMap.fst R H K)
        (jacobiRelator R (h₁, k₁) (h₂, k₂) (h₃, k₃)) = jacobiRelator R h₁ h₂ h₃ :=
      jacobiRelator_map (LieHom.fst R H K) _ _ _
    have hsnd : exteriorPower.map 2 (LinearMap.snd R H K)
        (jacobiRelator R (h₁, k₁) (h₂, k₂) (h₃, k₃)) = jacobiRelator R k₁ k₂ k₃ :=
      jacobiRelator_map (LieHom.snd R H K) _ _ _
    have hterm : ∀ (a b c : H × K),
        mixMap R H K (exteriorPower.ιMulti R 2 ![⁅a, b⁆, c]) ∈
          mixedJacobiSubmodule R H K := by
      intro a b c; rw [mixMap_ιMulti]
      exact sub_mem
        (Submodule.mem_sup_left
          ⟨⟨⁅a.1, b.1⁆, lie_mem_derivedSeries_one R a.1 b.1⟩ ⊗ₜ[R] c.2, rfl⟩)
        (Submodule.mem_sup_right
          ⟨c.1 ⊗ₜ[R] ⟨⁅a.2, b.2⁆, lie_mem_derivedSeries_one R a.2 b.2⟩, rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · change exteriorPower.map 2 (LinearMap.fst R H K) _ ∈ jacobiSubmodule R H
      rw [hfst, jacobiSubmodule_def]; exact Submodule.subset_span ⟨h₁, h₂, h₃, rfl⟩
    · change exteriorPower.map 2 (LinearMap.snd R H K) _ ∈ jacobiSubmodule R K
      rw [hsnd, jacobiSubmodule_def]; exact Submodule.subset_span ⟨k₁, k₂, k₃, rfl⟩
    · change mixMap R H K (jacobiRelator R (h₁, k₁) (h₂, k₂) (h₃, k₃)) ∈
        mixedJacobiSubmodule R H K
      rw [jacobiRelator_def, map_add, map_add]
      exact add_mem (add_mem (hterm _ _ _) (hterm _ _ _)) (hterm _ _ _)
  · intro w hw
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.mem_prod,
      Submodule.mem_prod] at hw
    rcases hw with ⟨hu, hv, ht⟩
    set p := exteriorSquareProdSplitEquiv R H K w
    have hw_eq : w = exteriorSquareProdBwd R H K p :=
      ((exteriorSquareProdSplitEquiv R H K).symm_apply_apply w).symm
    rw [hw_eq]
    dsimp only [exteriorSquareProdBwd]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    refine add_mem (add_mem
      (map_jacobiSubmodule_le (LieHom.inl R H K) (Submodule.mem_map_of_mem hu))
      (map_jacobiSubmodule_le (LieHom.inr R H K) (Submodule.mem_map_of_mem hv))) ?_
    rcases Submodule.mem_sup.mp ht with ⟨t₁, ⟨y₁, rfl⟩, t₂, ⟨y₂, rfl⟩, ht_eq⟩
    rw [← ht_eq, map_add]
    clear ht_eq
    refine add_mem ?_ ?_
    · induction y₁ using TensorProduct.inductionOn with
      | tmul d k =>
        rw [LinearMap.rTensor_tmul, Submodule.coe_subtype]
        exact mixInj_tmul_left_mem R H K d.property k
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    · induction y₂ using TensorProduct.inductionOn with
      | tmul h d =>
        rw [LinearMap.lTensor_tmul, Submodule.coe_subtype]
        exact mixInj_tmul_right_mem R H K h d.property
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

private noncomputable def prodQuotientProj :
    ⋀[R]^2 (H × K) →ₗ[R]
      GarlandCover R H × GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K)
        :=
  ((GarlandCover.mkQ R H).prodMap ((GarlandCover.mkQ R K).prodMap
      (TensorProduct.map (Abelianization.mk R H).toLinearMap
        (Abelianization.mk R K).toLinearMap))).comp
    (exteriorSquareProdSplitEquiv R H K).toLinearMap

private theorem prodQuotientProj_surjective :
    Function.Surjective (prodQuotientProj R H K) := by
  rw [prodQuotientProj, LinearMap.coe_comp, LinearMap.coe_prodMap, LinearMap.coe_prodMap]
  exact ((GarlandCover.mkQ_surjective R H).prodMap ((GarlandCover.mkQ_surjective R K).prodMap
    (TensorProduct.map_surjective (Abelianization.mk_surjective R H)
      (Abelianization.mk_surjective R K)))).comp (exteriorSquareProdSplitEquiv R H K).surjective

private theorem ker_prodQuotientProj :
    LinearMap.ker (prodQuotientProj R H K) = jacobiSubmodule R (H × K) := by
  have hker_ab :
      LinearMap.ker (TensorProduct.map (Abelianization.mk R H).toLinearMap
          (Abelianization.mk R K).toLinearMap) =
        mixedJacobiSubmodule R H K := by
    rw [show (Abelianization.mk R H).toLinearMap =
      (derivedSeries R H 1).toSubmodule.mkQ from by
        rw [Abelianization.mk_def, LieIdeal.coe_mkQ],
      show (Abelianization.mk R K).toLinearMap = (derivedSeries R K 1).toSubmodule.mkQ from by
        rw [Abelianization.mk_def, LieIdeal.coe_mkQ],
      TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
        (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)]
    exact sup_comm _ _
  rw [prodQuotientProj, LinearMap.ker_comp, LinearMap.ker_prodMap, LinearMap.ker_prodMap,
    GarlandCover.ker_mkQ, GarlandCover.ker_mkQ, hker_ab, ← jacobiSubmodule_prod_eq_comap]

private noncomputable def garlandCoverProdFwd :
    GarlandCover R (H × K) →ₗ[R]
      GarlandCover R H × GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K)
        :=
  GarlandCover.liftQ R (H × K) (prodQuotientProj R H K) (by rw [← ker_prodQuotientProj R H K])

private theorem garlandCoverProdFwd_bijective :
    Function.Bijective (garlandCoverProdFwd R H K) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    obtain ⟨w, rfl⟩ := GarlandCover.mkQ_surjective R (H × K) u
    rw [LinearMap.mem_ker, garlandCoverProdFwd, GarlandCover.liftQ_mkQ, ← LinearMap.mem_ker,
      ker_prodQuotientProj, ← GarlandCover.ker_mkQ] at hu
    exact hu
  · intro y; obtain ⟨w, rfl⟩ := prodQuotientProj_surjective R H K y
    exact ⟨GarlandCover.mkQ R (H × K) w, by rw [garlandCoverProdFwd, GarlandCover.liftQ_mkQ]⟩

/-- Künneth decomposition of Garland's exterior-square cover of a binary product of Lie algebras:
`GarlandCover R (H × K) ≃ₗ[R] GarlandCover R H × GarlandCover R K × (Abelianization R H ⊗[R]
Abelianization R K)`. -/
noncomputable def GarlandCover.prodEquiv :
    GarlandCover R (H × K) ≃ₗ[R]
      GarlandCover R H × GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K)
        :=
  LinearEquiv.ofBijective (garlandCoverProdFwd R H K) (garlandCoverProdFwd_bijective R H K)

/-- Evaluation of `GarlandCover.prodEquiv` on a generator `GarlandCover.pair R (H × K) v`. -/
@[simp, grind =]
theorem GarlandCover.prodEquiv_pair (v : Fin 2 → H × K) :
    GarlandCover.prodEquiv R H K (GarlandCover.pair R (H × K) v) =
      (GarlandCover.pair R H (Prod.fst ∘ v), GarlandCover.pair R K (Prod.snd ∘ v),
        Abelianization.mk R H (v 0).1 ⊗ₜ[R] Abelianization.mk R K (v 1).2 -
          Abelianization.mk R H (v 1).1 ⊗ₜ[R] Abelianization.mk R K (v 0).2) := by
  rw [← GarlandCover.mkQ_ιMulti, GarlandCover.prodEquiv, LinearEquiv.ofBijective_apply,
    garlandCoverProdFwd, GarlandCover.liftQ_mkQ]
  change ((GarlandCover.mkQ R H) ((exteriorPower.map 2 (LinearMap.fst R H K))
      (exteriorPower.ιMulti R 2 v)),
    (GarlandCover.mkQ R K) ((exteriorPower.map 2 (LinearMap.snd R H K))
      (exteriorPower.ιMulti R 2 v)),
    TensorProduct.map (Abelianization.mk R H).toLinearMap (Abelianization.mk R K).toLinearMap
      (mixMap R H K (exteriorPower.ιMulti R 2 v))) = _
  simp only [exteriorPower.map_apply_ιMulti, mixMap_ιMulti, map_sub, TensorProduct.map_tmul]
  rw [show LinearMap.fst R H K ∘ v = Prod.fst ∘ v from rfl,
    show LinearMap.snd R H K ∘ v = Prod.snd ∘ v from rfl,
    GarlandCover.mkQ_ιMulti, GarlandCover.mkQ_ιMulti]
  rfl

/-- The inverse of `GarlandCover.prodEquiv` embeds the first factor via `LieHom.inl R H K`. -/
@[simp]
theorem GarlandCover.prodEquiv_symm_inl (u : GarlandCover R H) :
    (GarlandCover.prodEquiv R H K).symm (u, 0, 0) = garlandCoverMap (LieHom.inl R H K) u := by
  apply (GarlandCover.prodEquiv R H K).injective
  rw [LinearEquiv.apply_symm_apply]
  have hlin : (GarlandCover.prodEquiv R H K).toLinearMap.comp
      (garlandCoverMap (LieHom.inl R H K)).toLinearMap =
      LinearMap.inl R (GarlandCover R H)
        (GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K)) := by
    refine GarlandCover.linearMap_ext fun h₁ h₂ ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap,
      garlandCoverMap_pair, GarlandCover.prodEquiv_pair, LinearMap.inl_apply]
    refine Prod.ext (congrArg (GarlandCover.pair R H) (by ext i; fin_cases i <;> rfl))
      (Prod.ext ?_ ?_)
    · rw [show Prod.snd ∘ (⇑(LieHom.inl R H K) ∘ ![h₁, h₂]) = ![0, 0] from by
        ext i; fin_cases i <;> rfl]
      exact (GarlandCover.pair R K).map_coord_zero 0 rfl
    · simp
  exact (LinearMap.congr_fun hlin u).symm

/-- The inverse of `GarlandCover.prodEquiv` embeds the second factor via `LieHom.inr R H K`. -/
@[simp]
theorem GarlandCover.prodEquiv_symm_inr (v : GarlandCover R K) :
    (GarlandCover.prodEquiv R H K).symm (0, v, 0) = garlandCoverMap (LieHom.inr R H K) v := by
  apply (GarlandCover.prodEquiv R H K).injective
  rw [LinearEquiv.apply_symm_apply]
  have hlin : (GarlandCover.prodEquiv R H K).toLinearMap.comp
      (garlandCoverMap (LieHom.inr R H K)).toLinearMap =
      (LinearMap.inr R (GarlandCover R H)
        (GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K))).comp
          (LinearMap.inl R (GarlandCover R K)
            (Abelianization R H ⊗[R] Abelianization R K)) := by
    refine GarlandCover.linearMap_ext fun k₁ k₂ ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap,
      garlandCoverMap_pair, GarlandCover.prodEquiv_pair, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply]
    refine Prod.ext ?_ (Prod.ext
      (congrArg (GarlandCover.pair R K) (by ext i; fin_cases i <;> rfl)) ?_)
    · rw [show Prod.fst ∘ (⇑(LieHom.inr R H K) ∘ ![k₁, k₂]) = ![0, 0] from by
        ext i; fin_cases i <;> rfl]
      exact (GarlandCover.pair R H).map_coord_zero 0 rfl
    · simp
  exact (LinearMap.congr_fun hlin v).symm

/-- The inverse of `GarlandCover.prodEquiv` sends `mk h ⊗ₜ mk k` in the cross summand to
`GarlandCover.pair R (H × K) ![(h, 0), (0, k)]`. -/
@[simp]
theorem GarlandCover.prodEquiv_symm_tmul (h : H) (k : K) :
    (GarlandCover.prodEquiv R H K).symm
        (0, 0, Abelianization.mk R H h ⊗ₜ[R] Abelianization.mk R K k) =
      GarlandCover.pair R (H × K) ![(h, 0), (0, k)] := by
  apply (GarlandCover.prodEquiv R H K).injective
  rw [LinearEquiv.apply_symm_apply, GarlandCover.prodEquiv_pair]
  have h1 : GarlandCover.pair R H (Prod.fst ∘ ![(h, (0 : K)), (0, k)]) = 0 :=
    (GarlandCover.pair R H).map_coord_zero 1 rfl
  have h2 : GarlandCover.pair R K (Prod.snd ∘ ![(h, (0 : K)), (0, k)]) = 0 :=
    (GarlandCover.pair R K).map_coord_zero 0 rfl
  simp [h1, h2]

private noncomputable def garlandCoverProdProj :
    GarlandCover R H × GarlandCover R K × (Abelianization R H ⊗[R] Abelianization R K) →ₗ[R]
      H × K :=
  (GarlandCover.projLinear R H).prodMap
    ((GarlandCover.projLinear R K).comp (LinearMap.fst _ _ _))

private theorem garlandCoverProdProj_comp_prodEquiv :
    (garlandCoverProdProj R H K).comp (GarlandCover.prodEquiv R H K).toLinearMap =
      GarlandCover.projLinear R (H × K) := by
  refine GarlandCover.linearMap_ext fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GarlandCover.prodEquiv_pair,
    garlandCoverProdProj, LinearMap.prodMap_apply, LinearMap.fst_apply,
    GarlandCover.projLinear_pair, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rfl

/-- `GarlandCover.prodEquiv` intertwines `GarlandCover.projLinear R (H × K)` with the product
of `GarlandCover.projLinear R H` and `GarlandCover.projLinear R K` (vanishing on the tensor
cross summand). -/
theorem GarlandCover.projLinear_comp_prodEquiv :
    ((GarlandCover.projLinear R H).prodMap
      ((GarlandCover.projLinear R K).comp
        (LinearMap.fst R (GarlandCover R K)
          (Abelianization R H ⊗[R] Abelianization R K)))).comp
        (GarlandCover.prodEquiv R H K).toLinearMap =
      GarlandCover.projLinear R (H × K) :=
  garlandCoverProdProj_comp_prodEquiv R H K

/-- `GarlandCover.prodEquiv` is compatible with the canonical projection
`GarlandCover.projLinear`: projecting `u : GarlandCover R (H × K)` onto `H × K` agrees with
projecting the `H`- and `K`-components of `GarlandCover.prodEquiv R H K u`. -/
theorem GarlandCover.projLinear_eq_prodEquiv (u : GarlandCover R (H × K)) :
    GarlandCover.projLinear R (H × K) u =
      (GarlandCover.projLinear R H (GarlandCover.prodEquiv R H K u).1,
        GarlandCover.projLinear R K (GarlandCover.prodEquiv R H K u).2.1) := by
  rw [← garlandCoverProdProj_comp_prodEquiv R H K, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rfl

/-- Projecting `(GarlandCover.prodEquiv R H K).symm (u, v, t)` onto `H × K` applies
`GarlandCover.projLinear` on `H` and `K` and annihilates the tensor cross summand. -/
theorem GarlandCover.projLinear_prodEquiv_symm (u : GarlandCover R H) (v : GarlandCover R K)
    (t : Abelianization R H ⊗[R] Abelianization R K) :
    GarlandCover.projLinear R (H × K) ((GarlandCover.prodEquiv R H K).symm (u, v, t)) =
      (GarlandCover.projLinear R H u, GarlandCover.projLinear R K v) := by
  rw [GarlandCover.projLinear_eq_prodEquiv, LinearEquiv.apply_symm_apply]

/-- **Künneth formula for second Lie algebra homology** over an arbitrary commutative ring `R`:
`SecondHomology R (H × K) ≃ₗ[R] SecondHomology R H × SecondHomology R K ×
(Abelianization R H ⊗[R] Abelianization R K)`. -/
noncomputable def SecondHomology.prodEquiv :
    SecondHomology R (H × K) ≃ₗ[R]
      SecondHomology R H × SecondHomology R K × (Abelianization R H ⊗[R] Abelianization R K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun z ↦
        have hp : garlandCoverProdProj R H K (GarlandCover.prodEquiv R H K z.val) = 0 := by
          change (garlandCoverProdProj R H K)
              ((GarlandCover.prodEquiv R H K).toLinearMap z.val) = 0
          rw [← LinearMap.comp_apply, garlandCoverProdProj_comp_prodEquiv,
            projLinear_eq_zero_iff_mem_secondHomology]
          exact z.property
        (⟨(GarlandCover.prodEquiv R H K z.val).1,
            (projLinear_eq_zero_iff_mem_secondHomology R _).mp (congrArg Prod.fst hp)⟩,
          ⟨(GarlandCover.prodEquiv R H K z.val).2.1,
            (projLinear_eq_zero_iff_mem_secondHomology R _).mp (congrArg Prod.snd hp)⟩,
          (GarlandCover.prodEquiv R H K z.val).2.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
    { toFun := fun ⟨u, v, t⟩ ↦
        ⟨(GarlandCover.prodEquiv R H K).symm (u.val, v.val, t), by
          rw [← projLinear_eq_zero_iff_mem_secondHomology,
            ← garlandCoverProdProj_comp_prodEquiv R H K, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          exact Prod.ext ((projLinear_eq_zero_iff_mem_secondHomology R u.val).mpr u.property)
            ((projLinear_eq_zero_iff_mem_secondHomology R v.val).mpr v.property)⟩
      map_add' := fun ⟨u₁, v₁, t₁⟩ ⟨u₂, v₂, t₂⟩ ↦ Subtype.ext <|
        (GarlandCover.prodEquiv R H K).symm.map_add (u₁.val, v₁.val, t₁) (u₂.val, v₂.val, t₂)
      map_smul' := fun r ⟨u, v, t⟩ ↦ Subtype.ext <|
        (GarlandCover.prodEquiv R H K).symm.map_smul r (u.val, v.val, t) }
    (LinearMap.ext fun ⟨u, v, t⟩ ↦ Prod.ext
      (Subtype.ext <| congrArg Prod.fst ((GarlandCover.prodEquiv R H K).apply_symm_apply _))
      (Prod.ext
        (Subtype.ext <|
          congrArg (fun p ↦ p.2.1) ((GarlandCover.prodEquiv R H K).apply_symm_apply _))
        (congrArg (fun p ↦ p.2.2) ((GarlandCover.prodEquiv R H K).apply_symm_apply _))))
    (LinearMap.ext fun z ↦ Subtype.ext ((GarlandCover.prodEquiv R H K).symm_apply_apply z.val))

/-- First component of `SecondHomology.prodEquiv R H K z`, coerced to `GarlandCover R H`. -/
@[simp]
theorem SecondHomology.coe_prodEquiv_fst (z : SecondHomology R (H × K)) :
    ((SecondHomology.prodEquiv R H K z).1 : GarlandCover R H) =
      (GarlandCover.prodEquiv R H K z.val).1 := by rfl

/-- Second component of `SecondHomology.prodEquiv R H K z`, coerced to `GarlandCover R K`. -/
@[simp]
theorem SecondHomology.coe_prodEquiv_snd_fst (z : SecondHomology R (H × K)) :
    ((SecondHomology.prodEquiv R H K z).2.1 : GarlandCover R K) =
      (GarlandCover.prodEquiv R H K z.val).2.1 := by rfl

/-- Tensor cross component of `SecondHomology.prodEquiv R H K z`. -/
@[simp]
theorem SecondHomology.prodEquiv_snd_snd (z : SecondHomology R (H × K)) :
    (SecondHomology.prodEquiv R H K z).2.2 = (GarlandCover.prodEquiv R H K z.val).2.2 := by rfl

/-- Coercion of `(SecondHomology.prodEquiv R H K).symm p` to `GarlandCover R (H × K)`. -/
@[simp]
theorem SecondHomology.coe_prodEquiv_symm
    (p : SecondHomology R H × SecondHomology R K ×
      (Abelianization R H ⊗[R] Abelianization R K)) :
    ((SecondHomology.prodEquiv R H K).symm p : GarlandCover R (H × K)) =
      (GarlandCover.prodEquiv R H K).symm (p.1.val, p.2.1.val, p.2.2) := by rfl

end KunnethEquiv

end Kunneth

end LieAlgebra
