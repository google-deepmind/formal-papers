/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.DyadicTower
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional

import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Dyadic Projection Limsup Vanishing and Spectral Truncation

This module develops two structural tools for dyadic matrix-unit towers in concrete finite von
Neumann algebras `M : VonNeumannAlgebra H`:
1. **Tower operator-norm domination (`norm_matrixUnitsMap_le_of_tower`)**: every matrix-unit
   embedding `matrixUnitsMap E X` is bounded in operator norm by `‖Matrix.toEuclideanCLM X‖`.
2. **Dyadic projection limsup vanishing (`inf_sup_vanish_of_dyadic_subequiv`)**: in any
   projection-finite concrete von Neumann algebra `M`, every sequence of projections `P k`
   subequivalent to shrinking dyadic corner projections satisfies `⋀_N ⋁_{j ≥ N} P j = 0`.
3. **Spectral truncation (`exists_trunc_proj_of_norm_toGNS_lt`)**: any small-`‖·‖₂` dyadic matrix
   element in `T` transfers along matched dyadic towers in `M` to a projection `P` subequivalent
   to a small dyadic corner projection such that `(1 - P)` cuts down the operator norm.

## Main declarations

* `VonNeumannAlgebra.norm_matrixUnitsMap_le_of_tower`: Euclidean operator-norm bound for dyadic
  matrix-unit maps.
* `VonNeumannAlgebra.inf_sup_vanish_of_dyadic_subequiv`: limsup vanishing for projections
  subequivalent to dyadic corner projections in projection-finite von Neumann algebras.
* `VonNeumannAlgebra.exists_trunc_proj_of_norm_toGNS_lt`: spectral truncation of small-`‖·‖₂`
  matrix differences in matched dyadic towers.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section DyadicLimsup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator-norm upper bound `‖matrixUnitsMap E X‖ ≤ ‖Matrix.toEuclideanCLM X‖` for any dyadic
matrix-unit system `E : Fin (2 ^ k) → Fin (2 ^ k) → M`. -/
theorem norm_matrixUnitsMap_le_of_tower {M : VonNeumannAlgebra H} {k : ℕ}
    {E : Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    ‖matrixUnitsMap E X‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X‖ := by
  let z0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  let e0 : H →L[ℂ] H := (E z0 z0).val
  let v : Fin (2 ^ k) → H →L[ℂ] H := fun i ↦ (E i z0).val
  have he0 : IsStarProjection e0 := by
    refine ⟨?_, ?_⟩
    · change (E z0 z0).val * (E z0 z0).val = (E z0 z0).val
      rw [← MulMemClass.coe_mul, hE_mul z0 z0 z0 z0]; simp only [↓reduceIte]
    · change star (E z0 z0).val = (E z0 z0).val
      rw [← StarMemClass.coe_star, hE_star z0 z0]
  have hv_init : ∀ i, star (v i) * v i = e0 := fun i ↦ by
    change star (E i z0).val * (E i z0).val = (E z0 z0).val
    rw [← StarMemClass.coe_star, ← MulMemClass.coe_mul, hE_star, hE_mul z0 i i z0]
    simp only [↓reduceIte]
  have hv_orth : ∀ i j, i ≠ j → star (v i) * v j = 0 := fun i j hij ↦ by
    change star (E i z0).val * (E j z0).val = 0
    rw [← StarMemClass.coe_star, ← MulMemClass.coe_mul, hE_star, hE_mul z0 i j z0]
    simp [hij]
  have hsum_eq : ((matrixUnitsMap E X : M) : H →L[ℂ] H) =
      ∑ i, ∑ j, X i j • (v i * star (v j)) := by
    rw [matrixUnitsMap_eq]
    have hcoe_sum : ∀ f : Fin (2 ^ k) → M,
        ((∑ i : Fin (2 ^ k), f i : M) : H →L[ℂ] H) = ∑ i : Fin (2 ^ k), (f i : H →L[ℂ] H) :=
      fun f ↦ map_sum M.toStarSubalgebra.subtype f Finset.univ
    rw [hcoe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hEij : E i j = E i z0 * star (E j z0) := by
      rw [hE_star, hE_mul i z0 z0 j]; simp only [↓reduceIte]
    rw [SetLike.val_smul, hEij, MulMemClass.coe_mul, StarMemClass.coe_star]
  change ‖((matrixUnitsMap E X : M) : H →L[ℂ] H)‖ ≤ _
  rw [hsum_eq]
  exact norm_sum_matrixUnits_le he0 hv_init hv_orth X

omit [CompleteSpace H] in
private lemma starProjection_congr_eq_ii1 {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma projLe_projJoin_left {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) : StarProjection.ProjLe p (projJoin p q) := by
  rw [StarProjection.projLe_iff]
  have hmul : projJoin p q * p = p := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    change (projJoin p q).val (p.val x) = p.val x
    rw [projJoin_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _
        (Submodule.mem_sup_left (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)))
  simpa only [star_mul, hp.isSelfAdjoint.star_eq,
    (isStarProjection_projJoin p q).isSelfAdjoint.star_eq] using congrArg star hmul

private lemma projLe_projJoin_right {M : VonNeumannAlgebra H} {p q : M}
    (hq : IsStarProjection q) : StarProjection.ProjLe q (projJoin p q) := by
  rw [StarProjection.projLe_iff]
  have hmul : projJoin p q * q = q := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    change (projJoin p q).val (q.val x) = q.val x
    rw [projJoin_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _
        (Submodule.mem_sup_right (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)))
  simpa only [star_mul, hq.isSelfAdjoint.star_eq,
    (isStarProjection_projJoin p q).isSelfAdjoint.star_eq] using congrArg star hmul

private lemma projJoin_comm {M : VonNeumannAlgebra H} (p q : M) :
    projJoin p q = projJoin q p := by
  apply Subtype.ext; rw [projJoin_def, projJoin_def]
  exact starProjection_congr_eq_ii1 (by rw [sup_comm])

private lemma projLe_projMeet_left {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) : StarProjection.ProjLe (projMeet p q) p := by
  rw [StarProjection.projLe_iff]
  have hmul : p * projMeet p q = projMeet p q := Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
    change p.val ((projMeet p q).val x) = (projMeet p q).val x
    let _ := hasOrthogonalProjection_inf (p : H →L[ℂ] H).range.topologicalClosure
      (q : H →L[ℂ] H).range.topologicalClosure
    have hy_mem : (projMeet p q).val x ∈
        (p : H →L[ℂ] H).range.topologicalClosure ⊓
          (q : H →L[ℂ] H).range.topologicalClosure := by
      rw [projMeet_def]
      exact Submodule.starProjection_apply_mem _ x
    have hcl := ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (isStarProjection_coe hp).isIdempotentElem
    have hy_rng : (projMeet p q).val x ∈ (p : H →L[ℂ] H).range := by
      rw [← hcl.submodule_topologicalClosure_eq]
      exact hy_mem.1
    obtain ⟨z, hz⟩ := hy_rng
    rw [← hz]
    exact DFunLike.congr_fun (congrArg Subtype.val hp.isIdempotentElem.eq) z
  simpa only [star_mul, hp.isSelfAdjoint.star_eq,
    (isStarProjection_projMeet p q).isSelfAdjoint.star_eq] using congrArg star hmul

private noncomputable def dyadicPartialJoin {M : VonNeumannAlgebra H} (P : ℕ → M) : ℕ → M
  | 0 => 0
  | m + 1 => projJoin (dyadicPartialJoin P m) (P m)

/-- **Dyadic projection limsup vanishing:** in any projection-finite concrete von Neumann algebra
`M` with a compatible dyadic matrix-unit tower `E`, any sequence of projections `P k ≾ E (k+1) 0 0`
satisfies `⋀_N ⋁_{j ≥ N} P j = 0`. -/
theorem inf_sup_vanish_of_dyadic_subequiv {M : VonNeumannAlgebra H}
    (hfin : StarProjection.IsProjectionFinite M)
    {E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_star : ∀ k i j, star (E k i j) = E k j i)
    (hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_compat : ∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    (P : ℕ → M) (hP : ∀ k, IsStarProjection (P k))
    (hP_sub : ∀ k, StarProjection.MurrayVonNeumannSubequiv (P k)
      (E (k + 1) ⟨0, by positivity⟩ ⟨0, by positivity⟩)) :
    projInfFamily (fun N : ℕ ↦ projSupFamily (fun j : {j : ℕ // N ≤ j} ↦ P j.val)) = 0 := by
  classical
  let z_step : ∀ k : ℕ, Fin (2 ^ (k + 1)) := fun _ ↦ ⟨0, by positivity⟩
  let o_step : ∀ k : ℕ, Fin (2 ^ (k + 1)) := fun k ↦ ⟨1, by
    have : 2 ^ (k + 1) ≥ 2 := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    omega⟩
  let E0 : ∀ k : ℕ, M := fun k ↦ E k ⟨0, by positivity⟩ ⟨0, by positivity⟩
  have hE0_proj : ∀ k, IsStarProjection (E0 k) := fun k ↦
    ⟨by change E k ⟨0, by positivity⟩ ⟨0, by positivity⟩ *
          E k ⟨0, by positivity⟩ ⟨0, by positivity⟩ =
          E k ⟨0, by positivity⟩ ⟨0, by positivity⟩
        rw [hE_mul]; simp only [↓reduceIte], hE_star k _ _⟩
  let r : ℕ → M := fun k ↦ E (k + 1) (o_step k) (o_step k)
  have hr_proj : ∀ k, IsStarProjection (r k) := fun k ↦
    ⟨by change E (k + 1) (o_step k) (o_step k) * E (k + 1) (o_step k) (o_step k) =
          E (k + 1) (o_step k) (o_step k)
        rw [hE_mul]; simp only [↓reduceIte], hE_star (k + 1) _ _⟩
  have hE0_add : ∀ k, E0 (k + 1) + r k = E0 k := fun k ↦ by
    let z0 : Fin (2 ^ k) := ⟨0, by positivity⟩
    have hcomp := hE_compat k (Matrix.single z0 z0 (1 : ℂ))
    have hR : matrixUnitsMap (E k) (Matrix.single z0 z0 (1 : ℂ)) = E0 k := by
      simpa only [one_smul] using matrixUnitsMap_single (E k) z0 z0 (1 : ℂ)
    have hL : matrixUnitsMap (E (k + 1)) (matrixDoubling k (Matrix.single z0 z0 (1 : ℂ))) =
        E0 (k + 1) + r k := by
      rw [matrixUnitsMap_matrixDoubling, matrixUnitsMap_single, one_smul]
      change (∑ t : Fin (2 ^ (k + 1 - k)),
        E (k + 1) (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
          (dyadicEquiv k (k + 1 - k) (z0, t)))
          (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
            (dyadicEquiv k (k + 1 - k) (z0, t)))) = E0 (k + 1) + r k
      have hsub : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
      let e1 : Fin 2 ≃ Fin (2 ^ (k + 1 - k)) := finCongr (by rw [hsub, pow_one])
      rw [← Equiv.sum_comp e1]
      simp only [Fin.sum_univ_two]
      congr 1
    rw [hL, hR] at hcomp
    exact hcomp
  have hstep_one : ∀ d : ℕ, StarProjection.ProjLe (E0 (d + 1)) (E0 d) := fun d ↦ by
    rw [StarProjection.projLe_iff, ← hE0_add d, mul_add]
    have h01 : E0 (d + 1) * r d = 0 := by
      change E (d + 1) (z_step d) (z_step d) * E (d + 1) (o_step d) (o_step d) = 0
      rw [hE_mul]; simp [Fin.ext_iff, z_step, o_step]
    rw [h01, add_zero, (hE0_proj (d + 1)).isIdempotentElem.eq]
  have hstep_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (E0 b) (E0 a) := by
    intro a b hab
    induction hab with
    | refl => exact StarProjection.projLe_refl (hE0_proj a)
    | @step d _ ih => exact (hstep_one d).trans ih
  have hr_le_E0 : ∀ {k m : ℕ}, k ≤ m → StarProjection.ProjLe (r m) (E0 k) := fun {k m} hkm ↦ by
    have hr_self : StarProjection.ProjLe (r m) (E0 m) := by
      rw [StarProjection.projLe_iff, ← hE0_add m, mul_add]
      have h01 : r m * E0 (m + 1) = 0 := by
        change E (m + 1) (o_step m) (o_step m) * E (m + 1) (z_step m) (z_step m) = 0
        rw [hE_mul]; simp [Fin.ext_iff, o_step, z_step]
      rw [h01, zero_add, (hr_proj m).isIdempotentElem.eq]
    exact hr_self.trans (hstep_le hkm)
  have hr_orth : ∀ {k l : ℕ}, k ≠ l → r k * r l = 0 := by
    intro k l hkl
    wlog hlt : k < l generalizing k l
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hr_proj l) (hr_proj k)
        (this hkl.symm (lt_of_le_of_ne (not_lt.mp hlt) hkl.symm))
    have hrk_E : r k * E0 (k + 1) = 0 := by
      change E (k + 1) (o_step k) (o_step k) * E (k + 1) (z_step k) (z_step k) = 0
      rw [hE_mul]; simp [Fin.ext_iff, o_step, z_step]
    have hrl_le : StarProjection.ProjLe (r l) (E0 (k + 1)) := hr_le_E0 hlt
    calc r k * r l = r k * (E0 (k + 1) * r l) := by
          rw [hrl_le.mul_eq_right (hr_proj l) (hE0_proj (k + 1))]
      _ = (r k * E0 (k + 1)) * r l := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hrk_E, zero_mul]
  have hE0_equiv_r : ∀ k : ℕ, StarProjection.MurrayVonNeumannEquiv (E0 (k + 1)) (r k) := fun k ↦ by
    refine ⟨E (k + 1) (o_step k) (z_step k), ?_, ?_⟩
    · rw [hE_star, hE_mul]; simp [E0, z_step]
    · rw [hE_star, hE_mul]; simp [r, o_step]
  have hP_sub_r : ∀ k : ℕ, StarProjection.MurrayVonNeumannSubequiv (P k) (r k) := fun k ↦
    (hP_sub k).trans (hP k) (hE0_proj (k + 1))
      ((hE0_equiv_r k).murrayVonNeumannSubequiv (hr_proj k))
  let S : ℕ → M := fun N ↦ projSupFamily (fun j : {j : ℕ // N ≤ j} ↦ P j.val)
  have hS_proj : ∀ N, IsStarProjection (S N) := fun N ↦ isStarProjection_projSupFamily _
  have hS_sub : ∀ N, StarProjection.MurrayVonNeumannSubequiv (S N) (E0 N) := fun N ↦ by
    let p_seq : ℕ → M := fun m ↦ P (N + m)
    let T : ℕ → M := dyadicPartialJoin p_seq
    have hT_proj : ∀ m, IsStarProjection (T m) := fun m ↦ by
      induction m with
      | zero => exact IsStarProjection.zero M
      | succ m _ => exact isStarProjection_projJoin _ _
    have hT_mono : ∀ m, StarProjection.ProjLe (T m) (T (m + 1)) := fun m ↦
      projLe_projJoin_left (hT_proj m)
    have hT_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (T a) (T b) := by
      intro a b hab
      induction hab with
      | refl => exact StarProjection.projLe_refl (hT_proj a)
      | @step d _ ih => exact ih.trans (hT_mono d)
    have hp_le_T : ∀ m, StarProjection.ProjLe (p_seq m) (T (m + 1)) := fun m ↦
      projLe_projJoin_right (hP (N + m))
    let B : ℕ → M := fun m ↦ T (m + 1) - T m
    have hB_proj : ∀ m, IsStarProjection (B m) := fun m ↦
      (hT_mono m).isStarProjection_sub (hT_proj m) (hT_proj (m + 1))
    have hB_le_T : ∀ m, StarProjection.ProjLe (B m) (T (m + 1)) := fun m ↦ by
      rw [StarProjection.projLe_iff]
      change (T (m + 1) - T m) * T (m + 1) = T (m + 1) - T m
      rw [sub_mul, (hT_proj (m + 1)).isIdempotentElem.eq, (hT_mono m).mul_eq]
    have hB_orth : ∀ m n : ℕ, m ≠ n → B m * B n = 0 := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hB_proj n) (hB_proj m)
          (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm))
      have hm_le : StarProjection.ProjLe (B m) (T n) := (hB_le_T m).trans (hT_le hlt)
      have hTn_Bn : T n * B n = 0 := by
        change T n * (T (n + 1) - T n) = 0
        rw [mul_sub, (hT_mono n).mul_eq, (hT_proj n).isIdempotentElem.eq, sub_self]
      calc B m * B n = (B m * T n) * B n := by rw [hm_le.mul_eq]
        _ = B m * (T n * B n) := mul_assoc _ _ _
        _ = 0 := by rw [hTn_Bn, mul_zero]
    have hB_sum : ∀ m, ∑ i ∈ Finset.range m, B i = T m := fun m ↦ by
      induction m with
      | zero => simp [T, dyadicPartialJoin]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        change T m + (T (m + 1) - T m) = T (m + 1)
        abel
    have hB_sup : projSupFamily B = S N := by
      apply Subtype.ext; rw [projSupFamily_def, projSupFamily_def]
      refine starProjection_congr_eq_ii1 (le_antisymm ?_ ?_)
      · refine Submodule.topologicalClosure_minimal _ (iSup_le fun m ↦
          Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
          (Submodule.isClosed_topologicalClosure _)
        let K₂ := (⨆ j : {j : ℕ // N ≤ j},
          ((P j.val : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
        have hT_le_K₂ : ∀ k : ℕ, ((T k : M) : H →L[ℂ] H).range ≤ K₂ := fun k ↦ by
          induction k with
          | zero =>
            rintro _ ⟨x, rfl⟩
            change ((0 : H →L[ℂ] H) x) ∈ K₂
            simp
          | succ k _ =>
            have hT_rng : ((T (k + 1) : M) : H →L[ℂ] H).range =
                (((T k : M) : H →L[ℂ] H).range.topologicalClosure ⊔
                  ((p_seq k : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
              change ((projJoin (T k) (p_seq k) : M) : H →L[ℂ] H).range = _
              rw [projJoin_def, Submodule.range_starProjection]
            rw [hT_rng]
            refine Submodule.topologicalClosure_minimal _ (sup_le ?_ ?_)
              (Submodule.isClosed_topologicalClosure _)
            · exact Submodule.topologicalClosure_minimal _ ‹_›
                (Submodule.isClosed_topologicalClosure _)
            · refine Submodule.topologicalClosure_mono ?_
              exact (Submodule.le_topologicalClosure _).trans
                (le_iSup (fun j : {j : ℕ // N ≤ j} ↦
                  ((P j.val : M) : H →L[ℂ] H).range.topologicalClosure)
                  ⟨N + k, Nat.le_add_right N k⟩)
        rintro _ ⟨x, rfl⟩
        exact hT_le_K₂ (m + 1) ⟨(B m).val x, DFunLike.congr_fun
          (congrArg Subtype.val ((hB_le_T m).mul_eq_right (hB_proj m) (hT_proj (m + 1)))) x⟩
      · refine Submodule.topologicalClosure_minimal _ (iSup_le fun j ↦
          Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
          (Submodule.isClosed_topologicalClosure _)
        rintro _ ⟨x, rfl⟩
        let m : ℕ := j.val - N
        have hm_eq : N + m = j.val := Nat.add_sub_of_le j.property
        have hP_le : StarProjection.ProjLe (P j.val) (T (m + 1)) := by
          rw [← hm_eq]; exact hp_le_T m
        have hP_rng : ((P j.val : M) : H →L[ℂ] H) x =
            (T (m + 1)).val (((P j.val : M) : H →L[ℂ] H) x) :=
          (DFunLike.congr_fun (congrArg Subtype.val
            (hP_le.mul_eq_right (hP j.val) (hT_proj (m + 1)))) x).symm
        change ((P j.val : M) : H →L[ℂ] H) x ∈ _
        rw [hP_rng, ← hB_sum (m + 1),
          show (∑ i ∈ Finset.range (m + 1), B i : M).val =
            ∑ i ∈ Finset.range (m + 1), (B i).val from map_sum M.toStarSubalgebra.subtype B _,
          FunLike.coe_sum, Finset.sum_apply]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.le_topologicalClosure _ ?_
        exact Submodule.mem_iSup_of_mem i (Submodule.le_topologicalClosure _ ⟨(P j.val).val x, rfl⟩)
    have hB_sub : ∀ m, StarProjection.MurrayVonNeumannSubequiv (B m) (r (N + m)) := fun m ↦ by
      have h1 : StarProjection.MurrayVonNeumannEquiv (B m)
          (p_seq m - projMeet (p_seq m) (T m)) := by
        simpa only [B, T, dyadicPartialJoin, p_seq, projJoin_comm (dyadicPartialJoin _ m) _] using
          murrayVonNeumannEquiv_projJoin_sub_projMeet (hP (N + m)) (hT_proj m)
      have h2 : StarProjection.ProjLe (p_seq m - projMeet (p_seq m) (T m)) (p_seq m) := by
        rw [StarProjection.projLe_iff, sub_mul, (hP (N + m)).isIdempotentElem.eq,
          (projLe_projMeet_left (hP (N + m))).mul_eq]
      have hdiff_proj := (projLe_projMeet_left (hP (N + m))).isStarProjection_sub
        (isStarProjection_projMeet (p_seq m) (T m)) (hP (N + m))
      exact (h1.murrayVonNeumannSubequiv hdiff_proj).trans (hB_proj m) hdiff_proj
        ((h2.murrayVonNeumannSubequiv hdiff_proj).trans hdiff_proj (hP (N + m))
          (hP_sub_r (N + m)))
    choose t ht_proj ht_le hv_eq using hB_sub
    let v : ℕ → M := fun m ↦ (hv_eq m).normalizedWitness
    have hv_pi : ∀ m, IsStarPartialIsometry (v m) := fun m ↦
      (hv_eq m).isPartialIsometry_normalizedWitness (hB_proj m) (ht_proj m)
    have hv_src : ∀ m, star (v m) * v m = B m := fun m ↦
      (hv_eq m).star_normalizedWitness_mul_self (hB_proj m) (ht_proj m)
    have hv_rng : ∀ m, v m * star (v m) = t m := fun m ↦
      (hv_eq m).normalizedWitness_mul_star_self (hB_proj m) (ht_proj m)
    have ht_orth : ∀ i j : ℕ, i ≠ j → t i * t j = 0 := fun i j hij ↦ by
      have hij' : N + i ≠ N + j := by omega
      calc t i * t j = (t i * r (N + i)) * (r (N + j) * t j) := by
            rw [(ht_le i).mul_eq, (ht_le j).mul_eq_right (ht_proj j) (hr_proj (N + j))]
        _ = t i * ((r (N + i) * r (N + j)) * t j) := by simp only [mul_assoc]
        _ = 0 := by rw [hr_orth hij', zero_mul, mul_zero]
    have hv_orth : ∀ i j : ℕ, i ≠ j →
        (star (v i) * v i) * (star (v j) * v j) = 0 ∧
          (v i * star (v i)) * (v j * star (v j)) = 0 := fun i j hij ↦ by
      rw [hv_src i, hv_src j, hv_rng i, hv_rng j]
      exact ⟨hB_orth i j hij, ht_orth i j hij⟩
    obtain ⟨W, _, _, hW_src, hW_rng⟩ := exists_sotSum_indexed_partialIsometry v hv_pi hv_orth
    have hW_src_eq : star W * W = S N := by
      rw [hW_src, ← hB_sup]
      congr 1; funext m; exact hv_src m
    have hW_rng_eq : W * star W = projSupFamily t := by
      rw [hW_rng]
      congr 1; funext m; exact hv_rng m
    have hsup_t_le : StarProjection.ProjLe (projSupFamily t) (E0 N) :=
      projSupFamily_projLe ht_proj (hE0_proj N) fun m ↦
        (ht_le m).trans (hr_le_E0 (Nat.le_add_right N m))
    exact ⟨projSupFamily t, isStarProjection_projSupFamily t, hsup_t_le,
      ⟨W, hW_src_eq, hW_rng_eq⟩⟩
  let Q_inf : M := projInfFamily S
  have hQ_proj : IsStarProjection Q_inf := isStarProjection_projInfFamily S
  have hQ_sub_r : ∀ k : ℕ, StarProjection.MurrayVonNeumannSubequiv Q_inf (r k) := fun k ↦ by
    have hQ_le_S : StarProjection.ProjLe Q_inf (S (k + 1)) := projLe_projInfFamily S hS_proj (k + 1)
    exact (hQ_le_S.murrayVonNeumannSubequiv hQ_proj).trans hQ_proj (hS_proj (k + 1))
      ((hS_sub (k + 1)).trans (hS_proj (k + 1)) (hE0_proj (k + 1))
        ((hE0_equiv_r k).murrayVonNeumannSubequiv (hr_proj k)))
  let c : ℕ → M := fun k ↦ (hQ_sub_r k).subproj
  have hc_proj : ∀ k, IsStarProjection (c k) := fun k ↦
    (hQ_sub_r k).isStarProjection_subproj
  have hc_le : ∀ k, StarProjection.ProjLe (c k) (r k) := fun k ↦
    (hQ_sub_r k).projLe_subproj
  have hc_eq : ∀ k, StarProjection.MurrayVonNeumannEquiv Q_inf (c k) := fun k ↦
    (hQ_sub_r k).murrayVonNeumannEquiv_subproj
  have hc_orth : ∀ i j : ℕ, i ≠ j → c i * c j = 0 := fun i j hij ↦ by
    calc c i * c j = (c i * r i) * (r j * c j) := by
          rw [(hc_le i).mul_eq, (hc_le j).mul_eq_right (hc_proj j) (hr_proj j)]
      _ = c i * ((r i * r j) * c j) := by simp only [mul_assoc]
      _ = 0 := by rw [hr_orth hij, zero_mul, mul_zero]
  let u : ℕ → M := fun k ↦ (hc_eq k).normalizedWitness
  have hu_src : ∀ k, star (u k) * u k = Q_inf := fun k ↦
    (hc_eq k).star_normalizedWitness_mul_self hQ_proj (hc_proj k)
  have hu_rng : ∀ k, u k * star (u k) = c k := fun k ↦
    (hc_eq k).normalizedWitness_mul_star_self hQ_proj (hc_proj k)
  have hu_right : ∀ k, u k * Q_inf = u k := fun k ↦
    (hc_eq k).normalizedWitness_mul_right hQ_proj
  let v : ℕ → M := fun k ↦ u (k + 1) * star (u k)
  have hv_src : ∀ k, star (v k) * v k = c k := fun k ↦ by
    dsimp only [v]
    calc star (u (k + 1) * star (u k)) * (u (k + 1) * star (u k))
        = u k * (star (u (k + 1)) * u (k + 1)) * star (u k) := by
          rw [star_mul, star_star]; simp only [mul_assoc]
      _ = (u k * Q_inf) * star (u k) := by rw [hu_src (k + 1)]
      _ = c k := by rw [hu_right k, hu_rng k]
  have hv_rng : ∀ k, v k * star (v k) = c (k + 1) := fun k ↦ by
    dsimp only [v]
    calc u (k + 1) * star (u k) * star (u (k + 1) * star (u k))
        = u (k + 1) * (star (u k) * u k) * star (u (k + 1)) := by
          rw [star_mul, star_star]; simp only [mul_assoc]
      _ = (u (k + 1) * Q_inf) * star (u (k + 1)) := by rw [hu_src k]
      _ = c (k + 1) := by rw [hu_right (k + 1), hu_rng (k + 1)]
  have hv_pi : ∀ k, IsStarPartialIsometry (v k) := fun k ↦
    isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hv_src k ▸ hc_proj k)
  have hv_orth : ∀ i j : ℕ, i ≠ j →
      (star (v i) * v i) * (star (v j) * v j) = 0 ∧
        (v i * star (v i)) * (v j * star (v j)) = 0 := fun i j hij ↦ by
    rw [hv_src i, hv_src j, hv_rng i, hv_rng j]
    exact ⟨hc_orth i j hij, hc_orth (i + 1) (j + 1) (by omega)⟩
  obtain ⟨W, hW_pi, _, hW_src, hW_rng⟩ := exists_sotSum_indexed_partialIsometry v hv_pi hv_orth
  let C : M := projSupFamily c
  let C' : M := projSupFamily (fun k ↦ c (k + 1))
  have hC : IsStarProjection C := isStarProjection_projSupFamily c
  have hC' : IsStarProjection C' := isStarProjection_projSupFamily _
  have hW_src_eq : star W * W = C := by
    rw [hW_src]; congr 1; funext k; exact hv_src k
  have hW_rng_eq : W * star W = C' := by
    rw [hW_rng]; congr 1; funext k; exact hv_rng k
  have hC'_le_C : StarProjection.ProjLe C' C :=
    projSupFamily_projLe (fun k ↦ hc_proj (k + 1)) hC fun k ↦ projLe_projSupFamily c hc_proj (k + 1)
  have h1C_C' : (1 - C) * C' = 0 := by
    rw [sub_mul, one_mul, hC'_le_C.mul_eq_right hC' hC, sub_self]
  have h1C_W : (1 - C) * W = 0 := by
    calc (1 - C) * W = (1 - C) * ((W * star W) * W) := by rw [hW_pi.mul_star_mul_self]
      _ = ((1 - C) * C') * W := by rw [hW_rng_eq, mul_assoc]
      _ = 0 := by rw [h1C_C', zero_mul]
  have hW_1C : W * (1 - C) = 0 := by
    have hW_C : W * C = W := by rw [← hW_src_eq, ← mul_assoc, hW_pi.mul_star_mul_self]
    calc W * (1 - C) = W - W * C := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hW_C, sub_self]
  have hsW_1C : star W * (1 - C) = 0 := by
    simpa [star_mul, hC.one_sub.isSelfAdjoint.star_eq] using congrArg star h1C_W
  have h1C_sW : (1 - C) * star W = 0 := by
    simpa [star_mul, hC.one_sub.isSelfAdjoint.star_eq] using congrArg star hW_1C
  let V : M := (1 - C) + W
  have hV_src : star V * V = 1 := by
    dsimp only [V]
    rw [star_add, hC.one_sub.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
      hC.one_sub.isIdempotentElem.eq, h1C_W, hsW_1C, hW_src_eq, add_zero, zero_add,
      sub_add_cancel]
  have hV_rng : V * star V = (1 - C) + C' := by
    dsimp only [V]
    rw [star_add, hC.one_sub.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add,
      hC.one_sub.isIdempotentElem.eq, h1C_sW, hW_1C, hW_rng_eq, add_zero, zero_add]
  have hq_proj : IsStarProjection ((1 - C) + C') := hC.one_sub.add hC' h1C_C'
  have hq_eq_1 : (1 - C) + C' = 1 :=
    hfin.eq_of_projLe_of_equiv hq_proj (StarProjection.projLe_one_right _) ⟨V, hV_src, hV_rng⟩
  have hC'_eq_C : C' = C := by
    calc C' = (C - 1) + ((1 - C) + C') := by abel
      _ = (C - 1) + 1 := by rw [hq_eq_1]
      _ = C := by abel
  have hc0_C' : c 0 * C' = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hC' (hc_proj 0)
      (projSupFamily_mul_eq_zero (fun k ↦ hc_proj (k + 1)) (hc_proj 0) fun k ↦
        hc_orth (k + 1) 0 (by omega))
  have hc0_C : c 0 * C = c 0 := (projLe_projSupFamily c hc_proj 0).mul_eq
  have hc0_zero : c 0 = 0 := by rw [← hc0_C, ← hC'_eq_C, hc0_C']
  exact (StarProjection.murrayVonNeumannEquiv_zero_right_iff hQ_proj).mp (hc0_zero ▸ hc_eq 0)

private lemma matrixDoublingIter_single_zero (k s : ℕ) :
    matrixDoublingIter k s
        (Matrix.single ⟨0, by positivity⟩ ⟨0, by positivity⟩ (1 : ℂ)) =
      Matrix.diagonal (fun i : Fin (2 ^ (k + s)) ↦ if i.val < 2 ^ s then (1 : ℂ) else 0) := by
  induction s with
  | zero =>
    ext i j
    change Matrix.single (⟨0, by positivity⟩ : Fin (2 ^ (k + 0))) ⟨0, by positivity⟩ (1 : ℂ) i j = _
    rw [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases h2 : i = j
    · subst h2
      by_cases h3 : i.val < 2 ^ 0
      · have hi0 : (⟨0, by positivity⟩ : Fin (2 ^ (k + 0))) = i :=
          Fin.ext (Nat.lt_one_iff.mp (pow_zero 2 ▸ h3)).symm
        simp only [hi0, and_self, ↓reduceIte, h3]
      · have hne : (⟨0, by positivity⟩ : Fin (2 ^ (k + 0))) ≠ i := fun h ↦ by
          rw [pow_zero] at h3; exact h3 ((congrArg Fin.val h).symm ▸ Nat.zero_lt_one)
        simp only [hne, and_self, ↓reduceIte, h3]
    · simp only [h2, ↓reduceIte, ite_eq_right_iff]
      intro ⟨hi, hj⟩
      exact absurd (hi.symm.trans hj) h2
  | succ s ih =>
    change matrixDoubling (k + s) (matrixDoublingIter k s _) = _
    rw [ih]
    ext i j
    simp only [matrixDoubling_apply, Matrix.diagonal_apply]
    let pi := (dyadicEquiv (k + s) 1).symm i
    let pj := (dyadicEquiv (k + s) 1).symm j
    have hi_val : i.val = pi.1.val * 2 + pi.2.val := by
      have h1 := (dyadicEquiv_val (k + s) 1 pi.1 pi.2).symm.trans
        (congrArg Fin.val ((dyadicEquiv (k + s) 1).apply_symm_apply i))
      simpa only [pow_one] using h1.symm
    have hlt_iff : pi.1.val < 2 ^ s ↔ i.val < 2 ^ (s + 1) := by
      have hpi2 : pi.2.val < 2 := by simpa using pi.2.isLt
      rw [hi_val, pow_succ 2 s]
      omega
    by_cases h2 : pi.2 = pj.2
    · by_cases h1 : pi.1 = pj.1
      · have hij : i = j := (dyadicEquiv (k + s) 1).symm.injective (Prod.ext h1 h2)
        subst hij
        dsimp only [pi] at hlt_iff
        simp [hlt_iff]
      · have hij : i ≠ j := fun h ↦ h1 (congrArg Prod.fst (congrArg (dyadicEquiv (k + s) 1).symm h))
        dsimp only [pi, pj] at h1 h2
        simp [h1, h2, hij]
    · have hij : i ≠ j := fun h ↦ h2 (congrArg Prod.snd (congrArg (dyadicEquiv (k + s) 1).symm h))
      dsimp only [pi, pj] at h2
      simp [h2, hij]

private lemma matrixUnitsMap_coarsen_diag_lt {M : VonNeumannAlgebra H}
    {E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_compat : ∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    {k m : ℕ} (hkm : k ≤ m) :
    matrixUnitsMap (E m)
        (Matrix.diagonal (fun i : Fin (2 ^ m) ↦ if i.val < 2 ^ (m - k) then (1 : ℂ) else 0)) =
      E k ⟨0, by positivity⟩ ⟨0, by positivity⟩ := by
  have hsum : k + (m - k) = m := Nat.add_sub_of_le hkm
  have hm_eq : ∀ d : ℕ, m = d →
      matrixUnitsMap (E m)
          (Matrix.diagonal (fun i : Fin (2 ^ m) ↦ if i.val < 2 ^ (m - k) then (1 : ℂ) else 0)) =
        matrixUnitsMap (E d)
          (Matrix.diagonal (fun i : Fin (2 ^ d) ↦ if i.val < 2 ^ (m - k) then (1 : ℂ) else 0)) := by
    rintro d rfl; rfl
  rw [hm_eq (k + (m - k)) hsum.symm, ← matrixDoublingIter_single_zero k (m - k),
    matrixDoublingIter_compat (fun d X ↦ matrixUnitsMap (E d) X) hE_compat k (m - k),
    matrixUnitsMap_single, one_smul]

/-- **Spectral truncation in matched dyadic towers:** given a small-`‖·‖₂` matrix difference
`D` at dyadic level `m` in `(T, τ)` (`‖τ.toGNS (matrixUnitsMap (E_N m) D)‖ < 2^{-(2j+2)}`),
there exists a $*$-projection `P ∈ M` subequivalent to `E_M (j+1) 0 0` such that
`‖matrixUnitsMap (E_M m) D * (1 - P)‖ ≤ 2^{-(j+1)}`. -/
theorem exists_trunc_proj_of_norm_toGNS_lt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    {M : VonNeumannAlgebra H₂}
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    (hEM_mul : ∀ k i j p q, E_M k i j * E_M k p q = if j = p then E_M k i q else 0)
    (hEM_sum : ∀ k, ∑ i : Fin (2 ^ k), E_M k i i = 1)
    (hEM_compat : ∀ k X,
      matrixUnitsMap (E_M (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_M k) X)
    {m j : ℕ} (D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (hL2 : ‖τ.toGNS (matrixUnitsMap (E_N m) D)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 2)) :
    ∃ P : M, IsStarProjection P ∧
      StarProjection.MurrayVonNeumannSubequiv P
        (E_M (j + 1) ⟨0, by positivity⟩ ⟨0, by positivity⟩) ∧
      ‖matrixUnitsMap (E_M m) D * (1 - P)‖ ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by
  classical
  let N : ℕ := 2 ^ m
  have hN_pos : 0 < N := by positivity
  let Hmat : Matrix (Fin N) (Fin N) ℂ := Dᴴ * D
  have hH : Hmat.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self D
  let U : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
  let μ : Fin N → ℝ := hH.eigenvalues
  have hμ_nn : ∀ i : Fin N, 0 ≤ μ i := fun i ↦ by
    have h1 := hH.eigenvalues_eq i
    have hdot : dotProduct (star ⇑(hH.eigenvectorBasis i))
          (Hmat *ᵥ ⇑(hH.eigenvectorBasis i)) =
        dotProduct (D *ᵥ ⇑(hH.eigenvectorBasis i))
          (star (D *ᵥ ⇑(hH.eigenvectorBasis i))) := by
      dsimp only [Hmat]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, dotProduct_comm]
    let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (D *ᵥ ⇑(hH.eigenvectorBasis i))
    rw [hdot, ← EuclideanSpace.inner_eq_star_dotProduct (x := v) (y := v),
      inner_self_eq_norm_sq (𝕜 := ℂ)] at h1
    change 0 ≤ hH.eigenvalues i
    rw [h1]; positivity
  set ε : ℝ := (2 : ℝ)⁻¹ ^ (j + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_sq : ε ^ 2 = (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
    dsimp only [ε]; rw [← pow_mul]; ring_nf
  let S : Finset (Fin N) := Finset.univ.filter (fun i ↦ ε ^ 2 < μ i)
  let dP : Fin N → ℂ := fun i ↦ if i ∈ S then 1 else 0
  let Pmat : Matrix (Fin N) (Fin N) ℂ := U.val * Matrix.diagonal dP * U.valᴴ
  have hPmat_idem : Pmat * Pmat = Pmat := by
    have hd_sq : Matrix.diagonal dP * Matrix.diagonal dP = Matrix.diagonal dP := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp only [dP]; split_ifs <;> simp
    calc Pmat * Pmat
        = U.val * Matrix.diagonal dP * (U.valᴴ * U.val) * Matrix.diagonal dP * U.valᴴ := by
          dsimp only [Pmat]; simp only [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal dP * Matrix.diagonal dP) * U.valᴴ := by
          rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Pmat := by rw [hd_sq]
  have hPmat_sa : Pmatᴴ = Pmat := by
    dsimp only [Pmat]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hsd : star dP = dP := by ext i; dsimp only [dP, Pi.star_apply]; split_ifs <;> simp
    rw [hsd]
  let P : M := matrixUnitsMap (E_M m) Pmat
  have hP_proj : IsStarProjection P :=
    ⟨by change matrixUnitsMap (E_M m) Pmat * matrixUnitsMap (E_M m) Pmat = _;
        rw [← matrixUnitsMap_mul (hEM_mul m), hPmat_idem],
      by change star (matrixUnitsMap (E_M m) Pmat) = P
         exact (matrixUnitsMap_star (hEM_star m) Pmat).symm.trans (by rw [hPmat_sa])⟩
  have hH_diag : Hmat = U.val * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * U.valᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  have htr_Hmat : (Hmat.trace).re = ∑ i : Fin N, μ i := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [μ]
  have hL2_sq : (N : ℝ)⁻¹ * (Hmat.trace).re < (2 : ℝ)⁻¹ ^ (4 * j + 4) := by
    rw [← norm_toGNS_matrixUnitsMap_sq hN_pos hτ.map_mul_comm hτ.map_one (hEN_star m) (hEN_mul m)
      (hEN_sum m) D]
    have h1 := pow_lt_pow_left₀ hL2 (norm_nonneg _) (by norm_num : 2 ≠ 0)
    have h2 : ((2 : ℝ)⁻¹ ^ (2 * j + 2)) ^ 2 = (2 : ℝ)⁻¹ ^ (4 * j + 4) := by
      rw [← pow_mul]; ring_nf
    exact h2 ▸ h1
  have htr_lt : (Hmat.trace).re < (N : ℝ) * (2 : ℝ)⁻¹ ^ (4 * j + 4) := by
    have hN_R : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have := mul_lt_mul_of_pos_left hL2_sq hN_R
    rwa [← mul_assoc, mul_inv_cancel₀ hN_R.ne', one_mul] at this
  have hS_card_bound : (S.card : ℝ) * ε ^ 2 ≤ (Hmat.trace).re := by
    rw [htr_Hmat]
    calc (S.card : ℝ) * ε ^ 2 = ∑ _i ∈ S, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, μ i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : Fin N, μ i := Finset.sum_le_univ_sum_of_nonneg hμ_nn
  have hS_lt : (S.card : ℝ) < (2 ^ m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
    have hmul : (S.card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) <
        ((2 ^ m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2)) * (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
      calc (S.card : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) = (S.card : ℝ) * ε ^ 2 := by rw [hε_sq]
        _ ≤ (Hmat.trace).re := hS_card_bound
        _ < (N : ℝ) * (2 : ℝ)⁻¹ ^ (4 * j + 4) := htr_lt
        _ = ((2 ^ m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2)) * (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
          dsimp only [N]; push_cast; rw [mul_assoc, ← pow_add]; ring_nf
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hP_sub : StarProjection.MurrayVonNeumannSubequiv P
      (E_M (j + 1) ⟨0, by positivity⟩ ⟨0, by positivity⟩) := by
    by_cases hm : j + 1 ≤ m
    · have hS_le_pow : S.card ≤ 2 ^ (m - (j + 1)) := by
        have hlt_real : (S.card : ℝ) < (2 ^ (m - (j + 1)) : ℝ) := by
          have hpow : (2 ^ m : ℝ) = (2 ^ (m - (j + 1)) : ℝ) * (2 ^ (j + 1) : ℝ) := by
            rw [← pow_add, Nat.sub_add_cancel hm]
          have hle1 : (2 ^ (m - (j + 1)) : ℝ) * (2 ^ (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) =
              (2 ^ (m - (j + 1)) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
            have hinv : (2 ^ (j + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) = (2 : ℝ)⁻¹ ^ (j + 1) := by
              rw [inv_pow, inv_pow]
              have h2 : (2 : ℝ) ^ (2 * j + 2) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) := by
                rw [← pow_add]; ring_nf
              rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            rw [mul_assoc, hinv]
          have hpow_le : (2 ^ (m - (j + 1)) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) ≤
              (2 ^ (m - (j + 1)) : ℝ) :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
          exact hS_lt.trans_le (by rw [hpow, hle1]; exact hpow_le)
        exact (Nat.lt_of_not_ge fun hge ↦ by
          have h1 : ((2 ^ (m - (j + 1)) : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hge
          push_cast at h1; linarith).le
      let T₀ : Finset (Fin N) := Finset.univ.filter (fun i ↦ i.val < 2 ^ (m - (j + 1)))
      have hT₀_card : T₀.card = 2 ^ (m - (j + 1)) := by
        have hleN : 2 ^ (m - (j + 1)) ≤ N :=
          Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m (j + 1))
        let f : Fin (2 ^ (m - (j + 1))) → Fin N := fun a ↦ ⟨a.val, lt_of_lt_of_le a.isLt hleN⟩
        have hbij : T₀ = Finset.univ.image f := by
          ext i; simp only [T₀, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
        have hinj : Function.Injective f := fun a b h ↦
          Fin.ext (by simpa [f] using congrArg Fin.val h)
        rw [hbij, Finset.card_image_of_injective Finset.univ hinj,
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq (hT₀_card.symm ▸ hS_le_pow)
      let eST : ↥S ≃ ↥T' := Fintype.equivOfCardEq (by simp [hT'_card])
      let Vmat : Matrix (Fin N) (Fin N) ℂ := ∑ s : S, Matrix.single (eST s).val s.val 1
      have hV_star_V : Vmatᴴ * Vmat = Matrix.diagonal dP := by
        dsimp only [Vmat]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
        ext a b
        rw [Matrix.sum_apply, Matrix.diagonal_apply]
        have hterm : ∀ s : S,
            (Matrix.single (eST s).val s.val (1 : ℂ))ᴴ *
              (∑ t : S, Matrix.single (eST t).val t.val (1 : ℂ)) =
              Matrix.single s.val s.val 1 := fun s ↦ by
          rw [Matrix.conjTranspose_single, star_one, Finset.mul_sum, Finset.sum_eq_single s]
          · rw [Matrix.single_mul_single_same, one_mul]
          · intro t _ hts
            have hne : (eST s).val ≠ (eST t).val := fun h ↦ hts (eST.injective (Subtype.ext h)).symm
            simp [hne]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        simp_rw [hterm, Matrix.single_apply]
        by_cases hab : a = b
        · subst hab
          by_cases ha : a ∈ S
          · rw [Finset.sum_eq_single ⟨a, ha⟩]
            · simp [dP, ha]
            · intro s _ hs; have hne : s.val ≠ a := fun h ↦ hs (Subtype.ext h)
              simp [hne]
            · simp
          · have hzero : ∑ s : S, (if s.val = a ∧ s.val = a then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun s _ ↦ by
                split_ifs with h
                · exact absurd (h.1 ▸ s.property) ha
                · rfl
            rw [hzero]; simp [dP, ha]
        · have hzero : ∑ s : S, (if s.val = a ∧ s.val = b then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              split_ifs with h
              · exact absurd (h.1.symm.trans h.2) hab
              · rfl
          rw [hzero]; simp [hab]
      have hV_V_star : Vmat * Vmatᴴ =
          Matrix.diagonal (fun k ↦ if k ∈ T' then (1 : ℂ) else 0) := by
        dsimp only [Vmat]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
        ext a b
        rw [Matrix.sum_apply, Matrix.diagonal_apply]
        have hterm : ∀ s : S,
            Matrix.single (eST s).val s.val (1 : ℂ) *
              (∑ t : S, (Matrix.single (eST t).val t.val (1 : ℂ))ᴴ) =
              Matrix.single (eST s).val (eST s).val 1 := fun s ↦ by
          rw [Finset.mul_sum, Finset.sum_eq_single s]
          · rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
          · intro t _ hts
            rw [Matrix.conjTranspose_single, star_one]
            have hne : s.val ≠ t.val := fun h ↦ hts (Subtype.ext h).symm
            simp [hne]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        simp_rw [hterm, Matrix.single_apply]
        by_cases hab : a = b
        · subst hab
          by_cases ha : a ∈ T'
          · rw [Finset.sum_eq_single (eST.symm ⟨a, ha⟩)]
            · simp [ha]
            · intro s _ hs
              have hne : (eST s).val ≠ a := fun h ↦ hs (by
                apply eST.injective; exact Subtype.ext (by simp [h]))
              simp [hne]
            · simp
          · have hzero : ∑ s : S, (if (eST s).val = a ∧ (eST s).val = a then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun s _ ↦ by
                split_ifs with h
                · exact absurd (h.1 ▸ (eST s).property) ha
                · rfl
            rw [hzero]; simp [ha]
        · have hzero : ∑ s : S, (if (eST s).val = a ∧ (eST s).val = b then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              split_ifs with h
              · exact absurd (h.1.symm.trans h.2) hab
              · rfl
          rw [hzero]; simp [hab]
      let Wmat : Matrix (Fin N) (Fin N) ℂ := Vmat * U.valᴴ
      let W : M := matrixUnitsMap (E_M m) Wmat
      let Rmat : Matrix (Fin N) (Fin N) ℂ :=
        Matrix.diagonal (fun k ↦ if k ∈ T' then (1 : ℂ) else 0)
      let R : M := matrixUnitsMap (E_M m) Rmat
      have hW_src : star W * W = P := by
        rw [← matrixUnitsMap_star (hEM_star m), ← matrixUnitsMap_mul (hEM_mul m)]
        congr 1; dsimp only [Wmat, Pmat]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc U.val * Vmatᴴ * (Vmat * U.valᴴ)
            = U.val * (Vmatᴴ * Vmat) * U.valᴴ := by simp only [Matrix.mul_assoc]
          _ = U.val * Matrix.diagonal dP * U.valᴴ := by rw [hV_star_V]
      have hW_rng : W * star W = R := by
        rw [← matrixUnitsMap_star (hEM_star m), ← matrixUnitsMap_mul (hEM_mul m)]
        congr 1; dsimp only [Wmat, Rmat]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Vmat * U.valᴴ * (U.val * Vmatᴴ)
            = Vmat * (U.valᴴ * U.val) * Vmatᴴ := by simp only [Matrix.mul_assoc]
          _ = Vmat * Vmatᴴ := by
            rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self, Matrix.mul_one]
          _ = _ := hV_V_star
      have hR_proj : IsStarProjection R := by
        refine ⟨?_, ?_⟩
        · change matrixUnitsMap (E_M m) Rmat * matrixUnitsMap (E_M m) Rmat = _
          rw [← matrixUnitsMap_mul (hEM_mul m)]
          congr 1; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp
        · change star (matrixUnitsMap (E_M m) Rmat) = R
          refine (matrixUnitsMap_star (hEM_star m) Rmat).symm.trans ?_
          congr 1; rw [Matrix.diagonal_conjTranspose]; congr 1
          ext k; dsimp only [Pi.star_apply]; split_ifs <;> simp
      have hR_le : StarProjection.ProjLe R
          (E_M (j + 1) ⟨0, by positivity⟩ ⟨0, by positivity⟩) := by
        rw [StarProjection.projLe_iff, ← matrixUnitsMap_coarsen_diag_lt hEM_compat hm,
          ← matrixUnitsMap_mul (hEM_mul m)]
        congr 1
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext k
        by_cases hk : k ∈ T'
        · have hk0 : k.val < 2 ^ (m - (j + 1)) := (Finset.mem_filter.mp (hT'_sub hk)).2
          simp [hk, hk0]
        · simp [hk]
      exact ⟨R, hR_proj, hR_le, ⟨W, hW_src, hW_rng⟩⟩
    · have hm_lt : m ≤ j := by omega
      have hS_lt1 : (S.card : ℝ) < 1 := by
        have hpow_le : (2 ^ m : ℝ) ≤ (2 ^ j : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm_lt
        have hprod : (2 ^ j : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) = (2 : ℝ)⁻¹ ^ (j + 2) := by
          rw [inv_pow, inv_pow]
          have h2 : (2 : ℝ) ^ (2 * j + 2) = (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 2) := by
            rw [← pow_add]; ring_nf
          rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hlt_half : (2 : ℝ)⁻¹ ^ (j + 2) < 1 :=
          pow_lt_one₀ (by positivity) (by norm_num) (by omega)
        calc (S.card : ℝ) < (2 ^ m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) := hS_lt
          _ ≤ (2 ^ j : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 2) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (j + 2) := hprod
          _ < 1 := hlt_half
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by
        by_contra h0
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        linarith)
      have hP0 : P = 0 := by
        have hPmat0 : Pmat = 0 := by
          have hd0 : dP = 0 := by ext i; simp [dP, hS_empty]
          simp [Pmat, hd0]
        simp [P, hPmat0]
      rw [hP0]
      refine ⟨0, IsStarProjection.zero M, StarProjection.projLe_zero_left _,
        StarProjection.murrayVonNeumannEquiv_refl (.zero M)⟩
  refine ⟨P, hP_proj, hP_sub, ?_⟩
  have h1P_eq : 1 - P = matrixUnitsMap (E_M m) (1 - Pmat) := by
    rw [matrixUnitsMap_sub, matrixUnitsMap_one (E_M m) (hEM_sum m)]
  rw [h1P_eq, ← matrixUnitsMap_mul (hEM_mul m)]
  refine (norm_matrixUnitsMap_le_of_tower (hEM_star m) (hEM_mul m) _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hε_pos.le fun v ↦ ?_
  let w := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (D * (1 - Pmat)) v
  have hw_sq : ‖w‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    let d_rem : Fin N → ℂ := fun i ↦ if i ∈ S then 0 else (μ i : ℂ)
    have h1P_diag : 1 - Pmat =
        U.val * Matrix.diagonal (fun i ↦ 1 - dP i) * U.valᴴ := by
      have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) =
          U.val * Matrix.diagonal (fun _ : Fin N ↦ (1 : ℂ)) * U.valᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, show U.valᴴ = (star U).val from rfl,
          Unitary.coe_mul_star_self]
      conv_lhs => rw [hU1]; dsimp only [Pmat]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    have hquad_mat : (1 - Pmat)ᴴ * Hmat * (1 - Pmat) = U.val * Matrix.diagonal d_rem * U.valᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPmat_sa, h1P_diag, hH_diag]
      have hU1 : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
      calc U.val * Matrix.diagonal (fun i ↦ 1 - dP i) * U.valᴴ *
            (U.val * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * U.valᴴ) *
            (U.val * Matrix.diagonal (fun i ↦ 1 - dP i) * U.valᴴ)
          = U.val * Matrix.diagonal (fun i ↦ 1 - dP i) * (U.valᴴ * U.val) *
              Matrix.diagonal (fun i ↦ (μ i : ℂ)) * (U.valᴴ * U.val) *
              Matrix.diagonal (fun i ↦ 1 - dP i) * U.valᴴ := by simp only [Matrix.mul_assoc]
        _ = U.val * (Matrix.diagonal (fun i ↦ 1 - dP i) *
              Matrix.diagonal (fun i ↦ (μ i : ℂ)) *
              Matrix.diagonal (fun i ↦ 1 - dP i)) * U.valᴴ := by
            rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U.val * Matrix.diagonal d_rem * U.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            refine congrArg (· * U.valᴴ) (congrArg (U.val * ·) (congrArg Matrix.diagonal ?_))
            funext i
            dsimp only [dP, d_rem]
            by_cases hi : i ∈ S <;> simp [hi]
    let y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (U.valᴴ *ᵥ v.ofLp)
    have hy_norm : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
      have hC : ((‖y‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.coe_algebraMap,
          ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change (U.valᴴ *ᵥ v.ofLp) ⬝ᵥ star (U.valᴴ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ star v.ofLp
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.vecMul_one,
          dotProduct_comm]
      exact_mod_cast hC
    have hw_inner : ((‖w‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin N, d_rem i * ((‖y.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
        EuclideanSpace.inner_eq_star_dotProduct]
      have hw_coe : w.ofLp = (D * (1 - Pmat)) *ᵥ v.ofLp := rfl
      rw [hw_coe]
      have hdot1 : (D * (1 - Pmat)) *ᵥ v.ofLp ⬝ᵥ star ((D * (1 - Pmat)) *ᵥ v.ofLp) =
          star v.ofLp ⬝ᵥ (((1 - Pmat)ᴴ * Hmat * (1 - Pmat)) *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
        dsimp only [Hmat]
        simp only [← Matrix.mulVec_mulVec, Matrix.conjTranspose_mul]
      rw [hdot1, hquad_mat]
      simp only [← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec]
      have hstar_vec : star v.ofLp ᵥ* U.val = star (U.valᴴ *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hstar_vec]
      change dotProduct (star y.ofLp) (Matrix.diagonal d_rem *ᵥ y.ofLp) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, mul_left_comm, mul_comm (star (y.ofLp i)) (y.ofLp i), Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    have hw_re : ‖w‖ ^ 2 = ∑ i : Fin N, (if i ∈ S then 0 else μ i) * ‖y.ofLp i‖ ^ 2 := by
      have h := congrArg Complex.re hw_inner
      rw [Complex.ofReal_re, Complex.re_sum] at h
      refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [d_rem]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc ‖w‖ ^ 2 = ∑ i : Fin N, (if i ∈ S then 0 else μ i) * ‖y.ofLp i‖ ^ 2 := hw_re
      _ ≤ ∑ i : Fin N, ε ^ 2 * ‖y.ofLp i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases hi : i ∈ S
          · simp [hi, sq_nonneg]
          · simp only [hi, ↓reduceIte]
            have hle : μ i ≤ ε ^ 2 := by
              by_contra hgt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩)
            exact hle
      _ = ε ^ 2 * ∑ i : Fin N, ‖y.ofLp i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ε ^ 2 * ‖y‖ ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]
      _ = (ε * ‖v‖) ^ 2 := by rw [hy_norm, mul_pow]
  have hnn : 0 ≤ ε * ‖v‖ := mul_nonneg hε_pos.le (norm_nonneg v)
  exact (sq_le_sq₀ (norm_nonneg w) hnn).mp hw_sq

end DyadicLimsup

end VonNeumannAlgebra
