/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Algebraic Pfaffians, Congruence Law, and Cayley's Identity `Pf(A)² = det(A)`

This module develops the (under standard Lean axioms) algebraic theory of the Pfaffian of an
even-dimensional real
matrix:

* `ProbabilityTheory.pfaffian`: algebraic Pfaffian of a `2m × 2m` real matrix.
* `ProbabilityTheory.pfaffian_congr`: congruence law `pfaffian (Pᵀ * A * P) = P.det * pfaffian A`.
* `ProbabilityTheory.pfaffian_sq_eq_det`: Cayley's identity `(pfaffian A) ^ 2 = A.det` for
  skew-symmetric real matrices `Aᵀ = -A`.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace ProbabilityTheory

/-- The algebraic **Pfaffian** of a `2m × 2m` real matrix `A`:
`Pf(A) = (2^m * m!)⁻¹ * ∑ σ, sgn(σ) * ∏ r : Fin m, A (σ (2r)) (σ (2r+1))`. -/
def pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign σ : ℝ) *
        ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)

/-- Definitional expansion of `ProbabilityTheory.pfaffian`. -/
theorem pfaffian_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    pfaffian A = ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
  rfl

/-- The Pfaffian of the `0 × 0` matrix is `1`. -/
@[simp] theorem pfaffian_zero_dim (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℝ) :
    pfaffian A = 1 := by
  simp [pfaffian_def]

/-- The Pfaffian of the zero `2(m+1) × 2(m+1)` matrix is `0`. -/
@[simp] theorem pfaffian_zero_succ (m : ℕ) :
    pfaffian (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ) = 0 := by
  rw [pfaffian_def]; simp

private lemma fin_mk_eq {n a : ℕ} {ha : a < n} {i : Fin n} (h : a = i.val) :
    (⟨a, ha⟩ : Fin n) = i := Fin.ext h

private lemma fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)

private lemma pfaffian_prod_update_split {m : ℕ} [DecidableEq (Fin (2 * m))]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (σ : Equiv.Perm (Fin (2 * m)))
    (v : Fin (2 * m) → (Fin (2 * m) → ℝ)) (k : Fin (2 * m)) (w : Fin (2 * m) → ℝ) :
    let r₀ : Fin m := ⟨(σ.symm k).val / 2, by omega⟩
    ∏ r : Fin m, (Function.update v k w (σ ⟨2 * r.val, by omega⟩) ⬝ᵥ
        (A *ᵥ Function.update v k w (σ ⟨2 * r.val + 1, by omega⟩))) =
      (Function.update v k w (σ ⟨2 * r₀.val, by omega⟩) ⬝ᵥ
        (A *ᵥ Function.update v k w (σ ⟨2 * r₀.val + 1, by omega⟩))) *
      ∏ r ∈ Finset.univ.erase r₀, (v (σ ⟨2 * r.val, by omega⟩) ⬝ᵥ
        (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩))) := by
  intro r₀
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  congr 1; refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
  have h1 : σ ⟨2 * r.val, by omega⟩ ≠ k := fun h ↦ by
    have := congrArg (fun x ↦ (σ.symm x).val) h
    simp only [Equiv.symm_apply_apply] at this
    exact hne (Fin.ext (by dsimp only [r₀]; omega))
  have h2 : σ ⟨2 * r.val + 1, by omega⟩ ≠ k := fun h ↦ by
    have := congrArg (fun x ↦ (σ.symm x).val) h
    simp only [Equiv.symm_apply_apply] at this
    exact hne (Fin.ext (by dsimp only [r₀]; omega))
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

private def pfaffianAlt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    (Fin (2 * m) → ℝ) [⋀^Fin (2 * m)]→ₗ[ℝ] ℝ where
  toFun v := ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign σ : ℝ) *
        ∏ r : Fin m,
          (v (σ ⟨2 * r.val, by omega⟩) ⬝ᵥ (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)))
  map_update_add' := by
    intro _ v k x y
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_add]; congr 1
    rw [pfaffian_prod_update_split A σ v k (x + y), pfaffian_prod_update_split A σ v k x,
      pfaffian_prod_update_split A σ v k y, ← add_mul]
    congr 1
    by_cases he : (σ.symm k).val % 2 = 0
    · have h1 : σ ⟨2 * ((σ.symm k).val / 2), by omega⟩ = k := by
        rw [fin_mk_eq (i := σ.symm k) (by omega)]; exact σ.apply_symm_apply k
      have h2 : σ ⟨2 * ((σ.symm k).val / 2) + 1, by omega⟩ ≠ k := fun h ↦ by
        have := congrArg (fun z ↦ (σ.symm z).val) h
        simp only [Equiv.symm_apply_apply] at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h2, add_dotProduct]
    · have h1 : σ ⟨2 * ((σ.symm k).val / 2), by omega⟩ ≠ k := fun h ↦ by
        have := congrArg (fun z ↦ (σ.symm z).val) h
        simp only [Equiv.symm_apply_apply] at this; omega
      have h2 : σ ⟨2 * ((σ.symm k).val / 2) + 1, by omega⟩ = k := by
        rw [fin_mk_eq (i := σ.symm k) (by omega)]; exact σ.apply_symm_apply k
      simp only [h2, Function.update_self, Function.update_of_ne h1, Matrix.mulVec_add,
        dotProduct_add]
  map_update_smul' := by
    intro _ v k c x
    simp only [smul_eq_mul, RingHom.id_apply]
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    conv_rhs => rw [mul_left_comm]
    congr 1
    rw [pfaffian_prod_update_split A σ v k (c • x), pfaffian_prod_update_split A σ v k x,
      ← mul_assoc]
    congr 1
    by_cases he : (σ.symm k).val % 2 = 0
    · have h1 : σ ⟨2 * ((σ.symm k).val / 2), by omega⟩ = k := by
        rw [fin_mk_eq (i := σ.symm k) (by omega)]; exact σ.apply_symm_apply k
      have h2 : σ ⟨2 * ((σ.symm k).val / 2) + 1, by omega⟩ ≠ k := fun h ↦ by
        have := congrArg (fun z ↦ (σ.symm z).val) h
        simp only [Equiv.symm_apply_apply] at this; omega
      simp only [h1, Function.update_self, Function.update_of_ne h2, smul_dotProduct, smul_eq_mul]
    · have h1 : σ ⟨2 * ((σ.symm k).val / 2), by omega⟩ ≠ k := fun h ↦ by
        have := congrArg (fun z ↦ (σ.symm z).val) h
        simp only [Equiv.symm_apply_apply] at this; omega
      have h2 : σ ⟨2 * ((σ.symm k).val / 2) + 1, by omega⟩ = k := by
        rw [fin_mk_eq (i := σ.symm k) (by omega)]; exact σ.apply_symm_apply k
      simp only [h2, Function.update_self, Function.update_of_ne h1, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    set S : ℝ := ∑ σ : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign σ : ℝ) *
        ∏ r : Fin m,
          (v (σ ⟨2 * r.val, by omega⟩) ⬝ᵥ (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)))
    suffices hS : S = -S by simp [S, show S = 0 by linarith]
    conv_lhs => rw [show S = ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign (Equiv.swap i j * σ) : ℝ) *
          ∏ r : Fin m, (v ((Equiv.swap i j * σ) ⟨2 * r.val, by omega⟩) ⬝ᵥ
            (A *ᵥ v ((Equiv.swap i j * σ) ⟨2 * r.val + 1, by omega⟩))) from
      (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) _).symm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsw (a : Fin (2 * m)) : v ((Equiv.swap i j * σ) a) = v (σ a) := by
      rw [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases h1 : σ a = i
      · rw [h1, Equiv.swap_apply_left, hv]
      · by_cases h2 : σ a = j
        · rw [h2, Equiv.swap_apply_right, hv]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsgn : (Equiv.Perm.sign (Equiv.swap i j * σ) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one]
      push_cast; ring
    simp_rw [hsw, hsgn]; ring

/-- **Pfaffian congruence identity**: for every `2m × 2m` real matrices `A` and `P`,
`pfaffian (Pᵀ * A * P) = P.det * pfaffian A`. -/
theorem pfaffian_congr {m : ℕ} (A P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    pfaffian (Pᵀ * A * P) = P.det * pfaffian A := by
  have hcomp := congrFun (congrArg DFunLike.coe
    (AlternatingMap.compLinearMap_eq_det_smul (Pi.basisFun ℝ (Fin (2 * m)))
      (pfaffianAlt A) P.mulVecLin)) (Pi.basisFun ℝ (Fin (2 * m)))
  simp only [AlternatingMap.compLinearMap_apply, smul_apply, smul_eq_mul,
    Matrix.det_mulVecLin] at hcomp
  have hlhs : (pfaffianAlt A) (fun i ↦ P.mulVecLin (Pi.basisFun ℝ (Fin (2 * m)) i)) =
      pfaffian (Pᵀ * A * P) := by
    rw [pfaffian_def]; dsimp only [pfaffianAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hcol (k : Fin (2 * m)) : P.mulVecLin (Pi.basisFun ℝ (Fin (2 * m)) k) = Pᵀ k := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hcol, hcol]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hrhs : (pfaffianAlt A) (Pi.basisFun ℝ (Fin (2 * m))) = pfaffian A := by
    rw [pfaffian_def]; dsimp only [pfaffianAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  rwa [hlhs, hrhs] at hcomp

private def swapPair {m : ℕ} (r₀ : Fin (m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) :=
  if r₀.val = 0 then 1
  else Equiv.swap ⟨0, by omega⟩ ⟨2 * r₀.val, by omega⟩ *
    Equiv.swap ⟨1, by omega⟩ ⟨2 * r₀.val + 1, by omega⟩

private lemma swapPair_sign {m : ℕ} (r₀ : Fin (m + 1)) :
    Equiv.Perm.sign (swapPair r₀) = 1 := by
  dsimp only [swapPair]; split_ifs with h0
  · simp
  · rw [map_mul, Equiv.Perm.sign_swap (fin_mk_ne (by omega)),
      Equiv.Perm.sign_swap (fin_mk_ne (by omega))]; simp

private lemma swapPair_apply_eval {m : ℕ} (r₀ : Fin (m + 1)) :
    swapPair r₀ ⟨0, by omega⟩ = ⟨2 * r₀.val, by omega⟩ ∧
    swapPair r₀ ⟨1, by omega⟩ = ⟨2 * r₀.val + 1, by omega⟩ ∧
    swapPair r₀ ⟨2 * r₀.val, by omega⟩ = ⟨0, by omega⟩ ∧
    swapPair r₀ ⟨2 * r₀.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
  dsimp only [swapPair]; split_ifs with h0
  · simp only [Equiv.Perm.coe_one, id_eq]
    refine ⟨Fin.ext (by simp only; omega), Fin.ext (by simp only; omega),
      Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hinner :
          (Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
            ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      rw [Equiv.Perm.coe_mul, Function.comp_apply, hinner, Equiv.swap_apply_left]
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))]
    · have hinner :
          (Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
            ⟨2 * r₀.val, by omega⟩ = ⟨2 * r₀.val, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      rw [Equiv.Perm.coe_mul, Function.comp_apply, hinner, Equiv.swap_apply_right]
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))]

private lemma swapPair_sq {m : ℕ} (r₀ : Fin (m + 1)) : swapPair r₀ * swapPair r₀ = 1 := by
  dsimp only [swapPair]; split_ifs with h0
  · simp
  · set s0 : Equiv.Perm (Fin (2 * (m + 1))) :=
      Equiv.swap ⟨0, by omega⟩ ⟨2 * r₀.val, by omega⟩
    set s1 : Equiv.Perm (Fin (2 * (m + 1))) :=
      Equiv.swap ⟨1, by omega⟩ ⟨2 * r₀.val + 1, by omega⟩
    have hdisj : Equiv.Perm.Disjoint s0 s1 := by
      rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset, Finset.disjoint_left]
      intro a ha hb; rw [Equiv.Perm.mem_supportFinset_iff] at ha hb
      have h1 : a = ⟨0, by omega⟩ ∨ a = ⟨2 * r₀.val, by omega⟩ := by
        by_contra h; push Not at h; exact ha (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      have h2 : a = ⟨1, by omega⟩ ∨ a = ⟨2 * r₀.val + 1, by omega⟩ := by
        by_contra h; push Not at h; exact hb (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        exact absurd h (fin_mk_ne (by omega))
    calc (s0 * s1) * (s0 * s1) = s0 * (s1 * s0) * s1 := by group
      _ = s0 * (s0 * s1) * s1 := by rw [hdisj.commute.symm.eq]
      _ = (s0 * s0) * (s1 * s1) := by group
      _ = 1 := by rw [Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one]

private lemma pfaffian_blockDiag_two {m : ℕ}
    {B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ} {c : ℝ}
    (h01 : B ⟨0, by omega⟩ ⟨1, by omega⟩ = c)
    (h10 : B ⟨1, by omega⟩ ⟨0, by omega⟩ = -c)
    (h0j : ∀ j : Fin (2 * (m + 1)),
      2 ≤ j.val → B ⟨0, by omega⟩ j = 0 ∧ B j ⟨0, by omega⟩ = 0) :
    pfaffian B = c * pfaffian (Matrix.of fun i j : Fin (2 * m) ↦
      B ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
  classical
  let A' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j ↦ B ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
  let eSplit : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let liftZero : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * (m + 1))) :=
    fun σ' ↦ eSplit.permCongr (Equiv.Perm.sumCongr 1 σ')
  have hlift_lt2 (σ' : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * (m + 1))) (hi : i.val < 2) :
      liftZero σ' i = i := by
    have hi_eq : i = eSplit (Sum.inl ⟨i.val, hi⟩) :=
      Fin.ext (by simp [eSplit, finSumFinEquiv_apply_left])
    rw [hi_eq]; simp [liftZero, Equiv.permCongr_apply]
  have hlift_0 (σ' : Equiv.Perm (Fin (2 * m))) :
      liftZero σ' ⟨0, by omega⟩ = ⟨0, by omega⟩ := hlift_lt2 σ' _ (by simp only; omega)
  have hlift_1 (σ' : Equiv.Perm (Fin (2 * m))) :
      liftZero σ' ⟨1, by omega⟩ = ⟨1, by omega⟩ := hlift_lt2 σ' _ (by simp only; omega)
  have hlift_ge2 (σ' : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
      liftZero σ' ⟨i.val + 2, by omega⟩ = ⟨(σ' i).val + 2, by omega⟩ := by
    have h1 : (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 1))) = eSplit (Sum.inr i) :=
      Fin.ext (by simp [eSplit, finSumFinEquiv_apply_right])
    rw [h1]; simp only [liftZero, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inr]
    exact Fin.ext (by simp [eSplit, finSumFinEquiv_apply_right])
  have hlift_sign (σ' : Equiv.Perm (Fin (2 * m))) :
      Equiv.Perm.sign (liftZero σ') = Equiv.Perm.sign σ' := by
    simp [liftZero, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  let flip01 : Bool → Equiv.Perm (Fin (2 * (m + 1))) := fun b ↦
    if b then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
  let Ψ : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * (m + 1))) :=
    fun ⟨r₀, b, σ'⟩ ↦ liftZero σ' * flip01 b * swapPair r₀
  have hΨ_r₀ (r₀ : Fin (m + 1)) (b : Bool) (σ' : Equiv.Perm (Fin (2 * m))) :
      Ψ (r₀, b, σ') ⟨2 * r₀.val, by omega⟩ =
        (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩) ∧
      Ψ (r₀, b, σ') ⟨2 * r₀.val + 1, by omega⟩ =
        (if b then ⟨0, by omega⟩ else ⟨1, by omega⟩) := by
    obtain ⟨_, _, hs3, hs4⟩ := swapPair_apply_eval r₀
    cases b
    · constructor
      · dsimp only [Ψ, flip01]
        simp only [Bool.false_eq_true, ite_false, mul_one, Equiv.Perm.coe_mul, Function.comp_apply,
          hs3, hlift_0]
      · dsimp only [Ψ, flip01]
        simp only [Bool.false_eq_true, ite_false, mul_one, Equiv.Perm.coe_mul, Function.comp_apply,
          hs4, hlift_1]
    · constructor
      · dsimp only [Ψ, flip01]
        simp only [ite_true, Equiv.Perm.coe_mul, Function.comp_apply, hs3, Equiv.swap_apply_left,
          hlift_1]
      · dsimp only [Ψ, flip01]
        simp only [ite_true, Equiv.Perm.coe_mul, Function.comp_apply, hs4, Equiv.swap_apply_right,
          hlift_0]
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨r₁, b₁, σ₁⟩ ⟨r₂, b₂, σ₂⟩ h
    have he1 := hΨ_r₀ r₁ b₁ σ₁; have he2 := hΨ_r₀ r₂ b₂ σ₂
    have hr : r₁ = r₂ := by
      by_contra hne
      have h01' : Ψ (r₁, b₁, σ₁) ⟨2 * r₁.val, by omega⟩ = ⟨0, by omega⟩ ∨
          Ψ (r₁, b₁, σ₁) ⟨2 * r₁.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
        cases b₁
        · exact Or.inl he1.1
        · exact Or.inr he1.2
      have h02' : Ψ (r₂, b₂, σ₂) ⟨2 * r₂.val, by omega⟩ = ⟨0, by omega⟩ ∨
          Ψ (r₂, b₂, σ₂) ⟨2 * r₂.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
        cases b₂
        · exact Or.inl he2.1
        · exact Or.inr he2.2
      rw [h] at h01'
      rcases h01' with ha | ha <;> rcases h02' with hb | hb <;>
        (have := congrArg Fin.val ((Ψ (r₂, b₂, σ₂)).injective (ha.trans hb.symm));
         simp at this; exact hne (Fin.ext (by omega)))
    subst hr
    have hb : b₁ = b₂ := by
      have hv := congrFun (congrArg DFunLike.coe h) ⟨2 * r₁.val, by omega⟩
      rw [he1.1, he2.1] at hv
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; have := congrArg Fin.val hv; simp at this
      · exfalso; have := congrArg Fin.val hv; simp at this
      · rfl
    subst hb
    have hσeq : liftZero σ₁ = liftZero σ₂ := mul_right_cancel (mul_right_cancel h)
    have hσ : σ₁ = σ₂ := by
      ext i; have hv := congrFun (congrArg DFunLike.coe hσeq) ⟨i.val + 2, by omega⟩
      rw [hlift_ge2, hlift_ge2] at hv; have := congrArg Fin.val hv; simp at this; omega
    simp [hσ]
  have hzero_out (σ : Equiv.Perm (Fin (2 * (m + 1)))) (hnot : σ ∉ Finset.univ.image Ψ) :
      ∏ r : Fin (m + 1),
        B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) = 0 := by
    set idx0 := σ.symm ⟨0, by omega⟩; let r₀ : Fin (m + 1) := ⟨idx0.val / 2, by omega⟩
    by_cases hpair : (σ ⟨2 * r₀.val, by omega⟩ = ⟨0, by omega⟩ ∧
        σ ⟨2 * r₀.val + 1, by omega⟩ = ⟨1, by omega⟩) ∨
        (σ ⟨2 * r₀.val, by omega⟩ = ⟨1, by omega⟩ ∧
        σ ⟨2 * r₀.val + 1, by omega⟩ = ⟨0, by omega⟩)
    · exfalso; apply hnot
      let b : Bool := decide (σ ⟨2 * r₀.val, by omega⟩ = ⟨1, by omega⟩)
      let τ : Equiv.Perm (Fin (2 * (m + 1))) := σ * swapPair r₀ * flip01 b
      obtain ⟨hs0, hs1, _, _⟩ := swapPair_apply_eval r₀
      have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        rcases hpair with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
        · have hb : b = false := by
            dsimp only [b]; rw [ha]; exact decide_eq_false (fin_mk_ne (by omega))
          dsimp only [τ, flip01]
          simp only [hb, Bool.false_eq_true, ite_false, mul_one, Equiv.Perm.coe_mul,
            Function.comp_apply, hs0, ha]
        · have hb : b = true := by dsimp only [b]; rw [ha]; exact decide_eq_true rfl
          dsimp only [τ, flip01]
          simp only [hb, ite_true, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_left, hs1, ha']
      have hτ1 : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
        rcases hpair with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
        · have hb : b = false := by
            dsimp only [b]; rw [ha]; exact decide_eq_false (fin_mk_ne (by omega))
          dsimp only [τ, flip01]
          simp only [hb, Bool.false_eq_true, ite_false, mul_one, Equiv.Perm.coe_mul,
            Function.comp_apply, hs1, ha']
        · have hb : b = true := by dsimp only [b]; rw [ha]; exact decide_eq_true rfl
          dsimp only [τ, flip01]
          simp only [hb, ite_true, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_right, hs0, ha]
      have hge2 (π : Equiv.Perm (Fin (2 * (m + 1))))
          (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
          (h1 : π ⟨1, by omega⟩ = ⟨1, by omega⟩)
          (i : Fin (2 * m)) :
          2 ≤ (π ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩).val := by
        by_contra hlt; push Not at hlt
        rcases Nat.eq_zero_or_pos
          (π ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩).val with hv | hv
        · have heq : π ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩ = ⟨0, by omega⟩ :=
            Fin.ext hv
          have hinj := congrArg Fin.val (π.injective (heq.trans h0.symm))
          simp only at hinj; omega
        · have heq : π ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩ = ⟨1, by omega⟩ :=
            Fin.ext (by change (π ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩).val = 1; omega)
          have hinj := congrArg Fin.val (π.injective (heq.trans h1.symm))
          simp only at hinj; omega
      have hτ_inv0 : τ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        τ.injective (by rw [τ.apply_symm_apply, hτ0])
      have hτ_inv1 : τ.symm ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        τ.injective (by rw [τ.apply_symm_apply, hτ1])
      let σ' : Equiv.Perm (Fin (2 * m)) :=
        { toFun := fun i ↦ ⟨(τ ⟨i.val + 2, by omega⟩).val - 2,
            by have := hge2 τ hτ0 hτ1 i; omega⟩
          invFun := fun i ↦ ⟨(τ.symm ⟨i.val + 2, by omega⟩).val - 2,
            by have := hge2 τ.symm hτ_inv0 hτ_inv1 i; omega⟩
          left_inv := fun i ↦ Fin.ext (by
            have hge := hge2 τ hτ0 hτ1 i
            have hs : (⟨(τ ⟨i.val + 2, by omega⟩).val - 2 + 2, by omega⟩ :
                Fin (2 * (m + 1))) = τ ⟨i.val + 2, by omega⟩ := fin_mk_eq (by omega)
            dsimp only; rw [hs, τ.symm_apply_apply]; simp only; omega)
          right_inv := fun i ↦ Fin.ext (by
            have hge := hge2 τ.symm hτ_inv0 hτ_inv1 i
            have hs : (⟨(τ.symm ⟨i.val + 2, by omega⟩).val - 2 + 2, by omega⟩ :
                Fin (2 * (m + 1))) = τ.symm ⟨i.val + 2, by omega⟩ := fin_mk_eq (by omega)
            dsimp only; rw [hs, τ.apply_symm_apply]; simp only; omega) }
      have hτ_eq : liftZero σ' = τ := by
        ext i; by_cases hi : i.val < 2
        · rw [hlift_lt2 σ' i hi]
          rcases Nat.eq_zero_or_pos i.val with h0 | hp
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hτ0]
          · rw [show i = ⟨1, by omega⟩ from Fin.ext (by change i.val = 1; omega), hτ1]
        · push Not at hi
          have hi_eq : i = ⟨(⟨i.val - 2, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ :=
            (fin_mk_eq (by simp only; omega)).symm
          rw [hi_eq, hlift_ge2]
          dsimp only [σ', Equiv.coe_fn_mk]
          have hge := hge2 τ hτ0 hτ1 ⟨i.val - 2, by omega⟩
          simp only at hge ⊢; omega
      refine Finset.mem_image.mpr ⟨(r₀, b, σ'), Finset.mem_univ _, ?_⟩
      have hfb_sq : flip01 b * flip01 b = 1 := by cases b <;> simp [flip01, Equiv.swap_mul_self]
      dsimp only [Ψ]; rw [hτ_eq]; dsimp only [τ]
      rw [mul_assoc (σ * swapPair r₀), hfb_sq, mul_one, mul_assoc, swapPair_sq, mul_one]
    · refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      by_cases he : idx0.val % 2 = 0
      · have h0 : σ ⟨2 * r₀.val, by omega⟩ = ⟨0, by omega⟩ := by
          rw [fin_mk_eq (i := idx0) (by dsimp only [r₀]; omega)]; exact σ.apply_symm_apply _
        rw [h0]; refine (h0j _ ?_).1
        have h1 : (σ ⟨2 * r₀.val + 1, by omega⟩).val ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val (σ.injective ((Fin.ext h).trans h0.symm))
          simp only at hv; omega
        have h2 : (σ ⟨2 * r₀.val + 1, by omega⟩).val ≠ 1 :=
          fun h ↦ hpair (Or.inl ⟨h0, Fin.ext h⟩)
        omega
      · have h0 : σ ⟨2 * r₀.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [fin_mk_eq (i := idx0) (by dsimp only [r₀]; omega)]; exact σ.apply_symm_apply _
        rw [h0]; refine (h0j _ ?_).2
        have h1 : (σ ⟨2 * r₀.val, by omega⟩).val ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val (σ.injective ((Fin.ext h).trans h0.symm))
          simp only at hv; omega
        have h2 : (σ ⟨2 * r₀.val, by omega⟩).val ≠ 1 :=
          fun h ↦ hpair (Or.inr ⟨Fin.ext h, h0⟩)
        omega
  rw [pfaffian_def, pfaffian_def]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Ψ))
    (fun σ _ hnot ↦ by rw [hzero_out σ hnot, mul_zero]),
    Finset.sum_image (fun _ _ _ _ h ↦ hΨ_inj h)]
  have hterm (r₀ : Fin (m + 1)) (b : Bool) (σ' : Equiv.Perm (Fin (2 * m))) :
      (Equiv.Perm.sign (Ψ (r₀, b, σ')) : ℝ) *
          ∏ r : Fin (m + 1),
            B (Ψ (r₀, b, σ') ⟨2 * r.val, by omega⟩)
              (Ψ (r₀, b, σ') ⟨2 * r.val + 1, by omega⟩) =
        c * ((Equiv.Perm.sign σ' : ℝ) *
          ∏ r : Fin m,
            A' (σ' ⟨2 * r.val, by omega⟩) (σ' ⟨2 * r.val + 1, by omega⟩)) := by
    have hsgn : (Equiv.Perm.sign (Ψ (r₀, b, σ')) : ℝ) =
        (if b then -1 else 1) * (Equiv.Perm.sign σ' : ℝ) := by
      dsimp only [Ψ]; rw [map_mul, map_mul, hlift_sign, swapPair_sign, mul_one]
      cases b
      · simp [flip01]
      · have hne01 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨1, by omega⟩ :=
          fin_mk_ne (by omega)
        dsimp only [flip01]; simp only [ite_true, Equiv.Perm.sign_swap hne01]; simp [mul_comm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hfac0 : (if b then (-1 : ℝ) else 1) *
        B (Ψ (r₀, b, σ') ⟨2 * r₀.val, by omega⟩)
          (Ψ (r₀, b, σ') ⟨2 * r₀.val + 1, by omega⟩) = c := by
      rw [(hΨ_r₀ r₀ b σ').1, (hΨ_r₀ r₀ b σ').2]; cases b
      · simp only [Bool.false_eq_true, ite_false, one_mul, h01]
      · simp only [ite_true, h10]; ring
    let ρ : Fin m → Fin (m + 1) := fun r ↦
      if r.val + 1 = r₀.val then ⟨0, by omega⟩ else ⟨r.val + 1, by omega⟩
    have hρ_inj : Function.Injective ρ := fun a d h ↦ by
      dsimp only [ρ] at h; split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd h (fin_mk_ne (by omega))
      · exact absurd h (fin_mk_ne (by omega))
      · have hv := congrArg Fin.val h; simp only at hv; exact Fin.ext (by omega)
    have hρ_img : Finset.univ.image ρ = Finset.univ.erase r₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        dsimp only [ρ]; split_ifs with h
        · intro h0; have hv := congrArg Fin.val h0; simp only at hv; omega
        · intro h0; have hv := congrArg Fin.val h0; simp only at hv; omega
      · rw [Finset.card_image_of_injective _ hρ_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
    have hprod_rest :
        ∏ r ∈ Finset.univ.erase r₀,
            B (Ψ (r₀, b, σ') ⟨2 * r.val, by omega⟩)
              (Ψ (r₀, b, σ') ⟨2 * r.val + 1, by omega⟩) =
          ∏ r : Fin m,
            A' (σ' ⟨2 * r.val, by omega⟩) (σ' ⟨2 * r.val + 1, by omega⟩) := by
      rw [← hρ_img, Finset.prod_image (fun _ _ _ _ h ↦ hρ_inj h)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hsp (p : ℕ) (hp : p < 2) :
          swapPair r₀ ⟨2 * (ρ r).val + p, by omega⟩ = ⟨2 * r.val + p + 2, by omega⟩ := by
        obtain ⟨hs0, hs1, _, _⟩ := swapPair_apply_eval r₀
        by_cases heq : r.val + 1 = r₀.val
        · have hρv : (ρ r).val = 0 := by simp [ρ, heq]
          rcases Nat.eq_zero_or_pos p with rfl | hp1
          · rw [show (⟨2 * (ρ r).val + 0, by omega⟩ : Fin (2 * (m + 1))) =
              ⟨0, by omega⟩ from fin_mk_eq (by simp only; omega), hs0]
            exact Fin.ext (by simp only; omega)
          · rw [show (⟨2 * (ρ r).val + p, by omega⟩ : Fin (2 * (m + 1))) =
              ⟨1, by omega⟩ from fin_mk_eq (by simp only; omega), hs1]
            exact Fin.ext (by simp only; omega)
        · have hρv : (ρ r).val = r.val + 1 := by simp [ρ, heq]
          dsimp only [swapPair]; split_ifs with hr0
          · rw [Equiv.Perm.coe_one, id_eq]; exact Fin.ext (by simp only; omega)
          · have hinner :
                (Equiv.swap (⟨1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
                  ⟨2 * (ρ r).val + p, by omega⟩ = ⟨2 * (ρ r).val + p, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
            have houter :
                (Equiv.swap (⟨0, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩)
                  ⟨2 * (ρ r).val + p, by omega⟩ = ⟨2 * (ρ r).val + p, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
            rw [Equiv.Perm.coe_mul, Function.comp_apply, hinner, houter]
            exact Fin.ext (by simp only; omega)
      have hfb (k : Fin (2 * m)) :
          flip01 b ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ =
            ⟨k.val + 2, Nat.add_lt_add_right k.isLt 2⟩ := by
        cases b
        · simp [flip01]
        · dsimp only [flip01]; simp only [ite_true]
          exact Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      have he1 : Ψ (r₀, b, σ') ⟨2 * (ρ r).val, by omega⟩ =
          ⟨(σ' ⟨2 * r.val, by omega⟩).val + 2, by omega⟩ := by
        dsimp only [Ψ]; rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          Function.comp_apply]
        have h0eq : (⟨2 * (ρ r).val, by omega⟩ : Fin (2 * (m + 1))) =
            ⟨2 * (ρ r).val + 0, by omega⟩ := fin_mk_eq (by simp only; omega)
        rw [h0eq, hsp 0 (by omega)]
        exact (congrArg (liftZero σ') (hfb ⟨2 * r.val, by omega⟩)).trans (hlift_ge2 _ _)
      have he2 : Ψ (r₀, b, σ') ⟨2 * (ρ r).val + 1, by omega⟩ =
          ⟨(σ' ⟨2 * r.val + 1, by omega⟩).val + 2, by omega⟩ := by
        dsimp only [Ψ]; rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          Function.comp_apply, hsp 1 (by omega)]
        exact (congrArg (liftZero σ') (hfb ⟨2 * r.val + 1, by omega⟩)).trans (hlift_ge2 _ _)
      rw [he1, he2]; rfl
    rw [hsgn, hprod_rest]
    calc (if b then (-1 : ℝ) else 1) * (Equiv.Perm.sign σ' : ℝ) *
            (B (Ψ (r₀, b, σ') ⟨2 * r₀.val, by omega⟩)
                (Ψ (r₀, b, σ') ⟨2 * r₀.val + 1, by omega⟩) *
              ∏ r : Fin m,
                A' (σ' ⟨2 * r.val, by omega⟩) (σ' ⟨2 * r.val + 1, by omega⟩))
        = ((if b then (-1 : ℝ) else 1) *
            B (Ψ (r₀, b, σ') ⟨2 * r₀.val, by omega⟩)
              (Ψ (r₀, b, σ') ⟨2 * r₀.val + 1, by omega⟩)) *
            ((Equiv.Perm.sign σ' : ℝ) *
              ∏ r : Fin m,
                A' (σ' ⟨2 * r.val, by omega⟩) (σ' ⟨2 * r.val + 1, by omega⟩)) := by ring
      _ = _ := by rw [hfac0]
  simp_rw [Fintype.sum_prod_type, hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hp1 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hp2 : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hp3 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac, pow_succ']; push_cast; dsimp only [A']; field_simp [hp1, hp2, hp3]

/-- **Cayley's Pfaffian theorem**: for every skew-symmetric `2m × 2m` real matrix `A`
(`Aᵀ = -A`), `(pfaffian A) ^ 2 = A.det`. -/
theorem pfaffian_sq_eq_det {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hA : Aᵀ = -A) :
    (pfaffian A) ^ 2 = A.det := by
  induction m with
  | zero => simp [pfaffian_zero_dim]
  | succ m ih =>
    let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let z1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    have hdiag (i : Fin (2 * (m + 1))) : A i i = 0 := by
      have h := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    have hskew (i j : Fin (2 * (m + 1))) : A j i = -A i j := by
      have h := congrFun (congrFun hA i) j
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
    by_cases hrow0 : ∀ j : Fin (2 * (m + 1)), A z0 j = 0
    · have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero z0 hrow0
      have hpf0 : pfaffian A = 0 := by
        rw [pfaffian_def]
        have hzero (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
            ∏ r : Fin (m + 1),
              A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) = 0 := by
          set idx0 := σ.symm z0; let r₀ : Fin (m + 1) := ⟨idx0.val / 2, by omega⟩
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          by_cases he : idx0.val % 2 = 0
          · rw [show σ ⟨2 * r₀.val, by omega⟩ = z0 from by
              rw [show (⟨2 * r₀.val, by omega⟩ : Fin (2 * (m + 1))) = idx0 from
                Fin.ext (by dsimp only [r₀]; omega)]; exact σ.apply_symm_apply _, hrow0]
          · rw [show σ ⟨2 * r₀.val + 1, by omega⟩ = z0 from by
              rw [show (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = idx0 from
                Fin.ext (by dsimp only [r₀]; omega)]; exact σ.apply_symm_apply _, hskew, hrow0,
              neg_zero]
        simp [hzero]
      rw [hdet0, hpf0, zero_pow two_ne_zero]
    · push Not at hrow0; obtain ⟨k, hk_ne⟩ := hrow0
      have hk0 : k ≠ z0 := fun h ↦ hk_ne (h ▸ hdiag _)
      let τ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap z1 k
      let P₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
        (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ).submatrix id τ
      have hP₁_sq : P₁.det ^ 2 = 1 := by
        rw [show P₁.det = ((Equiv.Perm.sign τ : ℤ) : ℝ) from by
          dsimp only [P₁]; rw [Matrix.det_permute', Matrix.det_one, mul_one]]
        have h1 : ((Equiv.Perm.sign τ : ℤ)) ^ 2 = 1 := by
          rw [sq, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
        exact_mod_cast h1
      let A₁ := P₁ᵀ * A * P₁
      have hA₁_e (i j : Fin (2 * (m + 1))) : A₁ i j = A (τ i) (τ j) := by
        have hP₁_m (a b : Fin (2 * (m + 1))) : P₁ a b = if a = τ b then 1 else 0 := by
          simp [P₁, Matrix.one_apply]
        simp only [A₁, Matrix.mul_apply, Matrix.transpose_apply, hP₁_m, ite_mul, one_mul,
          zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hA₁_skew : A₁ᵀ = -A₁ := by
        ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, hA₁_e, hA₁_e, hskew]
      set c : ℝ := A z0 k
      have hA₁_01 : A₁ z0 z1 = c := by
        rw [hA₁_e, Equiv.swap_apply_of_ne_of_ne (fin_mk_ne (by omega)) hk0.symm,
          Equiv.swap_apply_left]
      have hA₁_10 : A₁ z1 z0 = -c := by
        have h := congrFun (congrFun hA₁_skew z0) z1
        simpa only [Matrix.transpose_apply, Matrix.neg_apply, hA₁_01] using h
      have hA₁_diag (i : Fin (2 * (m + 1))) : A₁ i i = 0 := by rw [hA₁_e, hdiag]
      let P₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := Matrix.of fun i j ↦
        if i = j then 1
        else if i.val = 0 ∧ 2 ≤ j.val then A₁ z1 j / c
        else if i.val = 1 ∧ 2 ≤ j.val then -(A₁ z0 j / c)
        else 0
      have hP₂_det : P₂.det = 1 := by
        have htri : P₂.BlockTriangular id := fun i j hij ↦ by
          have hlt : j.val < i.val := hij
          have hne : i ≠ j := ne_of_gt hij
          dsimp only [P₂, Matrix.of_apply]
          split_ifs <;> first | rfl | omega
        rw [Matrix.det_of_isUpperTriangular htri]
        exact Finset.prod_eq_one fun i _ ↦ by simp [P₂]
      let B := P₂ᵀ * A₁ * P₂
      have hB_skew : Bᵀ = -B := by simp [B, Matrix.transpose_mul, hA₁_skew, Matrix.mul_assoc]
      have hP₂_c0 (i : Fin (2 * (m + 1))) : P₂ i z0 = if i = z0 then 1 else 0 := by
        dsimp only [P₂, Matrix.of_apply]
        have hz0 : z0.val = 0 := rfl
        split_ifs <;> first | rfl | omega
      have hP₂_c1 (i : Fin (2 * (m + 1))) : P₂ i z1 = if i = z1 then 1 else 0 := by
        dsimp only [P₂, Matrix.of_apply]
        have hz1 : z1.val = 1 := rfl
        split_ifs <;> first | rfl | omega
      have hP₂_cge2 (i j : Fin (2 * (m + 1))) (hj : 2 ≤ j.val) :
          P₂ i j = (if i = j then 1 else 0) +
            (if i = z0 then A₁ z1 j / c else 0) +
            (if i = z1 then -(A₁ z0 j / c) else 0) := by
        dsimp only [P₂, Matrix.of_apply]
        have hz0 : z0.val = 0 := rfl
        have hz1 : z1.val = 1 := rfl
        by_cases hij : i = j
        · subst hij
          have h0 : i ≠ z0 := fun h ↦ by have := congrArg Fin.val h; omega
          have h1 : i ≠ z1 := fun h ↦ by have := congrArg Fin.val h; omega
          simp [h0, h1]
        · by_cases hi0 : i = z0
          · subst hi0; have h01 : z0 ≠ z1 := fun h ↦ by have := congrArg Fin.val h; omega
            simp [hij, hj, h01, hz0]
          · by_cases hi1 : i = z1
            · subst hi1; have h10 : z1 ≠ z0 := fun h ↦ by have := congrArg Fin.val h; omega
              simp [hij, hj, h10, hz1]
            · have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
              simp [hij, hi0, hi1, hv0, hv1]
      have hBr0 (j : Fin (2 * (m + 1))) : B z0 j = ∑ b, A₁ z0 b * P₂ b j := by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, hP₂_c0, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hBr1 (j : Fin (2 * (m + 1))) : B z1 j = ∑ b, A₁ z1 b * P₂ b j := by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, hP₂_c1, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hB00 : B z0 z0 = 0 := by rw [hBr0]; simp [hP₂_c0, hA₁_diag]
      have hB11 : B z1 z1 = 0 := by rw [hBr1]; simp [hP₂_c1, hA₁_diag]
      have hB01 : B z0 z1 = c := by rw [hBr0]; simp [hP₂_c1, hA₁_01]
      have hB10 : B z1 z0 = -c := by rw [hBr1]; simp [hP₂_c0, hA₁_10]
      have hB0j (j : Fin (2 * (m + 1))) (hj : 2 ≤ j.val) : B z0 j = 0 ∧ B j z0 = 0 := by
        have h1 : B z0 j = 0 := by
          rw [hBr0]; simp only [hP₂_cge2 _ j hj, mul_add, Finset.sum_add_distrib, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hA₁_diag, zero_mul,
            add_zero, hA₁_01]
          field_simp [hk_ne]; ring
        have h2 : B j z0 = 0 := by
          have h := congrFun (congrFun hB_skew z0) j
          simpa only [Matrix.transpose_apply, Matrix.neg_apply, h1, neg_zero] using h
        exact ⟨h1, h2⟩
      have hB1j (j : Fin (2 * (m + 1))) (hj : 2 ≤ j.val) : B z1 j = 0 ∧ B j z1 = 0 := by
        have h1 : B z1 j = 0 := by
          rw [hBr1]; simp only [hP₂_cge2 _ j hj, mul_add, Finset.sum_add_distrib, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hA₁_diag, zero_mul,
            add_zero, hA₁_10]
          field_simp [hk_ne]; ring
        have h2 : B j z1 = 0 := by
          have h := congrFun (congrFun hB_skew z1) j
          simpa only [Matrix.transpose_apply, Matrix.neg_apply, h1, neg_zero] using h
        exact ⟨h1, h2⟩
      let A' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
        Matrix.of fun i j ↦ B ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      have hA'_skew : A'ᵀ = -A' := by
        ext i j
        have h := congrFun (congrFun hB_skew ⟨i.val + 2, by omega⟩) ⟨j.val + 2, by omega⟩
        simpa only [A', Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] using h
      have hpfB : pfaffian B = c * pfaffian A' := pfaffian_blockDiag_two hB01 hB10 hB0j
      have hdetB : B.det = c ^ 2 * A'.det := by
        let eS : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
          finSumFinEquiv.trans (finCongr (by omega))
        let B00 : Matrix (Fin 2) (Fin 2) ℝ := !![0, c; -c, 0]
        have heS_l0 : eS (Sum.inl 0) = z0 := Fin.ext (by simp [eS, finSumFinEquiv_apply_left, z0])
        have heS_l1 : eS (Sum.inl 1) = z1 := Fin.ext (by simp [eS, finSumFinEquiv_apply_left, z1])
        have heS_r (i : Fin (2 * m)) : eS (Sum.inr i) = ⟨i.val + 2, by omega⟩ :=
          Fin.ext (by simp [eS, finSumFinEquiv_apply_right])
        have hsub : B.submatrix eS eS = Matrix.fromBlocks B00 0 0 A' := by
          ext (i | i) (j | j)
          · fin_cases i <;> fin_cases j <;>
              simp [Matrix.submatrix_apply, heS_l0, heS_l1, B00, hB00, hB01, hB10, hB11]
          · fin_cases i
            · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                heS_r]
              have h0 : eS (Sum.inl ⟨0, by omega⟩) = z0 := heS_l0
              exact h0.symm ▸ (hB0j ⟨j.val + 2, by omega⟩ (by dsimp; omega)).1
            · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                heS_r]
              have h1 : eS (Sum.inl ⟨1, by omega⟩) = z1 := heS_l1
              exact h1.symm ▸ (hB1j ⟨j.val + 2, by omega⟩ (by dsimp; omega)).1
          · fin_cases j
            · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                heS_r]
              have h0 : eS (Sum.inl ⟨0, by omega⟩) = z0 := heS_l0
              exact h0.symm ▸ (hB0j ⟨i.val + 2, by omega⟩ (by dsimp; omega)).2
            · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                heS_r]
              have h1 : eS (Sum.inl ⟨1, by omega⟩) = z1 := heS_l1
              exact h1.symm ▸ (hB1j ⟨i.val + 2, by omega⟩ (by dsimp; omega)).2
          · simp [Matrix.submatrix_apply, heS_r, A']
        rw [← Matrix.det_submatrix_equiv_self eS B, hsub, Matrix.det_fromBlocks_zero₁₂,
          Matrix.det_fin_two]; simp [B00, sq]
      have hpf_rel : pfaffian B = P₁.det * pfaffian A := by
        rw [pfaffian_congr A₁ P₂, hP₂_det, one_mul, pfaffian_congr A P₁]
      have hdet_rel : B.det = A.det := by
        have h1 : B.det = P₂.det ^ 2 * (P₁.det ^ 2 * A.det) := by
          simp only [B, A₁, Matrix.det_mul, Matrix.det_transpose]; ring
        rw [h1, hP₂_det, hP₁_sq]; ring
      calc (pfaffian A) ^ 2 = P₁.det ^ 2 * (pfaffian A) ^ 2 := by rw [hP₁_sq, one_mul]
        _ = (pfaffian B) ^ 2 := by rw [hpf_rel]; ring
        _ = c ^ 2 * (pfaffian A') ^ 2 := by rw [hpfB]; ring
        _ = c ^ 2 * A'.det := by rw [ih hA'_skew]
        _ = A.det := hdetB.symm.trans hdet_rel

end ProbabilityTheory
