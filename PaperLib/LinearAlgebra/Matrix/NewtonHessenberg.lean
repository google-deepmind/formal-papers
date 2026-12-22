module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Characteristic Polynomial Shift Coefficients, Newton--Hessenberg, and Bordered Determinants

Characteristic polynomial shift coefficients `charpolyShiftCoeff A a` satisfying
`det (A + Λ • 1) = ∑ a ∈ Finset.range (n + 1), charpolyShiftCoeff A a * Λ ^ (n - a)`,
Faddeev--LeVerrier / Newton trace recurrences over arbitrary commutative rings, Newton's
lower-Hessenberg determinant identity `newtonDet (fun k ↦ (A ^ k).trace) a = charpolyShiftCoeff A a`
over characteristic-zero fields, and bordered rank-one determinant identities
`(M + u vᵀ).det = M.det - (rankOneBorderedMatrix M u v 0).det`.

All results are proved from standard Lean axioms.

## References

* Ioan Bucataru, Oana Constantinescu, Georgeta Cretu, *First integrals for Finsler metrics with
  vanishing $\chi$-curvature*, arXiv:2204.05678 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

section NewtonHessenberg

variable {R : Type*} [CommRing R]

/-- Coefficient of `Λ ^ (n - a)` in `det (A + Λ • 1)` for `a ≤ n` (and `0` for `a > n`). -/
noncomputable def charpolyShiftCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a : ℕ) : R :=
  if a ≤ n then (charmatrix (-A)).det.coeff (n - a) else 0

/-- Definitional formula for `Matrix.charpolyShiftCoeff`. -/
theorem charpolyShiftCoeff_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    charpolyShiftCoeff A a = if a ≤ n then (charmatrix (-A)).det.coeff (n - a) else 0 := by
  rw [charpolyShiftCoeff]

/-- Evaluation of `charpolyShiftCoeff A a` for `a ≤ n`. -/
theorem charpolyShiftCoeff_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {a : ℕ} (ha : a ≤ n) :
    charpolyShiftCoeff A a = (charmatrix (-A)).det.coeff (n - a) := by
  rw [charpolyShiftCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- Evaluation of `charpolyShiftCoeff A a` for `n < a`. -/
theorem charpolyShiftCoeff_of_gt {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {a : ℕ} (ha : n < a) :
    charpolyShiftCoeff A a = 0 := by
  rw [charpolyShiftCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha)]

private lemma charmatrix_neg_map_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (Λ : R) :
    (evalRingHom Λ).mapMatrix (charmatrix (-A)) = A + Λ • (1 : Matrix (Fin n) _ R) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, coe_evalRingHom, eval_sub,
    eval_C, Matrix.diagonal_apply]
  split_ifs <;> simp [add_comm]

/-- Expansion of `det (A + Λ • 1)` in terms of `charpolyShiftCoeff A`. -/
theorem det_add_smul_one_eq_sum_charpolyShiftCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (Λ : R) :
    (A + Λ • (1 : Matrix (Fin n) (Fin n) R)).det =
      ∑ a ∈ Finset.range (n + 1), charpolyShiftCoeff A a * Λ ^ (n - a) := by
  rw [← charmatrix_neg_map_eval A Λ, ← RingHom.map_det (evalRingHom Λ)]
  change (charmatrix (-A)).det.eval Λ = _
  have hdeg : (charmatrix (-A)).det.natDegree ≤ n := by
    nontriviality R; exact (charpoly_natDegree_eq_dim (-A)).le.trans (by simp)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    ← Finset.sum_range_reflect (fun k ↦ (charmatrix (-A)).det.coeff k * Λ ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [Nat.add_sub_cancel,
    charpolyShiftCoeff_of_le A (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]

/-- Leading coefficient: `charpolyShiftCoeff A 0 = 1`. -/
@[simp] theorem charpolyShiftCoeff_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    charpolyShiftCoeff A 0 = 1 := by
  rw [charpolyShiftCoeff_of_le A (Nat.zero_le n), Nat.sub_zero]; nontriviality R
  have hdeg : (-A).charpoly.natDegree = n := by
    simpa only [Fintype.card_fin] using charpoly_natDegree_eq_dim (-A)
  have hlc := (charpoly_monic (-A)).leadingCoeff
  rw [leadingCoeff, hdeg] at hlc; exact hlc

/-- First coefficient: `charpolyShiftCoeff A 1 = A.trace`. -/
@[simp] theorem charpolyShiftCoeff_one {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    charpolyShiftCoeff A 1 = A.trace := by
  cases n with
  | zero => rw [charpolyShiftCoeff_of_gt A (by omega : 0 < 1)]; simp [Matrix.trace]
  | succ m =>
    rw [charpolyShiftCoeff_of_le A (Nat.succ_le_succ (Nat.zero_le m)), Nat.succ_sub_one]
    have htr := trace_eq_neg_charpoly_coeff (-A)
    rw [show Fintype.card (Fin (m + 1)) - 1 = m by simp, trace_neg] at htr
    exact (neg_inj.mp htr).symm

/-- Constant coefficient: `charpolyShiftCoeff A n = A.det`. -/
@[simp] theorem charpolyShiftCoeff_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    charpolyShiftCoeff A n = A.det := by
  rw [charpolyShiftCoeff_of_le A le_rfl, Nat.sub_self]
  have h0 := det_add_smul_one_eq_sum_charpolyShiftCoeff A 0
  rw [zero_smul, add_zero] at h0; rw [h0, Finset.sum_eq_single n]
  · simp [charpolyShiftCoeff_of_le A le_rfl]
  · intro a ha hne
    have hlt : a < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- If `A` has a nontrivial kernel vector over an integral domain, `charpolyShiftCoeff A n = 0`. -/
theorem charpolyShiftCoeff_self_eq_zero_of_mulVec_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K} {y : Fin n → K} (hy : y ≠ 0) (hAy : A *ᵥ y = 0) :
    charpolyShiftCoeff A n = 0 := by
  rw [charpolyShiftCoeff_self]; exact exists_mulVec_eq_zero_iff.mp ⟨y, hy, hAy⟩

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (lcoeff R k) f s

private lemma coeff_charpolyRev_neg_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    (-A).charpolyRev.coeff a = charpolyShiftCoeff A a := by
  rw [charpolyRev_eq_reflect, Fintype.card_fin]
  by_cases ha : a ≤ n
  · rw [charpolyShiftCoeff_of_le A ha, coeff_reflect, revAt_le ha]; rfl
  · rw [charpolyShiftCoeff_of_gt A (not_le.mp ha), coeff_reflect,
      show revAt n a = a by change revAtFun n a = a; simp [revAtFun, ha]]
    nontriviality R; refine coeff_eq_zero_of_natDegree_lt ?_
    have hdeg : (-A).charpoly.natDegree = n := by
      simpa only [Fintype.card_fin] using charpoly_natDegree_eq_dim (-A)
    omega

private lemma derivative_charpolyRev_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (-A).charpolyRev.derivative =
      ((1 - (X : R[X]) • (-A).map C).adjugate * A.map C).trace := by
  let M : Matrix (Fin n) (Fin n) R[X] := 1 - (X : R[X]) • (-A).map C
  have hM' : ∀ i j, (M i j).derivative = C (A i j) := fun i j ↦ by
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.neg_apply, map_neg, smul_eq_mul, mul_neg, sub_neg_eq_add, derivative_add,
      derivative_mul, derivative_X, one_mul, derivative_C, mul_zero, add_zero]
    split_ifs <;> simp
  have hder : M.det.derivative = ∑ k : Fin n, (M.updateCol k fun i ↦ C (A i k)).det := by
    rw [det_apply, derivative_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).derivative =
          ∑ k : Fin n, Equiv.Perm.sign σ •
            ∏ i : Fin n, (M.updateCol k fun j ↦ C (A j k)) (σ i) i := by
      intro σ; rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, derivative_C_mul,
        derivative_prod_finset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast]; congr 1
      rw [hM' (σ k) k, ← Finset.prod_erase_mul Finset.univ
        (fun i ↦ (M.updateCol k fun j ↦ C (A j k)) (σ i) i) (Finset.mem_univ k)]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi ↦ by simp [updateCol_ne (Finset.mem_erase.mp hi).1])
        (by simp [updateCol_self])
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (det_apply _).symm
  change M.det.derivative = _; rw [hder, Matrix.trace]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [diag_apply, ← cramer_apply, cramer_eq_adjugate_mulVec]; rfl

/-- Faddeev--LeVerrier / Newton recurrence for `charpolyShiftCoeff A` over any commutative ring. -/
theorem mul_charpolyShiftCoeff_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    (a : R) * charpolyShiftCoeff A a =
      ∑ k ∈ Finset.Icc 1 a,
        (-1 : R) ^ (k - 1) * (A ^ k).trace * charpolyShiftCoeff A (a - k) := by
  cases a with
  | zero => simp
  | succ j =>
    let B : Matrix (Fin n) (Fin n) R[X] := (1 - (X : R[X]) • (-A).map C).adjugate
    let coeffMat : Matrix (Fin n) (Fin n) R := of fun r s ↦ (B r s).coeff j
    have hcoeff_j : coeffMat =
        ∑ r ∈ Finset.range (j + 1),
          charpolyShiftCoeff A r • (-1 : R) ^ (j - r) • A ^ (j - r) := by
      ext r s; simp only [coeffMat, Matrix.of_apply, B, coeff_adjugate_one_sub_X_smul_apply,
        coeff_charpolyRev_neg_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (-A) ^ (j - k) = (-1 : R) ^ (j - k) • A ^ (j - k) by
          rw [← neg_one_smul R A, smul_pow]]
        simp [smul_eq_mul]
    have hder := congrArg (fun p : R[X] ↦ p.coeff j) (derivative_charpolyRev_neg A)
    rw [coeff_derivative, coeff_charpolyRev_neg_eq A (j + 1)] at hder
    have htr : ((B * A.map C).trace).coeff j = (coeffMat * A).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, poly_finset_sum_coeff,
        Matrix.map_apply, coeffMat, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_comm, coeff_C_mul, mul_comm]
    change charpolyShiftCoeff A (j + 1) * (↑j + 1) = ((B * A.map C).trace).coeff j at hder
    rw [htr, hcoeff_j, Matrix.sum_mul, trace_sum] at hder
    rw [show ((j + 1 : ℕ) : R) * charpolyShiftCoeff A (j + 1) =
      charpolyShiftCoeff A (j + 1) * (↑j + 1) by push_cast; ring, hder]
    refine (Finset.sum_bij (fun k _ ↦ j + 1 - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ hk₁ _ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨j + 1 - r, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hr; omega,
        by rw [Finset.mem_range] at hr; omega⟩, by rw [Finset.mem_range] at hr; omega⟩)
      fun k hk ↦ ?_).symm
    rw [Finset.mem_Icc] at hk
    rw [show j - (j + 1 - k) = k - 1 by omega, smul_mul, smul_mul,
      show A ^ (k - 1) * A = A ^ k by rw [← pow_succ, Nat.sub_add_cancel hk.1],
      trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Newton's `a × a` lower-Hessenberg matrix associated to power-sum sequence `f : ℕ → R`. -/
def newtonHessenbergMatrix (f : ℕ → R) (a : ℕ) : Matrix (Fin a) (Fin a) R :=
  of fun i j ↦ if j.val ≤ i.val then f (i.val - j.val + 1)
    else if j.val = i.val + 1 then (i.val + 1 : R) else 0

/-- Definitional formula for `Matrix.newtonHessenbergMatrix`. -/
theorem newtonHessenbergMatrix_def (f : ℕ → R) (a : ℕ) :
    newtonHessenbergMatrix f a = of fun i j ↦ if j.val ≤ i.val then f (i.val - j.val + 1)
      else if j.val = i.val + 1 then (i.val + 1 : R) else 0 := by rw [newtonHessenbergMatrix]

/-- Entry evaluation for `Matrix.newtonHessenbergMatrix`. -/
@[simp] theorem newtonHessenbergMatrix_apply (f : ℕ → R) (a : ℕ) (i j : Fin a) :
    newtonHessenbergMatrix f a i j = if j.val ≤ i.val then f (i.val - j.val + 1)
      else if j.val = i.val + 1 then (i.val + 1 : R) else 0 := by
  rw [newtonHessenbergMatrix_def]; rfl

private def newtonHessenbergAux (f : ℕ → R) (m : ℕ) (r : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  of fun i j ↦ if i.val < m then
    if j.val ≤ i.val then f (i.val - j.val + 1)
    else if j.val = i.val + 1 then (i.val + 1 : R) else 0
  else r j

private lemma det_newtonHessenbergAux_succ (f : ℕ → R) (m : ℕ) (r : Fin (m + 2) → R) :
    (newtonHessenbergAux f (m + 1) r).det =
      r (Fin.last (m + 1)) * (newtonHessenbergMatrix f (m + 1)).det -
        ((m + 1 : ℕ) : R) * (newtonHessenbergAux f m fun j ↦ r j.castSucc).det := by
  rw [det_succ_column _ (Fin.last (m + 1)),
    Finset.sum_eq_add (Fin.last (m + 1)) (Fin.last m).castSucc]
  · have hsub1 : (newtonHessenbergAux f (m + 1) r).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last (m + 1)).succAbove = newtonHessenbergMatrix f (m + 1) := by
      ext i j; simp only [submatrix_apply, Fin.succAbove_last, newtonHessenbergAux,
        newtonHessenbergMatrix_apply, of_apply, Fin.val_castSucc]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
    have hsub2 : (newtonHessenbergAux f (m + 1) r).submatrix (Fin.last m).castSucc.succAbove
        (Fin.last (m + 1)).succAbove = newtonHessenbergAux f m fun j ↦ r j.castSucc := by
      ext i j; simp only [submatrix_apply, Fin.succAbove_last, newtonHessenbergAux,
        of_apply, Fin.val_castSucc]
      by_cases him : i.val < m
      · rw [Fin.succAbove_of_castSucc_lt _ _
          (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact him)]
        simp only [Fin.val_castSucc]
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd him h)]
      · rw [Fin.succAbove_of_le_castSucc _ _
          (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega)]
        simp only [Fin.val_succ, show i.val = m by omega, show ¬ (m + 1 < m + 1) by omega,
          ↓reduceIte, show ¬ (m < m) by omega]
    have hent2 : newtonHessenbergAux f (m + 1) r (Fin.last m).castSucc (Fin.last (m + 1)) =
        ((m + 1 : ℕ) : R) := by
      simp only [newtonHessenbergAux, of_apply, Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp
    have hs1 : (-1 : R) ^ ((Fin.last (m + 1)).val + (Fin.last (m + 1)).val) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    have hs2 : (-1 : R) ^ ((Fin.last m).castSucc.val + (Fin.last (m + 1)).val) = -1 := by
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hsub1, hsub2, show newtonHessenbergAux f (m + 1) r (Fin.last (m + 1)) (Fin.last (m + 1)) =
      r (Fin.last (m + 1)) by simp [newtonHessenbergAux], hent2, hs1, hs2]; ring
  · exact fun h ↦ absurd (congrArg Fin.val h) (by simp)
  · intro i _ h1; have : i.val ≠ m + 1 := fun h ↦ h1.1 (Fin.ext h)
    have : i.val ≠ m := fun h ↦ h1.2 (Fin.ext h)
    have hent : newtonHessenbergAux f (m + 1) r i (Fin.last (m + 1)) = 0 := by
      simp only [newtonHessenbergAux, of_apply, Fin.val_last]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
    rw [hent, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Scaled Newton--Hessenberg determinant `(a!)⁻¹ * det (newtonHessenbergMatrix f a)`. -/
noncomputable def newtonDet {K : Type*} [Field K] (f : ℕ → K) (a : ℕ) : K :=
  ((a.factorial : K)⁻¹) * (newtonHessenbergMatrix f a).det

/-- Definitional formula for `Matrix.newtonDet`. -/
theorem newtonDet_def {K : Type*} [Field K] (f : ℕ → K) (a : ℕ) :
    newtonDet f a = ((a.factorial : K)⁻¹) * (newtonHessenbergMatrix f a).det := by rw [newtonDet]

/-- Evaluation formula for `Matrix.newtonDet` at `a = 0`. -/
@[simp] theorem newtonDet_zero {K : Type*} [Field K] (f : ℕ → K) : newtonDet f 0 = 1 := by
  simp [newtonDet_def]

private lemma det_newtonHessenbergAux_eq_sum {K : Type*} [Field K] [CharZero K] (f : ℕ → K)
    (m : ℕ) (r : Fin (m + 1) → K) :
    ((m.factorial : K)⁻¹) * (newtonHessenbergAux f m r).det =
      ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * r ⟨m - k, by omega⟩ * newtonDet f (m - k) := by
  induction m with
  | zero => simp [newtonHessenbergAux, newtonDet_def]
  | succ m ih =>
    rw [det_newtonHessenbergAux_succ, mul_sub, Finset.sum_range_succ']
    have hhead : (((m + 1).factorial : K)⁻¹) *
        (r (Fin.last (m + 1)) * (newtonHessenbergMatrix f (m + 1)).det) =
        (-1 : K) ^ 0 * r ⟨m + 1 - 0, by omega⟩ * newtonDet f (m + 1 - 0) := by
      simp only [pow_zero, one_mul, Nat.sub_zero, newtonDet_def, Fin.last]; ring
    have htail : (((m + 1).factorial : K)⁻¹) *
        (((m + 1 : ℕ) : K) * (newtonHessenbergAux f m fun j ↦ r j.castSucc).det) =
        ((m.factorial : K)⁻¹) * (newtonHessenbergAux f m fun j ↦ r j.castSucc).det := by
      have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hm1, hmf]
    rw [hhead, htail, ih (fun j ↦ r j.castSucc), sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ by
      simp only [Nat.succ_sub_succ, pow_succ, Fin.castSucc_mk]; ring)

/-- Recurrence relation satisfied by `newtonDet`. -/
theorem mul_newtonDet_eq_sum {K : Type*} [Field K] [CharZero K] (f : ℕ → K) (a : ℕ) :
    (a : K) * newtonDet f a =
      ∑ k ∈ Finset.Icc 1 a, (-1 : K) ^ (k - 1) * f k * newtonDet f (a - k) := by
  cases a with
  | zero => simp
  | succ m =>
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hlhs : ((m + 1 : ℕ) : K) * newtonDet f (m + 1) =
        ((m.factorial : K)⁻¹) * (newtonHessenbergMatrix f (m + 1)).det := by
      rw [newtonDet_def, Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hm1, hmf]
    have haux : newtonHessenbergAux f m (fun j ↦ f (m - j.val + 1)) =
        newtonHessenbergMatrix f (m + 1) := by
      ext i j; simp only [newtonHessenbergAux, newtonHessenbergMatrix_apply, of_apply]
      by_cases him : i.val < m
      · simp [him]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him, show i.val = m by omega,
          ite_eq_left_iff.mpr (by omega)]
    rw [hlhs, ← haux, det_newtonHessenbergAux_eq_sum]
    refine Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ _ _ _ _ ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩) fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    simp only [Nat.add_sub_cancel, show m - (m - r) + 1 = r + 1 by omega,
      show m + 1 - (r + 1) = m - r by omega]

/-- **Newton's Hessenberg Determinant Identity.** Over any characteristic-zero field,
`newtonDet (fun k ↦ (A ^ k).trace) a = charpolyShiftCoeff A a` for every `a : ℕ`. -/
theorem newtonDet_eq_charpolyShiftCoeff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (a : ℕ) :
    newtonDet (fun k ↦ (A ^ k).trace) a = charpolyShiftCoeff A a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    cases a with
    | zero => rw [newtonDet_zero, charpolyShiftCoeff_zero]
    | succ m =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : K) ≠ 0)
      rw [mul_newtonDet_eq_sum, mul_charpolyShiftCoeff_eq_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [ih (m + 1 - k) (by omega)]

omit [CommRing R] in
/-- Rank-one bordered block matrix `[[M, u], [vᵀ, c]]` on `Fin n ⊕ Fin 1`. -/
def rankOneBorderedMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) (c : R) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
  fromBlocks M (of fun i (_ : Fin 1) ↦ u i) (of fun (_ : Fin 1) j ↦ v j) (of fun _ _ ↦ c)

omit [CommRing R] in
/-- Definitional formula for `Matrix.rankOneBorderedMatrix`. -/
theorem rankOneBorderedMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R)
    (c : R) :
    rankOneBorderedMatrix M u v c =
      fromBlocks M (of fun i (_ : Fin 1) ↦ u i) (of fun (_ : Fin 1) j ↦ v j) (of fun _ _ ↦ c) := by
  rw [rankOneBorderedMatrix]

/-- General bordered rank-one determinant identity over any commutative ring. -/
theorem det_add_of_mul_eq_det_sub_borderedDet {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (u v : Fin n → R) :
    (M + of fun i j ↦ u i * v j).det = M.det - (rankOneBorderedMatrix M u v 0).det := by
  let D : Matrix (Fin 1) (Fin 1) R := -(1 : Matrix (Fin 1) (Fin 1) R)
  have hD : D = of fun (_ _ : Fin 1) ↦ (-1 : R) := by ext i j; fin_cases i; fin_cases j; simp [D]
  let _ : Invertible D := ⟨D, by simp [D], by simp [D]⟩
  have hschur : (rankOneBorderedMatrix M u v (-1)).det = -(M + of fun i j ↦ u i * v j).det := by
    rw [rankOneBorderedMatrix_def, ← hD, det_fromBlocks₂₂, show ⅟D = D from rfl]
    have hp : M - (of fun i (_ : Fin 1) ↦ u i) * D * (of fun (_ : Fin 1) j ↦ v j) =
        M + of fun i j ↦ u i * v j := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        hD, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring
    rw [show D.det = -1 by simp [D], hp, neg_one_mul]
  have hlin : (rankOneBorderedMatrix M u v (-1)).det =
      (rankOneBorderedMatrix M u v 0).det - M.det := by
    have hr : rankOneBorderedMatrix M u v (-1) = (rankOneBorderedMatrix M u v 0).updateRow
        (Sum.inr 0) ((rankOneBorderedMatrix M u v 0) (Sum.inr 0) +
          fun j ↦ match j with | Sum.inl _ => 0 | Sum.inr _ => -1) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        (try fin_cases i) <;> (try fin_cases j) <;> simp [rankOneBorderedMatrix_def]
    rw [hr, det_updateRow_add, updateRow_eq_self]
    have h2 : (rankOneBorderedMatrix M u v 0).updateRow (Sum.inr 0)
        (fun j ↦ match j with | Sum.inl _ => 0 | Sum.inr _ => -1) =
        fromBlocks M (of fun i (_ : Fin 1) ↦ u i) 0 D := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        (try fin_cases i) <;> (try fin_cases j) <;> simp [rankOneBorderedMatrix_def, hD]
    rw [h2, det_fromBlocks_zero₂₁, show D.det = -1 by simp [D]]; ring
  rw [← neg_neg (M + of fun i j ↦ u i * v j).det, ← hschur, hlin]; ring

/-- **Bordered Determinant Identity for Singular Matrices.** If `M *ᵥ y = 0` for `y ≠ 0` over an
integral domain, then `(M + u vᵀ).det = -(rankOneBorderedMatrix M u v 0).det`. -/
theorem borderedDet_eq_neg_det_add_mulVec {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {y : Fin n → K} (hy : y ≠ 0) (hMy : M *ᵥ y = 0)
    (u v : Fin n → K) :
    (M + of fun i j ↦ u i * v j).det = -(rankOneBorderedMatrix M u v 0).det := by
  rw [det_add_of_mul_eq_det_sub_borderedDet, exists_mulVec_eq_zero_iff.mp ⟨y, hy, hMy⟩, zero_sub]

end NewtonHessenberg

end Matrix
