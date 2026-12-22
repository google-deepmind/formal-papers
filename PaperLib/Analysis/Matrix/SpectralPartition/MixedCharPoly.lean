/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import PaperLib.Analysis.Matrix.SpectralPartition.InterlacingFamily
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.PolyaSchur.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Mixed Characteristic Polynomials and Real Stability

Develops the Marcus–Spielman–Srivastava (2015, Section 4) mixed characteristic polynomial
theory over `ℝ[X]` and `MvPolynomial`:

1. **Differential operator (`MvPolynomial.prodOneSubPDeriv`)**: iterated application of
   `f ↦ f - pderiv a f` along a finite variable list, preserving `MvPolynomial.IsHalfPlaneStable`
   and commuting with partial derivatives, scalar multiplication, and disjoint specializations.
2. **Matrix pencils and mixed characteristic polynomials (`Matrix.detPencilPoly`,
   `Matrix.mixedCharPolyShift`, `Matrix.mixedCharPoly`)**: proves upper half-plane stability of
   `det(x I - S + ∑ i, z_i B_i)` for Hermitian `S` and positive-semidefinite `B_i`, monicity of
   degree `Fintype.card d`, and positive-leading real-rootedness (`IsPosLeadRealRooted`).
3. **Rank-1 expectation identity and interlacing realization**: proves Marcus–Spielman–Srivastava
   Theorem 4.1 (`Matrix.expectation_charpoly_rankOne_eq_mixedCharPolyShift` and
   `Matrix.expectation_charpoly_rankOne_eq_mixedCharPoly`) via rank-1 determinant affinity
   (`Matrix.det_add_smul_vecMulVec`), and Theorem 4.4
   (`Matrix.exists_maxRoot_charpoly_le_mixedCharPoly` and
   `Matrix.exists_sumVecMulVec_le_maxRoot_mixedCharPoly_smul_one`).

## Main declarations

* `MvPolynomial.prodOneSubPDeriv`, `MvPolynomial.prodOneSubPDeriv_nil`,
  `MvPolynomial.prodOneSubPDeriv_cons`.
* `Matrix.detPencilPoly`, `Matrix.detPencilPoly_def`, `Matrix.detPencilPoly_zero`,
  `Matrix.mixedCharPolyShift`, `Matrix.mixedCharPolyShift_def`, `Matrix.mixedCharPolyShift_zero`,
  `Matrix.mixedCharPoly`, `Matrix.mixedCharPoly_def`, `Matrix.mixedCharPoly_zero`.
* `Matrix.isHalfPlaneStable_detPencilPoly`, `Matrix.mixedCharPolyShift_monic`,
  `Matrix.mixedCharPolyShift_natDegree`, `Matrix.mixedCharPolyShift_isPosLeadRealRooted`,
  `Matrix.mixedCharPoly_monic`, `Matrix.mixedCharPoly_natDegree`,
  `Matrix.mixedCharPoly_isPosLeadRealRooted`.
* `Matrix.expectation_charpoly_rankOne_eq_mixedCharPolyShift`,
  `Matrix.expectation_charpoly_rankOne_eq_mixedCharPoly`,
  `Matrix.exists_maxRoot_charpoly_le_mixedCharPolyShift`,
  `Matrix.exists_maxRoot_charpoly_le_mixedCharPoly`,
  `Matrix.exists_sumVecMulVec_le_maxRoot_mixedCharPoly_smul_one`.
* `Matrix.mixedCharPoly_fin_one_witness`, `Matrix.mixedCharPoly_diag_witness`.
-/

public section

open Polynomial
open scoped MatrixOrder

namespace MvPolynomial

/-! ### 1. Iterated Differential Operator `∏ (1 - ∂_{z_i})` -/

section ProdOneSubPDeriv

/-- Iterated differential operator `∏ a ∈ l, (id - pderiv a)` acting on `MvPolynomial α R`. -/
noncomputable def prodOneSubPDeriv {α R : Type*} [CommRing R] :
    List α → MvPolynomial α R → MvPolynomial α R
  | [], f => f
  | a :: t, f =>
      let g := prodOneSubPDeriv t f
      g - MvPolynomial.pderiv a g

/-- Base case of `MvPolynomial.prodOneSubPDeriv` on the empty list. -/
@[simp]
theorem prodOneSubPDeriv_nil {α R : Type*} [CommRing R] (f : MvPolynomial α R) :
    prodOneSubPDeriv [] f = f := by
  rw [prodOneSubPDeriv]

/-- Recursive step of `MvPolynomial.prodOneSubPDeriv` on `a :: t`. -/
@[simp]
theorem prodOneSubPDeriv_cons {α R : Type*} [CommRing R] (a : α) (t : List α)
    (f : MvPolynomial α R) :
    prodOneSubPDeriv (a :: t) f =
      prodOneSubPDeriv t f - MvPolynomial.pderiv a (prodOneSubPDeriv t f) := by
  rw [prodOneSubPDeriv]

private lemma prodOneSubPDeriv_add {α R : Type*} [CommRing R] (l : List α)
    (f g : MvPolynomial α R) :
    prodOneSubPDeriv l (f + g) = prodOneSubPDeriv l f + prodOneSubPDeriv l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodOneSubPDeriv_cons, ih, map_add]
    ring

private lemma prodOneSubPDeriv_sum {α β R : Type*} [CommRing R] (l : List α) (s : Finset β)
    (f : β → MvPolynomial α R) :
    prodOneSubPDeriv l (∑ b ∈ s, f b) = ∑ b ∈ s, prodOneSubPDeriv l (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [Finset.sum_empty, prodOneSubPDeriv_cons] at ih ⊢
      rw [ih, map_zero, sub_zero]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, prodOneSubPDeriv_add, ih]

private lemma prodOneSubPDeriv_C_mul {α R : Type*} [CommRing R] (l : List α) (c : R)
    (f : MvPolynomial α R) :
    prodOneSubPDeriv l (C c * f) = C c * prodOneSubPDeriv l f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodOneSubPDeriv_cons, ih, pderiv_C_mul]
    ring

private lemma prodOneSubPDeriv_map {α R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : List α) (f : MvPolynomial α R) :
    prodOneSubPDeriv l (MvPolynomial.map φ f) = MvPolynomial.map φ (prodOneSubPDeriv l f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodOneSubPDeriv_cons, ih, pderiv_map, map_sub]

private lemma pderiv_prodOneSubPDeriv {α R : Type*} [CommRing R] (a : α) (l : List α)
    (f : MvPolynomial α R) :
    MvPolynomial.pderiv a (prodOneSubPDeriv l f) =
      prodOneSubPDeriv l (MvPolynomial.pderiv a f) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [prodOneSubPDeriv_cons, map_sub, ih, prodOneSubPDeriv_cons, MvPolynomial.pderiv_comm a b,
      ih]

private lemma prodOneSubPDeriv_cons_swap {α R : Type*} [CommRing R] (a : α) (l : List α)
    (f : MvPolynomial α R) :
    prodOneSubPDeriv (a :: l) f = prodOneSubPDeriv l (f - MvPolynomial.pderiv a f) := by
  simp only [prodOneSubPDeriv_cons, pderiv_prodOneSubPDeriv, prodOneSubPDeriv_add,
    show -MvPolynomial.pderiv a f = C (-1 : R) * MvPolynomial.pderiv a f by simp,
    prodOneSubPDeriv_C_mul, sub_eq_add_neg]
  simp

private lemma isHalfPlaneStable_prodOneSubPDeriv {α : Type*} (l : List α)
    {f : MvPolynomial α ℂ} (hf : f.IsHalfPlaneStable) :
    (prodOneSubPDeriv l f).IsHalfPlaneStable := by
  induction l with
  | nil => exact hf
  | cons a t ih =>
    simpa [prodOneSubPDeriv_cons, sub_eq_add_neg] using
      ih.add_C_mul_pderiv a (t := (-1 : ℂ)) (by simp)

end ProdOneSubPDeriv

end MvPolynomial

namespace Matrix

/-! ### 2. Matrix Pencil and Mixed Characteristic Polynomial -/

section PencilAndMixedCharPoly

/-- Multivariate determinant pencil `det(x I - S + ∑ i, z_i B_i)` in `Option (Fin m)`, where
`none` represents the spectral indeterminate `x` and `some i` represents `z_i`. -/
noncomputable def detPencilPoly {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    MvPolynomial (Option (Fin m)) ℝ :=
  (Matrix.scalar d (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) -
    S.map MvPolynomial.C +
    ∑ i : Fin m, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℝ) •
      (B i).map MvPolynomial.C).det

/-- Definitional expansion of `Matrix.detPencilPoly`. -/
theorem detPencilPoly_def {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    detPencilPoly m S B =
      (Matrix.scalar d (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) -
        S.map MvPolynomial.C +
        ∑ i : Fin m, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℝ) •
          (B i).map MvPolynomial.C).det := by
  rw [detPencilPoly]

/-- At `m = 0`, `detPencilPoly 0 S B` equals `det(x I - S)`. -/
@[simp]
theorem detPencilPoly_zero {d : Type*} [Fintype d] [DecidableEq d]
    (S : Matrix d d ℝ) (B : Fin 0 → Matrix d d ℝ) :
    detPencilPoly 0 S B = (Matrix.scalar d (MvPolynomial.X none) - S.map MvPolynomial.C).det := by
  simp [detPencilPoly_def]

/-- Shifted mixed characteristic polynomial
`μ_S[B_0, …, B_{m - 1}](x) = (∏ i, (1 - ∂_{z_i})) det(x I - S + ∑ i, z_i B_i)|_{z = 0}`. -/
noncomputable def mixedCharPolyShift {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0)
    (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPoly m S B))

/-- Definitional expansion of `Matrix.mixedCharPolyShift`. -/
theorem mixedCharPolyShift_def {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    mixedCharPolyShift S B =
      MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0)
        (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPoly m S B)) := by
  rw [mixedCharPolyShift]

/-- At `m = 0`, `mixedCharPolyShift S B` reduces to `S.charpoly`. -/
@[simp]
theorem mixedCharPolyShift_zero {d : Type*} [Fintype d] [DecidableEq d]
    (S : Matrix d d ℝ) (B : Fin 0 → Matrix d d ℝ) :
    mixedCharPolyShift S B = S.charpoly := by
  rw [mixedCharPolyShift_def, List.finRange_zero, List.map_nil,
    MvPolynomial.prodOneSubPDeriv_nil, detPencilPoly_zero]
  rw [Matrix.charpoly, Matrix.charmatrix, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b <;> simp [hab]

/-- Mixed characteristic polynomial `μ[B_0, …, B_{m - 1}](x) = mixedCharPolyShift 0 B`. -/
noncomputable def mixedCharPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℝ) : ℝ[X] :=
  mixedCharPolyShift 0 B

/-- Definitional expansion of `Matrix.mixedCharPoly`. -/
theorem mixedCharPoly_def {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℝ) :
    mixedCharPoly B = mixedCharPolyShift 0 B := by
  rw [mixedCharPoly]

/-- At `m = 0`, `mixedCharPoly B` equals `X ^ Fintype.card d`. -/
@[simp]
theorem mixedCharPoly_zero {d : Type*} [Fintype d] [DecidableEq d]
    (B : Fin 0 → Matrix d d ℝ) :
    mixedCharPoly B = Polynomial.X ^ Fintype.card d := by
  rw [mixedCharPoly_def, mixedCharPolyShift_zero, Matrix.charpoly_zero]

private lemma star_dotProduct_map_ofReal_im_eq_zero {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (v : d → ℂ) :
    (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v) =
      star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v := by
    have hM_C : (M.map (algebraMap ℝ ℂ)).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, map_apply, Complex.coe_algebraMap, Complex.star_def,
        Complex.conj_ofReal]
      exact congrArg ((↑) : ℝ → ℂ) (by simpa using (congrFun (congrFun hM.eq j) i).symm)
    calc star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v)
        = star ((M.map (algebraMap ℝ ℂ)) *ᵥ v) ⬝ᵥ v := by simp [dotProduct, mul_comm]
      _ = star v ⬝ᵥ (M.map (algebraMap ℝ ℂ))ᴴ *ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v := by rw [hM_C.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma star_dotProduct_map_ofReal_re_nonneg {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) (v : d → ℂ) :
    0 ≤ (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re := by
  let x : d → ℝ := fun a ↦ (v a).re
  let y : d → ℝ := fun a ↦ (v a).im
  have hsplit : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re =
      x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
    calc (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re
        = ∑ a : d, (star (v a) * ∑ b : d, ((M a b : ℂ) * v b)).re := by
            simp only [dotProduct, mulVec, Matrix.map_apply, Complex.coe_algebraMap, Pi.star_apply,
              Complex.re_sum]
      _ = ∑ a : d, ∑ b : d, (star (v a) * ((M a b : ℂ) * v b)).re := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Complex.re_sum]
      _ = ∑ a : d, ∑ b : d, (x a * (M a b * x b) + y a * (M a b * y b)) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero,
              x, y]
            ring
      _ = x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
            simp only [Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum]
  rw [hsplit]
  exact add_nonneg (hM.dotProduct_mulVec_nonneg x) (hM.dotProduct_mulVec_nonneg y)

/-- **Upper half-plane stability of Hermitian-PSD determinant pencils**: whenever `S` is Hermitian
and every `B i` is positive semidefinite, `(detPencilPoly m S B).map (algebraMap ℝ ℂ)` has no
zero in the open upper-half-plane polydomain `{z | ∀ o, 0 < (z o).im}`. -/
theorem isHalfPlaneStable_detPencilPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℝ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℝ}
    (hB : ∀ i, (B i).PosSemidef) :
    ((detPencilPoly m S B).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [MvPolynomial.isHalfPlaneStable_iff_forall]
  intro z hz heval
  let M : Matrix d d ℂ :=
    Matrix.scalar d (z none) - S.map (algebraMap ℝ ℂ) +
      ∑ i : Fin m, z (some i) • (B i).map (algebraMap ℝ ℂ)
  have hdet : M.det = 0 := by
    let ev := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z
    have hmap : MvPolynomial.eval z ((detPencilPoly m S B).map (algebraMap ℝ ℂ)) = M.det := by
      rw [detPencilPoly_def, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom]
      change ev _ = M.det
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_sub,
        map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, M,
        Complex.coe_algebraMap, ev]
      by_cases hab : a = b <;> simp [hab]
    rwa [hmap] at heval
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : star v ⬝ᵥ M *ᵥ v = 0 := by rw [hv_ker, dotProduct_zero]
  have hsc : (Matrix.scalar d (z none)) *ᵥ v = z none • v := by
    ext a
    simp [mulVec, Matrix.scalar_apply]
  have hform : star v ⬝ᵥ M *ᵥ v =
      z none * (star v ⬝ᵥ v) - star v ⬝ᵥ (S.map (algebraMap ℝ ℂ)) *ᵥ v +
        ∑ i : Fin m, z (some i) * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v) := by
    simp only [M, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
      hsc, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have him := congrArg Complex.im (hform.symm.trans hq)
  rw [Complex.add_im, Complex.sub_im, Complex.zero_im, Complex.im_sum] at him
  have hvv_im : (star v ⬝ᵥ v).im = 0 := by
    have h1 := star_dotProduct_map_ofReal_im_eq_zero (M := (1 : Matrix d d ℝ)) isHermitian_one v
    simpa [Matrix.map_one] using h1
  have hvv_pos : 0 < (star v ⬝ᵥ v).re := by
    have hne : ∃ a : d, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (_root_.funext h)
    obtain ⟨a₀, ha₀⟩ := hne
    have hre : (star v ⬝ᵥ v).re = ∑ a : d, Complex.normSq (v a) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hre]
    exact Finset.sum_pos' (fun a _ ↦ Complex.normSq_nonneg _)
      ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
  have hS_im := star_dotProduct_map_ofReal_im_eq_zero hS v
  have hB_im (i : Fin m) := star_dotProduct_map_ofReal_im_eq_zero (hB i).isHermitian v
  have hB_re (i : Fin m) := star_dotProduct_map_ofReal_re_nonneg (hB i) v
  have hterm1 : 0 < (z none * (star v ⬝ᵥ v)).im := by
    rw [Complex.mul_im, hvv_im, mul_zero, zero_add]
    exact mul_pos (hz none) hvv_pos
  have hsum_nn :
      0 ≤ ∑ i : Fin m, (z (some i) * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v)).im :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [Complex.mul_im, hB_im i, mul_zero, zero_add]
      exact mul_nonneg (hz (some i)).le (hB_re i)
  linarith

private lemma eval₂_optionElim_eq_map_eval_zero {m : ℕ}
    (F : MvPolynomial (Option (Fin m)) ℝ) :
    MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) F =
      (MvPolynomial.optionEquivLeft ℝ (Fin m) F).map (MvPolynomial.eval 0) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [hp]
    | some i => simp [hp]

private lemma optionEquivLeft_pderiv_some {ι : Type*} (i : ι)
    (F : MvPolynomial (Option ι) ℝ) (k : ℕ) :
    (MvPolynomial.optionEquivLeft ℝ ι (MvPolynomial.pderiv (some i) F)).coeff k =
      MvPolynomial.pderiv i ((MvPolynomial.optionEquivLeft ℝ ι F).coeff k) := by
  induction F using MvPolynomial.induction_on generalizing k with
  | C r =>
    simp only [MvPolynomial.pderiv_C, map_zero, MvPolynomial.optionEquivLeft_C, coeff_zero,
      coeff_C]
    split_ifs <;> simp
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq]
  | mul_X p o hp =>
    cases o with
    | none =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm,
        mul_zero, add_zero, map_mul, MvPolynomial.optionEquivLeft_X_none]
      cases k with
      | zero => simp
      | succ k => simp [hp k]
    | some j =>
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        MvPolynomial.optionEquivLeft_X_some, coeff_add, coeff_mul_C]
      by_cases hji : j = i
      · subst hji
        simp only [MvPolynomial.pderiv_X_self, map_one, mul_one, map_mul,
          MvPolynomial.optionEquivLeft_X_some, coeff_mul_C, MvPolynomial.pderiv_mul]
        rw [hp k, add_comm]
      · have hne : some j ≠ some i := fun h ↦ hji (Option.some.inj h)
        simp only [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hji,
          map_zero, mul_zero, add_zero, map_mul, MvPolynomial.optionEquivLeft_X_some,
          coeff_mul_C, MvPolynomial.pderiv_mul, coeff_zero]
        rw [hp k]

private lemma optionEquivLeft_prodOneSubPDeriv_monic {m d : ℕ} (l : List (Fin m))
    {F : MvPolynomial (Option (Fin m)) ℝ}
    (hmon : (MvPolynomial.optionEquivLeft ℝ (Fin m) F).Monic)
    (hdeg : (MvPolynomial.optionEquivLeft ℝ (Fin m) F).natDegree = d) :
    (MvPolynomial.optionEquivLeft ℝ (Fin m)
        (MvPolynomial.prodOneSubPDeriv (l.map some) F)).Monic ∧
      (MvPolynomial.optionEquivLeft ℝ (Fin m)
        (MvPolynomial.prodOneSubPDeriv (l.map some) F)).natDegree = d := by
  induction l with
  | nil => exact ⟨hmon, hdeg⟩
  | cons i t ih =>
    obtain ⟨hm, hd⟩ := ih
    set Q := MvPolynomial.optionEquivLeft ℝ (Fin m) (MvPolynomial.prodOneSubPDeriv (t.map some) F)
    set R := MvPolynomial.optionEquivLeft ℝ (Fin m)
      (MvPolynomial.pderiv (some i) (MvPolynomial.prodOneSubPDeriv (t.map some) F))
    have hcoeff_R (k : ℕ) : R.coeff k = MvPolynomial.pderiv i (Q.coeff k) :=
      optionEquivLeft_pderiv_some i _ k
    have hR_deg : R.natDegree < d ∨ R = 0 := by
      by_cases hR0 : R = 0
      · exact Or.inr hR0
      · left
        rw [← hd]
        refine lt_of_le_of_ne (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) fun hEq ↦ ?_
        · rw [hcoeff_R, coeff_eq_zero_of_natDegree_lt hk, map_zero]
        · have hlead_R : R.coeff Q.natDegree = 0 := by
            rw [hcoeff_R, coeff_natDegree, hm.leadingCoeff, ← MvPolynomial.C_1,
              MvPolynomial.pderiv_C]
          have : R.coeff R.natDegree = 0 := by rwa [hEq]
          exact leadingCoeff_ne_zero.mpr hR0 this
    have hsub : MvPolynomial.optionEquivLeft ℝ (Fin m)
        (MvPolynomial.prodOneSubPDeriv ((i :: t).map some) F) = Q - R := by
      simp [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, map_sub, Q, R]
    rw [hsub]
    rcases hR_deg with hlt | h0
    · have hlt_Q : R.natDegree < Q.natDegree := by omega
      have hdeg_lt : R.degree < Q.degree := by
        by_cases hR0 : R = 0
        · rw [hR0, degree_zero, degree_eq_natDegree hm.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hR0, degree_eq_natDegree hm.ne_zero]
          exact WithBot.coe_lt_coe.mpr hlt_Q
      exact ⟨hm.sub_of_left hdeg_lt, by rw [natDegree_sub_eq_left_of_natDegree_lt hlt_Q, hd]⟩
    · rw [h0, sub_zero]
      exact ⟨hm, hd⟩

private lemma optionEquivLeft_detPencilPoly_monic {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin m) (detPencilPoly m S B)).Monic ∧
      (MvPolynomial.optionEquivLeft ℝ (Fin m) (detPencilPoly m S B)).natDegree =
        Fintype.card d := by
  let M : Matrix d d (MvPolynomial (Fin m) ℝ) :=
    S.map MvPolynomial.C - ∑ i : Fin m,
      (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) • (B i).map MvPolynomial.C
  have heq : MvPolynomial.optionEquivLeft ℝ (Fin m) (detPencilPoly m S B) = M.charpoly := by
    let e := (MvPolynomial.optionEquivLeft ℝ (Fin m)).toRingHom
    have hnone : e (MvPolynomial.X none) = Polynomial.X := by
      change MvPolynomial.optionEquivLeft ℝ (Fin m) (MvPolynomial.X none) = Polynomial.X
      simp
    have hsome (i : Fin m) : e (MvPolynomial.X (some i)) = Polynomial.C (MvPolynomial.X i) := by
      change MvPolynomial.optionEquivLeft ℝ (Fin m) (MvPolynomial.X (some i)) =
        Polynomial.C (MvPolynomial.X i)
      simp
    have hC (r : ℝ) : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      change MvPolynomial.optionEquivLeft ℝ (Fin m) (MvPolynomial.C r) =
        Polynomial.C (MvPolynomial.C r)
      simp
    change e (detPencilPoly m S B) = M.charpoly
    rw [detPencilPoly_def, Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_sub,
      map_sum, map_mul, hsome, hC, M]
    by_cases hab : a = b <;> simp [hab, hnone] <;> ring
  rw [heq]
  exact ⟨M.charpoly_monic, M.charpoly_natDegree_eq_dim⟩

/-- `Matrix.mixedCharPolyShift S B` is monic over `ℝ`. -/
theorem mixedCharPolyShift_monic {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    (mixedCharPolyShift S B).Monic := by
  rw [mixedCharPolyShift_def, eval₂_optionElim_eq_map_eval_zero]
  obtain ⟨hmon, _⟩ := optionEquivLeft_detPencilPoly_monic m S B
  exact (optionEquivLeft_prodOneSubPDeriv_monic (List.finRange m) hmon rfl).1.map _

/-- `Matrix.mixedCharPolyShift S B` has degree `Fintype.card d`. -/
theorem mixedCharPolyShift_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) :
    (mixedCharPolyShift S B).natDegree = Fintype.card d := by
  rw [mixedCharPolyShift_def, eval₂_optionElim_eq_map_eval_zero]
  obtain ⟨hmon, hdeg⟩ := optionEquivLeft_detPencilPoly_monic m S B
  obtain ⟨hmon', hdeg'⟩ := optionEquivLeft_prodOneSubPDeriv_monic (List.finRange m) hmon hdeg
  rw [hmon'.natDegree_map, hdeg']

/-- `Matrix.mixedCharPoly B` is monic over `ℝ`. -/
theorem mixedCharPoly_monic {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℝ) :
    (mixedCharPoly B).Monic :=
  mixedCharPolyShift_monic 0 B

/-- `Matrix.mixedCharPoly B` has degree `Fintype.card d`. -/
theorem mixedCharPoly_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℝ) :
    (mixedCharPoly B).natDegree = Fintype.card d :=
  mixedCharPolyShift_natDegree 0 B

private lemma aeval_eval₂_optionElim_eq_eval_map {m : ℕ}
    (G : MvPolynomial (Option (Fin m)) ℝ) (t : ℂ) :
    Polynomial.aeval t (MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) G) =
      MvPolynomial.eval (Option.elim' t fun _ ↦ 0) (G.map (algebraMap ℝ ℂ)) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
  change ((Polynomial.aeval t).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X 0))) G =
    MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Option.elim' t fun _ ↦ 0) G
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun o ↦ ?_)
  cases o <;> simp

private lemma aeval_mixedCharPolyShift_eq_eval_subsetSpecialize {d : Type*} [Fintype d]
    [DecidableEq d] {m : ℕ} (S : Matrix d d ℝ) (B : Fin m → Matrix d d ℝ) (t : ℂ) :
    let F : MvPolynomial (Option (Fin m)) ℂ :=
      (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some)
        (detPencilPoly m S B)).map (algebraMap ℝ ℂ)
    let U : Finset (Option (Fin m)) := Finset.univ.image some
    Polynomial.aeval t (mixedCharPolyShift S B) =
      MvPolynomial.eval (Option.elim' t fun _ ↦ Complex.I)
        (MvPolynomial.subsetSpecialize U 0 F) := by
  intro F U
  rw [mixedCharPolyShift_def, aeval_eval₂_optionElim_eq_eval_map,
    MvPolynomial.eval_subsetSpecialize]
  refine congrArg (fun w ↦ MvPolynomial.eval w F) (_root_.funext fun o ↦ ?_)
  cases o with
  | none => simp [U]
  | some i =>
    have hi : some i ∈ U := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp [hi]

/-- **Real-rootedness of shifted mixed characteristic polynomials**: whenever `S` is Hermitian and
every `B i` is positive semidefinite, `mixedCharPolyShift S B` splits over `ℝ` with positive
leading coefficient `1`. -/
theorem mixedCharPolyShift_isPosLeadRealRooted {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℝ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℝ}
    (hB : ∀ i, (B i).PosSemidef) :
    (mixedCharPolyShift S B).IsPosLeadRealRooted := by
  refine ⟨?_, (mixedCharPolyShift_monic S B).leadingCoeff ▸ zero_lt_one⟩
  refine Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun t ht heval ↦ ?_
  let F : MvPolynomial (Option (Fin m)) ℂ :=
    (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some)
      (detPencilPoly m S B)).map (algebraMap ℝ ℂ)
  let U : Finset (Option (Fin m)) := Finset.univ.image some
  have hF_stab : F.IsHalfPlaneStable := by
    dsimp [F]
    rw [← MvPolynomial.prodOneSubPDeriv_map]
    exact MvPolynomial.isHalfPlaneStable_prodOneSubPDeriv _
      (isHalfPlaneStable_detPencilPoly hS hB)
  have hsub_stab : (MvPolynomial.subsetSpecialize U 0 F).IsHalfPlaneStable := by
    have hdisj := hF_stab.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable U 0
    have hmap0 : (fun i : Option (Fin m) ↦ ((0 : Option (Fin m) → ℝ) i : ℂ)) = 0 :=
      _root_.funext fun _ ↦ by simp
    rw [hmap0] at hdisj
    refine hdisj.resolve_left fun hzero ↦ ?_
    exact (mixedCharPolyShift_monic S B).ne_zero (Polynomial.funext fun x ↦ by
      have hx := aeval_mixedCharPolyShift_eq_eval_subsetSpecialize S B (x : ℂ)
      dsimp only at hx
      rw [hzero, map_zero] at hx
      have hev : (mixedCharPolyShift S B).eval x = 0 := by
        have hcomp : Polynomial.aeval (x : ℂ) (mixedCharPolyShift S B) =
            Complex.ofReal ((mixedCharPolyShift S B).eval x) := by
          rw [Polynomial.aeval_def]
          change (mixedCharPolyShift S B).eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) =
            algebraMap ℝ ℂ ((mixedCharPolyShift S B).eval₂ (RingHom.id ℝ) x)
          exact (Polynomial.hom_eval₂ (mixedCharPolyShift S B) (RingHom.id ℝ)
            (algebraMap ℝ ℂ) x).symm
        exact Complex.ofReal_eq_zero.mp (hcomp.symm.trans hx)
      simpa using hev)
  rw [aeval_mixedCharPolyShift_eq_eval_subsetSpecialize] at heval
  exact hsub_stab.eval_ne_zero (fun o ↦ by cases o <;> simp [ht]) heval

/-- **Real-rootedness of mixed characteristic polynomials**: for any `B : Fin m → Matrix d d ℝ`
with every `B i` positive semidefinite, `mixedCharPoly B` is positive-leading real-rooted. -/
theorem mixedCharPoly_isPosLeadRealRooted {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℝ} (hB : ∀ i, (B i).PosSemidef) :
    (mixedCharPoly B).IsPosLeadRealRooted :=
  mixedCharPolyShift_isPosLeadRealRooted isHermitian_zero hB

end PencilAndMixedCharPoly

/-! ### 3. Rank-1 Expectation Identity (MSS Theorem 4.1) -/

section ExpectationIdentity

private lemma det_map_C_add_X_smul_coeff_zero {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M H : Matrix d d R) :
    (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det.coeff 0 = M.det := by
  have hev : (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det.eval 0 =
      M.det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hev

private lemma coeff_one_det_add_X_smul_eq_sum_updateRow {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M H : Matrix d d R) :
    (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det.coeff 1 =
      ∑ i : d, (M.updateRow i (H i)).det := by
  let D : (d → R[X]) [⋀^d]→ₗ[R[X]] R[X] := detRowAlternating
  have hm : (fun i ↦ (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C) i) =
      (fun i ↦ (Polynomial.X : R[X]) • (fun j ↦ Polynomial.C (H i j))) +
        (fun i ↦ fun j ↦ Polynomial.C (M i j)) := by
    ext i j
    simp [add_comm]
  have hexp :
      (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det =
        ∑ s : Finset d, (Polynomial.X : R[X]) ^ s.card *
          D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
            (fun i j ↦ Polynomial.C (M i j))) := by
    refine (congrArg D hm).trans ((D.map_add_univ _ _).trans (Finset.sum_congr rfl fun s _ ↦ ?_))
    have hsmul :
        D (s.piecewise (fun i ↦ (Polynomial.X : R[X]) •
            (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) i)
          (s.piecewise (fun i j ↦ Polynomial.C (H i j))
            (fun i j ↦ Polynomial.C (M i j)))) =
          (∏ _i ∈ s, (Polynomial.X : R[X])) •
            D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) :=
      D.map_piecewise_smul (fun _ : d ↦ (Polynomial.X : R[X]))
        (s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j))) s
    have harg :
        s.piecewise (fun i ↦ (Polynomial.X : R[X]) • fun j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j)) =
          s.piecewise (fun i ↦ (Polynomial.X : R[X]) •
            (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) i)
            (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) :=
      s.piecewise_congr (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])
    rw [harg, hsmul, Finset.prod_const, smul_eq_mul]
  rw [hexp, finsetSum_coeff]
  let pieceMat : Finset d → Matrix d d R := fun s ↦ fun i j ↦ if i ∈ s then H i j else M i j
  have hsum :
      (∑ s : Finset d, ((Polynomial.X : R[X]) ^ s.card *
        D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j)))).coeff 1) =
        ∑ s : Finset d, if s.card = 1 then (pieceMat s).det else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hrow : s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j)) =
        (pieceMat s).map Polynomial.C := by
      funext i j
      rw [Matrix.map_apply]
      by_cases hi : i ∈ s <;> simp [pieceMat, hi]
    have hD : D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j))) = Polynomial.C (pieceMat s).det := by
      rw [hrow]
      change ((pieceMat s).map Polynomial.C).det = Polynomial.C (pieceMat s).det
      exact (RingHom.map_det (Polynomial.C : R →+* R[X]) (pieceMat s)).symm
    rw [hD, mul_comm, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hsum, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (i : d) _ ↦ {i}) (fun i _ ↦ by simp)
    (fun i _ j _ hij ↦ Finset.singleton_injective hij) ?_ ?_).symm
  · intro s hs
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    exact congrArg Matrix.det (Matrix.ext fun a b ↦ by
      by_cases hai : a = i <;> simp [pieceMat, hai])

private lemma det_sub_vecMulVec_eq {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M : Matrix d d R) (u : d → R) :
    (M - Matrix.vecMulVec u u).det =
      M.det - ∑ i : d, (M.updateRow i (Matrix.vecMulVec u u i)).det := by
  have haff : (M - Matrix.vecMulVec u u).det =
      M.det - ((M + Matrix.vecMulVec u u).det - M.det) := by
    rw [sub_eq_add_neg, ← neg_one_smul R (Matrix.vecMulVec u u), Matrix.det_add_smul_vecMulVec]
    ring
  have hpoly :
      (M.map Polynomial.C + (Polynomial.X : R[X]) • (Matrix.vecMulVec u u).map Polynomial.C).det =
        Polynomial.C M.det +
          Polynomial.X * Polynomial.C ((M + Matrix.vecMulVec u u).det - M.det) := by
    have hvec : (Matrix.vecMulVec u u).map Polynomial.C =
        Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ u) := by
      ext i j; simp [vecMulVec_apply]
    rw [hvec, Matrix.det_add_smul_vecMulVec]
    have hdet0 : (M.map Polynomial.C).det = Polynomial.C M.det :=
      (RingHom.map_det (Polynomial.C : R →+* R[X]) M).symm
    have hadd : M.map Polynomial.C + Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ u) =
        (M + Matrix.vecMulVec u u).map Polynomial.C := by
      rw [← hvec]
      ext i j
      simp
    have hdet1 : (M.map Polynomial.C + Matrix.vecMulVec (Polynomial.C ∘ u) (Polynomial.C ∘ u)).det =
        Polynomial.C (M + Matrix.vecMulVec u u).det := by
      rw [hadd]
      exact (RingHom.map_det (Polynomial.C : R →+* R[X]) (M + Matrix.vecMulVec u u)).symm
    rw [hdet0, hdet1, ← map_sub]
  have hcoeff1 : (M + Matrix.vecMulVec u u).det - M.det =
      ∑ i : d, (M.updateRow i (Matrix.vecMulVec u u i)).det := by
    have hc := congrArg (fun p : R[X] ↦ p.coeff 1) hpoly.symm
    rw [coeff_add, coeff_C_of_ne_zero one_ne_zero, zero_add, coeff_X_mul, coeff_C_zero,
      coeff_one_det_add_X_smul_eq_sum_updateRow] at hc
    exact hc
  rw [haff, hcoeff1]

private lemma det_updateRow_finset_sum_smul {d κ R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M : Matrix d d R) (i : d) (s : Finset κ) (w : κ → R) (f : κ → d → R) :
    (M.updateRow i (∑ a ∈ s, w a • f a)).det = ∑ a ∈ s, w a * (M.updateRow i (f a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul R (0 : d → R), det_updateRow_smul,
      zero_mul]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, det_updateRow_add, det_updateRow_smul, ih]

private lemma weighted_sum_det_sub_vecMulVec {d κ R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M : Matrix d d R) (s : Finset κ) (w : κ → R) (u : κ → d → R)
    (hw : ∑ a ∈ s, w a = 1) :
    let B : Matrix d d R := ∑ a ∈ s, w a • Matrix.vecMulVec (u a) (u a)
    ∑ a ∈ s, w a * (M - Matrix.vecMulVec (u a) (u a)).det =
      M.det - (M.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).det.coeff 1 := by
  intro B
  have hstep : ∀ a : κ, w a * (M - Matrix.vecMulVec (u a) (u a)).det =
      w a * M.det - ∑ i : d, w a * (M.updateRow i (Matrix.vecMulVec (u a) (u a) i)).det := by
    intro a
    rw [det_sub_vecMulVec_eq, mul_sub, Finset.mul_sum]
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, Finset.sum_comm (s := s)]
  congr 1
  rw [coeff_one_det_add_X_smul_eq_sum_updateRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : B i = ∑ a ∈ s, w a • Matrix.vecMulVec (u a) (u a) i := by
    ext j
    simp [B, Matrix.sum_apply]
  rw [hBi, det_updateRow_finset_sum_smul]

private noncomputable def dropZeroVar {m : ℕ} :
    Option (Fin (m + 1)) → MvPolynomial (Option (Fin m)) ℝ
  | none => MvPolynomial.X none
  | some i => Fin.cases (0 : MvPolynomial (Option (Fin m)) ℝ)
      (fun j ↦ MvPolynomial.X (some j)) i

private noncomputable def splitZeroVar {m : ℕ} :
    Option (Fin (m + 1)) → (MvPolynomial (Option (Fin m)) ℝ)[X]
  | none => Polynomial.C (MvPolynomial.X none)
  | some i => Fin.cases Polynomial.X (fun j ↦ Polynomial.C (MvPolynomial.X (some j))) i

private noncomputable def dropZeroHom (m : ℕ) :
    MvPolynomial (Option (Fin (m + 1))) ℝ →+* MvPolynomial (Option (Fin m)) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C dropZeroVar

private noncomputable def splitZeroHom (m : ℕ) :
    MvPolynomial (Option (Fin (m + 1))) ℝ →+* (MvPolynomial (Option (Fin m)) ℝ)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) splitZeroVar

private lemma dropZeroHom_C {m : ℕ} (r : ℝ) :
    dropZeroHom m (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.eval₂Hom_C _ _ r

private lemma dropZeroHom_X {m : ℕ} (o : Option (Fin (m + 1))) :
    dropZeroHom m (MvPolynomial.X o) = dropZeroVar o :=
  MvPolynomial.eval₂Hom_X' _ _ o

private lemma splitZeroHom_C {m : ℕ} (r : ℝ) :
    splitZeroHom m (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private lemma splitZeroHom_X {m : ℕ} (o : Option (Fin (m + 1))) :
    splitZeroHom m (MvPolynomial.X o) = splitZeroVar o :=
  MvPolynomial.eval₂Hom_X' _ _ o

private lemma dropZeroHom_eq_coeff_zero {m : ℕ} (F : MvPolynomial (Option (Fin (m + 1))) ℝ) :
    dropZeroHom m F = (splitZeroHom m F).coeff 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [dropZeroHom_C, splitZeroHom_C, coeff_C_zero]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, hp, dropZeroHom_X, splitZeroHom_X]
    cases o with
    | none => simp [dropZeroVar, splitZeroVar]
    | some i =>
      cases i using Fin.cases with
      | zero => simp [dropZeroVar, splitZeroVar]
      | succ j => simp [dropZeroVar, splitZeroVar]

private lemma dropZeroHom_pderiv_zero_eq_coeff_one {m : ℕ}
    (F : MvPolynomial (Option (Fin (m + 1))) ℝ) :
    dropZeroHom m (MvPolynomial.pderiv (some 0) F) = (splitZeroHom m F).coeff 1 := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.pderiv_C, map_zero, splitZeroHom_C, coeff_C_of_ne_zero one_ne_zero]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | mul_X p o hp =>
    rw [MvPolynomial.pderiv_mul]
    cases o with
    | none =>
      rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none 0).symm, mul_zero, add_zero, map_mul,
        hp, dropZeroHom_X, map_mul, splitZeroHom_X]
      simp [dropZeroVar, splitZeroVar, coeff_mul_C]
    | some i =>
      cases i using Fin.cases with
      | zero =>
        rw [MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, dropZeroHom_X]
        have hzero : (dropZeroVar (some (0 : Fin (m + 1))) : MvPolynomial (Option (Fin m)) ℝ) = 0 :=
          by simp [dropZeroVar]
        rw [hzero, mul_zero, zero_add, dropZeroHom_eq_coeff_zero p, map_mul, splitZeroHom_X]
        simp [splitZeroVar]
      | succ j =>
        have hne : some j.succ ≠ some (0 : Fin (m + 1)) := fun h ↦
          Fin.succ_ne_zero j (Option.some.inj h)
        rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero, add_zero, map_mul, hp, dropZeroHom_X,
          map_mul, splitZeroHom_X]
        simp [dropZeroVar, splitZeroVar, coeff_mul_C]

private lemma dropZeroHom_pderiv_succ {m : ℕ} (j : Fin m)
    (F : MvPolynomial (Option (Fin (m + 1))) ℝ) :
    dropZeroHom m (MvPolynomial.pderiv (some j.succ) F) =
      MvPolynomial.pderiv (some j) (dropZeroHom m F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.pderiv_C, map_zero, dropZeroHom_C, MvPolynomial.pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, dropZeroHom_X, map_mul,
      dropZeroHom_X, MvPolynomial.pderiv_mul]
    cases o with
    | none =>
      rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j.succ).symm, map_zero, mul_zero,
        add_zero]
      simp [dropZeroVar, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j).symm]
    | some i =>
      cases i using Fin.cases with
      | zero =>
        have hne : some (0 : Fin (m + 1)) ≠ some j.succ := fun h ↦
          (Fin.succ_ne_zero j).symm (Option.some.inj h)
        rw [MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero, add_zero]
        simp [dropZeroVar]
      | succ k =>
        by_cases hkj : k = j
        · subst hkj
          rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
          simp [dropZeroVar]
        · have hne1 : some k.succ ≠ some j.succ := fun h ↦
            hkj (Fin.succ_injective _ (Option.some.inj h))
          have hne2 : some k ≠ some j := fun h ↦ hkj (Option.some.inj h)
          rw [MvPolynomial.pderiv_X_of_ne hne1, map_zero, mul_zero, add_zero]
          simp [dropZeroVar, MvPolynomial.pderiv_X_of_ne hne2]

private lemma dropZeroHom_prodOneSubPDeriv_succ {m : ℕ} (l : List (Fin m))
    (F : MvPolynomial (Option (Fin (m + 1))) ℝ) :
    dropZeroHom m (MvPolynomial.prodOneSubPDeriv (l.map fun j ↦ some j.succ) F) =
      MvPolynomial.prodOneSubPDeriv (l.map some) (dropZeroHom m F) := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    simp only [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, map_sub, ih,
      dropZeroHom_pderiv_succ]

private lemma eval₂_optionElim_dropZeroHom {m : ℕ}
    (F : MvPolynomial (Option (Fin (m + 1))) ℝ) :
    MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) (dropZeroHom m F) =
      MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) F := by
  let evm : MvPolynomial (Option (Fin m)) ℝ →+* ℝ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X 0)
  let evs : MvPolynomial (Option (Fin (m + 1))) ℝ →+* ℝ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X 0)
  change evm (dropZeroHom m F) = evs F
  induction F using MvPolynomial.induction_on with
  | C r => simp [evm, evs, dropZeroHom_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, hp, dropZeroHom_X]
    cases o with
    | none => simp [evm, evs, dropZeroVar]
    | some i =>
      cases i using Fin.cases with
      | zero => simp [evm, evs, dropZeroVar]
      | succ j => simp [evm, evs, dropZeroVar]

private lemma list_finRange_succ_eq_map (m : ℕ) :
    List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp

private lemma sum_mixedCharPolyShift_rankOne_eq_cons {d κ₀ : Type*} [Fintype d] [DecidableEq d]
    (hκ₀ : Fintype κ₀) {m : ℕ} (S : Matrix d d ℝ) (B' : Fin m → Matrix d d ℝ)
    (v₀ : κ₀ → d → ℝ) (p₀ : κ₀ → ℝ) (hp₀ : ∑ a ∈ @Finset.univ κ₀ hκ₀, p₀ a = 1) :
    let B₀ : Matrix d d ℝ := ∑ a ∈ @Finset.univ κ₀ hκ₀, p₀ a • Matrix.vecMulVec (v₀ a) (v₀ a)
    ∑ a ∈ @Finset.univ κ₀ hκ₀, Polynomial.C (p₀ a) *
        mixedCharPolyShift (S + Matrix.vecMulVec (v₀ a) (v₀ a)) B' =
      mixedCharPolyShift S (Fin.cons B₀ B') := by
  intro B₀
  let M₀ : Matrix d d (MvPolynomial (Option (Fin m)) ℝ) :=
    Matrix.scalar d (MvPolynomial.X none) - S.map MvPolynomial.C +
      ∑ j : Fin m, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin m)) ℝ) •
        (B' j).map MvPolynomial.C
  let F : MvPolynomial (Option (Fin (m + 1))) ℝ := detPencilPoly (m + 1) S (Fin.cons B₀ B')
  have hsplit_F : splitZeroHom m F =
      (M₀.map Polynomial.C +
        (Polynomial.X : (MvPolynomial (Option (Fin m)) ℝ)[X]) •
          (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℝ)).map
            Polynomial.C).det := by
    dsimp [F]
    rw [detPencilPoly_def]
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [M₀, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.sum_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
    by_cases hij : i = j <;>
      simp [hij, splitZeroHom_X, splitZeroHom_C, splitZeroVar] <;>
      ring
  have hdrop_sub :
      dropZeroHom m (F - MvPolynomial.pderiv (some 0) F) =
        ∑ a ∈ @Finset.univ κ₀ hκ₀, MvPolynomial.C (p₀ a) *
          detPencilPoly m (S + Matrix.vecMulVec (v₀ a) (v₀ a)) B' := by
    rw [map_sub, dropZeroHom_eq_coeff_zero, dropZeroHom_pderiv_zero_eq_coeff_one, hsplit_F,
      det_map_C_add_X_smul_coeff_zero]
    have hp₀_mv : ∑ a ∈ @Finset.univ κ₀ hκ₀,
        (MvPolynomial.C (p₀ a) : MvPolynomial (Option (Fin m)) ℝ) = 1 := by
      rw [← map_sum MvPolynomial.C, hp₀, map_one]
    have hB₀_mv :
        (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℝ)) =
          ∑ a ∈ @Finset.univ κ₀ hκ₀,
            (MvPolynomial.C (p₀ a) : MvPolynomial (Option (Fin m)) ℝ) •
              Matrix.vecMulVec (fun k ↦ MvPolynomial.C (v₀ a k))
                (fun k ↦ MvPolynomial.C (v₀ a k)) := by
      ext i j
      simp only [B₀, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        vecMulVec_apply, map_sum, map_mul]
    have haff := weighted_sum_det_sub_vecMulVec M₀ (@Finset.univ κ₀ hκ₀)
      (fun a ↦ MvPolynomial.C (p₀ a)) (fun a k ↦ MvPolynomial.C (v₀ a k)) hp₀_mv
    dsimp only at haff
    rw [← hB₀_mv] at haff
    rw [← haff]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [detPencilPoly_def]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [M₀, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply,
      vecMulVec_apply, map_add, map_mul]
    ring
  rw [mixedCharPolyShift_def, list_finRange_succ_eq_map, List.map_cons,
    MvPolynomial.prodOneSubPDeriv_cons_swap, ← eval₂_optionElim_dropZeroHom,
    show ((List.finRange m).map Fin.succ).map some = (List.finRange m).map (fun j ↦ some j.succ) by
      simp [List.map_map, Function.comp_def],
    dropZeroHom_prodOneSubPDeriv_succ, hdrop_sub, MvPolynomial.prodOneSubPDeriv_sum,
    ← MvPolynomial.coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MvPolynomial.prodOneSubPDeriv_C_mul, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.coe_eval₂Hom, mixedCharPolyShift_def]

private def piSuccEquiv' {m : ℕ} (κ : Fin (m + 1) → Type*) :
    (∀ i : Fin (m + 1), κ i) ≃ κ 0 × ∀ j : Fin m, κ j.succ where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun z := Fin.cases z.1 z.2
  left_inv x := _root_.funext fun i ↦
    Fin.cases (motive := fun i ↦ Fin.cases (x 0) (fun j ↦ x j.succ) i = x i) rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl rfl

private lemma expectedPoly_succ' {m : ℕ} (κ : Fin (m + 1) → Type*)
    (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin (m + 1), κ i) → ℝ[X]) (p : ∀ i : Fin (m + 1), κ i → ℝ) :
    Polynomial.expectedPoly κ hκ f p =
      ∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) *
        Polynomial.expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
          (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ) := by
  have hbij :
      ∑ x ∈ @Finset.univ (∀ i : Fin (m + 1), κ i) (@Pi.instFintype _ _ _ _ hκ),
          C (∏ i : Fin (m + 1), p i (x i)) * f x =
        ∑ z ∈ @Finset.univ (κ 0) (hκ 0) ×ˢ
            @Finset.univ (∀ j : Fin m, κ j.succ)
              (@Pi.instFintype (Fin m) (fun j ↦ κ j.succ) _ _ fun j ↦ hκ j.succ),
          C (∏ i : Fin (m + 1), p i ((piSuccEquiv' κ).symm z i)) *
            f ((piSuccEquiv' κ).symm z) := by
    refine Finset.sum_bij (fun x _ ↦ piSuccEquiv' κ x) (fun _ _ ↦ Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ (piSuccEquiv' κ).injective h)
      (fun z _ ↦ ⟨(piSuccEquiv' κ).symm z, Finset.mem_univ _, (piSuccEquiv' κ).apply_symm_apply z⟩)
      (fun x _ ↦ by simp only [Equiv.symm_apply_apply])
  rw [Polynomial.expectedPoly_def, hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.expectedPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [piSuccEquiv', Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cases_zero,
    Fin.cases_succ, C_mul, mul_assoc]

/-- **Mixed characteristic polynomial rank-1 expectation identity** (Marcus–Spielman–Srivastava
2015, Theorem 4.1, shifted form): if `κ i` are finite index types with coordinate weights `p i`
summing to `1`, and `v i : κ i → d → ℝ` are independent random vectors with covariance matrices
`B i = ∑ a, p i a • vecMulVec (v i a) (v i a)`, then the expected characteristic polynomial of
`S + ∑ i, vecMulVec (v i (x i)) (v i (x i))` equals `mixedCharPolyShift S B`. -/
theorem expectation_charpoly_rankOne_eq_mixedCharPolyShift
    {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {m : ℕ} (S : Matrix d d ℝ) (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
      (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ),
      (∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) →
      Polynomial.expectedPoly κ hκ
        (fun x ↦ (S + ∑ i : Fin m,
          Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly) p =
        mixedCharPolyShift S
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a • Matrix.vecMulVec (v i a) (v i a))
  | 0, S, κ, hκ, v, p, _ => by
    rw [Polynomial.expectedPoly_zero, mixedCharPolyShift_zero]
    simp
  | m + 1, S, κ, hκ, v, p, hp_sum => by
    rw [expectedPoly_succ']
    have hinner (a : κ 0) :
        Polynomial.expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
            (fun y ↦ (S + ∑ i : Fin (m + 1),
              Matrix.vecMulVec (v i (Fin.cases a y i))
                (v i (Fin.cases a y i)) : Matrix d d ℝ).charpoly)
            (fun j ↦ p j.succ) =
          mixedCharPolyShift (S + Matrix.vecMulVec (v 0 a) (v 0 a))
            (fun j : Fin m ↦ ∑ b ∈ @Finset.univ (κ j.succ) (hκ j.succ),
              p j.succ b • Matrix.vecMulVec (v j.succ b) (v j.succ b)) := by
      have heq :
          (fun y : ∀ j : Fin m, κ j.succ ↦
            (S + ∑ i : Fin (m + 1),
              Matrix.vecMulVec (v i (Fin.cases a y i))
                (v i (Fin.cases a y i)) : Matrix d d ℝ).charpoly) =
          (fun y : ∀ j : Fin m, κ j.succ ↦
            ((S + Matrix.vecMulVec (v 0 a) (v 0 a)) + ∑ j : Fin m,
              Matrix.vecMulVec (v j.succ (y j)) (v j.succ (y j)) : Matrix d d ℝ).charpoly) := by
        ext y
        congr 2
        rw [Fin.sum_univ_succ, add_assoc]
        simp only [Fin.cases_zero, Fin.cases_succ]
      rw [heq]
      exact expectation_charpoly_rankOne_eq_mixedCharPolyShift
        (S + Matrix.vecMulVec (v 0 a) (v 0 a))
        (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ) (fun j ↦ v j.succ) (fun j ↦ p j.succ)
        (fun j ↦ hp_sum j.succ)
    simp_rw [hinner]
    have hcons :
        (fun i : Fin (m + 1) ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
          p i a • Matrix.vecMulVec (v i a) (v i a)) =
        Fin.cons (∑ a ∈ @Finset.univ (κ 0) (hκ 0), p 0 a • Matrix.vecMulVec (v 0 a) (v 0 a))
          (fun j : Fin m ↦ ∑ b ∈ @Finset.univ (κ j.succ) (hκ j.succ),
            p j.succ b • Matrix.vecMulVec (v j.succ b) (v j.succ b)) := by
      ext i a b
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcons]
    exact sum_mixedCharPolyShift_rankOne_eq_cons (hκ 0) S _ (v 0) (p 0) (hp_sum 0)

/-- **Mixed characteristic polynomial rank-1 expectation identity** (Marcus–Spielman–Srivastava
2015, Theorem 4.1, unshifted form `S = 0`). -/
theorem expectation_charpoly_rankOne_eq_mixedCharPoly
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) :
    Polynomial.expectedPoly κ hκ
      (fun x ↦ (∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly)
      p =
      mixedCharPoly
        (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a • Matrix.vecMulVec (v i a) (v i a)) := by
  simpa [mixedCharPoly_def] using
    expectation_charpoly_rankOne_eq_mixedCharPolyShift (0 : Matrix d d ℝ) κ hκ v p hp_sum

end ExpectationIdentity

/-! ### 4. Interlacing Family Realization Bound (MSS Theorem 4.4) -/

section RealizationBound

private lemma isHermitian_vecMulVec_self {d : Type*} (u : d → ℝ) :
    (Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isHermitian_finset_sum_vecMulVec {d : Type*} {m : ℕ} (u : Fin m → d → ℝ) :
    (∑ i : Fin m, Matrix.vecMulVec (u i) (u i)).IsHermitian :=
  Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero
    fun i _ ↦ isHermitian_vecMulVec_self (u i)

private lemma isPosLeadRealRooted_charpoly_of_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) : M.charpoly.IsPosLeadRealRooted :=
  ⟨hM.splits_charpoly, by rw [M.charpoly_monic.leadingCoeff]; exact zero_lt_one⟩

private lemma exists_pos_of_sum_eq_one {κ : Type*} (hκ : Fintype κ) (p : κ → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a ∈ @Finset.univ κ hκ, p a = 1) :
    ∃ a : κ, 0 < p a := by
  by_contra! hle
  have hzero : ∀ a ∈ @Finset.univ κ hκ, p a = 0 := fun a _ ↦ le_antisymm (hle a) (hp_nn a)
  rw [Finset.sum_eq_zero hzero] at hp_sum
  exact zero_ne_one hp_sum

/-- **Interlacing family realization for sums of independent rank-1 matrices**
(Marcus–Spielman–Srivastava 2015, Theorem 4.4, shifted form): under probability distributions
`p i` with `∑ a, p i a = 1`, there exists a positive-probability outcome `x` whose realized matrix
`S + ∑ i, v_i(x_i) v_i(x_i)ᵀ` has largest eigenvalue at most the maximum root of
`mixedCharPolyShift S B`. -/
theorem exists_maxRoot_charpoly_le_mixedCharPolyShift
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℝ} (hS : S.IsHermitian)
    (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      (S + ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly.maxRoot ≤
        (mixedCharPolyShift S
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (v i a))).maxRoot := by
  classical
  let f : (∀ i : Fin m, κ i) → ℝ[X] :=
    fun x ↦ (S + ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly
  rcases Nat.eq_zero_or_pos (Fintype.card d) with hcard0 | hcard_pos
  · have hex (i : Fin m) : ∃ a : κ i, 0 < p i a :=
      exists_pos_of_sum_eq_one (hκ i) (p i) (hp_nn i) (hp_sum i)
    choose x hx using hex
    refine ⟨x, hx, ?_⟩
    have hfx_1 : f x = 1 := Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _)
      (by rw [Matrix.charpoly_natDegree_eq_dim, hcard0])
    have hmix_1 : mixedCharPolyShift S (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
        p i a • Matrix.vecMulVec (v i a) (v i a)) = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (mixedCharPolyShift_monic S _)
        (by rw [mixedCharPolyShift_natDegree, hcard0])
    rw [show (S + ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly =
      f x from rfl, hfx_1, hmix_1]
  · have hf_pos (x : ∀ i : Fin m, κ i) : (f x).IsPosLeadRealRooted :=
      isPosLeadRealRooted_charpoly_of_isHermitian
        (hS.add (isHermitian_finset_sum_vecMulVec fun i ↦ v i (x i)))
    have hdeg (x : ∀ i : Fin m, κ i) : (f x).natDegree = Fintype.card d :=
      Matrix.charpoly_natDegree_eq_dim _
    have hp_pos (i : Fin m) : 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a := by
      rw [hp_sum i]; exact zero_lt_one
    have hsplits (w : ∀ i : Fin m, κ i → ℝ) (hw_nn : ∀ i a, 0 ≤ w i a) :
        (Polynomial.expectedPoly κ hκ f w).Splits := by
      by_cases hw_pos : ∀ i : Fin m, 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), w i a
      · let s : Fin m → ℝ := fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), w i a
        let q : ∀ i : Fin m, κ i → ℝ := fun i a ↦ w i a / s i
        have hq_nn (i : Fin m) (a : κ i) : 0 ≤ q i a := div_nonneg (hw_nn i a) (hw_pos i).le
        have hq_sum (i : Fin m) : ∑ a ∈ @Finset.univ (κ i) (hκ i), q i a = 1 := by
          simp only [q, ← Finset.sum_div]
          exact div_self (hw_pos i).ne'
        have hexp_eq : Polynomial.expectedPoly κ hκ f w =
            Polynomial.C (∏ i : Fin m, s i) * Polynomial.expectedPoly κ hκ f q := by
          rw [Polynomial.expectedPoly_def, Polynomial.expectedPoly_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc, ← Polynomial.C_mul, ← Finset.prod_mul_distrib]
          congr 2
          exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ (w i (x i)) (hw_pos i).ne').symm
        rw [hexp_eq, expectation_charpoly_rankOne_eq_mixedCharPolyShift S κ hκ v q hq_sum]
        have hB_psd (i : Fin m) :
            (∑ a ∈ @Finset.univ (κ i) (hκ i),
              q i a • Matrix.vecMulVec (v i a) (v i a)).PosSemidef :=
          Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
            fun a _ ↦ (posSemidef_vecMulVec_self (v i a)).smul (hq_nn i a)
        exact (mixedCharPolyShift_isPosLeadRealRooted hS hB_psd).splits.C_mul _
      · push Not at hw_pos
        obtain ⟨i₀, hi₀⟩ := hw_pos
        have hi₀_sum0 : ∑ a ∈ @Finset.univ (κ i₀) (hκ i₀), w i₀ a = 0 :=
          le_antisymm hi₀ (Finset.sum_nonneg fun a _ ↦ hw_nn i₀ a)
        have hi₀_zero : ∀ a ∈ @Finset.univ (κ i₀) (hκ i₀), w i₀ a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw_nn i₀ a).mp hi₀_sum0
        have hexp0 : Polynomial.expectedPoly κ hκ f w = 0 := by
          rw [Polynomial.expectedPoly_def]
          exact Finset.sum_eq_zero fun x _ ↦ by
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀_zero (x i₀) (Finset.mem_univ _))]
            simp
        rw [hexp0]
        exact Polynomial.Splits.zero
    obtain ⟨_, _, x, hx_pos, hx_le⟩ :=
      Polynomial.exists_choice_maxRoot_le_expectedPoly_of_weighted_splits
        κ hκ f p hcard_pos hf_pos hdeg hp_nn hp_pos hsplits
    rw [expectation_charpoly_rankOne_eq_mixedCharPolyShift S κ hκ v p hp_sum] at hx_le
    exact ⟨x, hx_pos, hx_le⟩

/-- Unshifted (`S = 0`) interlacing family realization for sums of independent rank-1 matrices. -/
theorem exists_maxRoot_charpoly_le_mixedCharPoly
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      (∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) : Matrix d d ℝ).charpoly.maxRoot ≤
        (mixedCharPoly
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (v i a))).maxRoot := by
  simpa [mixedCharPoly_def] using
    exists_maxRoot_charpoly_le_mixedCharPolyShift isHermitian_zero κ hκ v p hp_nn hp_sum

private lemma le_smul_one_of_maxRoot_charpoly_le {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) {r : ℝ} (hr : M.charpoly.maxRoot ≤ r) :
    M ≤ r • (1 : Matrix d d ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card d) with hcard0 | hcard_pos
  · have hemp := Fintype.card_eq_zero_iff.mp hcard0
    have heq : M = r • (1 : Matrix d d ℝ) := Matrix.ext fun i ↦ False.elim (hemp.false i)
    rw [heq]
  · have hdeg : 1 ≤ M.charpoly.natDegree := by
      rwa [Matrix.charpoly_natDegree_eq_dim]
    have hM_pos : M.charpoly.IsPosLeadRealRooted := isPosLeadRealRooted_charpoly_of_isHermitian hM
    have h_eig_le (j : d) : hM.eigenvalues j ≤ r := by
      have hmem : hM.eigenvalues j ∈ M.charpoly.roots := by
        rw [hM.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact (Polynomial.le_maxRoot_of_mem_roots hM_pos hdeg hmem).trans hr
    have hU : (hM.eigenvectorUnitary : Matrix d d ℝ) *
        (hM.eigenvectorUnitary : Matrix d d ℝ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    have heq : r • (1 : Matrix d d ℝ) - M =
        (hM.eigenvectorUnitary : Matrix d d ℝ) *
          Matrix.diagonal (fun j ↦ r - hM.eigenvalues j) *
          (hM.eigenvectorUnitary : Matrix d d ℝ)ᴴ := by
      have hspec : M = (hM.eigenvectorUnitary : Matrix d d ℝ) *
          Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary : Matrix d d ℝ)ᴴ := by
        have hs := hM.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hr1 : r • (1 : Matrix d d ℝ) = (hM.eigenvectorUnitary : Matrix d d ℝ) *
          Matrix.diagonal (fun _ ↦ r) * (hM.eigenvectorUnitary : Matrix d d ℝ)ᴴ := by
        have hdiag : Matrix.diagonal (fun _ : d ↦ r) = r • (1 : Matrix d d ℝ) :=
          Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      conv_lhs => rhs; rw [hspec]
      rw [hr1, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    rw [Matrix.le_iff, heq]
    exact (PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (h_eig_le j)).mul_mul_conjTranspose_same _

/-- **Loewner realization bound from mixed characteristic polynomial maximum root**: there exists
a positive-probability choice `x` such that `∑ i, vecMulVec (v i (x i)) (v i (x i))` is Loewner-
dominated by `(mixedCharPoly B).maxRoot • 1`. -/
theorem exists_sumVecMulVec_le_maxRoot_mixedCharPoly_smul_one
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) ≤
        (mixedCharPoly
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (v i a))).maxRoot • (1 : Matrix d d ℝ) := by
  obtain ⟨x, hx_pos, hx_le⟩ := exists_maxRoot_charpoly_le_mixedCharPoly κ hκ v p hp_nn hp_sum
  have hM : (∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i))).IsHermitian :=
    isHermitian_finset_sum_vecMulVec fun i ↦ v i (x i)
  exact ⟨x, hx_pos, le_smul_one_of_maxRoot_charpoly_le hM hx_le⟩

end RealizationBound

/-! ### 5. Base-Case Witnesses -/

section Witnesses

private lemma detPencilPoly_fin_one_two (a b : ℝ) :
    detPencilPoly 2 (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (Fin.cons !![a] (Fin.cons !![b] Fin.elim0)) =
      MvPolynomial.X none + MvPolynomial.C a * MvPolynomial.X (some 0) +
        MvPolynomial.C b * MvPolynomial.X (some 1) := by
  rw [detPencilPoly_def, Matrix.det_fin_one]
  simp [Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
  ring

/-- Concrete `1 × 1` two-vector mixed characteristic polynomial witness verifying both the
expectation identity (MSS Theorem 4.1) and the interlacing selection inequality (MSS Theorem 4.4)
for equal-probability rank-1 terms `1` and `0`. -/
theorem mixedCharPoly_fin_one_witness :
    let v : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ a ↦ Fin.cases ![1] ![0] a
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ ∑ a : Fin 2, p i a • Matrix.vecMulVec (v i a) (v i a)
    B 0 = !![(1 / 2 : ℝ)] ∧ B 1 = !![(1 / 2 : ℝ)] ∧
      mixedCharPoly B = X - C (1 : ℝ) ∧
      (mixedCharPoly B).maxRoot = 1 ∧
      Polynomial.expectedPoly (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ inferInstance)
        (fun x ↦
          (∑ i : Fin 2, Matrix.vecMulVec (v i (x i)) (v i (x i)) :
            Matrix (Fin 1) (Fin 1) ℝ).charpoly) p =
        X - C (1 : ℝ) := by
  dsimp only
  set v : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ a ↦ Fin.cases ![1] ![0] a
  set p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  set B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ ∑ a : Fin 2, p i a • Matrix.vecMulVec (v i a) (v i a)
  have hB (i : Fin 2) : B i = !![(1 / 2 : ℝ)] := by
    ext r s
    fin_cases r; fin_cases s
    simp [B, Fin.sum_univ_succ, v, p]
  have hp_sum (i : Fin 2) : ∑ a : Fin 2, p i a = 1 := by
    simp [p]
  have hexp := expectation_charpoly_rankOne_eq_mixedCharPoly (fun _ : Fin 2 ↦ Fin 2)
    (fun _ ↦ inferInstance) v p hp_sum
  have hB_cons : B = Fin.cons !![(1 / 2 : ℝ)] (Fin.cons !![(1 / 2 : ℝ)] Fin.elim0) := by
    ext i r s
    fin_cases i <;> simp [hB 0, hB 1]
  have hmix : mixedCharPoly B = X - C (1 : ℝ) := by
    rw [mixedCharPoly_def, mixedCharPolyShift_def, hB_cons, detPencilPoly_fin_one_two]
    have hpd : MvPolynomial.prodOneSubPDeriv ((List.finRange 2).map some)
        (MvPolynomial.X none + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 0) +
          MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 1)) =
        MvPolynomial.X none + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 0) +
          MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 1) - MvPolynomial.C (1 : ℝ) := by
      have hlist : (List.finRange 2).map some = [some (0 : Fin 2), some 1] := by decide
      rw [hlist]
      have h01 : (some (0 : Fin 2) : Option (Fin 2)) ≠ some 1 := by decide
      have h10 : (some (1 : Fin 2) : Option (Fin 2)) ≠ some 0 := by decide
      have hn0 : (none : Option (Fin 2)) ≠ some 0 := by simp
      have hn1 : (none : Option (Fin 2)) ≠ some 1 := by simp
      simp only [MvPolynomial.prodOneSubPDeriv_cons, MvPolynomial.prodOneSubPDeriv_nil, map_add,
        map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.pderiv_X_of_ne h10,
        MvPolynomial.pderiv_X_of_ne hn0, MvPolynomial.pderiv_X_of_ne hn1,
        MvPolynomial.pderiv_C, mul_zero, mul_one, add_zero, zero_add, sub_zero]
      have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Option (Fin 2)) ℝ) +
          MvPolynomial.C (1 / 2 : ℝ) = MvPolynomial.C 1 := by
        rw [← map_add]; norm_num
      rw [sub_eq_add_neg, sub_eq_add_neg]
      calc (MvPolynomial.X (none : Option (Fin 2)) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 0) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 1)) +
            -MvPolynomial.C (1 / 2 : ℝ) + -MvPolynomial.C (1 / 2 : ℝ)
          = (MvPolynomial.X (none : Option (Fin 2)) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 0) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 1)) +
            -(MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) := by ring
        _ = (MvPolynomial.X (none : Option (Fin 2)) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 0) +
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (some 1)) -
            MvPolynomial.C (1 : ℝ) := by
          rw [hhalf, sub_eq_add_neg]
    rw [hpd, ← MvPolynomial.coe_eval₂Hom]
    simp
  have hmax : (mixedCharPoly B).maxRoot = 1 := by
    rw [hmix, maxRoot_X_sub_C]
  exact ⟨hB 0, hB 1, hmix, hmax, hexp.trans hmix⟩

/-- Concrete `2 × 2` diagonal witness: for the standard rank-1 projections `E₀₀` and `E₁₁`,
`mixedCharPoly ![E₀₀, E₁₁] = (X - C 1) ^ 2` with maximum root `1`. -/
theorem mixedCharPoly_diag_witness :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![(1 : ℝ), 0], Matrix.diagonal ![(0 : ℝ), 1]]
    mixedCharPoly B = (X - C (1 : ℝ)) ^ 2 ∧ (mixedCharPoly B).maxRoot = 1 := by
  dsimp only
  set B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![(1 : ℝ), 0], Matrix.diagonal ![(0 : ℝ), 1]]
  have hdet : detPencilPoly 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) B =
      (MvPolynomial.X none + MvPolynomial.X (some 0)) *
        (MvPolynomial.X none + MvPolynomial.X (some 1)) := by
    rw [detPencilPoly_def, Matrix.det_fin_two]
    simp [B, Fin.sum_univ_two, Matrix.scalar_apply]
  have hmix : mixedCharPoly B = (X - C (1 : ℝ)) ^ 2 := by
    rw [mixedCharPoly_def, mixedCharPolyShift_def, hdet]
    have hpd : MvPolynomial.prodOneSubPDeriv ((List.finRange 2).map some)
        (((MvPolynomial.X none : MvPolynomial (Option (Fin 2)) ℝ) + MvPolynomial.X (some 0)) *
          (MvPolynomial.X none + MvPolynomial.X (some 1))) =
        (MvPolynomial.X none + MvPolynomial.X (some 0) - 1) *
          (MvPolynomial.X none + MvPolynomial.X (some 1) - 1) := by
      have hlist : (List.finRange 2).map some = [some (0 : Fin 2), some 1] := by decide
      rw [hlist]
      have h01 : (some (0 : Fin 2) : Option (Fin 2)) ≠ some 1 := by decide
      have h10 : (some (1 : Fin 2) : Option (Fin 2)) ≠ some 0 := by decide
      have hn0 : (none : Option (Fin 2)) ≠ some 0 := by simp
      have hn1 : (none : Option (Fin 2)) ≠ some 1 := by simp
      simp [h01, h10, hn0, hn1]
      ring
    rw [hpd, ← MvPolynomial.coe_eval₂Hom]
    simp [sq]
  have hmax : (mixedCharPoly B).maxRoot = 1 := by
    rw [hmix]
    have hpos : ((X - C (1 : ℝ)) ^ 2).IsPosLeadRealRooted := by
      refine ⟨(Splits.X_sub_C (1 : ℝ)).pow 2, ?_⟩
      rw [leadingCoeff_pow, (monic_X_sub_C (1 : ℝ)).leadingCoeff, one_pow]
      exact zero_lt_one
    have hdeg : ((X - C (1 : ℝ)) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    refine le_antisymm ?_ ?_
    · rw [maxRoot_le_iff_forall_mem_roots hpos (by omega)]
      intro r hr
      rw [roots_pow, Multiset.mem_nsmul, roots_X_sub_C, Multiset.mem_singleton] at hr
      linarith [hr.2]
    · refine le_maxRoot_of_mem_roots hpos (by omega) ?_
      rw [roots_pow, Multiset.mem_nsmul, roots_X_sub_C, Multiset.mem_singleton]
      exact ⟨by decide, rfl⟩
  exact ⟨hmix, hmax⟩

end Witnesses

end Matrix
