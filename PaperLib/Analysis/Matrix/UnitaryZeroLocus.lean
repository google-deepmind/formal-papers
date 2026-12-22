/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Matrix.ChebotarevMinor
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Real Polynomial Zero Sets and Generic Nonvanishing Minors on the Unitary Group

This module develops real-algebraic genericity on the complex unitary group
`Matrix.unitaryGroup n ℂ` and applies it to prove that unitary matrices with all square minors
nonzero (`Matrix.AllMinorsNeZero`) form an open, dense, Haar-probability-`1` subset.

## Main declarations

- `Matrix.realCoord` (`_def`, `_apply`, `Matrix.continuous_realCoord`): canonical real-coordinate
  embedding `Matrix n n ℂ → (n × n × Bool → ℝ)` splitting each matrix entry into real and
  imaginary parts.
- `Matrix.hermRealEquiv` (`_apply`, `_symm_toMatrix_apply`): linear equivalence identifying the
  real Hermitian Frobenius space `Matrix.HermFrobenius n` with `n × n → ℝ` for linearly ordered `n`.
- `Matrix.haarProb_eval_eq_zero_of_exists_ne_zero` and
  `Matrix.isOpen_dense_haarProb_one_eval_ne_zero`: Cayley–Fubini theorem showing that if a real
  multivariate polynomial in `Matrix.realCoord` is nonzero at some `U₀ ∈ unitaryGroup n ℂ`, then
  its zero set has `TauCeti.haarProb` measure `0` and its nonvanishing locus is open, dense, and
  has `TauCeti.haarProb` measure `1`.
- `Matrix.allMinorsNeZero_iff_entry_ne_zero_of_card_le_three` and
  `Matrix.dftMatrix_finFour_unitary_entry_ne_zero_not_allMinorsNeZero`: characterization of
  `Matrix.AllMinorsNeZero` for unitary matrices of dimension `≤ 3` via entrywise nonvanishing,
  together with a `4 × 4` DFT sharpness witness.
- `Matrix.cayley_smul_hilbertMatrix_mem_unitaryGroup`,
  `Matrix.exists_allMinorsNeZero_cayley_hilbertMatrix`, and
  `Matrix.isOpen_dense_haarProb_one_allMinorsNeZero`: explicit Cayley–Hilbert witness with all
  minors nonzero and genericity (openness, density, and Haar probability `1`) of
  `Matrix.AllMinorsNeZero` on `Matrix.unitaryGroup (Fin d) ℂ`.

## References

* Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur, *Convex roofs
  witnessing Kirkwood-Dirac nonpositivity*, arXiv:2407.04558 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Real-Coordinate Embedding and Hermitian Linear Coordinates -/

section RealCoord

/-- Canonical real-coordinate map of a complex matrix, sending `(i, j, false)` to `(U i j).re`
and `(i, j, true)` to `(U i j).im`. -/
def realCoord {n : Type*} (U : Matrix n n ℂ) (p : n × n × Bool) : ℝ :=
  if p.2.2 then (U p.1 p.2.1).im else (U p.1 p.2.1).re

/-- Definitional unfolding of `Matrix.realCoord`. -/
theorem realCoord_def {n : Type*} (U : Matrix n n ℂ) :
    realCoord U = fun p ↦ if p.2.2 then (U p.1 p.2.1).im else (U p.1 p.2.1).re := by
  ext p; rw [realCoord]

/-- Entrywise evaluation of `Matrix.realCoord`. -/
@[simp, grind =]
theorem realCoord_apply {n : Type*} (U : Matrix n n ℂ) (p : n × n × Bool) :
    realCoord U p = if p.2.2 then (U p.1 p.2.1).im else (U p.1 p.2.1).re := by
  rw [realCoord]

/-- The real-coordinate embedding `Matrix.realCoord` is continuous on `Matrix n n ℂ`. -/
@[fun_prop]
theorem continuous_realCoord {n : Type*} : Continuous (realCoord (n := n)) := by
  refine continuous_pi fun p ↦ ?_
  have hentry : Continuous fun U : Matrix n n ℂ ↦ U p.1 p.2.1 :=
    (continuous_apply p.2.1).comp (continuous_apply p.1)
  have heq : (fun U : Matrix n n ℂ ↦ realCoord U p) =
      fun U ↦ if p.2.2 then (U p.1 p.2.1).im else (U p.1 p.2.1).re := by
    ext U; rw [realCoord_apply]
  rw [heq]
  by_cases hp : p.2.2
  · simp only [hp, ite_true]; exact Complex.continuous_im.comp hentry
  · simp only [hp]; exact Complex.continuous_re.comp hentry

end RealCoord

section HermRealEquiv

private def hermOfRealFun {n : Type*} [LinearOrder n] (x : n × n → ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦
    if i = j then (x (i, i) : ℂ)
    else if i < j then (x (i, j) : ℂ) + (x (j, i) : ℂ) * I
    else (x (j, i) : ℂ) - (x (i, j) : ℂ) * I

private lemma isHermitian_hermOfRealFun {n : Type*} [LinearOrder n] (x : n × n → ℝ) :
    (hermOfRealFun x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermOfRealFun, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.ne, hij, hij.ne', hij.not_gt, Complex.conj_ofReal, sub_eq_add_neg]
  · simp [Complex.conj_ofReal]
  · simp [hij.ne', hij.not_gt, hij.ne, hij, Complex.conj_ofReal, sub_eq_add_neg]

/-- Linear equivalence identifying `Matrix.HermFrobenius n` with `n × n → ℝ` for any linearly
ordered index type `n`, reading `(H i j).re` for `i ≤ j` and `(H j i).im` for `j < i`. -/
def hermRealEquiv {n : Type*} [LinearOrder n] : HermFrobenius n ≃ₗ[ℝ] (n × n → ℝ) where
  toFun H p := if p.1 ≤ p.2 then (H.toMatrix p.1 p.2).re else (H.toMatrix p.2 p.1).im
  invFun x := HermFrobenius.ofIsHermitian (hermOfRealFun x) (isHermitian_hermOfRealFun x)
  left_inv H := by
    ext i j
    have hij_star : star (H.toMatrix j i) = H.toMatrix i j := by
      simpa only [Matrix.conjTranspose_apply] using
        congrFun (congrFun H.isHermitian_toMatrix i) j
    simp only [HermFrobenius.toMatrix_ofIsHermitian, hermOfRealFun, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij, hij.le, hij.not_ge]
    · have him : (H.toMatrix i i).im = 0 := Complex.conj_eq_iff_im.mp hij_star
      simp [Complex.ext_iff, him]
    · simp only [hij.ne', ↓reduceIte, hij.not_gt, hij.not_ge, hij.le]
      exact Complex.ext (by simpa using congrArg Complex.re hij_star)
        (by simpa using congrArg Complex.im hij_star)
  right_inv x := by
    ext ⟨i, j⟩
    simp only [HermFrobenius.toMatrix_ofIsHermitian, hermOfRealFun, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.le, hij.ne, hij]
    · simp
    · simp [hij.not_ge, hij.ne, hij]
  map_add' _ _ := by ext ⟨i, j⟩; by_cases h : i ≤ j <;> simp [h]
  map_smul' _ _ := by ext ⟨i, j⟩; by_cases h : i ≤ j <;> simp [h, Complex.real_smul]

/-- Entrywise evaluation of `Matrix.hermRealEquiv`. -/
@[simp, grind =]
theorem hermRealEquiv_apply {n : Type*} [LinearOrder n] (H : HermFrobenius n) (p : n × n) :
    hermRealEquiv H p =
      if p.1 ≤ p.2 then (H.toMatrix p.1 p.2).re else (H.toMatrix p.2 p.1).im := by
  dsimp only [hermRealEquiv]; rfl

/-- Explicit entrywise evaluation of `(hermRealEquiv.symm x).toMatrix`. -/
theorem hermRealEquiv_symm_toMatrix_apply {n : Type*} [LinearOrder n] (x : n × n → ℝ)
    (i j : n) :
    (hermRealEquiv.symm x).toMatrix i j =
      if i = j then (x (i, i) : ℂ)
      else if i < j then (x (i, j) : ℂ) + (x (j, i) : ℂ) * I
      else (x (j, i) : ℂ) - (x (i, j) : ℂ) * I := by
  change (hermRealEquiv.invFun x).toMatrix i j = _
  dsimp only [hermRealEquiv, HermFrobenius.toMatrix_ofIsHermitian, hermOfRealFun, Matrix.of_apply]
  rfl

end HermRealEquiv

private lemma det_ne_zero_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : U.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-! ### 2. Cayley–Fubini Theorem for Real Polynomials on `unitaryGroup n ℂ` -/

section CayleyFubini

private def reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).re

private def imMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).im

private lemma eval_reMvPoly {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (reMvPoly p) = (MvPolynomial.eval (fun v ↦ (x v : ℂ)) p).re := by
  rw [reMvPoly, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial,
    show ∏ v ∈ m.support, (x v : ℂ) ^ m v = ((∏ v ∈ m.support, x v ^ m v : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; rfl

private lemma eval_imMvPoly {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (imMvPoly p) = (MvPolynomial.eval (fun v ↦ (x v : ℂ)) p).im := by
  rw [imMvPoly, map_sum, MvPolynomial.eval_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial,
    show ∏ v ∈ m.support, (x v : ℂ) ^ m v = ((∏ v ∈ m.support, x v ^ m v : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]; rfl

private def hermMvPoly (n : Type*) [LinearOrder n] : Matrix n n (MvPolynomial (n × n) ℂ) :=
  Matrix.of fun i j ↦
    if i = j then MvPolynomial.X (i, i)
    else if i < j then MvPolynomial.X (i, j) + MvPolynomial.C I * MvPolynomial.X (j, i)
    else MvPolynomial.X (j, i) - MvPolynomial.C I * MvPolynomial.X (i, j)

private lemma eval_hermMvPoly {n : Type*} [LinearOrder n] (x : n × n → ℝ) (i j : n) :
    MvPolynomial.eval (fun v ↦ (x v : ℂ)) (hermMvPoly n i j) =
      (hermRealEquiv.symm x).toMatrix i j := by
  rw [hermRealEquiv_symm_toMatrix_apply, hermMvPoly, Matrix.of_apply]
  split_ifs <;> simp [mul_comm]

private lemma eval_map_ofRealHom {σ : Type*} (x : σ → ℝ) (q : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun v ↦ (x v : ℂ)) (MvPolynomial.map Complex.ofRealHom q) =
      (MvPolynomial.eval x q : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma continuous_cayley_herm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun H : HermFrobenius n ↦
      (⟨cayley H.toMatrix, H.isHermitian_toMatrix.cayley_mem_unitaryGroup⟩ :
        unitaryGroup n ℂ) := by
  refine Continuous.subtype_mk ?_ _
  simp_rw [Matrix.cayley_def]
  have hto := HermFrobenius.continuous_toMatrix (n := n)
  have h1 : Continuous fun H : HermFrobenius n ↦ 1 - I • H.toMatrix :=
    continuous_const.sub (hto.const_smul I)
  have hinv : Continuous fun H : HermFrobenius n ↦ (1 - I • H.toMatrix)⁻¹ := by
    rw [show (fun H : HermFrobenius n ↦ (1 - I • H.toMatrix)⁻¹) =
        fun H ↦ (1 - I • H.toMatrix).det⁻¹ • (1 - I • H.toMatrix).adjugate by
      ext H i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact ((Continuous.matrix_det h1).inv₀ fun H ↦
      H.isHermitian_toMatrix.isUnit_det_one_sub_I_smul.ne_zero).smul (Continuous.matrix_adjugate h1)
  exact (continuous_const.add (hto.const_smul I)).mul hinv

private lemma continuous_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous fun x : σ → ℝ ↦ MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

private def cayleyAsubPoly (n : Type*) [DecidableEq n] [LinearOrder n] :
    Matrix n n (MvPolynomial (n × n) ℂ) :=
  1 - (MvPolynomial.C I : MvPolynomial (n × n) ℂ) • hermMvPoly n

private def cayleyDenPoly (n : Type*) [Fintype n] [DecidableEq n] [LinearOrder n] :
    MvPolynomial (n × n) ℝ :=
  reMvPoly (cayleyAsubPoly n).det ^ 2 + imMvPoly (cayleyAsubPoly n).det ^ 2

private def cayleyNumMat {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (V : Matrix n n ℂ) : Matrix n n (MvPolynomial (n × n) ℂ) :=
  let det_p := (cayleyAsubPoly n).det
  let cI : MvPolynomial (n × n) ℂ := MvPolynomial.C I
  let det_conj : MvPolynomial (n × n) ℂ :=
    MvPolynomial.map Complex.ofRealHom (reMvPoly det_p) -
      cI * MvPolynomial.map Complex.ofRealHom (imMvPoly det_p)
  (V.map MvPolynomial.C * (1 + cI • hermMvPoly n) * (cayleyAsubPoly n).adjugate) *
    (det_conj • (1 : Matrix n n (MvPolynomial (n × n) ℂ)))

private def cayleyNumPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (V : Matrix n n ℂ) (p : n × n × Bool) : MvPolynomial (n × n) ℝ :=
  if p.2.2 then imMvPoly (cayleyNumMat V p.1 p.2.1) else reMvPoly (cayleyNumMat V p.1 p.2.1)

private def cayleyClearDenomPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (V : Matrix n n ℂ) (P : MvPolynomial (n × n × Bool) ℝ) : MvPolynomial (n × n) ℝ :=
  ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) *
    (∏ v ∈ m.support, cayleyNumPoly V v ^ m v) *
    cayleyDenPoly n ^ (P.totalDegree - ∑ v ∈ m.support, m v)

private lemma eval_cayleyAsubPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (x : n × n → ℝ) :
    (MvPolynomial.eval (fun v ↦ (x v : ℂ))).mapMatrix (cayleyAsubPoly n) =
      1 - I • (hermRealEquiv.symm x).toMatrix := by
  ext i j; by_cases hij : i = j <;> simp [cayleyAsubPoly, eval_hermMvPoly, hij]

private lemma eval_cayleyDenPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (x : n × n → ℝ) :
    MvPolynomial.eval x (cayleyDenPoly n) =
      Complex.normSq (1 - I • (hermRealEquiv.symm x).toMatrix).det := by
  have hdet : MvPolynomial.eval (fun v ↦ (x v : ℂ)) (cayleyAsubPoly n).det =
      (1 - I • (hermRealEquiv.symm x).toMatrix).det := by
    rw [RingHom.map_det, eval_cayleyAsubPoly x]
  simp only [cayleyDenPoly, map_add, map_pow, eval_reMvPoly, eval_imMvPoly, hdet,
    Complex.normSq_apply]
  ring

private lemma cayleyDenPoly_pos {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (x : n × n → ℝ) : 0 < MvPolynomial.eval x (cayleyDenPoly n) := by
  rw [eval_cayleyDenPoly]
  exact Complex.normSq_pos.mpr
    (hermRealEquiv.symm x).isHermitian_toMatrix.isUnit_det_one_sub_I_smul.ne_zero

private lemma eval_cayleyNumPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (V : Matrix n n ℂ) (x : n × n → ℝ) (p : n × n × Bool) :
    MvPolynomial.eval x (cayleyNumPoly V p) =
      MvPolynomial.eval x (cayleyDenPoly n) *
        realCoord (V * cayley (hermRealEquiv.symm x).toMatrix) p := by
  let H := (hermRealEquiv.symm x).toMatrix
  let D := (1 - I • H).det
  have hD_ne : D ≠ 0 :=
    (hermRealEquiv.symm x).isHermitian_toMatrix.isUnit_det_one_sub_I_smul.ne_zero
  let ev := MvPolynomial.eval (fun v ↦ (x v : ℂ))
  have h_ev_sub : ev.mapMatrix (cayleyAsubPoly n) = 1 - I • H := eval_cayleyAsubPoly x
  have h_ev_det : ev (cayleyAsubPoly n).det = D := by rw [RingHom.map_det, h_ev_sub]
  have h_ev_M : ev.mapMatrix (cayleyNumMat V) = (Complex.normSq D : ℂ) • (V * cayley H) := by
    have h_ev_V : ev.mapMatrix (V.map MvPolynomial.C) = V := by ext i j; simp [ev]
    have h_ev_add : ev.mapMatrix (1 + (MvPolynomial.C I : MvPolynomial (n × n) ℂ) •
        hermMvPoly n) = 1 + I • H := by
      ext i j; by_cases hij : i = j <;> simp [ev, eval_hermMvPoly, H, hij]
    have h_ev_conj_mat :
        ev.mapMatrix ((MvPolynomial.map Complex.ofRealHom (reMvPoly (cayleyAsubPoly n).det) -
          MvPolynomial.C I * MvPolynomial.map Complex.ofRealHom
            (imMvPoly (cayleyAsubPoly n).det)) •
          (1 : Matrix n n (MvPolynomial (n × n) ℂ))) = star D • 1 := by
      have hconj : ev (MvPolynomial.map Complex.ofRealHom (reMvPoly (cayleyAsubPoly n).det) -
          MvPolynomial.C I * MvPolynomial.map Complex.ofRealHom
            (imMvPoly (cayleyAsubPoly n).det)) = star D := by
        simp only [ev, map_sub, map_mul, MvPolynomial.eval_C, eval_map_ofRealHom,
          eval_reMvPoly, eval_imMvPoly, h_ev_det]
        apply Complex.ext <;> simp
      ext i j; by_cases hij : i = j <;> simp [ev, hconj, hij]
    have h_inv : (1 - I • H).adjugate = D • (1 - I • H)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hD_ne, one_smul]
    calc ev.mapMatrix (cayleyNumMat V)
        = (ev.mapMatrix (V.map MvPolynomial.C) *
            ev.mapMatrix (1 + (MvPolynomial.C I : MvPolynomial (n × n) ℂ) • hermMvPoly n) *
            ev.mapMatrix (cayleyAsubPoly n).adjugate) * (star D • 1) := by
            simp only [cayleyNumMat, RingHom.mapMatrix_apply, Matrix.map_mul]; congr 1
      _ = (star D * D) • (V * (1 + I • H) * (1 - I • H)⁻¹) := by
            rw [h_ev_V, h_ev_add, RingHom.map_adjugate, h_ev_sub, h_inv,
              Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, smul_smul]
      _ = (Complex.normSq D : ℂ) • (V * cayley H) := by
            rw [cayley_def, Matrix.mul_assoc, mul_comm (star D) D, RCLike.star_def,
              Complex.mul_conj]
  have hM_entry (i j : n) :
      ev (cayleyNumMat V i j) = (Complex.normSq D : ℂ) * (V * cayley H) i j := by
    simpa using congrFun (congrFun h_ev_M i) j
  rcases p with ⟨i, j, b⟩
  rw [eval_cayleyDenPoly]
  cases b <;> simp only [cayleyNumPoly, realCoord_apply, Bool.false_eq_true, ↓reduceIte,
    eval_reMvPoly, eval_imMvPoly]
  · change (ev (cayleyNumMat V i j)).re = _; simp only [hM_entry, Complex.re_ofReal_mul]; rfl
  · change (ev (cayleyNumMat V i j)).im = _; simp only [hM_entry, Complex.im_ofReal_mul]; rfl

private lemma eval_cayleyClearDenomPoly {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (V : Matrix n n ℂ) (P : MvPolynomial (n × n × Bool) ℝ) (x : n × n → ℝ) :
    MvPolynomial.eval x (cayleyClearDenomPoly V P) =
      (MvPolynomial.eval x (cayleyDenPoly n)) ^ P.totalDegree *
        MvPolynomial.eval (realCoord (V * cayley (hermRealEquiv.symm x).toMatrix)) P := by
  let denom := MvPolynomial.eval x (cayleyDenPoly n)
  rw [MvPolynomial.eval_eq _ P, Finset.mul_sum]
  simp only [cayleyClearDenomPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg_le : ∑ v ∈ m.support, m v ≤ P.totalDegree := by
    simpa only [Finsupp.sum] using MvPolynomial.le_totalDegree hm
  have hprod : ∏ v ∈ m.support, (MvPolynomial.eval x (cayleyNumPoly V v)) ^ m v =
      denom ^ (∑ v ∈ m.support, m v) *
        ∏ v ∈ m.support, (realCoord (V * cayley (hermRealEquiv.symm x).toMatrix) v) ^ m v := by
    simp_rw [eval_cayleyNumPoly, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod, show denom ^ P.totalDegree =
    denom ^ (∑ v ∈ m.support, m v) * denom ^ (P.totalDegree - ∑ v ∈ m.support, m v) by
    rw [← pow_add, Nat.add_sub_of_le hdeg_le]]
  ring

private lemma exists_theta_unitary_cayley {n : Type*} [Fintype n] [DecidableEq n]
    (P : MvPolynomial (n × n × Bool) ℝ) (V U₀ : unitaryGroup n ℂ)
    (hU₀ : MvPolynomial.eval (realCoord U₀.val) P ≠ 0) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧
      MvPolynomial.eval (realCoord (V.val * cayley A)) P ≠ 0 := by
  let f : Polynomial ℂ :=
    (V.val.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • U₀.val.map Polynomial.C).det
  have hf_eval (z : ℂ) : f.eval z = (V.val + z • U₀.val).det := by
    have hev := (Polynomial.evalRingHom z).map_det
      (V.val.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • U₀.val.map Polynomial.C)
    change f.eval z = _ at hev
    rw [hev]; congr 1; ext i j; simp; ring
  have hf_ne : f ≠ 0 := fun h0 ↦
    det_ne_zero_of_mem_unitaryGroup V.property
      (by simpa [hf_eval] using congrArg (Polynomial.eval 0) h0)
  let g : ℝ → ℝ := fun θ ↦ MvPolynomial.eval (realCoord (exp (I * (θ : ℂ)) • U₀.val)) P
  have hg_cont : Continuous g := (continuous_mvPolynomial_eval P).comp (continuous_realCoord.comp
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0))
    |g 0| (abs_pos.mpr (by simpa [g] using hU₀))
  let ε := min δ 1
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite (lt_min hδ_pos zero_lt_one)
  have hroots_fin : ({θ ∈ Set.Ioo (0 : ℝ) ε | f.eval (exp (I * (θ : ℂ))) = 0}).Finite := by
    have hinj : Set.InjOn (fun θ : ℝ ↦ exp (I * (θ : ℂ))) (Set.Ioo (0 : ℝ) ε) := by
      intro θ₁ hθ₁ θ₂ hθ₂ hEq
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by
        simpa [mul_comm I, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hEq
      have hε_pi : ε ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
      exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, hθ₁.2.le.trans hε_pi⟩
        ⟨hθ₂.1.le, hθ₂.2.le.trans hε_pi⟩ hcos
    let g_exp : Set.Ioo (0 : ℝ) ε → ℂ := fun θ ↦ exp (I * (θ.val : ℂ))
    have hg_inj : Function.Injective g_exp := fun θ₁ θ₂ hEq ↦
      Subtype.ext (hinj θ₁.property θ₂.property hEq)
    have hset_eq : {θ ∈ Set.Ioo (0 : ℝ) ε | f.eval (exp (I * (θ : ℂ))) = 0} =
        Subtype.val '' (g_exp ⁻¹' {z | f.IsRoot z}) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Polynomial.IsRoot,
        Subtype.exists, exists_and_right, exists_eq_right, g_exp]
      exact exists_prop.symm
    rw [hset_eq]
    exact ((Polynomial.finite_setOfPred_isRoot hf_ne).preimage hg_inj.injOn).image Subtype.val
  obtain ⟨θ, hθ_mem, hθ_root⟩ := (hinf.sdiff hroots_fin).nonempty
  let z : ℂ := exp (I * (θ : ℂ))
  have hz_mul : star z * z = 1 := by
    have hconj : star z = exp (-I * (θ : ℂ)) := by
      change starRingEnd ℂ (exp (I * (θ : ℂ))) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hconj, ← Complex.exp_add]; simp
  have hgθ : g θ ≠ 0 := by
    have hlt := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_mem.1]
      exact hθ_mem.2.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hlt
    intro h0; rw [h0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  have hV_star : star V.val * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hV_mul_star : V.val * star V.val = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  let W : Matrix n n ℂ := star V.val * (z • U₀.val)
  have hW_mem : W ∈ unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc star W * W
        = star (z • U₀.val) * ((V.val * star V.val) * (z • U₀.val)) := by
            simp only [W, star_mul, star_star, Matrix.mul_assoc]
      _ = (star z * z) • (star U₀.val * U₀.val) := by
            rw [hV_mul_star, Matrix.one_mul, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hz_mul, one_smul, Matrix.mem_unitaryGroup_iff'.mp U₀.property]
  have h1W_det : IsUnit (1 + W).det := by
    have hV_star_det : (star V.val).det ≠ 0 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
      exact star_ne_zero.mpr (det_ne_zero_of_mem_unitaryGroup V.property)
    rw [show 1 + W = star V.val * (V.val + z • U₀.val) by rw [Matrix.mul_add, hV_star],
      Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hV_star_det).mul
      (isUnit_iff_ne_zero.mpr fun h0 ↦ hθ_root ⟨hθ_mem, (hf_eval z).symm ▸ h0⟩)
  refine ⟨inverseCayley W, isHermitian_inverseCayley hW_mem, ?_⟩
  rw [cayley_inverseCayley h1W_det,
    show V.val * W = z • U₀.val by rw [← Matrix.mul_assoc, hV_mul_star, Matrix.one_mul]]
  exact hgθ

private lemma clearDenomCayleyPoly_exists {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (P : MvPolynomial (n × n × Bool) ℝ) (V U₀ : unitaryGroup n ℂ)
    (hU₀ : MvPolynomial.eval (realCoord U₀.val) P ≠ 0) :
    ∃ Q : MvPolynomial (n × n) ℝ, Q ≠ 0 ∧
      ∀ x : n × n → ℝ,
        (MvPolynomial.eval x Q = 0 ↔
          MvPolynomial.eval
            (realCoord (V.val * cayley (hermRealEquiv.symm x).toMatrix)) P = 0) := by
  refine ⟨cayleyClearDenomPoly V.val P, ?_, fun x ↦ ?_⟩
  · obtain ⟨A, hA_herm, hA_ne⟩ := exists_theta_unitary_cayley P V U₀ hU₀
    let x := hermRealEquiv (HermFrobenius.ofIsHermitian A hA_herm)
    have hx_eq : (hermRealEquiv.symm x).toMatrix = A := by simp [x]
    intro hQ0
    have hQ_ev0 : MvPolynomial.eval x (cayleyClearDenomPoly V.val P) = 0 := by rw [hQ0, map_zero]
    rw [eval_cayleyClearDenomPoly, mul_eq_zero, pow_eq_zero_iff', hx_eq] at hQ_ev0
    rcases hQ_ev0 with ⟨hden0, _⟩ | hP0
    · exact (cayleyDenPoly_pos x).ne' hden0
    · exact hA_ne hP0
  · rw [eval_cayleyClearDenomPoly, mul_eq_zero, or_iff_right]
    exact pow_ne_zero _ (cayleyDenPoly_pos x).ne'

private lemma dense_of_haarProb_compl_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {s : Set (unitaryGroup n ℂ)}
    (hs : TauCeti.haarProb (unitaryGroup n ℂ) sᶜ = 0) : Dense s := by
  rw [dense_iff_inter_open]
  intro V hV hV_ne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
  have hV_sub : V ⊆ sᶜ := fun _ hU hUs ↦ hdisj.le_bot ⟨hU, hUs⟩
  have hpos : 0 < TauCeti.haarProb (unitaryGroup n ℂ) V :=
    hV.measure_pos (TauCeti.haarProb (unitaryGroup n ℂ)) hV_ne
  exact not_le_of_gt hpos ((measure_mono hV_sub).trans_eq hs)

/-- **Cayley–Fubini zero-locus theorem on the unitary group**: if a real multivariate polynomial
in `Matrix.realCoord` is nonzero at some `U₀ ∈ unitaryGroup n ℂ`, then its zero locus on
`Matrix.unitaryGroup n ℂ` has `TauCeti.haarProb` measure `0`. -/
theorem haarProb_eval_eq_zero_of_exists_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (P : MvPolynomial (n × n × Bool) ℝ)
    (hP : ∃ U₀ ∈ unitaryGroup n ℂ, MvPolynomial.eval (realCoord U₀) P ≠ 0) :
    TauCeti.haarProb (unitaryGroup n ℂ)
      {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P = 0} = 0 := by
  classical
  obtain ⟨U₀_mat, hU₀_mem, hU₀_ne⟩ := hP
  let U₀ : unitaryGroup n ℂ := ⟨U₀_mat, hU₀_mem⟩
  let hlin : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let μ : Measure (unitaryGroup n ℂ) := TauCeti.haarProb (unitaryGroup n ℂ)
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let ν : Measure (n × n → ℝ) := Measure.pi fun _ : n × n ↦ ν₀
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let φ : (n × n → ℝ) → unitaryGroup n ℂ := fun x ↦
    ⟨cayley (@hermRealEquiv n hlin |>.symm x).toMatrix,
      (@hermRealEquiv n hlin |>.symm x).isHermitian_toMatrix.cayley_mem_unitaryGroup⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_cayley_herm).comp
      (LinearMap.continuous_of_finiteDimensional (@hermRealEquiv n hlin).symm.toLinearMap)) _
  let S : Set (unitaryGroup n ℂ) :=
    {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P = 0}
  have hS_closed : IsClosed S := isClosed_singleton.preimage
    ((continuous_mvPolynomial_eval P).comp (continuous_realCoord.comp continuous_subtypeVal))
  let E : Set (unitaryGroup n ℂ × (n × n → ℝ)) := {p | p.1 * φ p.2 ∈ S}
  have hE_meas : MeasurableSet E :=
    hS_closed.measurableSet.preimage (continuous_fst.mul (hφ_cont.comp continuous_snd)).measurable
  have h_prod_left : (μ.prod ν) E = μ S := by
    rw [Measure.prod_apply_symm hE_meas]
    simp_rw [show ∀ x : n × n → ℝ, μ ((fun V : unitaryGroup n ℂ ↦ (V, x)) ⁻¹' E) = μ S from
      fun x ↦ measure_preimage_mul_right μ (φ x) S, lintegral_const, measure_univ, mul_one]
  have h_prod_right : (μ.prod ν) E = 0 := by
    rw [Measure.prod_apply hE_meas]
    have h_fiber (V : unitaryGroup n ℂ) : ν (Prod.mk V ⁻¹' E) = 0 := by
      obtain ⟨Q, hQ_ne, hQ_iff⟩ := @clearDenomCayleyPoly_exists n _ _ hlin P V U₀ hU₀_ne
      rw [show Prod.mk V ⁻¹' E = {x : n × n → ℝ | MvPolynomial.eval x Q = 0} by
        ext x; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, S, Submonoid.coe_mul, φ]
        exact (hQ_iff x).symm]
      have hNull : ∀ _ : n × n, NullSingletonClass ν₀ := fun _ ↦
        ⟨fun r ↦ le_antisymm
          ((Measure.restrict_apply_le _ _).trans (measure_singleton r).le) bot_le⟩
      exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ ν₀) Q hQ_ne
    simp_rw [h_fiber, lintegral_zero]
  exact h_prod_left.symm.trans h_prod_right

/-- If a real multivariate polynomial in `Matrix.realCoord` is nonzero at some
`U₀ ∈ unitaryGroup n ℂ`, then its nonvanishing set in `Matrix.unitaryGroup n ℂ` is open, dense,
and has `TauCeti.haarProb` measure `1`. -/
theorem isOpen_dense_haarProb_one_eval_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (P : MvPolynomial (n × n × Bool) ℝ)
    (hP : ∃ U₀ ∈ unitaryGroup n ℂ, MvPolynomial.eval (realCoord U₀) P ≠ 0) :
    IsOpen {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P ≠ 0} ∧
      Dense {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P ≠ 0} ∧
      TauCeti.haarProb (unitaryGroup n ℂ)
        {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P ≠ 0} = 1 := by
  let S : Set (unitaryGroup n ℂ) :=
    {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P = 0}
  have hS_closed : IsClosed S := isClosed_singleton.preimage
    ((continuous_mvPolynomial_eval P).comp (continuous_realCoord.comp continuous_subtypeVal))
  have hμ0 : TauCeti.haarProb (unitaryGroup n ℂ) S = 0 :=
    haarProb_eval_eq_zero_of_exists_ne_zero P hP
  exact ⟨hS_closed.isOpen_compl, dense_of_haarProb_compl_eq_zero (by
      rw [show {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P ≠ 0} = Sᶜ from rfl,
        compl_compl]; exact hμ0),
    by rw [show {U : unitaryGroup n ℂ | MvPolynomial.eval (realCoord U.val) P ≠ 0} = Sᶜ from rfl,
      measure_compl hS_closed.measurableSet (measure_ne_top _ _), hμ0, measure_univ, tsub_zero]⟩

end CayleyFubini

/-! ### 3. Low-Dimensional Characterization (`Fintype.card n ≤ 3`) -/

section CardLeThree

private lemma submatrix_equiv_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (e : m ≃ n) :
    U.submatrix e e ∈ unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hUU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) (e i)) (e j)
  simpa [Matrix.mul_apply, ← e.sum_comp, Matrix.one_apply] using hUU

private lemma exists_succAbove_perm_of_finTwo {r : Fin 2 ↪ Fin 3} :
    ∃ (i₀ : Fin 3) (σ : Equiv.Perm (Fin 2)), ∀ a : Fin 2, r a = i₀.succAbove (σ a) := by
  have hcard : (Finset.univ.image r).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_fin, Finset.card_fin]; omega
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image r) (t := Finset.univ) hcard
  have hne : ∀ a : Fin 2, r a ≠ i₀ :=
    fun a ha ↦ hi₀ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
  let f : Fin 2 → Fin 2 := fun a ↦ (Fin.exists_succAbove_eq (hne a)).choose
  have hf_spec : ∀ a : Fin 2, i₀.succAbove (f a) = r a :=
    fun a ↦ (Fin.exists_succAbove_eq (hne a)).choose_spec
  have hf_inj : Function.Injective f :=
    fun a b hab ↦ r.injective (by rw [← hf_spec a, ← hf_spec b, hab])
  let σ : Equiv.Perm (Fin 2) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  exact ⟨i₀, σ, fun a ↦ (hf_spec a).symm⟩

private lemma det_submatrix_finTwo_of_unitary_finThree {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (hentry : ∀ i j, U i j ≠ 0)
    (r c : Fin 2 ↪ Fin 3) : (U.submatrix r c).det ≠ 0 := by
  obtain ⟨i₀, σ, hr⟩ := exists_succAbove_perm_of_finTwo (r := r)
  obtain ⟨j₀, τ, hc⟩ := exists_succAbove_perm_of_finTwo (r := c)
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hadj : U.adjugate = U.det • Uᴴ := by
    calc U.adjugate = (Uᴴ * U) * U.adjugate := by rw [hU_star_mul, Matrix.one_mul]
      _ = Uᴴ * (U * U.adjugate) := by rw [Matrix.mul_assoc]
      _ = Uᴴ * (U.det • 1) := by rw [Matrix.mul_adjugate]
      _ = U.det • Uᴴ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hadj_entry := Matrix.adjugate_fin_succ_eq_det_submatrix U j₀ i₀
  have hminor_ne : (U.submatrix i₀.succAbove j₀.succAbove).det ≠ 0 := by
    have hmul_ne : U.adjugate j₀ i₀ ≠ 0 := by
      rw [hadj, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
      exact mul_ne_zero (det_ne_zero_of_mem_unitaryGroup hU) (star_ne_zero.mpr (hentry i₀ j₀))
    intro h0; rw [h0, mul_zero] at hadj_entry; exact hmul_ne hadj_entry
  have hsub : U.submatrix r c =
      ((U.submatrix i₀.succAbove j₀.succAbove).submatrix σ id).submatrix id τ := by
    ext a b; simp [hr a, hc b]
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  exact mul_ne_zero (by simp) (mul_ne_zero (by simp) hminor_ne)

/-- For a complex unitary matrix `U` of dimension `Fintype.card n ≤ 3`, all square minors of `U`
are nonzero if and only if every single entry of `U` is nonzero. -/
theorem allMinorsNeZero_iff_entry_ne_zero_of_card_le_three {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hn : Fintype.card n ≤ 3) (hU : U ∈ unitaryGroup n ℂ) :
    U.AllMinorsNeZero ↔ ∀ i j, U i j ≠ 0 := by
  refine ⟨fun h ↦ h.apply_ne_zero, fun hentry ↦ ?_⟩
  rw [allMinorsNeZero_iff]
  intro k r c
  let d := Fintype.card n
  let e : n ≃ Fin d := Fintype.equivFin n
  let U' : Matrix (Fin d) (Fin d) ℂ := U.submatrix e.symm e.symm
  have hU' : U' ∈ unitaryGroup (Fin d) ℂ := submatrix_equiv_mem_unitaryGroup hU e.symm
  have hU'_entry : ∀ i j, U' i j ≠ 0 := fun i j ↦ hentry (e.symm i) (e.symm j)
  let r' : Fin k ↪ Fin d := r.trans e.toEmbedding
  let c' : Fin k ↪ Fin d := c.trans e.toEmbedding
  rw [show U.submatrix r c = U'.submatrix r' c' by ext i j; simp [U', r', c']]
  have hk_le : k ≤ d := by simpa using Fintype.card_le_of_injective r' r'.injective
  rcases Nat.eq_or_lt_of_le hk_le with hkd | hk_lt
  · subst hkd
    let σ : Equiv.Perm (Fin d) :=
      Equiv.ofBijective r' ((Fintype.bijective_iff_injective_and_card r').mpr ⟨r'.injective, rfl⟩)
    let τ : Equiv.Perm (Fin d) :=
      Equiv.ofBijective c' ((Fintype.bijective_iff_injective_and_card c').mpr ⟨c'.injective, rfl⟩)
    rw [show U'.submatrix r' c' = (U'.submatrix σ id).submatrix id τ by ext i j; rfl,
      Matrix.det_permute', Matrix.det_permute]
    exact mul_ne_zero (by simp) (mul_ne_zero (by simp) (det_ne_zero_of_mem_unitaryGroup hU'))
  · have hk3 : k < 3 := lt_of_lt_of_le hk_lt hn
    interval_cases k
    · rw [Matrix.det_isEmpty]; exact one_ne_zero
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply]; exact hU'_entry _ _
    · have hd_eq : d = 3 := by omega
      let f : Fin d ≃ Fin 3 := finCongr hd_eq
      let U3 : Matrix (Fin 3) (Fin 3) ℂ := U'.submatrix f.symm f.symm
      have hU3 : U3 ∈ unitaryGroup (Fin 3) ℂ := submatrix_equiv_mem_unitaryGroup hU' f.symm
      rw [show U'.submatrix r' c' =
          U3.submatrix (r'.trans f.toEmbedding) (c'.trans f.toEmbedding) by ext i j; simp [U3]]
      exact det_submatrix_finTwo_of_unitary_finThree hU3
        (fun i j ↦ hU'_entry (f.symm i) (f.symm j)) _ _

/-- Sharpness witness for `Fintype.card n ≤ 3`: the `4 × 4` normalized DFT matrix
`Matrix.dftMatrix 4` is unitary with every entry nonzero, yet fails `Matrix.AllMinorsNeZero`. -/
theorem dftMatrix_finFour_unitary_entry_ne_zero_not_allMinorsNeZero :
    dftMatrix 4 ∈ unitaryGroup (Fin 4) ℂ ∧
      (∀ i j, dftMatrix 4 i j ≠ 0) ∧ ¬ (dftMatrix 4).AllMinorsNeZero := by
  refine ⟨dftMatrix_mem_unitaryGroup 4, fun i j ↦ ?_, not_allMinorsNeZero_dftMatrix_finFour⟩
  rw [dftMatrix_apply]
  exact mul_ne_zero (inv_ne_zero (by norm_num)) (Complex.exp_ne_zero _)

end CardLeThree

/-! ### 4. Explicit Hilbert–Cayley Witness and Generic `AllMinorsNeZero` Theorem -/

section HilbertCayley

private lemma isHermitian_smul_hilbertMatrix (d : ℕ) (t : ℝ) :
    ((t : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    RCLike.star_def, map_mul, Complex.conj_ofReal, hilbertMatrix_apply, add_comm]

/-- For any `d : ℕ` and `t : ℝ`, the Cayley transform of `t • hilbertMatrix ℂ d` is unitary. -/
theorem cayley_smul_hilbertMatrix_mem_unitaryGroup (d : ℕ) (t : ℝ) :
    cayley ((t : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal) ∈ unitaryGroup (Fin d) ℂ :=
  (isHermitian_smul_hilbertMatrix d t).cayley_mem_unitaryGroup

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R k) f s

private lemma coeff_prod_eq_of_coeff_zero {k m : ℕ} (f : Fin k → Polynomial ℂ)
    [DecidablePred fun a : Fin k ↦ (f a).coeff 0 = 0] :
    let Z := Finset.univ.filter fun a : Fin k ↦ (f a).coeff 0 = 0
    (m < Z.card → (∏ a : Fin k, f a).coeff m = 0) ∧
    (Z.card = m →
      (∏ a : Fin k, f a).coeff m =
        (∏ a ∈ Z, (f a).coeff 1) * (∏ a ∈ Zᶜ, (f a).coeff 0)) := by
  intro Z
  have hdvd_Z : Polynomial.X ^ Z.card ∣ ∏ a ∈ Z, f a := by
    rw [show (Polynomial.X : Polynomial ℂ) ^ Z.card = ∏ _ ∈ Z, Polynomial.X by simp]
    exact Finset.prod_dvd_prod_of_dvd _ f fun a ha ↦
      Polynomial.X_dvd_iff.mpr (Finset.mem_filter.mp ha).2
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hdvd_all : Polynomial.X ^ Z.card ∣ ∏ a : Fin k, f a := by
      rw [← Finset.prod_mul_prod_compl Z f]; exact dvd_mul_of_dvd_left hdvd_Z _
    obtain ⟨g, hg⟩ := hdvd_all
    rw [hg, Polynomial.coeff_X_pow_mul']
    simp [not_le_of_gt hm]
  · have hfac : ∀ a ∈ Z, f a = Polynomial.X * (f a).divX := fun a ha ↦ by
      have h0 : (f a).coeff 0 = 0 := (Finset.mem_filter.mp ha).2
      simpa [h0] using (Polynomial.X_mul_divX_add (f a)).symm
    have hprod_Z : ∏ a ∈ Z, f a = Polynomial.X ^ m * ∏ a ∈ Z, (f a).divX := by
      calc ∏ a ∈ Z, f a = ∏ a ∈ Z, (Polynomial.X * (f a).divX) := Finset.prod_congr rfl hfac
        _ = (∏ _ ∈ Z, (Polynomial.X : Polynomial ℂ)) * ∏ a ∈ Z, (f a).divX :=
            Finset.prod_mul_distrib
        _ = Polynomial.X ^ m * ∏ a ∈ Z, (f a).divX := by simp [hm]
    rw [← Finset.prod_mul_prod_compl Z f, hprod_Z, mul_assoc]
    change (Polynomial.X ^ m * ((∏ a ∈ Z, (f a).divX) * ∏ a ∈ Zᶜ, f a)).coeff m = _
    nth_rw 2 [← zero_add m]
    rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
    congr 1
    · exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
    · exact Finset.prod_congr rfl fun _ _ ↦ by rw [← Polynomial.coeff_zero_eq_eval_zero]

private def hilbertCayleyPoly (d : ℕ) : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  let H : Matrix (Fin d) (Fin d) ℂ := (hilbertMatrix ℝ d).map Complex.ofReal
  let cIX : Polynomial ℂ := Polynomial.C I * Polynomial.X
  (1 + cIX • H.map Polynomial.C) * (1 - cIX • H.map Polynomial.C).adjugate

private lemma hilbertCayleyPoly_coeff {d : ℕ} :
    let H : Matrix (Fin d) (Fin d) ℂ := (hilbertMatrix ℝ d).map Complex.ofReal
    let M := hilbertCayleyPoly d
    (∀ i j, (M i j).coeff 0 = if i = j then 1 else 0) ∧
    (∀ i j, i ≠ j → (M i j).coeff 1 = 2 * I * H i j) := by
  intro H M
  let cIX : Polynomial ℂ := Polynomial.C I * Polynomial.X
  let A_sub : Matrix (Fin d) (Fin d) (Polynomial ℂ) := 1 - cIX • H.map Polynomial.C
  let B_add : Matrix (Fin d) (Fin d) (Polynomial ℂ) := 1 + cIX • H.map Polynomial.C
  let ev := Polynomial.evalRingHom (0 : ℂ)
  have hA_ev : ev.mapMatrix A_sub = 1 := by
    ext a b; by_cases hab : a = b <;> simp [ev, A_sub, cIX, Matrix.one_apply, hab]
  have hB_ev : ev.mapMatrix B_add = 1 := by
    ext a b; by_cases hab : a = b <;> simp [ev, B_add, cIX, Matrix.one_apply, hab]
  have hM0 : ∀ i j, (M i j).coeff 0 = if i = j then 1 else 0 := fun i j ↦ by
    have hev : ev.mapMatrix M = 1 := by
      change ev.mapMatrix (B_add * A_sub.adjugate) = _
      rw [RingHom.mapMatrix_apply, Matrix.map_mul]
      change ev.mapMatrix B_add * ev.mapMatrix A_sub.adjugate = _
      rw [RingHom.map_adjugate, hB_ev, hA_ev, Matrix.adjugate_one, Matrix.mul_one]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [ev, Matrix.one_apply] using congrFun (congrFun hev i) j
  refine ⟨hM0, fun i j hij ↦ ?_⟩
  have hMA : M * A_sub = A_sub.det • B_add := by
    change (B_add * A_sub.adjugate) * A_sub = _
    rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hdet0 : A_sub.det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; change ev A_sub.det = 1
    rw [RingHom.map_det, hA_ev, Matrix.det_one]
  have h_entry := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (congrFun (congrFun hMA i) j)
  have hlhs : ((M * A_sub) i j).coeff 1 = (M i j).coeff 1 - I * H i j := by
    rw [Matrix.mul_apply, coeff_finset_sum]
    have hterm (l : Fin d) : (M i l * A_sub l j).coeff 1 =
        (if l = j then (M i j).coeff 1 else 0) - (M i l).coeff 0 * (I * H l j) := by
      have hA_eq : A_sub l j =
          (if l = j then 1 else 0) - Polynomial.C (I * H l j) * Polynomial.X := by
        simp only [A_sub, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, cIX, map_mul]; ring
      rw [hA_eq, mul_sub, Polynomial.coeff_sub]
      congr 1
      · by_cases hlj : l = j <;> simp [hlj]
      · rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; congr 1
    rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [hM0 i l, hli.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [hM0 i i]
  have hrhs : ((A_sub.det • B_add) i j).coeff 1 = I * H i j := by
    have h1_eq : B_add i j = Polynomial.C (I * H i j) * Polynomial.X := by
      simp only [B_add, Matrix.add_apply, Matrix.one_apply, hij, ↓reduceIte, zero_add,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, cIX, map_mul]; ring
    rw [Matrix.smul_apply, smul_eq_mul, h1_eq, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, hdet0, one_mul]
  rw [hlhs, hrhs] at h_entry
  rw [sub_eq_iff_eq_add.mp h_entry]; ring

private lemma hilbertCayley_term_coeff_eq {d k m : ℕ} (r c : Fin k ↪ Fin d)
    (p : Fin k → Prop) [DecidablePred p] (A_idx : Finset (Fin k))
    (hA_def : A_idx = Finset.univ.filter fun a ↦ ¬ p a) (hm : A_idx.card = m)
    (σ₀ : Equiv.Perm (Fin k)) (hσ₀_p : ∀ {a}, p a → c (σ₀ a) = r a)
    (h_not_p : ∀ {a}, ¬ p a → ∀ b, r a ≠ c b) (σ : Equiv.Perm (Fin k))
    [Decidable (∀ a : Fin k, p a → σ a = σ₀ a)] :
    ((Equiv.Perm.sign σ : ℤ) •
        ∏ a : Fin k, (hilbertCayleyPoly d) (r a) (c (σ a))).coeff m =
      if ∀ a : Fin k, p a → σ a = σ₀ a then
        (Equiv.Perm.sign σ : ℂ) * (2 * I) ^ m *
          ∏ a ∈ A_idx, ((hilbertMatrix ℝ d).map Complex.ofReal) (r a) (c (σ a))
      else 0 := by
  classical
  let H : Matrix (Fin d) (Fin d) ℂ := (hilbertMatrix ℝ d).map Complex.ofReal
  let M := hilbertCayleyPoly d
  obtain ⟨hM0, hM1⟩ := hilbertCayleyPoly_coeff (d := d)
  change ∀ i j, (M i j).coeff 0 = if i = j then 1 else 0 at hM0
  change ∀ i j, i ≠ j → (M i j).coeff 1 = 2 * I * H i j at hM1
  let f_σ : Fin k → Polynomial ℂ := fun a ↦ M (r a) (c (σ a))
  let Z_σ : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ (f_σ a).coeff 0 = 0
  have hZ_iff (a : Fin k) : a ∈ Z_σ ↔ r a ≠ c (σ a) := by
    simp only [Z_σ, Finset.mem_filter, Finset.mem_univ, true_and, f_σ, hM0]
    split_ifs with h <;> simp [h]
  have hA_sub : A_idx ⊆ Z_σ := fun a ha ↦ (hZ_iff a).mpr
    (h_not_p (by rw [hA_def] at ha; exact (Finset.mem_filter.mp ha).2) (σ a))
  rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
  by_cases hσ : ∀ a : Fin k, p a → σ a = σ₀ a
  · simp only [eq_true hσ, ↓reduceIte]
    have hZ_eq : Z_σ = A_idx := by
      ext a
      rw [hZ_iff, hA_def]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hne hp_a ↦ hne (by rw [hσ a hp_a, hσ₀_p hp_a]),
        fun hnp heq ↦ h_not_p hnp (σ a) heq⟩
    have hZ_card : (Finset.univ.filter fun a : Fin k ↦ (f_σ a).coeff 0 = 0).card = m := by
      change Z_σ.card = m; rw [hZ_eq, hm]
    rw [(coeff_prod_eq_of_coeff_zero (m := m) f_σ).2 hZ_card]
    have h1 : ∏ a ∈ Z_σ, (f_σ a).coeff 1 = (2 * I) ^ m * ∏ a ∈ A_idx, H (r a) (c (σ a)) := by
      rw [hZ_eq]
      calc ∏ a ∈ A_idx, (M (r a) (c (σ a))).coeff 1
          = ∏ a ∈ A_idx, (2 * I * H (r a) (c (σ a))) :=
              Finset.prod_congr rfl fun a ha ↦ hM1 _ _ ((hZ_iff a).mp (hZ_eq ▸ ha))
        _ = (∏ _ ∈ A_idx, (2 * I)) * ∏ a ∈ A_idx, H (r a) (c (σ a)) := Finset.prod_mul_distrib
        _ = (2 * I) ^ m * ∏ a ∈ A_idx, H (r a) (c (σ a)) := by simp [hm]
    have h2 : ∏ a ∈ Z_σᶜ, (f_σ a).coeff 0 = 1 := Finset.prod_eq_one fun a ha ↦ by
      have heq : r a = c (σ a) := by
        by_contra hne; exact Finset.mem_compl.mp ha ((hZ_iff a).mpr hne)
      simp [f_σ, hM0, heq]
    rw [h1, h2, mul_one, mul_assoc]
  · simp only [eq_false hσ, ↓reduceIte]
    push Not at hσ
    obtain ⟨a₀, hp_a₀, hσ_ne⟩ := hσ
    have ha₀_Z : a₀ ∈ Z_σ := (hZ_iff a₀).mpr fun heq ↦
      hσ_ne (c.injective (heq.symm.trans (hσ₀_p hp_a₀).symm))
    have ha₀_notA : a₀ ∉ A_idx := by rw [hA_def, Finset.mem_filter]; exact fun h ↦ h.2 hp_a₀
    have hm_lt : m < Z_σ.card := hm ▸ Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun heq ↦ ha₀_notA (heq ▸ ha₀_Z)⟩)
    rw [(coeff_prod_eq_of_coeff_zero f_σ).1 hm_lt, mul_zero]

private lemma hilbertCayley_perm_bij {k m : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (α_A : Fin m ≃ {a : Fin k // ¬ p a}) (σ₀ : Equiv.Perm (Fin k)) :
    let emb : Equiv.Perm (Fin m) → Equiv.Perm (Fin k) := fun τ ↦ σ₀ * τ.extendDomain α_A
    (∀ τ a, p a → emb τ a = σ₀ a) ∧ Function.Injective emb ∧
    ∀ σ : Equiv.Perm (Fin k), (∀ a, p a → σ a = σ₀ a) → ∃ τ, emb τ = σ := by
  intro emb
  have hemb_fix : ∀ τ a, p a → emb τ a = σ₀ a := fun τ a ha ↦ by
    change σ₀ ((τ.extendDomain α_A) a) = σ₀ a
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun hna ↦ hna ha)]
  refine ⟨hemb_fix, fun τ₁ τ₂ hEq ↦ ?_, fun σ hσ ↦ ?_⟩
  · ext i
    have h1 := congrArg (fun σ : Equiv.Perm (Fin k) ↦ (σ₀⁻¹ * σ) (α_A i).val) hEq
    have h2 : (τ₁.extendDomain α_A) (α_A i).val = (τ₂.extendDomain α_A) (α_A i).val := by
      simpa [emb, ← mul_assoc] using h1
    rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at h2
    exact congrArg Fin.val (α_A.injective (Subtype.ext h2))
  · let π : Equiv.Perm (Fin k) := σ₀⁻¹ * σ
    have hπ_fix {a : Fin k} (ha : p a) : π a = a := by
      change σ₀.symm (σ a) = a; rw [hσ a ha, σ₀.symm_apply_apply]
    have hπ_not_p {a : Fin k} (ha : ¬ p a) : ¬ p (π a) := fun hp_π ↦
      ha ((π.injective (hπ_fix hp_π)) ▸ hp_π)
    let f : Fin m → Fin m := fun i ↦ α_A.symm ⟨π (α_A i).val, hπ_not_p (α_A i).property⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ hEq ↦ by
      have h1 := congrArg (fun j ↦ (α_A j).val) hEq
      simp only [f, Equiv.apply_symm_apply] at h1
      exact α_A.injective (Subtype.ext (π.injective h1))
    let τ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨τ, ?_⟩
    ext a
    by_cases ha : p a
    · rw [hemb_fix τ a ha, hσ a ha]
    · let i := α_A.symm ⟨a, ha⟩
      have hi : (α_A i).val = a := congrArg Subtype.val (α_A.apply_symm_apply ⟨a, ha⟩)
      have hcalc : emb τ a = σ a := calc
        emb τ a = σ₀ ((τ.extendDomain α_A) (α_A i).val) := by rw [hi]; rfl
        _ = σ₀ (α_A (τ i)).val := by rw [Equiv.Perm.extendDomain_apply_image]
        _ = σ₀ (π (α_A i).val) := by simp [τ, f]
        _ = σ a := by simp [π, hi]
      exact congrArg Fin.val hcalc

private lemma det_submatrix_hilbertMatrix_ne_zero {d m : ℕ} {u v : Fin m → Fin d}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (((hilbertMatrix ℝ d).map Complex.ofReal).submatrix u v).det ≠ 0 := by
  let x : Fin m → ℂ := fun i ↦ ((u i : ℕ) : ℂ) + 1
  let y : Fin m → ℂ := fun j ↦ ((v j : ℕ) : ℂ)
  rw [show ((hilbertMatrix ℝ d).map Complex.ofReal).submatrix u v = cauchyMatrix x y by
    ext i j; simp only [Matrix.submatrix_apply, cauchyMatrix_apply, Matrix.map_apply,
      hilbertMatrix_apply, x, y]; push_cast; ring_nf]
  exact det_cauchyMatrix_ne_zero
    (fun i j ↦ by
      rw [show x i + y j = (((u i).val + (v j).val + 1 : ℕ) : ℂ) by
        simp only [x, y]; push_cast; ring]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (fun i₁ i₂ h ↦ hu (Fin.ext (Nat.cast_injective (add_right_cancel h))))
    (fun j₁ j₂ h ↦ hv (Fin.ext (Nat.cast_injective h)))

private lemma det_submatrix_hilbertCayleyPoly_ne_zero {d k : ℕ} (r c : Fin k ↪ Fin d) :
    ((hilbertCayleyPoly d).submatrix r c).det ≠ 0 := by
  classical
  let H : Matrix (Fin d) (Fin d) ℂ := (hilbertMatrix ℝ d).map Complex.ofReal
  let R : Finset (Fin d) := Finset.univ.image r
  let C' : Finset (Fin d) := Finset.univ.image c
  let p : Fin k → Prop := fun a ↦ r a ∈ C'
  let q : Fin k → Prop := fun b ↦ c b ∈ R
  let I_r : Finset (Fin k) := Finset.univ.filter p
  let A_idx : Finset (Fin k) := Finset.univ.filter fun a ↦ ¬ p a
  let I_c : Finset (Fin k) := Finset.univ.filter q
  let B_idx : Finset (Fin k) := Finset.univ.filter fun b ↦ ¬ q b
  have hI_card : I_r.card = I_c.card := by
    have h1 : I_r.image r = R ∩ C' := by
      ext y; simp only [Finset.mem_image, I_r, Finset.mem_filter, Finset.mem_univ, true_and, p,
        Finset.mem_inter, R]
      exact ⟨fun ⟨a, ha, hy⟩ ↦ ⟨⟨a, hy⟩, hy ▸ ha⟩, fun ⟨⟨a, ha⟩, hy⟩ ↦ ⟨a, ha ▸ hy, ha⟩⟩
    have h2 : I_c.image c = R ∩ C' := by
      ext y; simp only [Finset.mem_image, I_c, Finset.mem_filter, Finset.mem_univ, true_and, q,
        Finset.mem_inter, C']
      exact ⟨fun ⟨b, hb, hy⟩ ↦ ⟨hy ▸ hb, ⟨b, hy⟩⟩, fun ⟨hy, ⟨b, hb⟩⟩ ↦ ⟨b, hb ▸ hy, hb⟩⟩
    rw [← Finset.card_image_of_injective I_r r.injective, h1,
      ← Finset.card_image_of_injective I_c c.injective, h2]
  have hAB_card : A_idx.card = B_idx.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) q
    change I_r.card + A_idx.card = Fintype.card (Fin k) at h1
    change I_c.card + B_idx.card = Fintype.card (Fin k) at h2
    omega
  let m : ℕ := A_idx.card
  let α_A : Fin m ≃ {a : Fin k // ¬ p a} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype (fun a ↦ ¬ p a)])).symm
  let β_B : Fin m ≃ {b : Fin k // ¬ q b} :=
    (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype (fun b ↦ ¬ q b)]; convert hAB_card.symm)).symm
  have h_ex_c (a : {a : Fin k // p a}) : ∃ b : {b : Fin k // q b}, c b.val = r a.val := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp a.property
    exact ⟨⟨b, Finset.mem_image.mpr ⟨a.val, Finset.mem_univ a.val, hb.symm⟩⟩, hb⟩
  let φ₀ : {a : Fin k // p a} ≃ {b : Fin k // q b} :=
    Equiv.ofBijective (fun a ↦ (h_ex_c a).choose) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ ha ↦ ?_,
        by simpa only [Fintype.card_subtype] using hI_card⟩
      have ha' : (h_ex_c a₁).choose = (h_ex_c a₂).choose := ha
      have h1 := (h_ex_c a₁).choose_spec; rw [ha'] at h1
      exact Subtype.ext (r.injective (h1.symm.trans (h_ex_c a₂).choose_spec)))
  let σ₀ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr φ₀ (α_A.symm.trans β_B)).trans (Equiv.sumCompl q))
  have hσ₀_p {a : Fin k} (ha : p a) : c (σ₀ a) = r a := by
    have h1 : (Equiv.sumCompl p).symm a = Sum.inl ⟨a, ha⟩ :=
      (Equiv.sumCompl p).symm_apply_eq.mpr (by simp)
    simp only [σ₀, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (h_ex_c ⟨a, ha⟩).choose_spec
  have hσ₀_not_p {a : Fin k} (ha : ¬ p a) : σ₀ a = (β_B (α_A.symm ⟨a, ha⟩)).val := by
    have h1 : (Equiv.sumCompl p).symm a = Sum.inr ⟨a, ha⟩ :=
      (Equiv.sumCompl p).symm_apply_eq.mpr (by simp)
    simp [σ₀, h1]
  have h_not_p {a : Fin k} (ha : ¬ p a) (b : Fin k) : r a ≠ c b :=
    fun heq ↦ ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, heq.symm⟩)
  let T_perm : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun σ ↦ ∀ a : Fin k, p a → σ a = σ₀ a
  let emb : Equiv.Perm (Fin m) → Equiv.Perm (Fin k) := fun τ ↦ σ₀ * τ.extendDomain α_A
  obtain ⟨hemb_fix, hemb_inj, hemb_surj⟩ := hilbertCayley_perm_bij p α_A σ₀
  have hemb_mem (τ : Equiv.Perm (Fin m)) : emb τ ∈ T_perm :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_fix τ⟩
  have hemb_apply (τ : Equiv.Perm (Fin m)) (i : Fin m) :
      emb τ (α_A i).val = (β_B (τ i)).val := by
    change σ₀ ((τ.extendDomain α_A) (α_A i).val) = _
    rw [Equiv.Perm.extendDomain_apply_image, hσ₀_not_p (α_A (τ i)).property, α_A.symm_apply_apply]
  have hdet_coeff : ((hilbertCayleyPoly d).submatrix r c).det.coeff m =
      (σ₀.sign : ℂ) * (2 * I) ^ m *
        (H.submatrix (fun i : Fin m ↦ r (α_A i).val) (fun j : Fin m ↦ c (β_B j).val)).det := by
    rw [← Matrix.det_transpose ((hilbertCayleyPoly d).submatrix r c), Matrix.det_apply,
      coeff_finset_sum]
    simp_rw [Matrix.transpose_apply, Matrix.submatrix_apply, Units.smul_def]
    rw [Finset.sum_congr rfl fun σ _ ↦
      hilbertCayley_term_coeff_eq r c p A_idx rfl rfl σ₀ hσ₀_p h_not_p σ, ← Finset.sum_filter]
    calc ∑ σ ∈ T_perm, (Equiv.Perm.sign σ : ℂ) * (2 * I) ^ m * ∏ a ∈ A_idx, H (r a) (c (σ a))
        = ∑ τ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign (emb τ) : ℂ) * (2 * I) ^ m * ∏ a ∈ A_idx, H (r a) (c (emb τ a)) := by
            symm
            refine Finset.sum_bij (fun τ _ ↦ emb τ) (fun τ _ ↦ hemb_mem τ)
              (fun _ _ _ _ h ↦ hemb_inj h) (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
            obtain ⟨τ, rfl⟩ := hemb_surj σ (Finset.mem_filter.mp hσ).2
            exact ⟨τ, Finset.mem_univ _, rfl⟩
      _ = ∑ τ : Equiv.Perm (Fin m), (σ₀.sign : ℂ) * (2 * I) ^ m *
            ((τ.sign : ℂ) * ∏ i : Fin m, H (r (α_A i).val) (c (β_B (τ i)).val)) := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hsign : (Equiv.Perm.sign (emb τ) : ℂ) = (σ₀.sign : ℂ) * (τ.sign : ℂ) := by
              simp [emb, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain]
            have hprod : ∏ a ∈ A_idx, H (r a) (c (emb τ a)) =
                ∏ i : Fin m, H (r (α_A i).val) (c (β_B (τ i)).val) := by
              symm
              refine Finset.prod_bij (fun i _ ↦ (α_A i).val)
                (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (α_A i).property⟩)
                (fun _ _ _ _ h ↦ α_A.injective (Subtype.ext h))
                (fun a ha ↦ ⟨α_A.symm ⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _,
                  by simp⟩)
                (fun i _ ↦ by rw [hemb_apply])
            rw [hsign, hprod]; ring
      _ = (σ₀.sign : ℂ) * (2 * I) ^ m *
            (H.submatrix (fun i : Fin m ↦ r (α_A i).val) (fun j : Fin m ↦ c (β_B j).val)).det := by
            rw [← Finset.mul_sum, ← Matrix.det_transpose
              (H.submatrix (fun i : Fin m ↦ r (α_A i).val) (fun j : Fin m ↦ c (β_B j).val)),
              Matrix.det_apply']; rfl
  have hdet_sub_ne := det_submatrix_hilbertMatrix_ne_zero
    (fun i₁ i₂ h ↦ α_A.injective (Subtype.ext (r.injective h)))
    (fun j₁ j₂ h ↦ β_B.injective (Subtype.ext (c.injective h)))
  have hcoeff_ne : ((hilbertCayleyPoly d).submatrix r c).det.coeff m ≠ 0 := by
    rw [hdet_coeff]
    exact mul_ne_zero (mul_ne_zero (by simp [Int.cast_eq_zero])
      (pow_ne_zero m (mul_ne_zero two_ne_zero I_ne_zero))) hdet_sub_ne
  intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl

/-- Explicit Hilbert–Cayley witness: for every `d : ℕ`, there exists `t₀ : ℝ` such that
`cayley ((t₀ : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal)` lies in `Matrix.unitaryGroup (Fin d) ℂ`
and has all square minors nonzero. -/
theorem exists_allMinorsNeZero_cayley_hilbertMatrix (d : ℕ) :
    ∃ t₀ : ℝ,
      cayley ((t₀ : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal) ∈ unitaryGroup (Fin d) ℂ ∧
      (cayley ((t₀ : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal)).AllMinorsNeZero := by
  classical
  let F : Polynomial ℂ :=
    ∏ k : Fin (d + 1), ∏ r : Fin k.val ↪ Fin d, ∏ c : Fin k.val ↪ Fin d,
      ((hilbertCayleyPoly d).submatrix r c).det
  have hF_ne : F ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ det_submatrix_hilbertCayleyPoly_ne_zero _ _
  obtain ⟨z, ⟨t₀, rfl⟩, hF_eval⟩ :=
    ((Set.infinite_range_of_injective Complex.ofReal_injective).sdiff
      (Polynomial.finite_setOfPred_isRoot hF_ne)).nonempty
  refine ⟨t₀, cayley_smul_hilbertMatrix_mem_unitaryGroup d t₀, ?_⟩
  rw [allMinorsNeZero_iff]
  intro k r c
  let k' : Fin (d + 1) :=
    ⟨k, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective r r.injective)⟩
  have hdet_eval : ((hilbertCayleyPoly d).submatrix r c).det.eval (t₀ : ℂ) ≠ 0 := by
    have h1 : ((hilbertCayleyPoly d).submatrix r c).det ∣
        ∏ c' : Fin k'.val ↪ Fin d, ((hilbertCayleyPoly d).submatrix r c').det :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    have h2 : (∏ c' : Fin k'.val ↪ Fin d, ((hilbertCayleyPoly d).submatrix r c').det) ∣
        ∏ r' : Fin k'.val ↪ Fin d, ∏ c' : Fin k'.val ↪ Fin d,
          ((hilbertCayleyPoly d).submatrix r' c').det :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    exact fun h0 ↦ hF_eval (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (h1.trans (h2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k')))) h0)
  let H : Matrix (Fin d) (Fin d) ℂ := (hilbertMatrix ℝ d).map Complex.ofReal
  let D : ℂ := (1 - I • ((t₀ : ℂ) • H)).det
  have hD_ne : D ≠ 0 :=
    (isHermitian_smul_hilbertMatrix d t₀).isUnit_det_one_sub_I_smul.ne_zero
  let ev := Polynomial.evalRingHom (t₀ : ℂ)
  have hev_M : ev.mapMatrix (hilbertCayleyPoly d) = D • cayley ((t₀ : ℂ) • H) := by
    have h_inv : (1 - I • ((t₀ : ℂ) • H)).adjugate = D • (1 - I • ((t₀ : ℂ) • H))⁻¹ := by
      have hmul := smul_smul D D⁻¹ (1 - I • ((t₀ : ℂ) • H)).adjugate
      rw [Matrix.inv_def, Ring.inverse_eq_inv', hmul, mul_inv_cancel₀ hD_ne, one_smul]
    calc ev.mapMatrix (hilbertCayleyPoly d)
        = (ev.mapMatrix (1 + (Polynomial.C I * Polynomial.X) • H.map Polynomial.C)) *
            (ev.mapMatrix (1 - (Polynomial.C I * Polynomial.X) • H.map Polynomial.C)).adjugate := by
            change ev.mapMatrix (_ * _) = _
            rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← RingHom.map_adjugate]; rfl
      _ = (1 + I • ((t₀ : ℂ) • H)) * (1 - I • ((t₀ : ℂ) • H)).adjugate := by
            congr 1
            · ext i j; by_cases hij : i = j <;> (simp [ev, hij]; ring)
            · congr 1; ext i j; by_cases hij : i = j <;> (simp [ev, hij]; ring)
      _ = D • cayley ((t₀ : ℂ) • H) := by rw [h_inv, Matrix.mul_smul, cayley_def]
  have hdet_eq : ((hilbertCayleyPoly d).submatrix r c).det.eval (t₀ : ℂ) =
      D ^ k * ((cayley ((t₀ : ℂ) • H)).submatrix r c).det := by
    change ev ((hilbertCayleyPoly d).submatrix r c).det = _
    rw [RingHom.map_det, show ev.mapMatrix ((hilbertCayleyPoly d).submatrix r c) =
        (ev.mapMatrix (hilbertCayleyPoly d)).submatrix r c from rfl, hev_M,
      show (D • cayley ((t₀ : ℂ) • H)).submatrix r c =
        D • (cayley ((t₀ : ℂ) • H)).submatrix r c from rfl, Matrix.det_smul, Fintype.card_fin]
  rw [hdet_eq] at hdet_eval
  exact right_ne_zero_of_mul hdet_eval

/-- **Genericity of `AllMinorsNeZero` on the unitary group**: for every `d : ℕ`, the set of
`d × d` unitary matrices with all square minors nonzero is open, dense, and has `TauCeti.haarProb`
measure `1`. -/
theorem isOpen_dense_haarProb_one_allMinorsNeZero (d : ℕ) :
    IsOpen {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} ∧
      Dense {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} ∧
      TauCeti.haarProb (unitaryGroup (Fin d) ℂ)
        {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} = 1 := by
  classical
  obtain ⟨t₀, hU₀_mem, hU₀_all⟩ := exists_allMinorsNeZero_cayley_hilbertMatrix d
  let U₀ : Matrix (Fin d) (Fin d) ℂ := cayley ((t₀ : ℂ) • (hilbertMatrix ℝ d).map Complex.ofReal)
  let Z : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d × Fin d × Bool) ℂ) := Matrix.of fun i j ↦
    MvPolynomial.X (i, j, false) + MvPolynomial.C I * MvPolynomial.X (i, j, true)
  let polyMinor : ∀ (k : ℕ) (_ _ : Fin k ↪ Fin d), MvPolynomial (Fin d × Fin d × Bool) ℝ :=
    fun k r c ↦ reMvPoly (Z.submatrix r c).det ^ 2 + imMvPoly (Z.submatrix r c).det ^ 2
  have hpoly_iff (M : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (r c : Fin k ↪ Fin d) :
      MvPolynomial.eval (realCoord M) (polyMinor k r c) ≠ 0 ↔ (M.submatrix r c).det ≠ 0 := by
    have hdet : MvPolynomial.eval (fun v ↦ (realCoord M v : ℂ)) (Z.submatrix r c).det =
        (M.submatrix r c).det := by
      rw [RingHom.map_det]; congr 1; ext i j
      simp only [Z, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.of_apply, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        realCoord_apply, Bool.false_eq_true, ↓reduceIte]
      rw [mul_comm, Complex.re_add_im]
    have hval : MvPolynomial.eval (realCoord M) (polyMinor k r c) =
        Complex.normSq (M.submatrix r c).det := by
      simp only [polyMinor, map_add, map_pow, eval_reMvPoly, eval_imMvPoly, hdet,
        Complex.normSq_apply]; ring
    rw [hval, ne_eq, Complex.normSq_eq_zero]
  let S_minor (k : ℕ) (r c : Fin k ↪ Fin d) : Set (unitaryGroup (Fin d) ℂ) :=
    {U : unitaryGroup (Fin d) ℂ | MvPolynomial.eval (realCoord U.val) (polyMinor k r c) ≠ 0}
  have h_inter : {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} =
      ⋂ (k : Fin (d + 1)) (r : Fin k.val ↪ Fin d) (c : Fin k.val ↪ Fin d), S_minor k.val r c := by
    ext U; simp only [Set.mem_ofPred_eq, Set.mem_iInter, S_minor, hpoly_iff, allMinorsNeZero_iff]
    exact ⟨fun h k r c ↦ h k.val r c, fun h k r c ↦ h
      ⟨k, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective r r.injective)⟩ r c⟩
  have h_minor_prop (k : Fin (d + 1)) (r c : Fin k.val ↪ Fin d) :
      IsOpen (S_minor k.val r c) ∧
        TauCeti.haarProb (unitaryGroup (Fin d) ℂ) (S_minor k.val r c)ᶜ = 0 := by
    obtain ⟨hopen, _, hprob⟩ := isOpen_dense_haarProb_one_eval_ne_zero (polyMinor k.val r c)
      ⟨U₀, hU₀_mem, (hpoly_iff U₀ k.val r c).mpr (hU₀_all.submatrix_det_ne_zero r c)⟩
    exact ⟨hopen, by
      rw [measure_compl hopen.measurableSet (measure_ne_top _ _), hprob, measure_univ, tsub_self]⟩
  have h_open : IsOpen {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} :=
    h_inter ▸ isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun r ↦
      isOpen_iInter_of_finite fun c ↦ (h_minor_prop k r c).1
  have h_compl_zero : TauCeti.haarProb (unitaryGroup (Fin d) ℂ)
      {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero}ᶜ = 0 := by
    rw [h_inter]; simp only [Set.compl_iInter]
    exact measure_iUnion_null fun k ↦ measure_iUnion_null fun r ↦
      measure_iUnion_null fun c ↦ (h_minor_prop k r c).2
  have h_prob : TauCeti.haarProb (unitaryGroup (Fin d) ℂ)
      {U : unitaryGroup (Fin d) ℂ | U.val.AllMinorsNeZero} = 1 := by
    have heq := measure_compl h_open.measurableSet.compl
      (measure_ne_top (TauCeti.haarProb (unitaryGroup (Fin d) ℂ)) _)
    rwa [compl_compl, h_compl_zero, measure_univ, tsub_zero] at heq
  exact ⟨h_open, dense_of_haarProb_compl_eq_zero h_compl_zero, h_prob⟩

end HilbertCayley

end Matrix
