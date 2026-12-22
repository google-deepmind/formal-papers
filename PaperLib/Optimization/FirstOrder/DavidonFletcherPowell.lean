/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.QuasiNewton

/-!
# Davidon–Fletcher–Powell (DFP) Quasi-Newton Updates and BFGS Duality

Matrix-theoretic foundations for primal and inverse Davidon–Fletcher–Powell (DFP) quasi-Newton
updates over arbitrary finite index types `ι` (`[Fintype ι]`), together with their Sherman–Morrison
duality with the BFGS updates in `PaperLib.Optimization.FirstOrder.QuasiNewton`, proved under
standard Lean axioms.

## Main definitions

* `Optimization.dfpInvUpdate` (`dfpInvUpdate_def`, `dfpInvUpdate_apply`): inverse DFP quasi-Newton
  update.
* `Optimization.dfpUpdate` (`dfpUpdate_def`, `dfpUpdate_apply`): primal DFP Hessian update.

## Main results

* **Algebra, secant equations & hereditary positive definiteness**: `dfpUpdate_eq_bfgsInvUpdate`,
  `dfpInvUpdate_eq_bfgsUpdate`, `isSymm_dfpUpdate`, `isHermitian_dfpUpdate`, `dfpUpdate_mulVec`,
  `trace_dfpUpdate`, `posDef_dfpUpdate`, `isSymm_dfpInvUpdate`, `isHermitian_dfpInvUpdate`,
  `dfpInvUpdate_mulVec`, `trace_dfpInvUpdate`, `posDef_dfpInvUpdate`.
* **DFP–BFGS inverse duality, determinant & descent**: `inv_bfgsInvUpdate`, `inv_dfpUpdate`,
  `inv_dfpInvUpdate`, `dfpUpdate_mul_dfpInvUpdate`, `dfpInvUpdate_mul_dfpUpdate`,
  `det_dfpInvUpdate_of_isSymm`, `det_dfpInvUpdate`, `det_dfpUpdate`, `dfpUpdate_descent`,
  `dfpInvUpdate_descent`.
* **Concrete `Fin 2` witnesses**: `exists_finTwo_dfp_witness`,
  `not_posDef_dfpInvUpdate_of_neg_curvature_finTwo`.

## References

* W. C. Davidon, *Variable metric method for minimization*, SIAM Journal on Optimization **1**
  (1991), no. 1, 1–17 (reprint of Argonne National Laboratory Report ANL-5990, 1959).
* R. Fletcher and M. J. D. Powell, *A rapidly convergent descent method for minimization*,
  The Computer Journal **6** (1963), no. 2, 163–168.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  Chapter 6.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Section 9.5, ISBN 978-0-521-83378-3.
* Ola Shorinwa, Mac Schwager, *Distributed Quasi-Newton Method for Multi-Agent Optimization*,
  arXiv:2402.06778 (2024) (source licensed under CC BY 4.0).

## Tags

quasi-Newton, DFP, Davidon-Fletcher-Powell, BFGS duality, Sherman-Morrison, positive definite
-/

public section

open Matrix

namespace Optimization

/-! ### Primal and Inverse DFP Updates -/

section DFP

variable {ι : Type*} [Fintype ι]

/-- **Inverse DFP quasi-Newton update**:
`B⁺ = B - (1 / (w ⬝ᵥ (B *ᵥ w))) • (B *ᵥ w) ⊗ (B *ᵥ w) + (1 / (d ⬝ᵥ w)) • d ⊗ d`. -/
@[expose] noncomputable def dfpInvUpdate (B : Matrix ι ι ℝ) (d w : ι → ℝ) : Matrix ι ι ℝ :=
  B - (1 / (w ⬝ᵥ (B *ᵥ w))) • Matrix.vecMulVec (B *ᵥ w) (B *ᵥ w) +
    (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec d d

/-- Definitional unfolding of `Optimization.dfpInvUpdate`. -/
theorem dfpInvUpdate_def (B : Matrix ι ι ℝ) (d w : ι → ℝ) :
    dfpInvUpdate B d w =
      B - (1 / (w ⬝ᵥ (B *ᵥ w))) • Matrix.vecMulVec (B *ᵥ w) (B *ᵥ w) +
        (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec d d := rfl

/-- Duality bridge: `dfpInvUpdate B d w = bfgsUpdate B w d`. -/
theorem dfpInvUpdate_eq_bfgsUpdate (B : Matrix ι ι ℝ) (d w : ι → ℝ) :
    dfpInvUpdate B d w = bfgsUpdate B w d := rfl

/-- Entrywise formula for `Optimization.dfpInvUpdate`. -/
@[simp, grind =]
theorem dfpInvUpdate_apply (B : Matrix ι ι ℝ) (d w : ι → ℝ) (i j : ι) :
    dfpInvUpdate B d w i j =
      B i j - (1 / (w ⬝ᵥ (B *ᵥ w))) * ((B *ᵥ w) i * (B *ᵥ w) j) +
        (1 / (d ⬝ᵥ w)) * (d i * d j) := rfl

/-- Symmetry preservation of `Optimization.dfpInvUpdate`. -/
theorem isSymm_dfpInvUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (d w : ι → ℝ) :
    (dfpInvUpdate B d w).IsSymm :=
  isSymm_bfgsUpdate hB w d

/-- Hermitian preservation of `Optimization.dfpInvUpdate` over `ℝ`. -/
theorem isHermitian_dfpInvUpdate {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (d w : ι → ℝ) :
    (dfpInvUpdate B d w).IsHermitian :=
  isHermitian_bfgsUpdate hB w d

/-- **Inverse DFP secant equation**: `dfpInvUpdate B d w *ᵥ w = d`. -/
theorem dfpInvUpdate_mulVec {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hw : w ⬝ᵥ (B *ᵥ w) ≠ 0) (hdw : d ⬝ᵥ w ≠ 0) :
    dfpInvUpdate B d w *ᵥ w = d :=
  bfgsUpdate_mulVec hw hdw

/-- Exact trace identity for `Optimization.dfpInvUpdate`. -/
theorem trace_dfpInvUpdate (B : Matrix ι ι ℝ) (d w : ι → ℝ) :
    (dfpInvUpdate B d w).trace =
      B.trace - (B *ᵥ w) ⬝ᵥ (B *ᵥ w) / (w ⬝ᵥ (B *ᵥ w)) + (d ⬝ᵥ d) / (d ⬝ᵥ w) :=
  trace_bfgsUpdate B w d

/-- **Hereditary positive definiteness of the inverse DFP update**. -/
theorem posDef_dfpInvUpdate {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB : B.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) : (dfpInvUpdate B d w).PosDef :=
  posDef_bfgsUpdate hB hw hdw

section PrimalDFP

variable [DecidableEq ι]

/-- **Primal DFP quasi-Newton Hessian update**:
`H⁺ = (1 - ρ w dᵀ) H (1 - ρ d wᵀ) + ρ w wᵀ` with `ρ = 1 / (d ⬝ᵥ w)`. -/
@[expose] noncomputable def dfpUpdate (H : Matrix ι ι ℝ) (d w : ι → ℝ) : Matrix ι ι ℝ :=
  (1 - (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec w d) * H *
    (1 - (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec d w) + (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec w w

/-- Definitional unfolding of `Optimization.dfpUpdate`. -/
theorem dfpUpdate_def (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    dfpUpdate H d w =
      (1 - (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec w d) * H *
        (1 - (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec d w) +
        (1 / (d ⬝ᵥ w)) • Matrix.vecMulVec w w := rfl

/-- Duality bridge: `dfpUpdate H d w = bfgsInvUpdate H w d`. -/
theorem dfpUpdate_eq_bfgsInvUpdate (H : Matrix ι ι ℝ) (d w : ι → ℝ) :
    dfpUpdate H d w = bfgsInvUpdate H w d := rfl

/-- Entrywise formula for `Optimization.dfpUpdate`. -/
@[simp, grind =]
theorem dfpUpdate_apply (H : Matrix ι ι ℝ) (d w : ι → ℝ) (i j : ι) :
    dfpUpdate H d w i j =
      H i j - (1 / (d ⬝ᵥ w)) * (w i * (d ᵥ* H) j) -
        (1 / (d ⬝ᵥ w)) * ((H *ᵥ d) i * w j) +
        (1 / (d ⬝ᵥ w)) * (1 + (1 / (d ⬝ᵥ w)) * (d ⬝ᵥ (H *ᵥ d))) * (w i * w j) :=
  bfgsInvUpdate_apply H w d i j

/-- Symmetry preservation of `Optimization.dfpUpdate`. -/
theorem isSymm_dfpUpdate {H : Matrix ι ι ℝ} (hH : H.IsSymm) (d w : ι → ℝ) :
    (dfpUpdate H d w).IsSymm :=
  isSymm_bfgsInvUpdate hH w d

/-- Hermitian preservation of `Optimization.dfpUpdate` over `ℝ`. -/
theorem isHermitian_dfpUpdate {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (d w : ι → ℝ) :
    (dfpUpdate H d w).IsHermitian :=
  isHermitian_bfgsInvUpdate hH w d

/-- **Primal DFP secant equation**: `dfpUpdate H d w *ᵥ d = w` when `d ⬝ᵥ w ≠ 0`. -/
theorem dfpUpdate_mulVec (H : Matrix ι ι ℝ) {d w : ι → ℝ} (hdw : d ⬝ᵥ w ≠ 0) :
    dfpUpdate H d w *ᵥ d = w :=
  bfgsInvUpdate_mulVec H hdw

/-- Exact trace identity for `Optimization.dfpUpdate` when `H` is symmetric. -/
theorem trace_dfpUpdate {H : Matrix ι ι ℝ} (hH : H.IsSymm) (d w : ι → ℝ) :
    (dfpUpdate H d w).trace =
      H.trace - 2 * (w ⬝ᵥ (H *ᵥ d)) / (d ⬝ᵥ w) +
        (1 / (d ⬝ᵥ w)) * (1 + (d ⬝ᵥ (H *ᵥ d)) / (d ⬝ᵥ w)) * (w ⬝ᵥ w) :=
  trace_bfgsInvUpdate hH w d

/-- **Hereditary positive definiteness of the primal DFP update**. -/
theorem posDef_dfpUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hdw : 0 < d ⬝ᵥ w) : (dfpUpdate H d w).PosDef :=
  posDef_bfgsInvUpdate hH hdw

end PrimalDFP

end DFP

/-! ### DFP–BFGS Sherman–Morrison Duality, Determinant, and Descent -/

section DualityDeterminantDescent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse duality for `Optimization.bfgsInvUpdate`:
`(bfgsInvUpdate B d w)⁻¹ = bfgsUpdate B⁻¹ d w` for positive definite `B`, `d ≠ 0`, `0 < w ⬝ᵥ d`. -/
theorem inv_bfgsInvUpdate {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB : B.PosDef) (hd : d ≠ 0) (hwd : 0 < w ⬝ᵥ d) :
    (bfgsInvUpdate B d w)⁻¹ = bfgsUpdate B⁻¹ d w := by
  have hBinv_inv : (B⁻¹)⁻¹ = B :=
    Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hmul : bfgsUpdate B⁻¹ d w * bfgsInvUpdate B d w = 1 := by
    simpa only [hBinv_inv] using bfgsUpdate_mul_bfgsInvUpdate hB.inv hd hwd
  exact Matrix.inv_eq_left_inv hmul

/-- **DFP–BFGS Sherman–Morrison inverse duality**:
`(dfpUpdate H d w)⁻¹ = dfpInvUpdate H⁻¹ d w` for positive definite `H`, `w ≠ 0`, `0 < d ⬝ᵥ w`. -/
theorem inv_dfpUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) :
    (dfpUpdate H d w)⁻¹ = dfpInvUpdate H⁻¹ d w :=
  inv_bfgsInvUpdate hH hw hdw

/-- **Inverse DFP–BFGS Sherman–Morrison duality**:
`(dfpInvUpdate B d w)⁻¹ = dfpUpdate B⁻¹ d w` for positive definite `B`, `w ≠ 0`, `0 < d ⬝ᵥ w`. -/
theorem inv_dfpInvUpdate {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB : B.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) :
    (dfpInvUpdate B d w)⁻¹ = dfpUpdate B⁻¹ d w :=
  inv_bfgsUpdate hB hw hdw

/-- Right-inverse identity `dfpUpdate H d w * dfpInvUpdate H⁻¹ d w = 1`. -/
theorem dfpUpdate_mul_dfpInvUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) :
    dfpUpdate H d w * dfpInvUpdate H⁻¹ d w = 1 := by
  rw [← inv_dfpUpdate hH hw hdw]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_dfpUpdate hH hdw).det_pos.ne')

/-- Left-inverse identity `dfpInvUpdate H⁻¹ d w * dfpUpdate H d w = 1`. -/
theorem dfpInvUpdate_mul_dfpUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) :
    dfpInvUpdate H⁻¹ d w * dfpUpdate H d w = 1 := by
  rw [← inv_dfpUpdate hH hw hdw]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_dfpUpdate hH hdw).det_pos.ne')

/-- **Determinant formula for `Optimization.dfpInvUpdate`** for invertible symmetric `B`. -/
theorem det_dfpInvUpdate_of_isSymm {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB_sym : B.IsSymm) (hB_det : B.det ≠ 0)
    (hw : w ⬝ᵥ (B *ᵥ w) ≠ 0) (hdw : d ⬝ᵥ w ≠ 0) :
    (dfpInvUpdate B d w).det = ((d ⬝ᵥ w) / (w ⬝ᵥ (B *ᵥ w))) * B.det :=
  det_bfgsUpdate_of_isSymm hB_sym hB_det hw hdw

/-- **Determinant formula for `Optimization.dfpInvUpdate`** for positive definite `B`. -/
theorem det_dfpInvUpdate {B : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hB : B.PosDef) (hw : w ≠ 0) (hdw : d ⬝ᵥ w ≠ 0) :
    (dfpInvUpdate B d w).det = ((d ⬝ᵥ w) / (w ⬝ᵥ (B *ᵥ w))) * B.det :=
  det_bfgsUpdate hB hw hdw

/-- **Determinant formula for `Optimization.dfpUpdate`** for positive definite `H`. -/
theorem det_dfpUpdate {H : Matrix ι ι ℝ} {d w : ι → ℝ}
    (hH : H.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) :
    (dfpUpdate H d w).det = ((w ⬝ᵥ (H⁻¹ *ᵥ w)) / (d ⬝ᵥ w)) * H.det := by
  have hdet := det_dfpInvUpdate hH.inv hw hdw.ne'
  rw [← inv_dfpUpdate hH hw hdw, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv] at hdet
  have hdet_up : (dfpUpdate H d w).det ≠ 0 := (posDef_dfpUpdate hH hdw).det_pos.ne'
  have hdet_H : H.det ≠ 0 := hH.det_pos.ne'
  have hdw_ne : d ⬝ᵥ w ≠ 0 := hdw.ne'
  have hwHinvw_ne : w ⬝ᵥ (H⁻¹ *ᵥ w) ≠ 0 := by
    simpa only [star_trivial] using (hH.inv.dotProduct_mulVec_pos hw).ne'
  simp only [Ring.inverse_eq_inv'] at hdet
  field_simp [hdet_up, hdet_H, hdw_ne, hwHinvw_ne] at hdet ⊢
  nlinarith

/-- Strict descent property of the primal DFP direction `-((dfpUpdate H d w)⁻¹ *ᵥ g)`. -/
theorem dfpUpdate_descent {H : Matrix ι ι ℝ} {d w g : ι → ℝ}
    (hH : H.PosDef) (hdw : 0 < d ⬝ᵥ w) (hg : g ≠ 0) :
    g ⬝ᵥ (-((dfpUpdate H d w)⁻¹ *ᵥ g)) < 0 :=
  dotProduct_neg_inv_mulVec_lt_zero (posDef_dfpUpdate hH hdw) hg

omit [DecidableEq ι] in
/-- Strict descent property of the inverse DFP direction `-(dfpInvUpdate B d w *ᵥ g)`. -/
theorem dfpInvUpdate_descent {B : Matrix ι ι ℝ} {d w g : ι → ℝ}
    (hB : B.PosDef) (hw : w ≠ 0) (hdw : 0 < d ⬝ᵥ w) (hg : g ≠ 0) :
    g ⬝ᵥ (-(dfpInvUpdate B d w *ᵥ g)) < 0 := by
  rw [dotProduct_neg]
  have hpos := (posDef_dfpInvUpdate hB hw hdw).dotProduct_mulVec_pos hg
  rw [star_trivial] at hpos
  linarith

end DualityDeterminantDescent

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness verifying DFP primal/inverse positive definiteness, secant identity,
and inverse duality on non-parallel step and gradient-difference vectors. -/
theorem exists_finTwo_dfp_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![2, 1]
    (dfpUpdate H d w).PosDef ∧
      (dfpInvUpdate H d w).PosDef ∧
      dfpUpdate H d w *ᵥ d = w ∧
      dfpInvUpdate H d w *ᵥ w = d ∧
      (dfpUpdate H d w)⁻¹ = dfpInvUpdate H⁻¹ d w := by
  intro H d w
  have hH : H.PosDef := Matrix.PosDef.one
  have hw : w ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w] at this
  have hdw : 0 < d ⬝ᵥ w := by simp only [dotProduct, Fin.sum_univ_two, d, w]; norm_num
  have hwHw : w ⬝ᵥ (H *ᵥ w) ≠ 0 := by
    simp only [H, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, w]; norm_num
  exact ⟨posDef_dfpUpdate hH hdw, posDef_dfpInvUpdate hH hw hdw,
    dfpUpdate_mulVec H hdw.ne', dfpInvUpdate_mulVec hwHw hdw.ne',
    inv_dfpUpdate hH hw hdw⟩

/-- Necessity of the curvature condition `0 < d ⬝ᵥ w`: for `B = 1` on `Fin 2`, `d = ![1, 0]`,
and `w = ![-1, 0]` (`d ⬝ᵥ w = -1 < 0`), `dfpInvUpdate B d w` fails positive definiteness. -/
theorem not_posDef_dfpInvUpdate_of_neg_curvature_finTwo :
    ¬ (dfpInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![-1, 0]).PosDef := by
  intro hpos
  have h := hpos.dotProduct_mulVec_pos (x := ![(1 : ℝ), 0]) (fun hx ↦ by
    have := congrFun hx 0; norm_num at this)
  simp only [dfpInvUpdate, dotProduct, mulVec, Fin.sum_univ_two, star_trivial,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul] at h
  norm_num at h

end Witnesses

end Optimization
