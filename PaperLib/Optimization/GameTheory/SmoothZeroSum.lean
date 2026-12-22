module

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Smooth Two-Player Zero-Sum Games and Saddle-Point Jacobian Definiteness

This module develops the second-order local optimality and Jacobian spectral theory for smooth
two-player zero-sum games $\max_x \min_y f(x, y)$ (equivalently $\min_x \max_y (-f)(x, y)$) on
finite-dimensional Euclidean spaces $E_x = \mathbb{R}^m$ and $E_y = \mathbb{R}^n$:

1. **Quadratic-form definiteness for general (possibly non-symmetric) real matrices
   (`GameTheory.IsQuadNegSemidef`, `GameTheory.IsQuadNegDef`,
   `GameTheory.IsQuadPosSemidef`, `GameTheory.IsQuadPosDef`)**: quadratic-form sign predicates
   $v^\top M v \le 0$, $v^\top M v < 0$ ($v \ne 0$), $v^\top M v \ge 0$, and $v^\top M v > 0$
   ($v \ne 0$) without symmetry restrictions, together with symmetric `Matrix.PosSemidef` /
   `Matrix.PosDef` equivalences and complexified-spectrum real-part bounds
   (`GameTheory.re_mem_complexifiedSpectrum_nonpos_of_isQuadNegSemidef`,
   `GameTheory.re_mem_complexifiedSpectrum_neg_of_isQuadNegDef`).
2. **Block saddle-point game matrices (`GameTheory.zeroSumGameBlockMatrix`,
   `GameTheory.dotProduct_zeroSumGameBlockMatrix_mulVec`,
   `GameTheory.isQuadNegSemidef_zeroSumGameBlockMatrix_iff`,
   `GameTheory.isQuadNegDef_zeroSumGameBlockMatrix_iff`)**: for $M = \bigl(\begin{smallmatrix}
   A & B \\ -B^\top & -C \end{smallmatrix}\bigr)$, the skew-symmetric off-diagonal blocks cancel
   in the quadratic form $(u, w)^\top M (u, w) = u^\top A u - w^\top C w$, characterizing
   negative (semi-)definiteness of $M$ by negative (semi-)definiteness of $A$ and positive
   (semi-)definiteness of $C$.
3. **Smooth zero-sum games and local Nash equilibria (`GameTheory.IsLocalNashEq`,
   `GameTheory.IsStrictLocalNashEq`, `GameTheory.zeroSumVectorField`,
   `GameTheory.zeroSumJacobian`, `GameTheory.isQuadNegSemidef_zeroSumJacobian_iff`,
   `GameTheory.isQuadNegDef_zeroSumJacobian_iff`,
   `GameTheory.IsLocalNashEq.isQuadNegSemidef_zeroSumJacobian`,
   `GameTheory.isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef`)**: Fréchet
   differentiability of the simultaneous gradient field $V(x, y) = (\nabla_x f(x, y),
   -\nabla_y f(x, y))$ with coordinate Jacobian $V'(x, y) = \bigl(\begin{smallmatrix}
   D_{xx}^2 f & D_{xy}^2 f \\ -D_{yx}^2 f & -D_{yy}^2 f \end{smallmatrix}\bigr)$, second-order
   necessary conditions at any local Nash equilibrium, and strict second-order sufficient
   conditions at stationary points with negative-definite $V'(\bar{x}, \bar{y})$.
4. **Planar zero-sum game witnesses (`GameTheory.dampedBilinearPayoff`,
   `GameTheory.pureBilinearPayoff`)**: concrete $2 \times 2$ witnesses separating strict
   negative-definite local Nash equilibria (Hurwitz Jacobian) from marginal bilinear saddle
   points where $V'$ is negative semi-definite with purely imaginary eigenvalues $\pm i$.

## Main declarations

* `GameTheory.IsQuadNegSemidef`, `GameTheory.IsQuadNegDef`,
  `GameTheory.IsQuadPosSemidef`, `GameTheory.IsQuadPosDef`,
  `GameTheory.re_mem_complexifiedSpectrum_nonpos_of_isQuadNegSemidef`,
  `GameTheory.re_mem_complexifiedSpectrum_neg_of_isQuadNegDef`.
* `GameTheory.zeroSumGameBlockMatrix`,
  `GameTheory.dotProduct_zeroSumGameBlockMatrix_mulVec`,
  `GameTheory.isQuadNegSemidef_zeroSumGameBlockMatrix_iff`,
  `GameTheory.isQuadNegDef_zeroSumGameBlockMatrix_iff`.
* `GameTheory.IsLocalNashEq`, `GameTheory.IsStrictLocalNashEq`,
  `GameTheory.zeroSumVectorField`, `GameTheory.hessianXX`, `GameTheory.hessianXY`,
  `GameTheory.hessianYY`, `GameTheory.zeroSumJacobian`,
  `GameTheory.hasFDerivAt_zeroSumVectorField`,
  `GameTheory.isQuadNegSemidef_zeroSumJacobian_iff`,
  `GameTheory.isQuadNegDef_zeroSumJacobian_iff`,
  `GameTheory.IsLocalNashEq.isQuadNegSemidef_zeroSumJacobian`,
  `GameTheory.isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef`.
* `GameTheory.dampedBilinearPayoff`, `GameTheory.pureBilinearPayoff`.

## References

* Sachin Kumar Danisetty, Santhosh Reddy Mylaram, Pawan Kumar, *Adaptive Consensus Optimization
  Method for GANs*, arXiv:2304.10317 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory

open Filter Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### Section 1: Quadratic-form definiteness for general real matrices -/

section QuadraticDefiniteness

/-- Quadratic-form negative semi-definiteness for a (possibly non-symmetric) real square matrix:
`v ⬝ᵥ (M *ᵥ v) ≤ 0` for all `v : n → ℝ`. -/
def IsQuadNegSemidef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ 0

/-- Definitional unfolding of `GameTheory.IsQuadNegSemidef`. -/
theorem isQuadNegSemidef_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegSemidef M = (∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ 0) := rfl

/-- Characterization of `GameTheory.IsQuadNegSemidef`. -/
@[simp, grind =] theorem isQuadNegSemidef_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegSemidef M ↔ ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ 0 := Iff.rfl

/-- Quadratic-form evaluation inequality for `GameTheory.IsQuadNegSemidef`. -/
theorem IsQuadNegSemidef.nonpos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadNegSemidef M) (v : n → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ 0 := h v

/-- Quadratic-form negative definiteness for a (possibly non-symmetric) real square matrix:
`v ⬝ᵥ (M *ᵥ v) < 0` for all nonzero `v : n → ℝ`. -/
def IsQuadNegDef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ (M *ᵥ v) < 0

/-- Definitional unfolding of `GameTheory.IsQuadNegDef`. -/
theorem isQuadNegDef_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegDef M = (∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ (M *ᵥ v) < 0) := rfl

/-- Characterization of `GameTheory.IsQuadNegDef`. -/
@[simp, grind =] theorem isQuadNegDef_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegDef M ↔ ∀ v : n → ℝ, v ≠ 0 → v ⬝ᵥ (M *ᵥ v) < 0 := Iff.rfl

/-- Strict quadratic-form inequality for `GameTheory.IsQuadNegDef`. -/
theorem IsQuadNegDef.neg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadNegDef M) {v : n → ℝ} (hv : v ≠ 0) : v ⬝ᵥ (M *ᵥ v) < 0 := h v hv

/-- Every quadratic negative-definite matrix is quadratic negative semi-definite. -/
theorem IsQuadNegDef.isQuadNegSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadNegDef M) : IsQuadNegSemidef M := fun v ↦ by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h v hv).le

/-- Quadratic-form positive semi-definiteness for a (possibly non-symmetric) real square matrix:
`0 ≤ v ⬝ᵥ (M *ᵥ v)` for all `v : n → ℝ`. -/
def IsQuadPosSemidef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

/-- Definitional unfolding of `GameTheory.IsQuadPosSemidef`. -/
theorem isQuadPosSemidef_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadPosSemidef M = (∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)) := rfl

/-- Characterization of `GameTheory.IsQuadPosSemidef`. -/
@[simp, grind =] theorem isQuadPosSemidef_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadPosSemidef M ↔ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := Iff.rfl

/-- Quadratic-form nonnegativity for `GameTheory.IsQuadPosSemidef`. -/
theorem IsQuadPosSemidef.nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadPosSemidef M) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := h v

/-- Quadratic-form positive definiteness for a (possibly non-symmetric) real square matrix:
`0 < v ⬝ᵥ (M *ᵥ v)` for all nonzero `v : n → ℝ`. -/
def IsQuadPosDef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)

/-- Definitional unfolding of `GameTheory.IsQuadPosDef`. -/
theorem isQuadPosDef_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadPosDef M = (∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) := rfl

/-- Characterization of `GameTheory.IsQuadPosDef`. -/
@[simp, grind =] theorem isQuadPosDef_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadPosDef M ↔ ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := Iff.rfl

/-- Strict quadratic-form positivity for `GameTheory.IsQuadPosDef`. -/
theorem IsQuadPosDef.pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadPosDef M) {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (M *ᵥ v) := h v hv

/-- Every quadratic positive-definite matrix is quadratic positive semi-definite. -/
theorem IsQuadPosDef.isQuadPosSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : IsQuadPosDef M) : IsQuadPosSemidef M := fun v ↦ by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h v hv).le

/-- Negating a matrix exchanges `IsQuadNegSemidef` and `IsQuadPosSemidef`. -/
@[grind =] theorem isQuadNegSemidef_neg_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegSemidef (-M) ↔ IsQuadPosSemidef M := by
  simp [isQuadNegSemidef_iff, isQuadPosSemidef_iff, Matrix.neg_mulVec, dotProduct_neg]

/-- Negating a matrix exchanges `IsQuadNegDef` and `IsQuadPosDef`. -/
@[grind =] theorem isQuadNegDef_neg_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    IsQuadNegDef (-M) ↔ IsQuadPosDef M := by
  simp [isQuadNegDef_iff, isQuadPosDef_iff, Matrix.neg_mulVec, dotProduct_neg]

/-- For a symmetric real matrix, `IsQuadPosSemidef M` coincides with `M.PosSemidef`. -/
theorem isQuadPosSemidef_iff_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsymm : M.IsSymm) : IsQuadPosSemidef M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨fun h ↦ ⟨hsymm, by simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩

/-- For a symmetric real matrix, `IsQuadPosDef M` coincides with `M.PosDef`. -/
theorem isQuadPosDef_iff_posDef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsymm : M.IsSymm) : IsQuadPosDef M ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  exact ⟨fun h ↦ ⟨hsymm, by simpa using h⟩, fun ⟨_, h⟩ ↦ by simpa using h⟩

/-- For a symmetric real matrix, `IsQuadNegSemidef M` coincides with `(-M).PosSemidef`. -/
theorem isQuadNegSemidef_iff_neg_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsymm : M.IsSymm) : IsQuadNegSemidef M ↔ (-M).PosSemidef := by
  have hsymm' : (-M).IsSymm := by simpa using hsymm.neg
  rw [← isQuadPosSemidef_iff_posSemidef hsymm', ← isQuadNegSemidef_neg_iff, neg_neg]

/-- For a symmetric real matrix, `IsQuadNegDef M` coincides with `(-M).PosDef`. -/
theorem isQuadNegDef_iff_neg_posDef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsymm : M.IsSymm) : IsQuadNegDef M ↔ (-M).PosDef := by
  have hsymm' : (-M).IsSymm := by simpa using hsymm.neg
  rw [← isQuadPosDef_iff_posDef hsymm', ← isQuadNegDef_neg_iff, neg_neg]

private lemma complex_quad_re_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ ((M.map Complex.ofReal) *ᵥ w)).re =
      (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ (fun i ↦ (w i).re)) +
      (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ (fun i ↦ (w i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum,
    Matrix.map_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma complex_star_dot_smul_re {n : Type*} [Fintype n] (μ : ℂ) (w : n → ℂ) :
    (star w ⬝ᵥ (μ • w)).re = μ.re * ∑ i : n, ((w i).re ^ 2 + (w i).im ^ 2) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Every complexified eigenvalue `μ` of a (possibly non-symmetric) quadratic negative semi-definite
real matrix `M` has nonpositive real part `μ.re ≤ 0`. -/
theorem re_mem_complexifiedSpectrum_nonpos_of_isQuadNegSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsQuadNegSemidef M) {μ : ℂ}
    (hμ : μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' M)) : μ.re ≤ 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hμ
  have hmap : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [hmap, ← Matrix.charpoly_map]
  have hμ_spec : μ ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar, Polynomial.eval_map]
    exact hμ
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  let u : Fin n → ℝ := fun i ↦ (w i).re
  let v : Fin n → ℝ := fun i ↦ (w i).im
  have hid : (star w ⬝ᵥ ((M.map Complex.ofReal) *ᵥ w)).re = (star w ⬝ᵥ (μ • w)).re := by
    rw [hMw]
  rw [complex_quad_re_eq, complex_star_dot_smul_re] at hid
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hnorm_pos : 0 < ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) := by
    have hi₀_pos : 0 < (w i₀).re ^ 2 + (w i₀).im ^ 2 := by
      by_contra hle
      have h0 : (w i₀).re = 0 ∧ (w i₀).im = 0 := ⟨by nlinarith, by nlinarith⟩
      exact hi₀ (Complex.ext h0.1 h0.2)
    exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum
      (f := fun i : Fin n ↦ (w i).re ^ 2 + (w i).im ^ 2)
      (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
  have hquad_np : u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) ≤ 0 := add_nonpos (hM u) (hM v)
  have hprod_np : μ.re * ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) ≤ 0 := hid ▸ hquad_np
  exact nonpos_of_mul_nonpos_left hprod_np hnorm_pos

/-- Every complexified eigenvalue `μ` of a (possibly non-symmetric) quadratic negative definite
real matrix `M` has strictly negative real part `μ.re < 0`. -/
theorem re_mem_complexifiedSpectrum_neg_of_isQuadNegDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsQuadNegDef M) {μ : ℂ}
    (hμ : μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' M)) : μ.re < 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hμ
  have hmap : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [hmap, ← Matrix.charpoly_map]
  have hμ_spec : μ ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar, Polynomial.eval_map]
    exact hμ
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  let u : Fin n → ℝ := fun i ↦ (w i).re
  let v : Fin n → ℝ := fun i ↦ (w i).im
  have hid : (star w ⬝ᵥ ((M.map Complex.ofReal) *ᵥ w)).re = (star w ⬝ᵥ (μ • w)).re := by
    rw [hMw]
  rw [complex_quad_re_eq, complex_star_dot_smul_re] at hid
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hnorm_pos : 0 < ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) := by
    have hi₀_pos : 0 < (w i₀).re ^ 2 + (w i₀).im ^ 2 := by
      by_contra hle
      have h0 : (w i₀).re = 0 ∧ (w i₀).im = 0 := ⟨by nlinarith, by nlinarith⟩
      exact hi₀ (Complex.ext h0.1 h0.2)
    exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum
      (f := fun i : Fin n ↦ (w i).re ^ 2 + (w i).im ^ 2)
      (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hi₀ (Complex.ext (congrFun hboth.1 i₀) (congrFun hboth.2 i₀))
  have hquad_neg : u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) < 0 := by
    rcases huv_ne with hu | hv
    · exact add_neg_of_neg_of_nonpos (hM.neg hu) (hM.isQuadNegSemidef v)
    · exact add_neg_of_nonpos_of_neg (hM.isQuadNegSemidef u) (hM.neg hv)
  have hprod_neg : μ.re * ∑ i : Fin n, ((w i).re ^ 2 + (w i).im ^ 2) < 0 := hid ▸ hquad_neg
  exact neg_of_mul_neg_left hprod_neg hnorm_pos.le

end QuadraticDefiniteness

/-! ### Section 2: Block saddle-point zero-sum game matrices -/

section BlockZeroSumMatrix

/-- The $2 \times 2$ block Jacobian matrix `[[A, B], [-Bᵀ, -C]]` of a smooth two-player zero-sum
game `max_x min_y f(x, y)`. -/
def zeroSumGameBlockMatrix {m n : Type*} (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks A B (-Bᵀ) (-C)

/-- Definitional unfolding of `GameTheory.zeroSumGameBlockMatrix`. -/
theorem zeroSumGameBlockMatrix_def {m n : Type*} (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n n ℝ) :
    zeroSumGameBlockMatrix A B C = Matrix.fromBlocks A B (-Bᵀ) (-C) := rfl

@[simp, grind =] theorem zeroSumGameBlockMatrix_inl_inl {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n n ℝ) (i j : m) :
    zeroSumGameBlockMatrix A B C (Sum.inl i) (Sum.inl j) = A i j := rfl

@[simp, grind =] theorem zeroSumGameBlockMatrix_inl_inr {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n n ℝ) (i : m) (j : n) :
    zeroSumGameBlockMatrix A B C (Sum.inl i) (Sum.inr j) = B i j := rfl

@[simp, grind =] theorem zeroSumGameBlockMatrix_inr_inl {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n n ℝ) (i : n) (j : m) :
    zeroSumGameBlockMatrix A B C (Sum.inr i) (Sum.inl j) = -B j i := rfl

@[simp, grind =] theorem zeroSumGameBlockMatrix_inr_inr {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n n ℝ) (i j : n) :
    zeroSumGameBlockMatrix A B C (Sum.inr i) (Sum.inr j) = -C i j := rfl

private lemma sum_elim_dotProduct_elim {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℝ) (w₁ w₂ : n → ℝ) :
    Sum.elim u₁ w₁ ⬝ᵥ Sum.elim u₂ w₂ = u₁ ⬝ᵥ u₂ + w₁ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- **Skew-cancellation quadratic form identity**: for `M = [[A, B], [-Bᵀ, -C]]`, the
off-diagonal coupling terms `u ⬝ᵥ (B *ᵥ w)` and `-w ⬝ᵥ (Bᵀ *ᵥ u)` cancel identically, yielding
`Sum.elim u w ⬝ᵥ (M *ᵥ Sum.elim u w) = u ⬝ᵥ (A *ᵥ u) - w ⬝ᵥ (C *ᵥ w)`. -/
theorem dotProduct_zeroSumGameBlockMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) (u : m → ℝ) (w : n → ℝ) :
    Sum.elim u w ⬝ᵥ (zeroSumGameBlockMatrix A B C *ᵥ Sum.elim u w) =
      u ⬝ᵥ (A *ᵥ u) - w ⬝ᵥ (C *ᵥ w) := by
  have hmul : zeroSumGameBlockMatrix A B C *ᵥ Sum.elim u w =
      Sum.elim (A *ᵥ u + B *ᵥ w) ((-Bᵀ) *ᵥ u + (-C) *ᵥ w) := by
    rw [zeroSumGameBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hmul, sum_elim_dotProduct_elim]
  have hskew : w ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [dotProduct_add, Matrix.neg_mulVec, dotProduct_neg, hskew]
  ring

/-- **Block negative semi-definiteness criterion**:
`[[A, B], [-Bᵀ, -C]]` is negative semi-definite if and only if `A` is negative semi-definite and
`C` is positive semi-definite. -/
theorem isQuadNegSemidef_zeroSumGameBlockMatrix_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) :
    IsQuadNegSemidef (zeroSumGameBlockMatrix A B C) ↔
      IsQuadNegSemidef A ∧ IsQuadPosSemidef C := by
  rw [isQuadNegSemidef_iff, isQuadNegSemidef_iff, isQuadPosSemidef_iff]
  constructor
  · intro h
    refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
    · simpa [dotProduct_zeroSumGameBlockMatrix_mulVec] using h (Sum.elim u 0)
    · have hw := h (Sum.elim 0 w)
      rw [dotProduct_zeroSumGameBlockMatrix_mulVec, Matrix.mulVec_zero, dotProduct_zero, zero_sub,
        neg_nonpos] at hw
      exact hw
  · rintro ⟨hA, hC⟩ v
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Sum.elim u w :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, by ext x; cases x <;> rfl⟩
    rw [dotProduct_zeroSumGameBlockMatrix_mulVec]
    linarith [hA u, hC w]

/-- **Block negative definiteness criterion**:
`[[A, B], [-Bᵀ, -C]]` is negative definite if and only if `A` is negative definite and `C` is
positive definite. -/
theorem isQuadNegDef_zeroSumGameBlockMatrix_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) :
    IsQuadNegDef (zeroSumGameBlockMatrix A B C) ↔ IsQuadNegDef A ∧ IsQuadPosDef C := by
  rw [isQuadNegDef_iff, isQuadNegDef_iff, isQuadPosDef_iff]
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · have hne : Sum.elim u (0 : n → ℝ) ≠ 0 := fun h0 ↦
        hu (funext fun i ↦ congrFun h0 (Sum.inl i))
      simpa [dotProduct_zeroSumGameBlockMatrix_mulVec] using h (Sum.elim u 0) hne
    · have hne : Sum.elim (0 : m → ℝ) w ≠ 0 := fun h0 ↦
        hw (funext fun j ↦ congrFun h0 (Sum.inr j))
      have hw' := h (Sum.elim 0 w) hne
      rw [dotProduct_zeroSumGameBlockMatrix_mulVec, Matrix.mulVec_zero, dotProduct_zero, zero_sub,
        neg_lt_zero] at hw'
      exact hw'
  · rintro ⟨hA, hC⟩ v hv
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Sum.elim u w :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, by ext x; cases x <;> rfl⟩
    rw [dotProduct_zeroSumGameBlockMatrix_mulVec]
    have huw : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hv (funext fun x ↦ by cases x <;> simp [hboth.1, hboth.2])
    rcases huw with hu | hw
    · have hw0 : 0 ≤ w ⬝ᵥ (C *ᵥ w) := by
        rcases eq_or_ne w 0 with rfl | hw'
        · simp
        · exact (hC w hw').le
      linarith [hA u hu]
    · have hu0 : u ⬝ᵥ (A *ᵥ u) ≤ 0 := by
        rcases eq_or_ne u 0 with rfl | hu'
        · simp
        · exact (hA u hu').le
      linarith [hC w hw]

end BlockZeroSumMatrix

/-! ### Section 3: Smooth two-player zero-sum games and local Nash equilibria -/

section SmoothZeroSumGames

/-- Local Nash equilibrium `(x, y)` for a two-player zero-sum game `max_x min_y f(x, y)`:
`x` locally maximizes `x' ↦ f (x', y)` and `y` locally minimizes `y' ↦ f (x, y')` (equivalently
maximizes `-f (x, y')`). -/
def IsLocalNashEq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → ℝ) (x : E) (y : F) : Prop :=
  IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMin (fun y' ↦ f (x, y')) y

/-- Definitional unfolding of `GameTheory.IsLocalNashEq`. -/
theorem isLocalNashEq_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → ℝ) (x : E) (y : F) :
    IsLocalNashEq f x y = (IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMin (fun y' ↦ f (x, y')) y) :=
  rfl

/-- Characterization of `GameTheory.IsLocalNashEq`. -/
@[simp, grind =] theorem isLocalNashEq_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → ℝ) (x : E) (y : F) :
    IsLocalNashEq f x y ↔
      IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMin (fun y' ↦ f (x, y')) y :=
  Iff.rfl

/-- Strict local Nash equilibrium `(x, y)` for `max_x min_y f(x, y)`: `x` strictly locally maximizes
`x' ↦ f (x', y)` and `y` strictly locally minimizes `y' ↦ f (x, y')`. -/
def IsStrictLocalNashEq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → ℝ) (x : E) (y : F) : Prop :=
  IsStrictLocalMinOn (fun x' ↦ -f (x', y)) Set.univ x ∧
    IsStrictLocalMinOn (fun y' ↦ f (x, y')) Set.univ y

/-- Definitional unfolding of `GameTheory.IsStrictLocalNashEq`. -/
theorem isStrictLocalNashEq_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → ℝ) (x : E) (y : F) :
    IsStrictLocalNashEq f x y =
      (IsStrictLocalMinOn (fun x' ↦ -f (x', y)) Set.univ x ∧
        IsStrictLocalMinOn (fun y' ↦ f (x, y')) Set.univ y) := rfl

/-- Characterization of `GameTheory.IsStrictLocalNashEq`. -/
@[simp, grind =] theorem isStrictLocalNashEq_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → ℝ) (x : E) (y : F) :
    IsStrictLocalNashEq f x y ↔
      IsStrictLocalMinOn (fun x' ↦ -f (x', y)) Set.univ x ∧
        IsStrictLocalMinOn (fun y' ↦ f (x, y')) Set.univ y := Iff.rfl

/-- Every strict local Nash equilibrium is a local Nash equilibrium. -/
theorem IsStrictLocalNashEq.isLocalNashEq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → ℝ} {x : E} {y : F} (h : IsStrictLocalNashEq f x y) :
    IsLocalNashEq f x y := by
  have hx_min : IsLocalMin (fun x' ↦ -f (x', y)) x := by
    simpa [IsLocalMin, IsLocalMinOn] using h.1.isLocalMinOn
  have hx_max : IsLocalMax (fun x' ↦ f (x', y)) x := by
    simpa using hx_min.neg
  have hy_min : IsLocalMin (fun y' ↦ f (x, y')) y := by
    simpa [IsLocalMin, IsLocalMinOn] using h.2.isLocalMinOn
  exact ⟨hx_max, hy_min⟩

/-- Simultaneous gradient vector field `V(x, y) = (∇_x f(x, y), -∇_y f(x, y))` of a two-player
zero-sum game `max_x min_y f(x, y)` on Euclidean spaces. -/
noncomputable def zeroSumVectorField {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (∇ (fun x' ↦ f (x', p.2)) p.1, -∇ (fun y' ↦ f (p.1, y')) p.2)

/-- Definitional unfolding of `GameTheory.zeroSumVectorField`. -/
theorem zeroSumVectorField_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    zeroSumVectorField f p =
      (∇ (fun x' ↦ f (x', p.2)) p.1, -∇ (fun y' ↦ f (p.1, y')) p.2) := rfl

@[simp, grind =] theorem zeroSumVectorField_fst {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (zeroSumVectorField f p).1 = ∇ (fun x' ↦ f (x', p.2)) p.1 := rfl

@[simp, grind =] theorem zeroSumVectorField_snd {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (zeroSumVectorField f p).2 = -∇ (fun y' ↦ f (p.1, y')) p.2 := rfl

/-- Pure `x`-Hessian matrix `D_{xx}^2 f(x, y)`. -/
noncomputable def hessianXX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  hessianMatrix (fun x' ↦ f (x', y)) x

/-- Definitional unfolding of `GameTheory.hessianXX`. -/
theorem hessianXX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessianXX f x y = hessianMatrix (fun x' ↦ f (x', y)) x := rfl

/-- Pure `y`-Hessian matrix `D_{yy}^2 f(x, y)`. -/
noncomputable def hessianYY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  hessianMatrix (fun y' ↦ f (x, y')) y

/-- Definitional unfolding of `GameTheory.hessianYY`. -/
theorem hessianYY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessianYY f x y = hessianMatrix (fun y' ↦ f (x, y')) y := rfl

/-- Mixed second-derivative matrix `D_{xy}^2 f(x, y)`. -/
noncomputable def hessianXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) (x, y)
      (EuclideanSpace.single i (1 : ℝ), 0) (0, EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `GameTheory.hessianXY`. -/
theorem hessianXY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessianXY f x y = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) (x, y)
        (EuclideanSpace.single i (1 : ℝ), 0) (0, EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp, grind =] theorem hessianXY_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    hessianXY f x y i j = fderiv ℝ (fderiv ℝ f) (x, y)
      (EuclideanSpace.single i (1 : ℝ), 0) (0, EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Block Jacobian matrix `V'(x, y) = [[D_{xx}^2 f, D_{xy}^2 f], [-D_{yx}^2 f, -D_{yy}^2 f]]`
of the zero-sum vector field `V`. -/
noncomputable def zeroSumJacobian {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  zeroSumGameBlockMatrix (hessianXX f x y) (hessianXY f x y) (hessianYY f x y)

/-- Definitional unfolding of `GameTheory.zeroSumJacobian`. -/
theorem zeroSumJacobian_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    zeroSumJacobian f x y =
      zeroSumGameBlockMatrix (hessianXX f x y) (hessianXY f x y) (hessianYY f x y) := rfl

private lemma contDiffAt_slice_left {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    ContDiffAt ℝ 2 (fun x' ↦ f (x', y)) x :=
  hf.comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_slice_right {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    ContDiffAt ℝ 2 (fun y' ↦ f (x, y')) y :=
  hf.comp y (contDiffAt_const.prodMk contDiffAt_id)

private lemma fderiv_slice_left_apply {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (x, y)) (u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x' ↦ f (x', y)) x u = fderiv ℝ f (x, y) (u, 0) := by
  have hcomp : HasFDerivAt (fun x' ↦ f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [hcomp.fderiv]
  rfl

private lemma fderiv_slice_right_apply {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (x, y)) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y' ↦ f (x, y')) y w = fderiv ℝ f (x, y) (0, w) := by
  have hcomp : HasFDerivAt (fun y' ↦ f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ _ _)) y :=
    hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [hcomp.fderiv]
  rfl

private lemma hessianXX_apply_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (i k : Fin m) :
    hessianXX f x y i k =
      fderiv ℝ (fderiv ℝ f) (x, y)
        (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single k (1 : ℝ), 0) := by
  have hf_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ f p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hslice_ev :
      (fun x' ↦ fderiv ℝ (fun z ↦ f (z, y)) x' (EuclideanSpace.single k (1 : ℝ))) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ f (x', y) (EuclideanSpace.single k (1 : ℝ), 0) := by
    have hpt : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ f (x', y) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := x)).eventually hf_ev
    exact hpt.mono fun x' hx' ↦ fderiv_slice_left_apply hx' _
  have h1 : HasFDerivAt (fun x' ↦ fderiv ℝ (fun z ↦ f (z, y)) x')
      (fderiv ℝ (fderiv ℝ (fun z ↦ f (z, y))) x) x :=
    (((contDiffAt_slice_left hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h1_apply : HasFDerivAt
      (fun x' ↦ fderiv ℝ (fun z ↦ f (z, y)) x' (EuclideanSpace.single k (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ f (z, y))) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp x h1
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ f p (EuclideanSpace.single k (1 : ℝ), 0))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)))).comp (fderiv ℝ (fderiv ℝ f) (x, y))) (x, y) := by
    refine (hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.flip_apply]
  have h2_slice : HasFDerivAt
      (fun x' ↦ fderiv ℝ f (x', y) (EuclideanSpace.single k (1 : ℝ), 0))
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)))).comp
        (fderiv ℝ (fderiv ℝ f) (x, y))).comp (ContinuousLinearMap.inl ℝ _ _)) x := by
    have hpair : HasFDerivAt
        (fun x' : EuclideanSpace ℝ (Fin m) ↦ (x', y))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    refine (h2.comp x hpair).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u ↦ by simp
  have heq_fderiv := (h1_apply.congr_of_eventuallyEq hslice_ev.symm).unique h2_slice
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) heq_fderiv
  change hessianMatrix (fun x' ↦ f (x', y)) x i k = _
  rw [hessianMatrix_apply]
  exact heval

private lemma hessianYY_apply_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (j l : Fin n) :
    hessianYY f x y j l =
      fderiv ℝ (fderiv ℝ f) (x, y)
        (0, EuclideanSpace.single j (1 : ℝ)) (0, EuclideanSpace.single l (1 : ℝ)) := by
  have hf_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ f p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hslice_ev :
      (fun y' ↦ fderiv ℝ (fun z ↦ f (x, z)) y' (EuclideanSpace.single l (1 : ℝ))) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ f (x, y') (0, EuclideanSpace.single l (1 : ℝ)) := by
    have hpt : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ f (x, y') :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := y)).eventually hf_ev
    exact hpt.mono fun y' hy' ↦ fderiv_slice_right_apply hy' _
  have h1 : HasFDerivAt (fun y' ↦ fderiv ℝ (fun z ↦ f (x, z)) y')
      (fderiv ℝ (fderiv ℝ (fun z ↦ f (x, z))) y) y :=
    (((contDiffAt_slice_right hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h1_apply : HasFDerivAt
      (fun y' ↦ fderiv ℝ (fun z ↦ f (x, z)) y' (EuclideanSpace.single l (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ f (x, z))) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp y h1
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ f p (0, EuclideanSpace.single l (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin m)),
        EuclideanSpace.single l (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (x, y))) (x, y) := by
    refine (hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.flip_apply]
  have h2_slice : HasFDerivAt
      (fun y' ↦ fderiv ℝ f (x, y') (0, EuclideanSpace.single l (1 : ℝ)))
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin m)),
        EuclideanSpace.single l (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) (x, y))).comp (ContinuousLinearMap.inr ℝ _ _)) y := by
    have hpair : HasFDerivAt
        (fun y' : EuclideanSpace ℝ (Fin n) ↦ (x, y'))
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    refine (h2.comp y hpair).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w ↦ by simp
  have heq_fderiv := (h1_apply.congr_of_eventuallyEq hslice_ev.symm).unique h2_slice
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ))) heq_fderiv
  change hessianMatrix (fun y' ↦ f (x, y')) y j l = _
  rw [hessianMatrix_apply]
  exact heval

/-- **Block Jacobian Formula for Zero-Sum Vector Field**:
At any $C^2$ point `(x, y)`, `zeroSumVectorField f` is Fréchet differentiable at `(x, y)` and
its Fréchet derivative acts in standard coordinates via `zeroSumJacobian f x y`. -/
theorem hasFDerivAt_zeroSumVectorField {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    ∃ DF : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (zeroSumVectorField f) DF (x, y) ∧
      (∀ (k : Fin m) (i : Fin m),
        (DF (EuclideanSpace.single k 1, 0)).1.ofLp i = hessianXX f x y i k) ∧
      (∀ (l : Fin n) (i : Fin m),
        (DF (0, EuclideanSpace.single l 1)).1.ofLp i = hessianXY f x y i l) ∧
      (∀ (k : Fin m) (j : Fin n),
        (DF (EuclideanSpace.single k 1, 0)).2.ofLp j = -(hessianXY f x y)ᵀ j k) ∧
      (∀ (l : Fin n) (j : Fin n),
        (DF (0, EuclideanSpace.single l 1)).2.ofLp j = -hessianYY f x y j l) := by
  let toDualX := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap
  let toDualY := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  let inl : EuclideanSpace ℝ (Fin m) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.inl ℝ _ _
  let inr : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.inr ℝ _ _
  have hf_ev : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ f p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let gx : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ toDualX ((fderiv ℝ f p).comp inl)
  let gy : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ -toDualY ((fderiv ℝ f p).comp inr)
  have hgx_eq : (fun p ↦ (zeroSumVectorField f p).1) =ᶠ[𝓝 (x, y)] gx :=
    hf_ev.mono fun p hp ↦ by
      have hsub : fderiv ℝ (fun x' ↦ f (x', p.2)) p.1 = (fderiv ℝ f p).comp inl := by
        ext u
        exact fderiv_slice_left_apply hp u
      change ∇ (fun x' ↦ f (x', p.2)) p.1 = toDualX ((fderiv ℝ f p).comp inl)
      rw [gradient, hsub]
      rfl
  have hgy_eq : (fun p ↦ (zeroSumVectorField f p).2) =ᶠ[𝓝 (x, y)] gy :=
    hf_ev.mono fun p hp ↦ by
      have hsub : fderiv ℝ (fun y' ↦ f (p.1, y')) p.2 = (fderiv ℝ f p).comp inr := by
        ext w
        exact fderiv_slice_right_apply hp w
      change -∇ (fun y' ↦ f (p.1, y')) p.2 = -toDualY ((fderiv ℝ f p).comp inr)
      rw [gradient, hsub]
      rfl
  let precompX : ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip inl
  let precompY : ((EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip inr
  let DF₁ := (toDualX.comp precompX).comp (fderiv ℝ (fderiv ℝ f) (x, y))
  let DF₂ := -(toDualY.comp precompY).comp (fderiv ℝ (fderiv ℝ f) (x, y))
  have hDF₁ : HasFDerivAt (fun p ↦ (zeroSumVectorField f p).1) DF₁ (x, y) :=
    ((toDualX.comp precompX).hasFDerivAt.comp (x, y)
      hf'_diff.hasFDerivAt).congr_of_eventuallyEq hgx_eq
  have hDF₂ : HasFDerivAt (fun p ↦ (zeroSumVectorField f p).2) DF₂ (x, y) :=
    (((toDualY.comp precompY).hasFDerivAt.comp (x, y)
      hf'_diff.hasFDerivAt).neg).congr_of_eventuallyEq hgy_eq
  refine ⟨DF₁.prod DF₂, hDF₁.prodMk hDF₂, ?_, ?_, ?_, ?_⟩
  · intro k i
    have hi : (toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
        (EuclideanSpace.single k 1, 0)))).ofLp i =
        ⟪toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
          (EuclideanSpace.single k 1, 0))), EuclideanSpace.single i 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    change (toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
      (EuclideanSpace.single k 1, 0)))).ofLp i = _
    rw [hi]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (precompX (fderiv ℝ (fderiv ℝ f) (x, y) (EuclideanSpace.single k 1, 0))),
      EuclideanSpace.single i 1⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (fderiv ℝ f) (x, y) (EuclideanSpace.single k 1, 0)
      (EuclideanSpace.single i 1, 0) = _
    rw [hessianXX_apply_eq hf, hf.isSymmSndFDerivAt (by norm_num) _ _]
  · intro l i
    have hi : (toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
        (0, EuclideanSpace.single l 1)))).ofLp i =
        ⟪toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
          (0, EuclideanSpace.single l 1))), EuclideanSpace.single i 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    change (toDualX (precompX (fderiv ℝ (fderiv ℝ f) (x, y)
      (0, EuclideanSpace.single l 1)))).ofLp i = _
    rw [hi]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (precompX (fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single l 1))),
      EuclideanSpace.single i 1⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single l 1)
      (EuclideanSpace.single i 1, 0) = _
    rw [hessianXY, Matrix.of_apply, hf.isSymmSndFDerivAt (by norm_num) _ _]
  · intro k j
    have hj : (-(toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
        (EuclideanSpace.single k 1, 0))))).ofLp j =
        -⟪toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
          (EuclideanSpace.single k 1, 0))), EuclideanSpace.single j 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    change (-(toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
      (EuclideanSpace.single k 1, 0))))).ofLp j = _
    rw [hj]
    change -⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (precompY (fderiv ℝ (fderiv ℝ f) (x, y) (EuclideanSpace.single k 1, 0))),
      EuclideanSpace.single j 1⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change -fderiv ℝ (fderiv ℝ f) (x, y) (EuclideanSpace.single k 1, 0)
      (0, EuclideanSpace.single j 1) = _
    simp [hessianXY]
  · intro l j
    have hj : (-(toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
        (0, EuclideanSpace.single l 1))))).ofLp j =
        -⟪toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
          (0, EuclideanSpace.single l 1))), EuclideanSpace.single j 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    change (-(toDualY (precompY (fderiv ℝ (fderiv ℝ f) (x, y)
      (0, EuclideanSpace.single l 1))))).ofLp j = _
    rw [hj]
    change -⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (precompY (fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single l 1))),
      EuclideanSpace.single j 1⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change -fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single l 1)
      (0, EuclideanSpace.single j 1) = _
    rw [hessianYY_apply_eq hf, hf.isSymmSndFDerivAt (by norm_num) _ _]

/-- **Block Negative Semi-Definiteness of Zero-Sum Game Jacobian**:
`zeroSumJacobian f x y` is negative semi-definite if and only if `hessianXX f x y` (`D_{xx}^2 f`)
is negative semi-definite and `hessianYY f x y` (`D_{yy}^2 f`) is positive semi-definite. -/
theorem isQuadNegSemidef_zeroSumJacobian_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsQuadNegSemidef (zeroSumJacobian f x y) ↔
      IsQuadNegSemidef (hessianXX f x y) ∧ IsQuadPosSemidef (hessianYY f x y) :=
  isQuadNegSemidef_zeroSumGameBlockMatrix_iff _ _ _

/-- **Block Negative Definiteness of Zero-Sum Game Jacobian**:
`zeroSumJacobian f x y` is negative definite if and only if `hessianXX f x y` (`D_{xx}^2 f`)
is negative definite and `hessianYY f x y` (`D_{yy}^2 f`) is positive definite. -/
theorem isQuadNegDef_zeroSumJacobian_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsQuadNegDef (zeroSumJacobian f x y) ↔
      IsQuadNegDef (hessianXX f x y) ∧ IsQuadPosDef (hessianYY f x y) :=
  isQuadNegDef_zeroSumGameBlockMatrix_iff _ _ _

/-- **Necessary Second-Order Condition at a Local Nash Equilibrium**:
At any $C^2$ local Nash equilibrium `(x, y)` of `max_x min_y f(x, y)`,
`zeroSumVectorField f (x, y) = 0` and `zeroSumJacobian f x y` is negative semi-definite. -/
theorem IsLocalNashEq.isQuadNegSemidef_zeroSumJacobian {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hnash : IsLocalNashEq f x y) :
    zeroSumVectorField f (x, y) = 0 ∧ IsQuadNegSemidef (zeroSumJacobian f x y) := by
  have hx_cd : ContDiffAt ℝ 2 (fun x' ↦ f (x', y)) x := contDiffAt_slice_left hf
  have hy_cd : ContDiffAt ℝ 2 (fun y' ↦ f (x, y')) y := contDiffAt_slice_right hf
  have hdx0 : fderiv ℝ (fun x' ↦ f (x', y)) x = 0 := hnash.1.fderiv_eq_zero
  have hdy0 : fderiv ℝ (fun y' ↦ f (x, y')) y = 0 := hnash.2.fderiv_eq_zero
  have hv0 : zeroSumVectorField f (x, y) = 0 := by
    ext <;> simp [zeroSumVectorField_def, gradient, hdx0, hdy0]
  have hxx : IsQuadNegSemidef (hessianXX f x y) := fun u ↦ by
    let uE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
    have h1 := TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
      (((hx_cd.of_le one_le_two).eventually (by simp)).mono fun _ h ↦ h.differentiableAt_one)
      hnash.1 uE
    rwa [fderiv_fderiv_eq_dotProduct_mulVec] at h1
  have hyy : IsQuadPosSemidef (hessianYY f x y) := fun w ↦ by
    let wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
    have h1 := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
      (((hy_cd.of_le one_le_two).eventually (by simp)).mono fun _ h ↦ h.differentiableAt_one)
      hnash.2 wE
    rwa [fderiv_fderiv_eq_dotProduct_mulVec] at h1
  exact ⟨hv0, (isQuadNegSemidef_zeroSumJacobian_iff f x y).mpr ⟨hxx, hyy⟩⟩

/-- **Sufficient Second-Order Condition for a Strict Local Nash Equilibrium**:
If `(x, y)` is a $C^2$ stationary point of `zeroSumVectorField f` and `zeroSumJacobian f x y` is
negative definite, then `(x, y)` is a strict local Nash equilibrium (hence a local Nash
equilibrium). -/
theorem isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hv0 : zeroSumVectorField f (x, y) = 0)
    (hneg : IsQuadNegDef (zeroSumJacobian f x y)) :
    IsStrictLocalNashEq f x y := by
  obtain ⟨hxx, hyy⟩ := (isQuadNegDef_zeroSumJacobian_iff f x y).mp hneg
  have hgx0 : ∇ (fun x' ↦ f (x', y)) x = 0 := congrArg Prod.fst hv0
  have hgy0 : ∇ (fun y' ↦ f (x, y')) y = 0 := by
    have h2 : -∇ (fun y' ↦ f (x, y')) y = 0 := congrArg Prod.snd hv0
    exact neg_eq_zero.mp h2
  have hfx0 : fderiv ℝ (fun x' ↦ f (x', y)) x = 0 := by
    simpa [gradient] using hgx0
  have hfy0 : fderiv ℝ (fun y' ↦ f (x, y')) y = 0 := by
    simpa [gradient] using hgy0
  let Px : NonlinearProgram (EuclideanSpace ℝ (Fin m)) Empty Empty :=
    { obj := fun x' ↦ -f (x', y)
      eqCon := Empty.elim
      ineqCon := Empty.elim }
  let Py : NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty Empty :=
    { obj := fun y' ↦ f (x, y')
      eqCon := Empty.elim
      ineqCon := Empty.elim }
  have hkkt_x : Px.IsKKTPoint x Empty.elim Empty.elim := by
    rw [Px.isKKTPoint_iff]
    refine ⟨⟨fun e ↦ e.elim, fun e ↦ e.elim⟩, fun e ↦ e.elim, fun e ↦ e.elim, ?_⟩
    simp [Px, hfx0]
  have hkkt_y : Py.IsKKTPoint y Empty.elim Empty.elim := by
    rw [Py.isKKTPoint_iff]
    refine ⟨⟨fun e ↦ e.elim, fun e ↦ e.elim⟩, fun e ↦ e.elim, fun e ↦ e.elim, ?_⟩
    simp [Py, hfy0]
  have hstrict_x : Px.HasStrictComplementarity x Empty.elim := fun e _ ↦ Empty.elim e
  have hstrict_y : Py.HasStrictComplementarity y Empty.elim := fun e _ ↦ Empty.elim e
  have hssosc_x : Px.HasSSOSC x Empty.elim Empty.elim := by
    rw [Px.hasSSOSC_iff_matrix]
    intro p _ hp
    have hhess : Px.lagrangianHessianMatrix x Empty.elim Empty.elim = -hessianXX f x y := by
      ext i k
      simp only [Px, NonlinearProgram.lagrangianHessianMatrix_def, hessianMatrix_apply,
        NonlinearProgram.lagrangian_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        Matrix.neg_apply, hessianXX]
      have hdiff_fd : DifferentiableAt ℝ (fun y_1 : EuclideanSpace ℝ (Fin m) ↦
          fderiv ℝ (fun z ↦ f (z, y)) y_1) x :=
        ((contDiffAt_slice_left hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      have hfd_neg_eq : (fderiv ℝ fun y_1 : EuclideanSpace ℝ (Fin m) ↦ -f (y_1, y)) =
          fun y_1 ↦ -fderiv ℝ (fun z ↦ f (z, y)) y_1 := funext fun _ ↦ fderiv_neg
      have hneg_fd : HasFDerivAt (fun y_1 : EuclideanSpace ℝ (Fin m) ↦
          -fderiv ℝ (fun z ↦ f (z, y)) y_1)
          (-fderiv ℝ (fun y_1 : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun z ↦ f (z, y)) y_1) x) x :=
        hdiff_fd.hasFDerivAt.neg
      rw [hfd_neg_eq, hneg_fd.fderiv]
      simp
    rw [hhess, Matrix.neg_mulVec, dotProduct_neg, neg_pos]
    exact hxx p hp
  have hssosc_y : Py.HasSSOSC y Empty.elim Empty.elim := by
    rw [Py.hasSSOSC_iff_matrix]
    intro q _ hq
    have hhess : Py.lagrangianHessianMatrix y Empty.elim Empty.elim = hessianYY f x y := by
      ext j l
      simp only [Py, NonlinearProgram.lagrangianHessianMatrix_def, hessianMatrix_apply,
        NonlinearProgram.lagrangian_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        hessianYY]
    rw [hhess]
    exact hyy q hq
  have hx_min := Px.isStrictLocalMinOn_of_ssosc (contDiffAt_slice_left hf).neg
    (fun e ↦ e.elim) (fun e ↦ e.elim) hkkt_x hstrict_x hssosc_x
  have hy_min := Py.isStrictLocalMinOn_of_ssosc (contDiffAt_slice_right hf)
    (fun e ↦ e.elim) (fun e ↦ e.elim) hkkt_y hstrict_y hssosc_y
  have hfx_eq : Px.feasibleSet = Set.univ := by ext; simp [Px]
  have hfy_eq : Py.feasibleSet = Set.univ := by ext; simp [Py]
  rw [hfx_eq] at hx_min
  rw [hfy_eq] at hy_min
  exact ⟨hx_min, hy_min⟩

end SmoothZeroSumGames

/-! ### Section 4: Planar smooth zero-sum game witnesses -/

section SmoothZeroSumWitnesses

/-- Damped bilinear saddle payoff `f(x, y) = -(1/2) x₀^2 + x₀ y₀ + (1/2) y₀^2` on `ℝ^1 × ℝ^1`. -/
noncomputable def dampedBilinearPayoff
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + p.1.ofLp 0 * p.2.ofLp 0 + (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2

/-- Definitional unfolding of `GameTheory.dampedBilinearPayoff`. -/
theorem dampedBilinearPayoff_def
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    dampedBilinearPayoff p =
      -(1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + p.1.ofLp 0 * p.2.ofLp 0 +
        (1 / 2 : ℝ) * (p.2.ofLp 0) ^ 2 := rfl

/-- Pure bilinear payoff `f(x, y) = x₀ y₀` on `ℝ^1 × ℝ^1`. -/
def pureBilinearPayoff
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  p.1.ofLp 0 * p.2.ofLp 0

/-- Definitional unfolding of `GameTheory.pureBilinearPayoff`. -/
theorem pureBilinearPayoff_def
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    pureBilinearPayoff p = p.1.ofLp 0 * p.2.ofLp 0 := rfl

private lemma contDiff_dampedBilinearPayoff : ContDiff ℝ 2 dampedBilinearPayoff := by
  have heq : dampedBilinearPayoff = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      -(1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1) ^ 2 +
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 *
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2 +
        (1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2) ^ 2 := by
    ext p
    simp [dampedBilinearPayoff]
  rw [heq]
  fun_prop

private lemma fderiv_dampedBilinearPayoff
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt dampedBilinearPayoff
      (((-(p.1.ofLp 0) + p.2.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) +
       ((p.1.ofLp 0 + p.2.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) p := by
  let L₁ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  have h₁ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1.ofLp 0)
      L₁ p := L₁.hasFDerivAt
  have h₂ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0)
      L₂ p := L₂.hasFDerivAt
  have hcomb := (((h₁.pow 2).const_mul (-(1 / 2 : ℝ))).add (h₁.mul h₂)).add
    ((h₂.pow 2).const_mul (1 / 2 : ℝ))
  refine hcomb.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [L₁, L₂, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma hessianXX_dampedBilinearPayoff :
    hessianXX dampedBilinearPayoff 0 0 = -1 := by
  ext i k
  fin_cases i
  fin_cases k
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfn : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ dampedBilinearPayoff (x', 0)) =
      fun x' ↦ -(1 / 2 : ℝ) * (e₀ x') ^ 2 := by
    ext x'
    simp [dampedBilinearPayoff, e₀]
  have hfd_fn : fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ dampedBilinearPayoff (x', 0)) =
      fun x' ↦ -(e₀ x' • e₀) := by
    ext x' u
    rw [hfn]
    have hd : HasFDerivAt (fun x'' : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 2 : ℝ) * (e₀ x'') ^ 2)
        (-(e₀ x' • e₀)) x' := by
      have hsq := ((e₀.hasFDerivAt (x := x')).pow 2).const_mul (-(1 / 2 : ℝ))
      exact hsq.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
    rw [hd.fderiv]
  change hessianMatrix (fun x' ↦ dampedBilinearPayoff (x', 0)) 0 0 0 = -1
  rw [hessianMatrix_apply, hfd_fn]
  have hd2 : HasFDerivAt (fun x' ↦ -(e₀ x' • e₀))
      (-(e₀ (0 : EuclideanSpace ℝ (Fin 1)) • 0 + e₀.smulRight e₀)) 0 :=
    ((e₀.hasFDerivAt (x := 0)).smul
      (hasFDerivAt_const e₀ (0 : EuclideanSpace ℝ (Fin 1)))).neg
  rw [hd2.fderiv]
  simp [e₀]

private lemma hessianYY_dampedBilinearPayoff :
    hessianYY dampedBilinearPayoff 0 0 = 1 := by
  ext j l
  fin_cases j
  fin_cases l
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfn : (fun y' : EuclideanSpace ℝ (Fin 1) ↦ dampedBilinearPayoff (0, y')) =
      fun y' ↦ (1 / 2 : ℝ) * (e₀ y') ^ 2 := by
    ext y'
    simp [dampedBilinearPayoff, e₀]
  have hfd_fn : fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ dampedBilinearPayoff (0, y')) =
      fun y' ↦ e₀ y' • e₀ := by
    ext y' w
    rw [hfn]
    have hd : HasFDerivAt (fun y'' : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (e₀ y'') ^ 2)
        (e₀ y' • e₀) y' := by
      have hsq := ((e₀.hasFDerivAt (x := y')).pow 2).const_mul (1 / 2 : ℝ)
      exact hsq.congr_fderiv (ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul]; ring)
    rw [hd.fderiv]
  change hessianMatrix (fun y' ↦ dampedBilinearPayoff (0, y')) 0 0 0 = 1
  rw [hessianMatrix_apply, hfd_fn]
  have hd2 : HasFDerivAt (fun y' ↦ e₀ y' • e₀)
      (e₀ (0 : EuclideanSpace ℝ (Fin 1)) • 0 + e₀.smulRight e₀) 0 :=
    (e₀.hasFDerivAt (x := 0)).smul (hasFDerivAt_const e₀ (0 : EuclideanSpace ℝ (Fin 1)))
  rw [hd2.fderiv]
  simp [e₀]

/-- The origin `(0, 0)` is a stationary point of `dampedBilinearPayoff` with negative-definite
`zeroSumJacobian` (`hessianXX = -I`, `hessianYY = I`) and is therefore a strict local Nash
equilibrium whose Jacobian complexified eigenvalues `{-1 + i, -1 - i}` have strictly negative
real part `-1`. -/
theorem isStrictLocalNashEq_dampedBilinearPayoff :
    IsStrictLocalNashEq dampedBilinearPayoff 0 0 ∧
      IsQuadNegDef (zeroSumJacobian dampedBilinearPayoff 0 0) ∧
      ∀ μ ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (zeroSumJacobian dampedBilinearPayoff 0 0)), μ.re < 0 := by
  have hC2 : ContDiffAt ℝ 2 dampedBilinearPayoff (0, 0) :=
    contDiff_dampedBilinearPayoff.contDiffAt
  have hfd0 : fderiv ℝ dampedBilinearPayoff (0, 0) = 0 := by
    have h := (fderiv_dampedBilinearPayoff (0, 0)).fderiv
    simpa using h
  have hdiff0 : DifferentiableAt ℝ dampedBilinearPayoff (0, 0) :=
    contDiff_dampedBilinearPayoff.differentiable (by norm_num) (0, 0)
  have hv0 : zeroSumVectorField dampedBilinearPayoff (0, 0) = 0 := by
    refine Prod.ext ?_ ?_
    · change ∇ (fun x' ↦ dampedBilinearPayoff (x', 0)) 0 = 0
      have hzero : fderiv ℝ (fun x' ↦ dampedBilinearPayoff (x', 0)) 0 = 0 := by
        ext u
        rw [fderiv_slice_left_apply hdiff0, hfd0]
        rfl
      rw [gradient, hzero, map_zero]
    · change -∇ (fun y' ↦ dampedBilinearPayoff (0, y')) 0 = 0
      have hzero : fderiv ℝ (fun y' ↦ dampedBilinearPayoff (0, y')) 0 = 0 := by
        ext w
        rw [fderiv_slice_right_apply hdiff0, hfd0]
        rfl
      rw [gradient, hzero, map_zero, neg_zero]
  have hneg : IsQuadNegDef (zeroSumJacobian dampedBilinearPayoff 0 0) := by
    rw [isQuadNegDef_zeroSumJacobian_iff, hessianXX_dampedBilinearPayoff,
      hessianYY_dampedBilinearPayoff]
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      have hdot : v ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) = -(v 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec]
        ring
      rw [hdot, neg_lt_zero]
      exact sq_pos_of_ne_zero hv0'
    · have hw0' : w 0 ≠ 0 := fun h0 ↦ hw (funext fun j ↦ by fin_cases j; exact h0)
      have hdot : w ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w) = (w 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec]
        ring
      rw [hdot]
      exact sq_pos_of_ne_zero hw0'
  have hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (zeroSumJacobian dampedBilinearPayoff 0 0)), μ.re < 0 := by
    let e : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      (zeroSumJacobian dampedBilinearPayoff 0 0).submatrix e.symm e.symm
    have hM₂_neg : IsQuadNegDef M₂ := fun v hv ↦ by
      have hv' : v ∘ e ≠ 0 := fun h0 ↦ hv (funext fun k ↦ by
        simpa [e] using congrFun h0 (e.symm k))
      have hquad := hneg.neg hv'
      have hdot : (v ∘ e) ⬝ᵥ (zeroSumJacobian dampedBilinearPayoff 0 0 *ᵥ (v ∘ e)) =
          v ⬝ᵥ (M₂ *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, M₂, Matrix.submatrix_apply, Function.comp_apply]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1; simp
      rwa [hdot] at hquad
    intro μ hμ
    have hμ' : μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' M₂) := by
      rwa [Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv]
    exact re_mem_complexifiedSpectrum_neg_of_isQuadNegDef hM₂_neg hμ'
  exact ⟨isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef hC2 hv0 hneg,
    hneg, hspec⟩

private lemma contDiff_pureBilinearPayoff : ContDiff ℝ 2 pureBilinearPayoff := by
  have heq : pureBilinearPayoff = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2 := by
    ext p
    simp [pureBilinearPayoff]
  rw [heq]
  fun_prop

private lemma hessianXY_pureBilinearPayoff :
    hessianXY pureBilinearPayoff 0 0 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  let L₁ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  have hfd : fderiv ℝ pureBilinearPayoff = fun p ↦ L₂ p • L₁ + L₁ p • L₂ := by
    funext p
    have hp : HasFDerivAt pureBilinearPayoff (L₂ p • L₁ + L₁ p • L₂) p := by
      have hmul := (L₁.hasFDerivAt (x := p)).mul (L₂.hasFDerivAt (x := p))
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [L₁, L₂, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    exact hp.fderiv
  rw [hessianXY_apply, hfd]
  have hd2 : HasFDerivAt (fun p ↦ L₂ p • L₁ + L₁ p • L₂)
      ((L₂ (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) • 0 + L₂.smulRight L₁) +
       (L₁ (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) • 0 + L₁.smulRight L₂))
      (0, 0) :=
    ((L₂.hasFDerivAt (x := (0, 0))).smul (hasFDerivAt_const L₁ (0, 0))).add
      ((L₁.hasFDerivAt (x := (0, 0))).smul (hasFDerivAt_const L₂ (0, 0)))
  rw [hd2.fderiv]
  simp [L₁, L₂]

/-- The origin `(0, 0)` is a local Nash equilibrium of `pureBilinearPayoff` whose Jacobian
`V'(0, 0) = [[0, 1], [-1, 0]]` is quadratic negative semi-definite yet has purely imaginary
eigenvalues `±i` (`Re(±i) = 0`), showing that quadratic negative semi-definiteness alone does not
imply left-half-plane eigenvalues. -/
theorem isLocalNashEq_pureBilinearPayoff :
    IsLocalNashEq pureBilinearPayoff 0 0 ∧
      IsQuadNegSemidef (zeroSumJacobian pureBilinearPayoff 0 0) ∧
      Complex.I ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (zeroSumJacobian pureBilinearPayoff 0 0)) ∧
      (-Complex.I) ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (zeroSumJacobian pureBilinearPayoff 0 0)) := by
  have hnash : IsLocalNashEq pureBilinearPayoff 0 0 := by
    rw [isLocalNashEq_iff]
    exact ⟨Filter.Eventually.of_forall fun x' ↦ by simp [pureBilinearPayoff],
      Filter.Eventually.of_forall fun y' ↦ by simp [pureBilinearPayoff]⟩
  have hnsd : IsQuadNegSemidef (zeroSumJacobian pureBilinearPayoff 0 0) :=
    (hnash.isQuadNegSemidef_zeroSumJacobian contDiff_pureBilinearPayoff.contDiffAt).2
  have hxx : hessianXX pureBilinearPayoff 0 0 = 0 := by
    ext i k
    have h0 : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ pureBilinearPayoff (x', 0)) = fun _ ↦ 0 := by
      ext x'; simp [pureBilinearPayoff]
    simp [hessianXX_def, hessianMatrix_apply, h0]
  have hyy : hessianYY pureBilinearPayoff 0 0 = 0 := by
    ext j l
    have h0 : (fun y' : EuclideanSpace ℝ (Fin 1) ↦ pureBilinearPayoff (0, y')) = fun _ ↦ 0 := by
      ext y'; simp [pureBilinearPayoff]
    simp [hessianYY_def, hessianMatrix_apply, h0]
  let e : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    (zeroSumJacobian pureBilinearPayoff 0 0).submatrix e.symm e.symm
  have hM00 : M₂ 0 0 = 0 := by
    change zeroSumJacobian pureBilinearPayoff 0 0 (Sum.inl 0) (Sum.inl 0) = 0
    simp [zeroSumJacobian_def, hxx]
  have hM01 : M₂ 0 1 = 1 := by
    change zeroSumJacobian pureBilinearPayoff 0 0 (Sum.inl 0) (Sum.inr 0) = 1
    simp [zeroSumJacobian_def, hessianXY_pureBilinearPayoff]
  have hM10 : M₂ 1 0 = -1 := by
    change zeroSumJacobian pureBilinearPayoff 0 0 (Sum.inr 0) (Sum.inl 0) = -1
    simp [zeroSumJacobian_def, hessianXY_pureBilinearPayoff]
  have hM11 : M₂ 1 1 = 0 := by
    change zeroSumJacobian pureBilinearPayoff 0 0 (Sum.inr 0) (Sum.inr 0) = 0
    simp [zeroSumJacobian_def, hyy]
  have htr : M₂.trace = 0 := by simp [Matrix.trace_fin_two, hM00, hM11]
  have hdet : M₂.det = 1 := by simp [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
  have hmem : ∀ μ : ℂ, μ ^ 2 + 1 = 0 →
      μ ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (zeroSumJacobian pureBilinearPayoff 0 0)) := by
    intro μ hμ2
    have hM₂_mem : μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' M₂) := by
      rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Matrix.charpoly_fin_two,
        htr, hdet]
      simpa using hμ2
    rwa [Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv] at hM₂_mem
  refine ⟨hnash, hnsd, hmem Complex.I (by simp [Complex.I_sq]),
    hmem (-Complex.I) (by simp [Complex.I_sq])⟩

end SmoothZeroSumWitnesses

end GameTheory
