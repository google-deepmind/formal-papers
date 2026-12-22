module

public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Basis

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Uniform Mesh, Global $C^1$ Septic Hermite Spline, and Dirichlet Reduction

Uniform mesh partitions, global degree-of-freedom indexing in `Fin (6 * N + 2)`, element-local
pullback evaluations, global $C^1$-conforming piecewise septic Hermite splines on `[x_l, x_r]`,
and homogeneous Dirichlet boundary reduction to `Fin (6 * N)`.

## Main definitions

* `PaperLib.NumericalAnalysis.HermiteCollocation.meshStep`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.meshNode`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemCell`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.localCoord`: uniform partition geometry and local
  affine pullback coordinates.
* `PaperLib.NumericalAnalysis.HermiteCollocation.elemDofIndex`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemLocalVec`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemLocalVecLM`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemEval`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemEvalDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemEvalSecondDeriv`: global-to-local
  degree-of-freedom indexing and element-level function and derivative evaluations.
* `PaperLib.NumericalAnalysis.HermiteCollocation.elemIdx`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicSpline`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicSplineDeriv`: clamped active-element
  selector and global $C^1$ piecewise septic Hermite spline and derivative.
* `PaperLib.NumericalAnalysis.HermiteCollocation.dirichletToFull`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.fullToDirichlet`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.padDirichletDofs`: homogeneous Dirichlet reduced
  index embeddings and zero-padding linear operator
  `(Fin (6 * N) → ℝ) →ₗ[ℝ] (Fin (6 * N + 2) → ℝ)`.

## Main results

* `PaperLib.NumericalAnalysis.HermiteCollocation.elemEval_interface`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.elemEvalDeriv_interface`: shared $C^1$ value and
  first-derivative matching across interior mesh vertices.
* `PaperLib.NumericalAnalysis.HermiteCollocation.septicSpline_eqOn_elemCell`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicSplineDeriv_eqOn_elemCell`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.continuousOn_septicSpline`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.continuousOn_septicSplineDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.hasDerivAt_septicSpline_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicSpline_dirichlet_iff`: cellwise agreement,
  global $C^1$ regularity on `[x_l, x_r]`, interior pointwise differentiability across mesh
  interfaces, and Dirichlet boundary characterization.
* `PaperLib.NumericalAnalysis.HermiteCollocation.dirichletToFull_injective`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.padDirichletDofs_injective`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.exists_padDirichletDofs_eq`: injectivity of the
  reduced Dirichlet embeddings and exact characterization of the range of `padDirichletDofs`.

## References

* Bernard Bialecki, Graeme Fairweather, and Karin R. Bennett, *Fast direct solvers for piecewise
  Hermite bicubic orthogonal spline collocation equations*, SIAM J. Numer. Anal. **29** (1992),
  `doi:10.1137/0729010`.
* Jim Douglas and Todd Dupont, *Collocation Methods for Parabolic Equations in a Single Space
  Variable*, Lecture Notes in Mathematics **385**, Springer, 1974, `doi:10.1007/bfb0057337`.
* Larry L. Schumaker, *Spline Functions: Basic Theory*, Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511618994`.
* Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, *A Robust Septic Hermite Collocation
  technique for Dirichlet Boundary Condition Heat Conduction Equation*, arXiv:2312.05042 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Polynomial

namespace PaperLib.NumericalAnalysis.HermiteCollocation

/-! ### Uniform Mesh Geometry and Local Pullback Coordinates -/

/-- Uniform subinterval length `(x_r - x_l) / N` on `[x_l, x_r]` with `N` elements. -/
def meshStep (x_l x_r : ℝ) (N : ℕ) : ℝ :=
  (x_r - x_l) / (N : ℝ)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.meshStep`. -/
theorem meshStep_def (x_l x_r : ℝ) (N : ℕ) :
    meshStep x_l x_r N = (x_r - x_l) / (N : ℝ) := by
  rfl

/-- When `x_l < x_r` and `0 < N`, the uniform mesh step `meshStep x_l x_r N` is strictly
positive. -/
theorem meshStep_pos {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N) :
    0 < meshStep x_l x_r N := by
  exact div_pos (sub_pos.mpr hxr) (Nat.cast_pos.mpr hN)

/-- When `x_l ≠ x_r` and `0 < N`, the uniform mesh step `meshStep x_l x_r N` is nonzero. -/
theorem meshStep_ne_zero {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (hN : 0 < N) :
    meshStep x_l x_r N ≠ 0 := by
  exact div_ne_zero (sub_ne_zero.mpr hxr.symm) (Nat.cast_ne_zero.mpr hN.ne')

/-- Uniform mesh vertex `x_j = x_l + j * meshStep x_l x_r N` on `[x_l, x_r]`. -/
def meshNode (x_l x_r : ℝ) (N j : ℕ) : ℝ :=
  x_l + (j : ℝ) * meshStep x_l x_r N

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.meshNode`. -/
theorem meshNode_def (x_l x_r : ℝ) (N j : ℕ) :
    meshNode x_l x_r N j = x_l + (j : ℝ) * meshStep x_l x_r N := by
  rfl

@[simp, grind =]
theorem meshNode_zero (x_l x_r : ℝ) (N : ℕ) : meshNode x_l x_r N 0 = x_l := by
  simp [meshNode]

/-- For `0 < N`, the right-most mesh vertex `meshNode x_l x_r N N` equals `x_r`. -/
theorem meshNode_last (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) : meshNode x_l x_r N N = x_r := by
  rw [meshNode_def, meshStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  ring

/-- Stepwise recurrence `meshNode x_l x_r N (j + 1) = meshNode x_l x_r N j + meshStep x_l x_r N`. -/
theorem meshNode_succ (x_l x_r : ℝ) (N j : ℕ) :
    meshNode x_l x_r N (j + 1) = meshNode x_l x_r N j + meshStep x_l x_r N := by
  simp only [meshNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- When `x_l ≤ x_r`, `j ↦ meshNode x_l x_r N j` is monotone on `ℕ`. -/
theorem meshNode_mono {x_l x_r : ℝ} (hxr : x_l ≤ x_r) (N : ℕ) :
    Monotone (meshNode x_l x_r N) := by
  intro i j hij
  rw [meshNode_def, meshNode_def]
  have hh : 0 ≤ meshStep x_l x_r N :=
    div_nonneg (sub_nonneg.mpr hxr) (Nat.cast_nonneg N)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) x_l

/-- When `x_l < x_r` and `0 < N`, the mesh vertices indexed by `Fin (N + 1)` are strictly
increasing. -/
theorem meshNode_strictMono {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N) :
    StrictMono (fun j : Fin (N + 1) ↦ meshNode x_l x_r N j.val) := by
  intro i j hij
  dsimp only
  rw [meshNode_def, meshNode_def]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (meshStep_pos hxr hN)) x_l

/-- Closed subinterval `[x_k, x_{k + 1}]` corresponding to element `k : Fin N`. -/
def elemCell (x_l x_r : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Icc (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1))

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.elemCell`. -/
theorem elemCell_def (x_l x_r : ℝ) (N : ℕ) (k : Fin N) :
    elemCell x_l x_r N k =
      Set.Icc (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1)) := by
  rfl

@[grind =]
theorem mem_elemCell_iff (x_l x_r : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    x ∈ elemCell x_l x_r N k ↔
      meshNode x_l x_r N k.val ≤ x ∧ x ≤ meshNode x_l x_r N (k.val + 1) := by
  exact Iff.rfl

/-- Element-local reference coordinate `(x - x_k) / h` mapping `[x_k, x_{k + 1}]` onto `[0, 1]`. -/
def localCoord (x_l x_r : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) : ℝ :=
  (x - meshNode x_l x_r N k.val) / meshStep x_l x_r N

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.localCoord`. -/
theorem localCoord_def (x_l x_r : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    localCoord x_l x_r N k x = (x - meshNode x_l x_r N k.val) / meshStep x_l x_r N := by
  rfl

/-- At the left endpoint `x_k` of element `k`, the local coordinate equals `0`. -/
@[simp, grind =]
theorem localCoord_left (x_l x_r : ℝ) (N : ℕ) (k : Fin N) :
    localCoord x_l x_r N k (meshNode x_l x_r N k.val) = 0 := by
  simp [localCoord]

/-- At the right endpoint `x_{k + 1}` of element `k`, the local coordinate equals `1` whenever
`x_l ≠ x_r`. -/
theorem localCoord_right {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (k : Fin N) :
    localCoord x_l x_r N k (meshNode x_l x_r N (k.val + 1)) = 1 := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [localCoord_def, meshNode_succ, add_sub_cancel_left,
    div_self (meshStep_ne_zero hxr hN)]

/-- For `x_l < x_r`, `localCoord x_l x_r N k x ∈ [0, 1]` if and only if `x ∈ elemCell x_l x_r N k`.
-/
theorem localCoord_mem_Icc_iff {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) (x : ℝ) :
    localCoord x_l x_r N k x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ elemCell x_l x_r N k := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  rw [localCoord_def, Set.mem_Icc, mem_elemCell_iff, div_nonneg_iff, div_le_one hh,
    meshNode_succ]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨by linarith, hh.le⟩, by linarith⟩

/-- For `x_l < x_r`, `localCoord x_l x_r N k x ∈ (0, 1)` if and only if
`x ∈ (x_k, x_{k + 1})`. -/
theorem localCoord_mem_Ioo_iff {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) (x : ℝ) :
    localCoord x_l x_r N k x ∈ Set.Ioo (0 : ℝ) 1 ↔
      x ∈ Set.Ioo (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1)) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  rw [localCoord_def, Set.mem_Ioo, Set.mem_Ioo, div_pos_iff_of_pos_right hh,
    div_lt_one hh, meshNode_succ]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Global Degree-of-Freedom Indexing and Element Evaluations -/

/-- Global degree-of-freedom index `6 * k + m` in `Fin (6 * N + 2)` for local basis index
`m : Fin 8` on element `k : Fin N`. -/
def elemDofIndex {N : ℕ} (k : Fin N) (m : Fin 8) : Fin (6 * N + 2) :=
  ⟨6 * k.val + m.val, by omega⟩

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.elemDofIndex`. -/
theorem elemDofIndex_def {N : ℕ} (k : Fin N) (m : Fin 8) :
    elemDofIndex k m = ⟨6 * k.val + m.val, by omega⟩ := by
  rfl

@[simp, grind =]
theorem elemDofIndex_val {N : ℕ} (k : Fin N) (m : Fin 8) :
    (elemDofIndex k m).val = 6 * k.val + m.val := by
  rfl

/-- Interface sharing of the value degree of freedom between element `k` (`m = 6`) and element
`k + 1` (`m = 0`). -/
theorem elemDofIndex_six {N : ℕ} (k : Fin N) (hk : k.val + 1 < N) :
    elemDofIndex k 6 = elemDofIndex ⟨k.val + 1, hk⟩ 0 := by
  ext
  simp
  omega

/-- Interface sharing of the first-derivative degree of freedom between element `k` (`m = 7`) and
element `k + 1` (`m = 1`). -/
theorem elemDofIndex_seven {N : ℕ} (k : Fin N) (hk : k.val + 1 < N) :
    elemDofIndex k 7 = elemDofIndex ⟨k.val + 1, hk⟩ 1 := by
  ext
  simp
  omega

/-- Left domain-boundary value index `elemDofIndex ⟨0, hN⟩ 0 = 0`. -/
@[simp, grind =]
theorem elemDofIndex_zero_zero {N : ℕ} (hN : 0 < N) :
    elemDofIndex ⟨0, hN⟩ 0 = 0 := by
  ext
  simp

/-- Right domain-boundary value index `elemDofIndex ⟨N - 1, _⟩ 6 = ⟨6 * N, _⟩`. -/
@[simp, grind =]
theorem elemDofIndex_last_six {N : ℕ} (hN : 0 < N) :
    elemDofIndex ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ 6 = ⟨6 * N, by omega⟩ := by
  ext
  simp
  omega

/-- Extraction of the eight element-local septic Hermite coefficients on element `k : Fin N` from a
global coefficient vector `a : Fin (6 * N + 2) → ℝ`. -/
def elemLocalVec {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) : Fin 8 → ℝ :=
  fun m ↦ a (elemDofIndex k m)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.elemLocalVec`. -/
theorem elemLocalVec_def {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    elemLocalVec a k = fun m ↦ a (elemDofIndex k m) := by
  rfl

@[grind =]
theorem elemLocalVec_apply {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (m : Fin 8) :
    elemLocalVec a k m = a (elemDofIndex k m) := by
  rfl

/-- Bundled `ℝ`-linear map extracting the eight local septic Hermite coefficients on element `k`. -/
def elemLocalVecLM {N : ℕ} (k : Fin N) : (Fin (6 * N + 2) → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun a := elemLocalVec a k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem elemLocalVecLM_apply {N : ℕ} (k : Fin N) (a : Fin (6 * N + 2) → ℝ) :
    elemLocalVecLM k a = elemLocalVec a k := by
  rfl

/-- Element-level septic Hermite polynomial pullback evaluation on element `k : Fin N`. -/
def elemEval (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  ∑ m : Fin 8, elemLocalVec a k m *
    (septicBasis (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.elemEval`. -/
theorem elemEval_def (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) :
    elemEval x_l x_r a k x =
      ∑ m : Fin 8, elemLocalVec a k m *
        (septicBasis (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x) := by
  rfl

/-- Element-level first spatial derivative evaluation on element `k : Fin N`. -/
def elemEvalDeriv (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  (∑ m : Fin 8, elemLocalVec a k m *
    (septicBasisDeriv (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x)) /
    meshStep x_l x_r N

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.elemEvalDeriv`. -/
theorem elemEvalDeriv_def (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) :
    elemEvalDeriv x_l x_r a k x =
      (∑ m : Fin 8, elemLocalVec a k m *
        (septicBasisDeriv (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x)) /
        meshStep x_l x_r N := by
  rfl

/-- Element-level second spatial derivative evaluation on element `k : Fin N`. -/
def elemEvalSecondDeriv (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  (∑ m : Fin 8, elemLocalVec a k m *
    (septicBasisSecondDeriv (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x)) /
    (meshStep x_l x_r N) ^ 2

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.elemEvalSecondDeriv`. -/
theorem elemEvalSecondDeriv_def (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N)
    (x : ℝ) :
    elemEvalSecondDeriv x_l x_r a k x =
      (∑ m : Fin 8, elemLocalVec a k m *
        (septicBasisSecondDeriv (meshStep x_l x_r N) m).eval (localCoord x_l x_r N k x)) /
        (meshStep x_l x_r N) ^ 2 := by
  rfl

/-- Pointwise differentiability of `elemEval x_l x_r a k` with derivative
`elemEvalDeriv x_l x_r a k x`. -/
theorem hasDerivAt_elemEval (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) :
    HasDerivAt (elemEval x_l x_r a k) (elemEvalDeriv x_l x_r a k x) x := by
  exact hasDerivAt_sum_septicBasis_pullback (meshNode x_l x_r N k.val) (meshStep x_l x_r N)
    (elemLocalVec a k) x

/-- Pointwise `deriv` formula for `elemEval x_l x_r a k`. -/
theorem deriv_elemEval (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) :
    deriv (elemEval x_l x_r a k) x = elemEvalDeriv x_l x_r a k x :=
  (hasDerivAt_elemEval x_l x_r a k x).deriv

/-- Pointwise differentiability of `elemEvalDeriv x_l x_r a k` with derivative
`elemEvalSecondDeriv x_l x_r a k x`. -/
theorem hasDerivAt_elemEvalDeriv (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N)
    (x : ℝ) :
    HasDerivAt (elemEvalDeriv x_l x_r a k) (elemEvalSecondDeriv x_l x_r a k x) x := by
  have hfun : elemEvalDeriv x_l x_r a k = deriv (elemEval x_l x_r a k) :=
    funext fun t ↦ (deriv_elemEval x_l x_r a k t).symm
  rw [hfun]
  exact hasDerivAt_deriv_sum_septicBasis_pullback (meshNode x_l x_r N k.val) (meshStep x_l x_r N)
    (elemLocalVec a k) x

/-- Pointwise `deriv` formula for `elemEvalDeriv x_l x_r a k`. -/
theorem deriv_elemEvalDeriv (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) (x : ℝ) :
    deriv (elemEvalDeriv x_l x_r a k) x = elemEvalSecondDeriv x_l x_r a k x :=
  (hasDerivAt_elemEvalDeriv x_l x_r a k x).deriv

/-- Continuity of `elemEval x_l x_r a k` on `ℝ`. -/
theorem continuous_elemEval (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    Continuous (elemEval x_l x_r a k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_elemEval x_l x_r a k x).continuousAt

/-- Continuity of `elemEvalDeriv x_l x_r a k` on `ℝ`. -/
theorem continuous_elemEvalDeriv (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    Continuous (elemEvalDeriv x_l x_r a k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_elemEvalDeriv x_l x_r a k x).continuousAt

/-- Left-endpoint evaluation `elemEval x_l x_r a k x_k = a (elemDofIndex k 0)`. -/
@[simp, grind =]
theorem elemEval_left (x_l x_r : ℝ) {N : ℕ} (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    elemEval x_l x_r a k (meshNode x_l x_r N k.val) = a (elemDofIndex k 0) := by
  simp [elemEval, elemLocalVec_apply]

/-- Right-endpoint evaluation `elemEval x_l x_r a k x_{k + 1} = a (elemDofIndex k 6)` when
`x_l ≠ x_r`. -/
theorem elemEval_right {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) :
    elemEval x_l x_r a k (meshNode x_l x_r N (k.val + 1)) = a (elemDofIndex k 6) := by
  rw [elemEval_def, localCoord_right hxr]
  simp [elemLocalVec_apply]

/-- Left-endpoint derivative evaluation `elemEvalDeriv x_l x_r a k x_k = a (elemDofIndex k 1)`
when `x_l ≠ x_r`. -/
theorem elemEvalDeriv_left {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) :
    elemEvalDeriv x_l x_r a k (meshNode x_l x_r N k.val) = a (elemDofIndex k 1) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [← deriv_elemEval]
  exact deriv_sum_septicBasis_pullback_left (meshStep_ne_zero hxr hN) (elemLocalVec a k)

/-- Right-endpoint derivative evaluation
`elemEvalDeriv x_l x_r a k x_{k + 1} = a (elemDofIndex k 7)` when `x_l ≠ x_r`. -/
theorem elemEvalDeriv_right {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) :
    elemEvalDeriv x_l x_r a k (meshNode x_l x_r N (k.val + 1)) = a (elemDofIndex k 7) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hh : meshStep x_l x_r N ≠ 0 := meshStep_ne_zero hxr hN
  rw [elemEvalDeriv_def, localCoord_right hxr]
  simp [← derivative_septicBasis, mul_div_cancel_right₀ _ hh, elemLocalVec_apply]

/-- Interface value matching: at an interior mesh vertex `x_{k + 1}`, element `k` and element
`k + 1` agree in value when `x_l ≠ x_r`. -/
theorem elemEval_interface {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (hk : k.val + 1 < N) :
    elemEval x_l x_r a k (meshNode x_l x_r N (k.val + 1)) =
      elemEval x_l x_r a ⟨k.val + 1, hk⟩ (meshNode x_l x_r N (k.val + 1)) := by
  rw [elemEval_right hxr, elemEval_left, elemDofIndex_six k hk]

/-- Interface first-derivative matching: at an interior mesh vertex `x_{k + 1}`, element `k` and
element `k + 1` agree in first derivative when `x_l ≠ x_r`. -/
theorem elemEvalDeriv_interface {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) (hk : k.val + 1 < N) :
    elemEvalDeriv x_l x_r a k (meshNode x_l x_r N (k.val + 1)) =
      elemEvalDeriv x_l x_r a ⟨k.val + 1, hk⟩ (meshNode x_l x_r N (k.val + 1)) := by
  rw [elemEvalDeriv_right hxr, elemEvalDeriv_left hxr, elemDofIndex_seven k hk]

/-! ### Global $C^1$ Piecewise Septic Hermite Spline -/

/-- Active element selector `min (N - 1) ⌊(x - x_l) / h⌋₊` in `Fin N` for `0 < N`. -/
def elemIdx (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨min (N - 1) (Nat.floor ((x - x_l) / meshStep x_l x_r N)),
    Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.elemIdx`. -/
theorem elemIdx_def (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    elemIdx x_l x_r hN x =
      ⟨min (N - 1) (Nat.floor ((x - x_l) / meshStep x_l x_r N)),
        Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩ := by
  rfl

@[simp, grind =]
theorem elemIdx_val (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (elemIdx x_l x_r hN x).val = min (N - 1) (Nat.floor ((x - x_l) / meshStep x_l x_r N)) := by
  rfl

private lemma elemIdx_eq_of_mem_Ico {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (k : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ico (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1))) :
    elemIdx x_l x_r hN x = k := by
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  have hlt1 : (x - x_l) / meshStep x_l x_r N < (k.val : ℝ) + 1 := by
    rw [div_lt_iff₀ hh]
    have hx2 := hx.2
    rw [meshNode_def, Nat.cast_add, Nat.cast_one] at hx2
    linarith
  have hge : (k.val : ℝ) ≤ (x - x_l) / meshStep x_l x_r N := by
    rw [le_div_iff₀ hh]
    have hx1 := hx.1
    rw [meshNode_def] at hx1
    linarith
  have hfl : Nat.floor ((x - x_l) / meshStep x_l x_r N) = k.val :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k.val) hge)).mpr ⟨hge, hlt1⟩
  ext
  rw [elemIdx_val, hfl, min_eq_right (Nat.le_sub_one_of_lt k.isLt)]

private lemma elemIdx_eq_last_of_ge_right {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x_r ≤ x) :
    elemIdx x_l x_r hN x = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  have hge : (N : ℝ) ≤ (x - x_l) / meshStep x_l x_r N := by
    rw [le_div_iff₀ hh, meshStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    linarith
  have hfl : N ≤ Nat.floor ((x - x_l) / meshStep x_l x_r N) := Nat.le_floor hge
  ext
  simp only [elemIdx_val]
  exact min_eq_left (by omega)

/-- Global $C^1$ piecewise septic Hermite spline on `[x_l, x_r]` evaluated via `elemIdx`. -/
def septicSpline (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (a : Fin (6 * N + 2) → ℝ) (x : ℝ) : ℝ :=
  elemEval x_l x_r a (elemIdx x_l x_r hN x) x

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.septicSpline`. -/
theorem septicSpline_def (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (a : Fin (6 * N + 2) → ℝ) (x : ℝ) :
    septicSpline x_l x_r hN a x = elemEval x_l x_r a (elemIdx x_l x_r hN x) x := by
  rfl

/-- Global first spatial derivative of `septicSpline` on `[x_l, x_r]`. -/
def septicSplineDeriv (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (a : Fin (6 * N + 2) → ℝ) (x : ℝ) : ℝ :=
  elemEvalDeriv x_l x_r a (elemIdx x_l x_r hN x) x

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.septicSplineDeriv`. -/
theorem septicSplineDeriv_def (x_l x_r : ℝ) {N : ℕ} (hN : 0 < N) (a : Fin (6 * N + 2) → ℝ)
    (x : ℝ) :
    septicSplineDeriv x_l x_r hN a x = elemEvalDeriv x_l x_r a (elemIdx x_l x_r hN x) x := by
  rfl

/-- On every element cell `elemCell x_l x_r N k` (`x_l < x_r`), `septicSpline` agrees identically
with the local polynomial pullback `elemEval x_l x_r a k`. -/
theorem septicSpline_eqOn_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    Set.EqOn (septicSpline x_l x_r hN a) (elemEval x_l x_r a k) (elemCell x_l x_r N k) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · by_cases hk : k.val + 1 < N
    · have hnext : meshNode x_l x_r N (k.val + 1) ∈
          Set.Ico (meshNode x_l x_r N (k.val + 1)) (meshNode x_l x_r N (k.val + 1 + 1)) := by
        refine ⟨le_rfl, ?_⟩
        rw [meshNode_succ x_l x_r N (k.val + 1)]
        linarith [meshStep_pos hxr hN]
      have hidx : elemIdx x_l x_r hN (meshNode x_l x_r N (k.val + 1)) = ⟨k.val + 1, hk⟩ :=
        elemIdx_eq_of_mem_Ico hxr hN ⟨k.val + 1, hk⟩ hnext
      rw [septicSpline_def, hidx, ← elemEval_interface hxr.ne a k hk]
    · have hkN : k.val + 1 = N := by omega
      have hlast : k = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by ext; simp; omega
      have hnode : meshNode x_l x_r N (k.val + 1) = x_r := by
        rw [hkN, meshNode_last x_l x_r hN]
      rw [septicSpline_def, elemIdx_eq_last_of_ge_right hxr hN hnode.symm.le, ← hlast]
  · rw [septicSpline_def, elemIdx_eq_of_mem_Ico hxr hN k ⟨hx.1, hlt⟩]

/-- On every element cell `elemCell x_l x_r N k` (`x_l < x_r`), `septicSplineDeriv` agrees
identically with `elemEvalDeriv x_l x_r a k`. -/
theorem septicSplineDeriv_eqOn_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    Set.EqOn (septicSplineDeriv x_l x_r hN a) (elemEvalDeriv x_l x_r a k)
      (elemCell x_l x_r N k) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · by_cases hk : k.val + 1 < N
    · have hnext : meshNode x_l x_r N (k.val + 1) ∈
          Set.Ico (meshNode x_l x_r N (k.val + 1)) (meshNode x_l x_r N (k.val + 1 + 1)) := by
        refine ⟨le_rfl, ?_⟩
        rw [meshNode_succ x_l x_r N (k.val + 1)]
        linarith [meshStep_pos hxr hN]
      have hidx : elemIdx x_l x_r hN (meshNode x_l x_r N (k.val + 1)) = ⟨k.val + 1, hk⟩ :=
        elemIdx_eq_of_mem_Ico hxr hN ⟨k.val + 1, hk⟩ hnext
      rw [septicSplineDeriv_def, hidx, ← elemEvalDeriv_interface hxr.ne a k hk]
    · have hkN : k.val + 1 = N := by omega
      have hlast : k = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by ext; simp; omega
      have hnode : meshNode x_l x_r N (k.val + 1) = x_r := by
        rw [hkN, meshNode_last x_l x_r hN]
      rw [septicSplineDeriv_def, elemIdx_eq_last_of_ge_right hxr hN hnode.symm.le, ← hlast]
  · rw [septicSplineDeriv_def, elemIdx_eq_of_mem_Ico hxr hN k ⟨hx.1, hlt⟩]

private lemma exists_mem_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc x_l x_r) :
    ∃ k : Fin N, x ∈ elemCell x_l x_r N k := by
  let k := elemIdx x_l x_r hN x
  refine ⟨k, ?_⟩
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  have hdiv_nonneg : 0 ≤ (x - x_l) / meshStep x_l x_r N :=
    div_nonneg (sub_nonneg.mpr hx.1) hh.le
  rw [mem_elemCell_iff]
  by_cases hlt : Nat.floor ((x - x_l) / meshStep x_l x_r N) < N - 1
  · have hk_val : k.val = Nat.floor ((x - x_l) / meshStep x_l x_r N) :=
      min_eq_right (le_of_lt hlt)
    have hfl_le : (k.val : ℝ) ≤ (x - x_l) / meshStep x_l x_r N := by
      rw [hk_val]
      exact Nat.floor_le hdiv_nonneg
    have hlt_succ : (x - x_l) / meshStep x_l x_r N < (k.val : ℝ) + 1 := by
      rw [hk_val]
      exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hh] at hfl_le
    rw [div_lt_iff₀ hh] at hlt_succ
    rw [meshNode_def, meshNode_def, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  · have hk_val : k.val = N - 1 := min_eq_left (not_lt.mp hlt)
    have hfl_ge : N - 1 ≤ Nat.floor ((x - x_l) / meshStep x_l x_r N) := not_lt.mp hlt
    have hle : ((N - 1 : ℕ) : ℝ) ≤ (x - x_l) / meshStep x_l x_r N :=
      le_trans (Nat.cast_le.mpr hfl_ge) (Nat.floor_le hdiv_nonneg)
    rw [le_div_iff₀ hh] at hle
    have hright : meshNode x_l x_r N (k.val + 1) = x_r := by
      rw [hk_val, Nat.sub_add_cancel hN, meshNode_last x_l x_r hN]
    rw [hright, meshNode_def, hk_val]
    exact ⟨by linarith, hx.2⟩

private lemma iUnion_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin N, elemCell x_l x_r N k) = Set.Icc x_l x_r := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨?_, exists_mem_elemCell hxr hN⟩
  rintro ⟨k, hx⟩
  have hmono := meshNode_mono hxr.le N
  refine ⟨?_, ?_⟩
  · calc
      x_l = meshNode x_l x_r N 0 := (meshNode_zero x_l x_r N).symm
      _ ≤ meshNode x_l x_r N k.val := hmono (Nat.zero_le _)
      _ ≤ x := hx.1
  · calc
      x ≤ meshNode x_l x_r N (k.val + 1) := hx.2
      _ ≤ meshNode x_l x_r N N := hmono k.isLt
      _ = x_r := meshNode_last x_l x_r hN

private lemma continuousOn_iUnion_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : ∀ k : Fin N, ContinuousOn f (elemCell x_l x_r N k)) :
    ContinuousOn f (Set.Icc x_l x_r) := by
  rw [← iUnion_elemCell hxr hN]
  have hclosed : ∀ k : Fin N, IsClosed (elemCell x_l x_r N k) := fun _ ↦ isClosed_Icc
  intro x _hx
  rw [ContinuousWithinAt]
  have hsub := (locallyFinite_of_finite (elemCell x_l x_r N)).eventually_subset hclosed x
  have hnhds : ∀ k : Fin N, x ∈ elemCell x_l x_r N k →
      Filter.Tendsto f (nhdsWithin x (elemCell x_l x_r N k)) (nhds (f x)) := fun k hxk ↦
    hf k x hxk
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have hall : ∀ k : Fin N,
      ∀ᶠ y in nhds x, y ∈ elemCell x_l x_r N k → x ∈ elemCell x_l x_r N k → f y ∈ s := by
    intro k
    by_cases hxk : x ∈ elemCell x_l x_r N k
    · have h1 := (hnhds k hxk).eventually hs
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with y hy hyk _ using hy hyk
    · exact Filter.Eventually.of_forall fun _ _ hcontra ↦ (hxk hcontra).elim
  rw [eventually_nhdsWithin_iff]
  have hfin : ∀ᶠ y in nhds x, ∀ k : Fin N,
      y ∈ elemCell x_l x_r N k → x ∈ elemCell x_l x_r N k → f y ∈ s :=
    Filter.eventually_all.mpr hall
  filter_upwards [hsub, hfin] with y hy_sub hy_all hy_mem
  obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hy_mem
  exact hy_all k hyk (hy_sub hyk)

/-- The global septic Hermite spline `septicSpline x_l x_r hN a` is continuous on `[x_l, x_r]`
whenever `x_l < x_r`. -/
theorem continuousOn_septicSpline {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    ContinuousOn (septicSpline x_l x_r hN a) (Set.Icc x_l x_r) :=
  continuousOn_iUnion_elemCell hxr hN fun k ↦
    (continuous_elemEval x_l x_r a k).continuousOn.congr (septicSpline_eqOn_elemCell hxr hN a k)

/-- The global first derivative `septicSplineDeriv x_l x_r hN a` is continuous on `[x_l, x_r]`
whenever `x_l < x_r`. -/
theorem continuousOn_septicSplineDeriv {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    ContinuousOn (septicSplineDeriv x_l x_r hN a) (Set.Icc x_l x_r) :=
  continuousOn_iUnion_elemCell hxr hN fun k ↦
    (continuous_elemEvalDeriv x_l x_r a k).continuousOn.congr
      (septicSplineDeriv_eqOn_elemCell hxr hN a k)

private lemma hasDerivAt_septicSpline_interior_node {x_l x_r : ℝ} (hxr : x_l < x_r)
    {N : ℕ} (hN : 0 < N) (a : Fin (6 * N + 2) → ℝ) {j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    HasDerivAt (septicSpline x_l x_r hN a)
      (septicSplineDeriv x_l x_r hN a (meshNode x_l x_r N j)) (meshNode x_l x_r N j) := by
  let kp : Fin N := ⟨j - 1, by omega⟩
  let kc : Fin N := ⟨j, hjN⟩
  let x : ℝ := meshNode x_l x_r N j
  have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
  have hkp_succ : kp.val + 1 = j := Nat.sub_add_cancel hj0
  have hx_gt_prev : meshNode x_l x_r N kp.val < x := by
    have hsucc := meshNode_succ x_l x_r N kp.val
    rw [hkp_succ] at hsucc
    change x = meshNode x_l x_r N kp.val + meshStep x_l x_r N at hsucc
    linarith
  have hx_lt_next : x < meshNode x_l x_r N (kc.val + 1) := by
    change x < meshNode x_l x_r N (j + 1)
    rw [meshNode_succ]
    change x < x + meshStep x_l x_r N
    linarith
  have hx_mem_prev : x ∈ elemCell x_l x_r N kp := by
    rw [mem_elemCell_iff, hkp_succ]
    exact ⟨hx_gt_prev.le, le_rfl⟩
  have hx_mem_curr : x ∈ elemCell x_l x_r N kc := by
    rw [mem_elemCell_iff]
    exact ⟨le_rfl, hx_lt_next.le⟩
  have hd_left : septicSplineDeriv x_l x_r hN a x = elemEvalDeriv x_l x_r a kp x :=
    septicSplineDeriv_eqOn_elemCell hxr hN a kp hx_mem_prev
  have hd_right : septicSplineDeriv x_l x_r hN a x = elemEvalDeriv x_l x_r a kc x :=
    septicSplineDeriv_eqOn_elemCell hxr hN a kc hx_mem_curr
  have hleft_within : HasDerivWithinAt (septicSpline x_l x_r hN a)
      (septicSplineDeriv x_l x_r hN a x) (Set.Iic x) x := by
    rw [hd_left]
    refine (hasDerivAt_elemEval x_l x_r a kp x).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      ?_ le_rfl
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hx_gt_prev] with y hy_gt hy_le
    refine septicSpline_eqOn_elemCell hxr hN a kp ⟨hy_gt.le, ?_⟩
    rwa [hkp_succ]
  have hright_within : HasDerivWithinAt (septicSpline x_l x_r hN a)
      (septicSplineDeriv x_l x_r hN a x) (Set.Ici x) x := by
    rw [hd_right]
    refine (hasDerivAt_elemEval x_l x_r a kc x).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      ?_ le_rfl
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hx_lt_next] with y hy_lt hy_ge
    exact septicSpline_eqOn_elemCell hxr hN a kc ⟨hy_ge, hy_lt.le⟩
  have hunion := hleft_within.union hright_within
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- At every strictly interior point `x ∈ (x_l, x_r)`, the global piecewise septic Hermite spline is
differentiable with derivative `septicSplineDeriv x_l x_r hN a x` (including at all interior mesh
interfaces `x_1, …, x_{N - 1}`). -/
theorem hasDerivAt_septicSpline_of_mem_Ioo {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo x_l x_r) :
    HasDerivAt (septicSpline x_l x_r hN a) (septicSplineDeriv x_l x_r hN a x) x := by
  obtain ⟨k, hxk⟩ := exists_mem_elemCell hxr hN ⟨hx.1.le, hx.2.le⟩
  rcases eq_or_lt_of_le hxk.1 with heq_left | hgt
  · have hk_pos : 0 < k.val := by
      by_contra hk0
      have hk0' : k.val = 0 := by omega
      rw [hk0', meshNode_zero] at heq_left
      exact hx.1.ne heq_left
    rw [← heq_left]
    exact hasDerivAt_septicSpline_interior_node hxr hN a hk_pos k.isLt
  · rcases lt_or_eq_of_le hxk.2 with hlt | heq_right
    · have heq_nhds : septicSpline x_l x_r hN a =ᶠ[nhds x] elemEval x_l x_r a k := by
        filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
        exact septicSpline_eqOn_elemCell hxr hN a k ⟨hy.1.le, hy.2.le⟩
      have hd_val : septicSplineDeriv x_l x_r hN a x = elemEvalDeriv x_l x_r a k x :=
        septicSplineDeriv_eqOn_elemCell hxr hN a k hxk
      rw [hd_val]
      exact (hasDerivAt_elemEval x_l x_r a k x).congr_of_eventuallyEq heq_nhds
    · have hk_succ : k.val + 1 < N := by
        by_contra hge
        have hkN : k.val + 1 = N := by omega
        rw [hkN, meshNode_last x_l x_r hN] at heq_right
        exact hx.2.ne heq_right
      rw [heq_right]
      exact hasDerivAt_septicSpline_interior_node hxr hN a (Nat.succ_pos k.val) hk_succ

/-- Pointwise `deriv` formula for `septicSpline` at every interior point `x ∈ (x_l, x_r)`. -/
theorem deriv_septicSpline_of_mem_Ioo {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo x_l x_r) :
    deriv (septicSpline x_l x_r hN a) x = septicSplineDeriv x_l x_r hN a x :=
  (hasDerivAt_septicSpline_of_mem_Ioo hxr hN a hx).deriv

/-- Evaluation of `septicSpline` at the left domain boundary `x_l` equals `a 0` when
`x_l < x_r`. -/
@[simp, grind =]
theorem septicSpline_left {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    septicSpline x_l x_r hN a x_l = a 0 := by
  have hmem : x_l ∈ elemCell x_l x_r N ⟨0, hN⟩ := by
    rw [mem_elemCell_iff, meshNode_zero, meshNode_succ, meshNode_zero]
    exact ⟨le_rfl, by linarith [meshStep_pos hxr hN]⟩
  have hx0 : x_l = meshNode x_l x_r N (⟨0, hN⟩ : Fin N).val := (meshNode_zero x_l x_r N).symm
  rw [septicSpline_eqOn_elemCell hxr hN a ⟨0, hN⟩ hmem]
  conv_lhs => arg 5; rw [hx0]
  rw [elemEval_left, elemDofIndex_zero_zero hN]

/-- Evaluation of `septicSpline` at the right domain boundary `x_r` equals `a ⟨6 * N, _⟩` when
`x_l < x_r`. -/
@[simp, grind =]
theorem septicSpline_right {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    septicSpline x_l x_r hN a x_r = a ⟨6 * N, by omega⟩ := by
  let klast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have hnode_right : meshNode x_l x_r N (klast.val + 1) = x_r := by
    change meshNode x_l x_r N (N - 1 + 1) = x_r
    rw [Nat.sub_add_cancel hN, meshNode_last x_l x_r hN]
  have hmem : x_r ∈ elemCell x_l x_r N klast := by
    rw [mem_elemCell_iff, hnode_right]
    refine ⟨?_, le_rfl⟩
    have hsucc := meshNode_succ x_l x_r N klast.val
    rw [hnode_right] at hsucc
    linarith [meshStep_pos hxr hN]
  rw [septicSpline_eqOn_elemCell hxr hN a klast hmem]
  conv_lhs => arg 5; rw [← hnode_right]
  rw [elemEval_right hxr.ne a klast, elemDofIndex_last_six hN]

/-- Homogeneous Dirichlet boundary conditions `u(x_l) = 0 ∧ u(x_r) = 0` hold for `septicSpline` if
and only if the boundary value degrees of freedom `a 0` and `a ⟨6 * N, _⟩` vanish. -/
theorem septicSpline_dirichlet_iff {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    (septicSpline x_l x_r hN a x_l = 0 ∧ septicSpline x_l x_r hN a x_r = 0) ↔
      (a 0 = 0 ∧ a ⟨6 * N, by omega⟩ = 0) := by
  rw [septicSpline_left hxr hN a, septicSpline_right hxr hN a]

/-! ### Homogeneous Dirichlet Boundary Reduction (`Fin (6 * N)`) -/

/-- Embedding of reduced homogeneous-Dirichlet degree-of-freedom indices `Fin (6 * N)` into the
full global index set `Fin (6 * N + 2)`, skipping `0` (`u(x_l)`) and `6 * N` (`u(x_r)`). -/
def dirichletToFull {N : ℕ} (j : Fin (6 * N)) : Fin (6 * N + 2) :=
  if j.val < 6 * N - 1 then ⟨j.val + 1, by omega⟩ else ⟨6 * N + 1, by omega⟩

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.dirichletToFull`. -/
theorem dirichletToFull_def {N : ℕ} (j : Fin (6 * N)) :
    dirichletToFull j =
      if j.val < 6 * N - 1 then ⟨j.val + 1, by omega⟩ else ⟨6 * N + 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem dirichletToFull_val {N : ℕ} (j : Fin (6 * N)) :
    (dirichletToFull j).val = if j.val < 6 * N - 1 then j.val + 1 else 6 * N + 1 := by
  rw [dirichletToFull_def]
  split_ifs <;> rfl

/-- Partial inverse mapping full global indices `Fin (6 * N + 2)` to `Option (Fin (6 * N))`,
sending the Dirichlet boundary value indices `0` and `6 * N` to `none`. -/
def fullToDirichlet {N : ℕ} (g : Fin (6 * N + 2)) : Option (Fin (6 * N)) :=
  if h1 : 1 ≤ g.val ∧ g.val < 6 * N then some ⟨g.val - 1, by omega⟩
  else if h2 : g.val = 6 * N + 1 ∧ 0 < N then some ⟨6 * N - 1, by omega⟩
  else none

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.fullToDirichlet`. -/
theorem fullToDirichlet_def {N : ℕ} (g : Fin (6 * N + 2)) :
    fullToDirichlet g =
      if h1 : 1 ≤ g.val ∧ g.val < 6 * N then some ⟨g.val - 1, by omega⟩
      else if h2 : g.val = 6 * N + 1 ∧ 0 < N then some ⟨6 * N - 1, by omega⟩
      else none := by
  rfl

@[simp, grind =]
theorem fullToDirichlet_zero_left {N : ℕ} :
    fullToDirichlet (0 : Fin (6 * N + 2)) = none := by
  rw [fullToDirichlet_def]
  split_ifs with h1 h2 <;> simp at *

@[simp, grind =]
theorem fullToDirichlet_zero_right {N : ℕ} :
    fullToDirichlet (⟨6 * N, by omega⟩ : Fin (6 * N + 2)) = none := by
  rw [fullToDirichlet_def]
  split_ifs with h1 h2 <;> simp at *

/-- Left-inverse identity `fullToDirichlet (dirichletToFull j) = some j`. -/
@[simp, grind =]
theorem fullToDirichlet_dirichletToFull {N : ℕ} (j : Fin (6 * N)) :
    fullToDirichlet (dirichletToFull j) = some j := by
  have hN : 0 < N := by
    have hjlt := j.isLt
    omega
  rw [dirichletToFull_def]
  split_ifs with hj
  · rw [fullToDirichlet_def]
    split_ifs with h1 h2
    · exact congrArg some (Fin.ext (by simp))
    · exfalso
      apply h1
      exact ⟨by simp, by simp; omega⟩
    · exfalso
      apply h1
      exact ⟨by simp, by simp; omega⟩
  · rw [fullToDirichlet_def]
    split_ifs with h1 h2
    · simp at h1
    · exact congrArg some (Fin.ext (by simp; omega))
    · exfalso
      apply h2
      exact ⟨rfl, hN⟩

/-- Injectivity of `dirichletToFull : Fin (6 * N) → Fin (6 * N + 2)`. -/
theorem dirichletToFull_injective (N : ℕ) :
    Function.Injective (dirichletToFull (N := N)) := by
  intro i j hij
  have h := congrArg fullToDirichlet hij
  simpa using h

/-- Bundled `ℝ`-linear zero-padding operator embedding reduced Dirichlet coefficient vectors
`Fin (6 * N) → ℝ` into full global coefficient vectors `Fin (6 * N + 2) → ℝ`. -/
def padDirichletDofs (N : ℕ) : (Fin (6 * N) → ℝ) →ₗ[ℝ] (Fin (6 * N + 2) → ℝ) where
  toFun c g :=
    match fullToDirichlet g with
    | none => 0
    | some j => c j
  map_add' c d := by
    ext g
    simp only [Pi.add_apply]
    cases fullToDirichlet g <;> simp
  map_smul' r c := by
    ext g
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    cases fullToDirichlet g <;> simp

/-- Definitional evaluation formula for
`PaperLib.NumericalAnalysis.HermiteCollocation.padDirichletDofs`. -/
theorem padDirichletDofs_def (N : ℕ) (c : Fin (6 * N) → ℝ) (g : Fin (6 * N + 2)) :
    padDirichletDofs N c g =
      match fullToDirichlet g with
      | none => 0
      | some j => c j := by
  rfl

/-- Evaluating `padDirichletDofs N c` at `dirichletToFull j` recovers `c j`. -/
@[simp, grind =]
theorem padDirichletDofs_apply_dirichletToFull {N : ℕ} (c : Fin (6 * N) → ℝ) (j : Fin (6 * N)) :
    padDirichletDofs N c (dirichletToFull j) = c j := by
  simp [padDirichletDofs_def]

/-- `padDirichletDofs` sets the left boundary value coordinate `0` to `0`. -/
@[simp, grind =]
theorem padDirichletDofs_zero_left (N : ℕ) (c : Fin (6 * N) → ℝ) :
    padDirichletDofs N c 0 = 0 := by
  simp [padDirichletDofs_def]

/-- `padDirichletDofs` sets the right boundary value coordinate `⟨6 * N, _⟩` to `0`. -/
@[simp, grind =]
theorem padDirichletDofs_zero_right (N : ℕ) (c : Fin (6 * N) → ℝ) :
    padDirichletDofs N c ⟨6 * N, by omega⟩ = 0 := by
  simp [padDirichletDofs_def]

/-- Injectivity of the linear zero-padding operator `padDirichletDofs N`. -/
theorem padDirichletDofs_injective (N : ℕ) :
    Function.Injective (padDirichletDofs N) := by
  intro c d hcd
  ext j
  simpa using congrFun hcd (dirichletToFull j)

/-- For `0 < N`, any full global vector `a : Fin (6 * N + 2) → ℝ` with vanishing boundary value
coordinates `a 0 = 0` and `a ⟨6 * N, _⟩ = 0` lies in the range of `padDirichletDofs N`. -/
theorem exists_padDirichletDofs_eq {N : ℕ} (hN : 0 < N) {a : Fin (6 * N + 2) → ℝ}
    (h0 : a 0 = 0) (h6N : a ⟨6 * N, by omega⟩ = 0) :
    ∃ c : Fin (6 * N) → ℝ, padDirichletDofs N c = a := by
  refine ⟨fun j ↦ a (dirichletToFull j), ?_⟩
  ext g
  rw [padDirichletDofs_def]
  by_cases hg0 : g.val = 0
  · have hg : g = 0 := Fin.ext hg0
    rw [hg, fullToDirichlet_zero_left, h0]
  · by_cases hg6 : g.val = 6 * N
    · have hg : g = ⟨6 * N, by omega⟩ := Fin.ext hg6
      rw [hg, fullToDirichlet_zero_right, h6N]
    · by_cases hlt : g.val < 6 * N
      · rw [fullToDirichlet_def]
        split_ifs with h1 h2
        · dsimp only
          rw [dirichletToFull_def]
          split_ifs with h3
          · exact congrArg a (Fin.ext (by simp; omega))
          · exfalso
            apply h3
            simp
            omega
        · exfalso
          apply h1
          exact ⟨by omega, hlt⟩
        · exfalso
          apply h1
          exact ⟨by omega, hlt⟩
      · have hg_last : g.val = 6 * N + 1 := by omega
        rw [fullToDirichlet_def]
        split_ifs with h1 h2
        · exfalso
          omega
        · dsimp only
          rw [dirichletToFull_def]
          split_ifs with h3
          · simp at h3
          · exact congrArg a (Fin.ext (by simp; omega))
        · exfalso
          apply h2
          exact ⟨hg_last, hN⟩

/-- Left homogeneous Dirichlet boundary value
`septicSpline x_l x_r hN (padDirichletDofs N c) x_l = 0` when `x_l < x_r`. -/
theorem septicSpline_padDirichletDofs_left {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (c : Fin (6 * N) → ℝ) :
    septicSpline x_l x_r hN (padDirichletDofs N c) x_l = 0 := by
  rw [septicSpline_left hxr hN, padDirichletDofs_zero_left]

/-- Right homogeneous Dirichlet boundary value
`septicSpline x_l x_r hN (padDirichletDofs N c) x_r = 0` when `x_l < x_r`. -/
theorem septicSpline_padDirichletDofs_right {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (c : Fin (6 * N) → ℝ) :
    septicSpline x_l x_r hN (padDirichletDofs N c) x_r = 0 := by
  rw [septicSpline_right hxr hN, padDirichletDofs_zero_right]

end PaperLib.NumericalAnalysis.HermiteCollocation
