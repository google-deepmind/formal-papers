/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

/-!
# Lagrange Nodal and Chebyshev–Gauss–Lobatto Spectral Differentiation

This module constructs the nodal Lagrange differentiation matrix over an arbitrary field `K` and
specializes it to Chebyshev–Gauss–Lobatto collocation grids on compact intervals `[0, l]`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Lagrange nodal differentiation matrix (`PaperLib.Lagrange.diffMatrix`)**: for a finite index
   type `ι` with decidable equality and node vector `x : ι → K`, the matrix `D(x) : Matrix ι ι K`
   has diagonal entries `∑ n ∈ Finset.univ.erase j, (x j - x n)⁻¹` and off-diagonal entries
   `(x j - x i)⁻¹ * ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹`.
   When `x` is injective, `D(x)_{i,j} = (Lagrange.basis Finset.univ x j).derivative.eval (x i)`
   (`PaperLib.Lagrange.diffMatrix_apply_eq_eval_derivative_basis`), so `D(x)` differentiates every
   polynomial of degree strictly less than `Fintype.card ι` exactly at all nodes
   (`PaperLib.Lagrange.diffMatrix_mulVec_eval`), annihilates constant vectors
   (`PaperLib.Lagrange.diffMatrix_mulVec_const`), and scales contravariantly under invertible
   affine node maps (`PaperLib.Lagrange.diffMatrix_affine`).
2. **Chebyshev–Gauss–Lobatto nodes and differentiation on `[0, l]`**: shifting and scaling
   `Polynomial.Chebyshev.clenshawCurtisNode N` via `(l / 2) * (1 - clenshawCurtisNode N i)`
   defines `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode N l` and its spectral
   differentiation matrix `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix N l`. For `0 < l`, the
   nodes strictly increase from `0` to `l` (with right endpoint `l` when `0 < N`) and
   `lobattoDiffMatrix N l` differentiates every real polynomial of `natDegree ≤ N` exactly at all
   `N + 1` nodes.
3. **Non-vacuity and sharpness**: concrete `N = 2, l = 2` evaluation on `[0, 2]` for `X ^ 2`,
   together with a `ℚ` counterexample showing polynomial differentiation fails when nodes are not
   injective.

## Main definitions

* `PaperLib.Lagrange.diffMatrix`: nodal Lagrange differentiation matrix `D(x) : Matrix ι ι K`.
* `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode`: Chebyshev–Gauss–Lobatto nodes on `[0, l]`.
* `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix`: Chebyshev–Gauss–Lobatto spectral
  differentiation matrix on `[0, l]`.

## Main results

* `PaperLib.Lagrange.diffMatrix_def`, `PaperLib.Lagrange.diffMatrix_apply`,
  `PaperLib.Lagrange.diffMatrix_diag`, `PaperLib.Lagrange.diffMatrix_offDiag`,
  `PaperLib.Lagrange.diffMatrix_congr`: entrywise API and congruence for `diffMatrix`.
* `PaperLib.Lagrange.diffMatrix_apply_eq_eval_derivative_basis`: exact identity between
  `diffMatrix x i j` and `(Lagrange.basis Finset.univ x j).derivative.eval (x i)` for injective
  `x`.
* `PaperLib.Lagrange.diffMatrix_mulVec_eval`,
  `PaperLib.Lagrange.diffMatrix_mulVec_eval_of_natDegree_lt`,
  `PaperLib.Lagrange.diffMatrix_mulVec_const`, `PaperLib.Lagrange.sum_diffMatrix_row`: exact
  polynomial differentiation and constant nullspace theorems.
* `PaperLib.Lagrange.diffMatrix_affine`: affine coordinate scaling
  `diffMatrix x' = a⁻¹ • diffMatrix x`.
* `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_def`,
  `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_eq_cos`,
  `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_zero`,
  `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_last`,
  `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_mem_Icc`,
  `PaperLib.Polynomial.Chebyshev.strictMono_lobattoIntervalNode`,
  `PaperLib.Polynomial.Chebyshev.injective_lobattoIntervalNode`: cosine formula, boundary values,
  monotonicity, and injectivity of interval Chebyshev–Gauss–Lobatto nodes.
* `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_def`,
  `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_eq_smul_clenshawCurtis`,
  `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_scale`,
  `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_mulVec_eval`,
  `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_mulVec_const`: affine scaling and polynomial
  exactness for `lobattoDiffMatrix`.
* `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode_two_two`,
  `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix_two_two_mulVec_sq`,
  `PaperLib.Lagrange.diffMatrix_nonInjective_counterexample_rat`: concrete `N = 2, l = 2`
  evaluation and injectivity sharpness counterexample over `ℚ`.

## References

* Lloyd N. Trefethen, *Spectral Methods in MATLAB*, Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, 2000, `ISBN 978-0-89871-465-4`,
  `doi:10.1137/1.9780898719598`.
* Bruno D. Welfert, *Generation of Pseudospectral Differentiation Matrices I*, SIAM Journal on
  Numerical Analysis **34** (1997), 1640–1657, `doi:10.1137/s0036142993295545`.
* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics **41**, Springer-Verlag, Berlin, 2011,
  `ISBN 978-3-540-71040-0`, `doi:10.1007/978-3-540-71041-7`.
* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial
  and Applied Mathematics (SIAM), Philadelphia, PA, 2013, `ISBN 978-1-61197-239-9`.
* Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik, *Transitions from Monotonicity to Chaos in Gas
  Mixture Dynamics in Pipeline Networks*, arXiv:2303.17692 (2023) (source licensed under CC BY
  4.0).

## Tags

Lagrange interpolation, spectral differentiation, Chebyshev-Gauss-Lobatto nodes, pseudospectral
-/

public section

open scoped Matrix Polynomial

namespace PaperLib

section
open _root_.Lagrange (basis basisDivisor eq_interpolate interpolate interpolate_apply)

namespace Lagrange

section DiffMatrix

/-- The nodal Lagrange differentiation matrix associated with a finite index set `ι` and node
map `x : ι → K` over a field `K`. When `x` is injective, the `(i, j)`-entry equals the derivative
of the `j`-th Lagrange basis polynomial evaluated at `x i`; repeated nodes totalize via
`0⁻¹ = 0` in `K`. -/
@[expose]
def diffMatrix {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (x : ι → K) :
    Matrix ι ι K :=
  Matrix.of fun i j ↦
    if i = j then ∑ n ∈ Finset.univ.erase j, (x j - x n)⁻¹
    else (x j - x i)⁻¹ * ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹

/-- Definitional unfolding of `PaperLib.Lagrange.diffMatrix`. -/
theorem diffMatrix_def {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (x : ι → K) :
    diffMatrix x =
      Matrix.of fun i j ↦
        if i = j then ∑ n ∈ Finset.univ.erase j, (x j - x n)⁻¹
        else (x j - x i)⁻¹ * ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹ :=
  rfl

/-- Entrywise formula for `PaperLib.Lagrange.diffMatrix`. -/
theorem diffMatrix_apply {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (x : ι → K) (i j : ι) :
    diffMatrix x i j =
      if i = j then ∑ n ∈ Finset.univ.erase j, (x j - x n)⁻¹
      else (x j - x i)⁻¹ * ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹ :=
  rfl

/-- Diagonal entry formula for `PaperLib.Lagrange.diffMatrix`. -/
@[simp, grind =]
theorem diffMatrix_diag {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (x : ι → K) (j : ι) :
    diffMatrix x j j = ∑ n ∈ Finset.univ.erase j, (x j - x n)⁻¹ := by
  simp [diffMatrix_apply]

/-- Off-diagonal entry formula for `PaperLib.Lagrange.diffMatrix`. -/
theorem diffMatrix_offDiag {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (x : ι → K) {i j : ι} (hij : i ≠ j) :
    diffMatrix x i j =
      (x j - x i)⁻¹ * ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹ := by
  simp [diffMatrix_apply, hij]

/-- Congruence of `PaperLib.Lagrange.diffMatrix` under pointwise equality of node maps. -/
theorem diffMatrix_congr {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {x y : ι → K} (h : ∀ i, x i = y i) :
    diffMatrix x = diffMatrix y :=
  congrArg diffMatrix (funext h)

/-- **Exact basis derivative identity**: when `x : ι → K` is injective, the `(i, j)`-entry of
`PaperLib.Lagrange.diffMatrix x` equals
`(Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval (x i)`. -/
theorem diffMatrix_apply_eq_eval_derivative_basis {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {x : ι → K} (hx : Function.Injective x) (i j : ι) :
    diffMatrix x i j = (Polynomial.derivative (basis Finset.univ x j)).eval (x i) := by
  have hbd_deriv : ∀ n : ι,
      Polynomial.derivative (basisDivisor (x j) (x n)) = Polynomial.C (x j - x n)⁻¹ := fun n ↦ by
    rw [basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  have hderiv : Polynomial.derivative (basis Finset.univ x j) =
      ∑ n ∈ Finset.univ.erase j,
        (∏ m ∈ (Finset.univ.erase j).erase n, basisDivisor (x j) (x m)) *
          Polynomial.C (x j - x n)⁻¹ := by
    rw [basis, Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hbd_deriv]
  have heval : (Polynomial.derivative (basis Finset.univ x j)).eval (x i) =
      ∑ n ∈ Finset.univ.erase j,
        (∏ m ∈ (Finset.univ.erase j).erase n, (x i - x m) * (x j - x m)⁻¹) *
          (x j - x n)⁻¹ := by
    rw [hderiv, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, mul_comm]
  by_cases hij : i = j
  · subst hij
    rw [diffMatrix_diag, heval]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hprod : ∏ m ∈ (Finset.univ.erase i).erase n, (x i - x m) * (x i - x m)⁻¹ = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (hx.ne hmi.symm))
    rw [hprod, one_mul]
  · rw [diffMatrix_offDiag x hij, heval]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [Finset.sum_eq_single_of_mem i hi_mem]
    · rw [mul_comm]
    · intro n _ hni
      have hi_in : i ∈ (Finset.univ.erase j).erase n := Finset.mem_erase.mpr ⟨hni.symm, hi_mem⟩
      have hprod_zero :
          ∏ m ∈ (Finset.univ.erase j).erase n, (x i - x m) * (x j - x m)⁻¹ = 0 :=
        Finset.prod_eq_zero hi_in (by simp)
      rw [hprod_zero, zero_mul]

/-- **Exact polynomial differentiation theorem**: for injective nodes `x : ι → K` and every
polynomial `P : K[X]` with `P.degree < (Fintype.card ι : WithBot ℕ)`, matrix multiplication by
`PaperLib.Lagrange.diffMatrix x` evaluates `Polynomial.derivative P` exactly at every node `x i`.
-/
theorem diffMatrix_mulVec_eval {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {x : ι → K} (hx : Function.Injective x) {P : K[X]}
    (hP : P.degree < (Fintype.card ι : WithBot ℕ)) (i : ι) :
    (diffMatrix x *ᵥ (fun k ↦ P.eval (x k))) i = (Polynomial.derivative P).eval (x i) := by
  have hcard : P.degree < ((Finset.univ : Finset ι).card : WithBot ℕ) := by
    simpa only [Finset.card_univ] using hP
  have hP_eq : P = interpolate Finset.univ x (fun j ↦ P.eval (x j)) :=
    eq_interpolate hx.injOn hcard
  have hderiv : Polynomial.derivative P =
      ∑ j : ι, Polynomial.C (P.eval (x j)) * Polynomial.derivative (basis Finset.univ x j) := by
    conv_lhs => rw [hP_eq, interpolate_apply]
    rw [Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.derivative_C_mul]
  rw [hderiv, Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diffMatrix_apply_eq_eval_derivative_basis hx, Polynomial.eval_mul, Polynomial.eval_C,
    mul_comm]

/-- Exact polynomial differentiation corollary in terms of `Polynomial.natDegree`: for injective
nodes `x : ι → K` and any `P : K[X]` with `P.natDegree < Fintype.card ι` (which automatically
forces `Nonempty ι`), `PaperLib.Lagrange.diffMatrix x` differentiates `P` exactly at every node
`x i`. -/
theorem diffMatrix_mulVec_eval_of_natDegree_lt {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {x : ι → K} (hx : Function.Injective x) {P : K[X]}
    (hP : P.natDegree < Fintype.card ι) (i : ι) :
    (diffMatrix x *ᵥ (fun k ↦ P.eval (x k))) i = (Polynomial.derivative P).eval (x i) :=
  diffMatrix_mulVec_eval hx
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)) i

/-- **Constant nullspace corollary**: for injective nodes `x : ι → K` on a nonempty finite index
type `ι`, `PaperLib.Lagrange.diffMatrix x` annihilates every constant vector `fun _ ↦ c`. -/
theorem diffMatrix_mulVec_const {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [Nonempty ι] {x : ι → K} (hx : Function.Injective x) (c : K) :
    diffMatrix x *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  have hdeg : (Polynomial.C c).degree < (Fintype.card ι : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Fintype.card_pos)
  simpa only [Polynomial.eval_C, Polynomial.derivative_C, Polynomial.eval_zero, Pi.zero_apply]
    using diffMatrix_mulVec_eval hx hdeg i

/-- Every row of `PaperLib.Lagrange.diffMatrix x` sums to zero when `x` is injective and `ι` is
nonempty. -/
theorem sum_diffMatrix_row {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [Nonempty ι] {x : ι → K} (hx : Function.Injective x) (i : ι) :
    ∑ j : ι, diffMatrix x i j = 0 := by
  have h := congrFun (diffMatrix_mulVec_const hx (1 : K)) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- **Affine coordinate scaling**: if `x' i = a * x i + b` for all `i` with `a ≠ 0`, then
`PaperLib.Lagrange.diffMatrix x' = a⁻¹ • PaperLib.Lagrange.diffMatrix x`. -/
theorem diffMatrix_affine {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {x x' : ι → K} {a b : K} (ha : a ≠ 0) (hx' : ∀ i, x' i = a * x i + b) :
    diffMatrix x' = a⁻¹ • diffMatrix x := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [diffMatrix_diag, diffMatrix_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hx' i, hx' n, show a * x i + b - (a * x n + b) = a * (x i - x n) by ring, mul_inv]
  · rw [diffMatrix_offDiag x' hij, diffMatrix_offDiag x hij]
    have hfront : (x' j - x' i)⁻¹ = a⁻¹ * (x j - x i)⁻¹ := by
      rw [hx' j, hx' i, show a * x j + b - (a * x i + b) = a * (x j - x i) by ring, mul_inv]
    have hprod :
        ∏ n ∈ (Finset.univ.erase j).erase i, (x' i - x' n) * (x' j - x' n)⁻¹ =
          ∏ n ∈ (Finset.univ.erase j).erase i, (x i - x n) * (x j - x n)⁻¹ := by
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [hx' i, hx' j, hx' n,
        show a * x i + b - (a * x n + b) = a * (x i - x n) by ring,
        show a * x j + b - (a * x n + b) = a * (x j - x n) by ring, mul_inv]
      calc (a * (x i - x n)) * (a⁻¹ * (x j - x n)⁻¹)
          = (a * a⁻¹) * ((x i - x n) * (x j - x n)⁻¹) := by ring
        _ = (x i - x n) * (x j - x n)⁻¹ := by rw [mul_inv_cancel₀ ha, one_mul]
    rw [hfront, hprod]
    ring

/-- **Sharpness counterexample for injectivity over `ℚ`**: on the non-injective nodes
`![(0 : ℚ), 0]`, the polynomial `P = X` satisfies `P.degree < 2`, yet `diffMatrix` gives `0`
instead of `(derivative X).eval 0 = 1`. -/
theorem diffMatrix_nonInjective_counterexample_rat :
    ¬ Function.Injective ![(0 : ℚ), 0] ∧
      (Polynomial.X : ℚ[X]).degree < (Fintype.card (Fin 2) : WithBot ℕ) ∧
      (diffMatrix ![(0 : ℚ), 0] *ᵥ
          (fun k ↦ (Polynomial.X : ℚ[X]).eval (![(0 : ℚ), 0] k))) 0 ≠
        (Polynomial.derivative (Polynomial.X : ℚ[X])).eval (![(0 : ℚ), 0] 0) := by
  refine ⟨fun hinj ↦ ?_, ?_, ?_⟩
  · have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  · rw [Polynomial.degree_X, Fintype.card_fin]
    norm_cast
  · have hzero : (fun k : Fin 2 ↦ (Polynomial.X : ℚ[X]).eval (![(0 : ℚ), 0] k)) = 0 := by
      ext k
      fin_cases k <;> simp
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, Polynomial.derivative_X, Polynomial.eval_one]
    exact zero_ne_one

end DiffMatrix

end Lagrange

end

section
open _root_.Polynomial.Chebyshev
  (clenshawCurtisNode clenshawCurtisNode_def clenshawCurtisNode_eq_cos clenshawCurtisNode_mem_Icc
   clenshawCurtisNode_zero node node_eq_neg_one strictAnti_clenshawCurtisNode)

namespace Polynomial.Chebyshev

section LobattoInterval

/-- The `N + 1` Chebyshev–Gauss–Lobatto nodes on `[0, l]`, obtained by affinely transplanting
`Polynomial.Chebyshev.clenshawCurtisNode N` from `[-1, 1]` to `[0, l]` via
`i ↦ (l / 2) * (1 - clenshawCurtisNode N i)`. -/
@[expose]
noncomputable def lobattoIntervalNode (N : ℕ) (l : ℝ) (i : Fin (N + 1)) : ℝ :=
  (l / 2) * (1 - clenshawCurtisNode N i)

/-- Definitional formula for `PaperLib.Polynomial.Chebyshev.lobattoIntervalNode`. -/
theorem lobattoIntervalNode_def (N : ℕ) (l : ℝ) (i : Fin (N + 1)) :
    lobattoIntervalNode N l i = (l / 2) * (1 - clenshawCurtisNode N i) :=
  rfl

/-- Explicit cosine formula `(l / 2) * (1 - Real.cos ((i : ℝ) * Real.pi / N))` for
`PaperLib.Polynomial.Chebyshev.lobattoIntervalNode`. -/
theorem lobattoIntervalNode_eq_cos (N : ℕ) (l : ℝ) (i : Fin (N + 1)) :
    lobattoIntervalNode N l i = (l / 2) * (1 - Real.cos ((i : ℝ) * Real.pi / N)) := by
  rw [lobattoIntervalNode_def, clenshawCurtisNode_eq_cos]

/-- The initial Chebyshev–Gauss–Lobatto node on `[0, l]` equals `0`. -/
@[simp, grind =]
theorem lobattoIntervalNode_zero (N : ℕ) (l : ℝ) : lobattoIntervalNode N l 0 = 0 := by
  rw [lobattoIntervalNode_def, clenshawCurtisNode_zero, sub_self, mul_zero]

/-- For `0 < N`, the final Chebyshev–Gauss–Lobatto node on `[0, l]` equals `l`. -/
theorem lobattoIntervalNode_last {N : ℕ} (hN : 0 < N) (l : ℝ) :
    lobattoIntervalNode N l (Fin.last N) = l := by
  rw [lobattoIntervalNode_def, clenshawCurtisNode_def]
  have hlast : node N (Fin.last N : ℕ) = -1 := by
    simpa only [Fin.val_last] using node_eq_neg_one hN.ne'
  rw [hlast]
  ring

/-- For `0 ≤ l`, every Chebyshev–Gauss–Lobatto node `lobattoIntervalNode N l i` lies in `[0, l]`.
-/
theorem lobattoIntervalNode_mem_Icc (N : ℕ) {l : ℝ} (hl : 0 ≤ l) (i : Fin (N + 1)) :
    lobattoIntervalNode N l i ∈ Set.Icc 0 l := by
  have hmem := clenshawCurtisNode_mem_Icc N i
  rw [lobattoIntervalNode_def, Set.mem_Icc]
  exact ⟨by nlinarith [hmem.2], by nlinarith [hmem.1]⟩

/-- For `0 < l`, the Chebyshev–Gauss–Lobatto nodes `lobattoIntervalNode N l` are strictly
increasing on `Fin (N + 1)`. -/
theorem strictMono_lobattoIntervalNode (N : ℕ) {l : ℝ} (hl : 0 < l) :
    StrictMono (lobattoIntervalNode N l) := by
  intro i j hij
  have hanti := strictAnti_clenshawCurtisNode N hij
  rw [lobattoIntervalNode_def, lobattoIntervalNode_def]
  nlinarith

/-- For `0 < l`, the Chebyshev–Gauss–Lobatto nodes `lobattoIntervalNode N l` are pairwise
distinct on `Fin (N + 1)`. -/
theorem injective_lobattoIntervalNode (N : ℕ) {l : ℝ} (hl : 0 < l) :
    Function.Injective (lobattoIntervalNode N l) :=
  (strictMono_lobattoIntervalNode N hl).injective

/-- The `(N + 1) × (N + 1)` Chebyshev–Gauss–Lobatto spectral differentiation matrix on `[0, l]`,
defined as `PaperLib.Lagrange.diffMatrix (lobattoIntervalNode N l)`. -/
@[expose]
noncomputable def lobattoDiffMatrix (N : ℕ) (l : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Lagrange.diffMatrix (lobattoIntervalNode N l)

/-- Definitional formula for `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix`. -/
theorem lobattoDiffMatrix_def (N : ℕ) (l : ℝ) :
    lobattoDiffMatrix N l = Lagrange.diffMatrix (lobattoIntervalNode N l) :=
  rfl

/-- Relation between `lobattoDiffMatrix N l` and the reference Clenshaw–Curtis differentiation
matrix on `[-1, 1]` for `l ≠ 0`:
`lobattoDiffMatrix N l = (-(l / 2))⁻¹ • PaperLib.Lagrange.diffMatrix (clenshawCurtisNode N)`. -/
theorem lobattoDiffMatrix_eq_smul_clenshawCurtis (N : ℕ) {l : ℝ} (hl : l ≠ 0) :
    lobattoDiffMatrix N l = (-(l / 2))⁻¹ • Lagrange.diffMatrix (clenshawCurtisNode N) := by
  rw [lobattoDiffMatrix_def]
  refine Lagrange.diffMatrix_affine (a := -(l / 2)) (b := l / 2)
    (neg_ne_zero.mpr (div_ne_zero hl two_ne_zero)) fun i ↦ ?_
  rw [lobattoIntervalNode_def]
  ring

/-- Interval length scaling for `PaperLib.Polynomial.Chebyshev.lobattoDiffMatrix`: for `l ≠ 0`,
`lobattoDiffMatrix N l = l⁻¹ • lobattoDiffMatrix N 1`. -/
theorem lobattoDiffMatrix_scale (N : ℕ) {l : ℝ} (hl : l ≠ 0) :
    lobattoDiffMatrix N l = l⁻¹ • lobattoDiffMatrix N 1 := by
  rw [lobattoDiffMatrix_def, lobattoDiffMatrix_def]
  refine Lagrange.diffMatrix_affine (a := l) (b := 0) hl fun i ↦ ?_
  simp only [lobattoIntervalNode_def]
  ring

/-- **Exact polynomial differentiation on interval Chebyshev–Gauss–Lobatto nodes**: for `0 < l`
and any polynomial `P : ℝ[X]` with `P.natDegree ≤ N`, `lobattoDiffMatrix N l` evaluates
`Polynomial.derivative P` exactly at all `N + 1` nodes `lobattoIntervalNode N l i`. -/
theorem lobattoDiffMatrix_mulVec_eval {N : ℕ} {l : ℝ} (hl : 0 < l) {P : ℝ[X]}
    (hP : P.natDegree ≤ N) (i : Fin (N + 1)) :
    (lobattoDiffMatrix N l *ᵥ (fun k ↦ P.eval (lobattoIntervalNode N l k))) i =
      (Polynomial.derivative P).eval (lobattoIntervalNode N l i) := by
  rw [lobattoDiffMatrix_def]
  refine Lagrange.diffMatrix_mulVec_eval_of_natDegree_lt (injective_lobattoIntervalNode N hl) ?_ i
  simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hP

/-- **Constant nullspace for interval Chebyshev–Gauss–Lobatto differentiation**: for `0 < l`,
`lobattoDiffMatrix N l` annihilates every constant vector `fun _ ↦ c`. -/
theorem lobattoDiffMatrix_mulVec_const (N : ℕ) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    lobattoDiffMatrix N l *ᵥ (fun _ ↦ c) = 0 :=
  Lagrange.diffMatrix_mulVec_const (injective_lobattoIntervalNode N hl) c

/-- **Concrete `N = 2, l = 2` node witness**: on `[0, 2]` with `N = 2`, the three
Chebyshev–Gauss–Lobatto nodes evaluate to `![0, 1, 2]`. -/
theorem lobattoIntervalNode_two_two :
    lobattoIntervalNode 2 2 = ![0, 1, 2] := by
  ext i
  fin_cases i
  · exact lobattoIntervalNode_zero 2 2
  · rw [lobattoIntervalNode_eq_cos]
    simp [Real.cos_pi_div_two]
  · exact lobattoIntervalNode_last (by norm_num) 2

/-- **Concrete `N = 2, l = 2` exact differentiation witness**: `lobattoDiffMatrix 2 2`
differentiates `X ^ 2` exactly at all three nodes `![0, 1, 2]` to `![0, 2, 4]`. -/
theorem lobattoDiffMatrix_two_two_mulVec_sq :
    lobattoDiffMatrix 2 2 *ᵥ
        (fun k ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval (lobattoIntervalNode 2 2 k)) =
      ![0, 2, 4] := by
  ext i
  rw [lobattoDiffMatrix_mulVec_eval (by norm_num) (by simp) i]
  have hderiv : Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ 2) =
      Polynomial.C 2 * Polynomial.X := by
    rw [Polynomial.derivative_X_pow]
    norm_num
  rw [hderiv, lobattoIntervalNode_two_two]
  fin_cases i <;> simp; norm_num

end LobattoInterval

end Polynomial.Chebyshev

end

end PaperLib

end
