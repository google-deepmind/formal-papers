module

public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Spline
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Data.Nat.Dist

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Global Septic Hermite Collocation Matrices, Invertibility, and Crank–Nicolson $L^2$ Contraction

Global reduced homogeneous-Dirichlet septic Hermite collocation operators on `Fin (6 * N)` for an
arbitrary $N$-element uniform partition, $13$-banded sparsity (`Nat.dist ≤ 6`), unconditional
invertibility of the collocation value matrix `collocMatrix` for every nonzero mesh step `h ≠ 0`
and every $6$-tuple of pairwise distinct interior collocation nodes in `(0, 1)`, exact degree-$12$
$6$-point Gauss–Legendre quadrature remainder and discrete integration-by-parts energy identities,
unconditional invertibility of the Crank–Nicolson step matrix `cnLeftMatrix` (`0 < dt`), discrete
weighted $L^2$ contraction for Crank–Nicolson trajectories, a concrete one-element non-vacuity
example, and a boundary-necessity counterexample.

## Main definitions

* `PaperLib.NumericalAnalysis.HermiteCollocation.collocRowEquiv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocScaledSecondDerivMatrix`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.cnLeftMatrix`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.cnRightMatrix`: canonical row bijection
  `Fin N × Fin 6 ≃ Fin (6 * N)` and reduced homogeneous-Dirichlet collocation value, scaled
  second-derivative, and Crank–Nicolson left/right step matrices.
* `PaperLib.NumericalAnalysis.HermiteCollocation.gl6NodalPoly`: monic degree-$6$ nodal polynomial
  of the $6$-point Gauss–Legendre quadrature nodes on `[0, 1]`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.collocWeightedInner`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocWeightedNormSq`: Gauss–Legendre weighted
  discrete $L^2$ inner product and squared norm on `Fin (6 * N) → ℝ`.

## Main results

* Matrix-vector evaluation formulas connecting reduced Dirichlet vectors to `septicSpline` and
  `thetaWeight 0`: `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix_mulVec_apply`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix_mulVec_eq_septicSpline`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocScaledSecondDerivMatrix_mulVec_apply`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocScaledSecondDerivMatrix_mulVec_eq_elemEval`,
  and `collocScaledSecondDerivMatrix_mulVec_eq_septicSpline` (in namespace
  `PaperLib.NumericalAnalysis.HermiteCollocation`), along with `cnLeftMatrix_mulVec_apply`,
  `cnRightMatrix_mulVec_apply`, and `cnLeftMatrix_mulVec_eq_cnRightMatrix_iff`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix_eq_zero_of_dist_gt`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.collocScaledSecondDerivMatrix_eq_zero_of_dist_gt`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.cnLeftMatrix_eq_zero_of_dist_gt`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.cnRightMatrix_eq_zero_of_dist_gt`:
  bandwidth-$13$ vanishing outside `Nat.dist r.val c.val ≤ 6`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix_mulVec_injective`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.isUnit_collocMatrix`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.isUnit_det_collocMatrix`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.existsUnique_collocMatrix_mulVec`: universal
  invertibility of `collocMatrix` for all `N : ℕ`, `h ≠ 0`, and injective nodes in `(0, 1)`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.integral_sub_gaussLegendre6_eq_coeff_twelve`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.gaussLegendre6_neg_mul_secondDeriv_eq`: $6$-point
  Gauss–Legendre degree-$12$ quadrature remainder and integration-by-parts energy identity for
  polynomials of degree at most $7$.
* Telescoping Dirichlet integration by parts and definiteness (in
  `PaperLib.NumericalAnalysis.HermiteCollocation`): `collocWeightedInner_sub_thetaWeight`,
  `collocWeightedInner_collocMatrix_neg_secondDeriv_eq`,
  `collocWeightedInner_collocMatrix_neg_secondDeriv_nonneg`, and
  `collocWeightedNormSq_collocMatrix_eq_zero_iff`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.isUnit_cnLeftMatrix_gaussLegendre`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.isUnit_det_cnLeftMatrix_gaussLegendre`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.existsUnique_cnLeftMatrix_gaussLegendre_mulVec`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.crankNicolson_gaussLegendre_l2_contraction`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.crankNicolson_gaussLegendre_l2_contraction_iter`:
  unconditional Crank–Nicolson invertibility and single-step / $n$-step $L^2$ contraction for
  `0 < dt`.
* `PaperLib.NumericalAnalysis.HermiteCollocation.exists_gl_ibp_energy_neg_without_dirichlet`:
  boundary-necessity counterexample (complementing the one-element non-vacuity example).

## References

* Carl de Boor and Blair Swartz, *Collocation at Gaussian points*, SIAM J. Numer. Anal. **10**
  (1973), `doi:10.1137/0710052`.
* Jim Douglas and Todd Dupont, *Collocation Methods for Parabolic Equations in a Single Space
  Variable*, Lecture Notes in Mathematics **385**, Springer, 1974, `doi:10.1007/bfb0057337`.
* Bernard Bialecki and Graeme Fairweather, *Orthogonal spline collocation methods for partial
  differential equations*, J. Comput. Appl. Math. **128** (2001),
  `doi:10.1016/s0377-0427(00)00509-4`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
* Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, *A Robust Septic Hermite Collocation
  technique for Dirichlet Boundary Condition Heat Conduction Equation*, arXiv:2312.05042 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Polynomial

namespace PaperLib.NumericalAnalysis.HermiteCollocation

open _root_.NumericalAnalysis

/-! ### Section 1: Collocation Row Indexing, Global Dirichlet Matrices, and Bandedness -/

/-- Canonical bijection flattening `(k, i) : Fin N × Fin 6` (element index and local collocation
node index) to global row index `6 * k + i` in `Fin (6 * N)`. -/
def collocRowEquiv {N : ℕ} : Fin N × Fin 6 ≃ Fin (6 * N) where
  toFun p := ⟨6 * p.1.val + p.2.val, by omega⟩
  invFun r :=
    (⟨r.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩,
     ⟨r.val % 6, Nat.mod_lt r.val (by decide)⟩)
  left_inv p := by
    have hp2 : p.2.val < 6 := p.2.isLt
    ext
    · simp only
      omega
    · simp only
      omega
  right_inv r := by
    ext
    simp only
    omega

/-- Definitional expansion of `collocRowEquiv` on `(k, i)`. -/
theorem collocRowEquiv_def {N : ℕ} (k : Fin N) (i : Fin 6) :
    collocRowEquiv (k, i) = ⟨6 * k.val + i.val, by omega⟩ := by rfl

/-- Definitional expansion of `collocRowEquiv.symm` on `r`. -/
theorem collocRowEquiv_symm_def {N : ℕ} (r : Fin (6 * N)) :
    collocRowEquiv.symm r =
      (⟨r.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩,
       ⟨r.val % 6, Nat.mod_lt r.val (by decide)⟩) := by rfl

@[simp, grind =]
theorem collocRowEquiv_apply_val {N : ℕ} (k : Fin N) (i : Fin 6) :
    (collocRowEquiv (k, i)).val = 6 * k.val + i.val := by rfl

@[simp, grind =]
theorem collocRowEquiv_symm_apply_fst {N : ℕ} (r : Fin (6 * N)) :
    (collocRowEquiv.symm r).1 = ⟨r.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ := by rfl

@[simp, grind =]
theorem collocRowEquiv_symm_apply_snd {N : ℕ} (r : Fin (6 * N)) :
    (collocRowEquiv.symm r).2 = ⟨r.val % 6, Nat.mod_lt r.val (by decide)⟩ := by rfl

/-- Global reduced homogeneous-Dirichlet septic Hermite collocation value matrix `W` of size
`(6 * N) × (6 * N)` at step `h` and reference nodes `ξ : Fin 6 → ℝ`. -/
def collocMatrix (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) :
    Matrix (Fin (6 * N)) (Fin (6 * N)) ℝ :=
  Matrix.of fun r j ↦ ∑ m : Fin 8,
    if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
      (septicBasis h m).eval (ξ (collocRowEquiv.symm r).2)
    else 0

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.collocMatrix`. -/
theorem collocMatrix_def (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) :
    collocMatrix N h ξ = Matrix.of fun r j ↦ ∑ m : Fin 8,
      if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
        (septicBasis h m).eval (ξ (collocRowEquiv.symm r).2)
      else 0 := by rfl

@[grind =]
theorem collocMatrix_apply (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) (r j : Fin (6 * N)) :
    collocMatrix N h ξ r j = ∑ m : Fin 8,
      if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
        (septicBasis h m).eval (ξ (collocRowEquiv.symm r).2)
      else 0 := by rfl

/-- Global reduced homogeneous-Dirichlet septic Hermite scaled second-derivative collocation matrix
`B` (`h ^ 2 * u''`) of size `(6 * N) × (6 * N)`. -/
def collocScaledSecondDerivMatrix (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) :
    Matrix (Fin (6 * N)) (Fin (6 * N)) ℝ :=
  Matrix.of fun r j ↦ ∑ m : Fin 8,
    if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
      (septicBasisSecondDeriv h m).eval (ξ (collocRowEquiv.symm r).2)
    else 0

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.collocScaledSecondDerivMatrix`. -/
theorem collocScaledSecondDerivMatrix_def (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) :
    collocScaledSecondDerivMatrix N h ξ = Matrix.of fun r j ↦ ∑ m : Fin 8,
      if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
        (septicBasisSecondDeriv h m).eval (ξ (collocRowEquiv.symm r).2)
      else 0 := by rfl

@[grind =]
theorem collocScaledSecondDerivMatrix_apply (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ)
    (r j : Fin (6 * N)) :
    collocScaledSecondDerivMatrix N h ξ r j = ∑ m : Fin 8,
      if elemDofIndex (collocRowEquiv.symm r).1 m = dirichletToFull j then
        (septicBasisSecondDeriv h m).eval (ξ (collocRowEquiv.symm r).2)
      else 0 := by rfl

/-- Crank–Nicolson left-hand-side collocation step matrix
`(1 / dt) • collocMatrix N h ξ - (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ`. -/
def cnLeftMatrix (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) :
    Matrix (Fin (6 * N)) (Fin (6 * N)) ℝ :=
  (1 / dt) • collocMatrix N h ξ - (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.cnLeftMatrix`. -/
theorem cnLeftMatrix_def (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) :
    cnLeftMatrix N dt α h ξ =
      (1 / dt) • collocMatrix N h ξ -
        (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ := by rfl

@[grind =]
theorem cnLeftMatrix_apply (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (r j : Fin (6 * N)) :
    cnLeftMatrix N dt α h ξ r j =
      (1 / dt) * collocMatrix N h ξ r j -
        (α ^ 2 / (2 * h ^ 2)) * collocScaledSecondDerivMatrix N h ξ r j := by rfl

/-- Crank–Nicolson right-hand-side collocation step matrix
`(1 / dt) • collocMatrix N h ξ + (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ`. -/
def cnRightMatrix (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) :
    Matrix (Fin (6 * N)) (Fin (6 * N)) ℝ :=
  (1 / dt) • collocMatrix N h ξ + (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.cnRightMatrix`. -/
theorem cnRightMatrix_def (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) :
    cnRightMatrix N dt α h ξ =
      (1 / dt) • collocMatrix N h ξ +
        (α ^ 2 / (2 * h ^ 2)) • collocScaledSecondDerivMatrix N h ξ := by rfl

@[grind =]
theorem cnRightMatrix_apply (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (r j : Fin (6 * N)) :
    cnRightMatrix N dt α h ξ r j =
      (1 / dt) * collocMatrix N h ξ r j +
        (α ^ 2 / (2 * h ^ 2)) * collocScaledSecondDerivMatrix N h ξ r j := by rfl

private lemma fullToDirichlet_eq_some_iff {N : ℕ} (g : Fin (6 * N + 2)) (j : Fin (6 * N)) :
    fullToDirichlet g = some j ↔ dirichletToFull j = g := by
  constructor
  · intro hg
    have hjN : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by
      rw [hN0, mul_zero] at j
      exact Fin.elim0 j
    rw [fullToDirichlet_def] at hg
    split_ifs at hg with h1 h2
    · obtain ⟨rfl⟩ := Option.some.inj hg
      rw [dirichletToFull_def]
      split_ifs with hlt
      · ext; simp; omega
      · exfalso; apply hlt; simp; omega
    · obtain ⟨rfl⟩ := Option.some.inj hg
      rw [dirichletToFull_def]
      split_ifs with hlt
      · simp at hlt
      · ext; simp; omega
  · rintro rfl
    exact fullToDirichlet_dirichletToFull j

private lemma sum_ite_dirichletToFull_eq_padDirichletDofs {N : ℕ} (c : Fin (6 * N) → ℝ)
    (g : Fin (6 * N + 2)) (w : ℝ) :
    (∑ j : Fin (6 * N), if g = dirichletToFull j then w * c j else 0) =
      padDirichletDofs N c g * w := by
  rw [padDirichletDofs_def]
  cases hft : fullToDirichlet g with
  | none =>
    rw [zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hgj ↦ ?_
    exfalso
    have hsome : fullToDirichlet g = some j := (fullToDirichlet_eq_some_iff g j).mpr hgj.symm
    rw [hft] at hsome
    cases hsome
  | some j₀ =>
    have hgj₀ : g = dirichletToFull j₀ := ((fullToDirichlet_eq_some_iff g j₀).mp hft).symm
    have hiff : ∀ j : Fin (6 * N), g = dirichletToFull j ↔ j = j₀ := fun j ↦ by
      rw [hgj₀]
      exact ⟨fun heq ↦ (dirichletToFull_injective N heq).symm, fun heq ↦ by rw [heq]⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq' Finset.univ j₀ fun j ↦ w * c j, ite_eq_left (Finset.mem_univ j₀),
      mul_comm]

private lemma mulVec_colloc_sum_helper {N : ℕ} (basis : Fin 8 → ℝ[X]) (ξ : Fin 6 → ℝ)
    (c : Fin (6 * N) → ℝ) (k : Fin N) (i : Fin 6) :
    ∑ j : Fin (6 * N),
        (∑ m : Fin 8,
          if elemDofIndex k m = dirichletToFull j then (basis m).eval (ξ i) else 0) * c j =
      ∑ m : Fin 8, padDirichletDofs N c (elemDofIndex k m) * (basis m).eval (ξ i) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact sum_ite_dirichletToFull_eq_padDirichletDofs c (elemDofIndex k m) ((basis m).eval (ξ i))

/-- Entrywise evaluation of `(collocMatrix N h ξ).mulVec c` at row `collocRowEquiv (k, i)`. -/
theorem collocMatrix_mulVec_apply (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ)
    (k : Fin N) (i : Fin 6) :
    (collocMatrix N h ξ).mulVec c (collocRowEquiv (k, i)) =
      ∑ m : Fin 8, padDirichletDofs N c (elemDofIndex k m) * (septicBasis h m).eval (ξ i) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [collocMatrix_apply, Equiv.symm_apply_apply]
  exact mulVec_colloc_sum_helper (septicBasis h) ξ c k i

/-- On a uniform partition `[x_l, x_r]` with `x_l < x_r` and `0 < N`, evaluating
`(collocMatrix N h ξ).mulVec c` at `(k, i)` with `ξ i ∈ [0, 1]` yields the global spline value
`septicSpline x_l x_r hN (padDirichletDofs N c) (x_k + h * ξ i)`. -/
theorem collocMatrix_mulVec_eq_septicSpline {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ}
    (hN : 0 < N) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ) (k : Fin N) {i : Fin 6}
    (hξi : ξ i ∈ Set.Icc (0 : ℝ) 1) :
    (collocMatrix N (meshStep x_l x_r N) ξ).mulVec c (collocRowEquiv (k, i)) =
      septicSpline x_l x_r hN (padDirichletDofs N c)
        (meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i) := by
  have hh_ne : meshStep x_l x_r N ≠ 0 := meshStep_ne_zero hxr.ne hN
  let x := meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i
  have hloc : localCoord x_l x_r N k x = ξ i := by
    dsimp only [x]
    rw [localCoord_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_ne]
  have hmem : x ∈ elemCell x_l x_r N k :=
    (localCoord_mem_Icc_iff hxr k x).mp (by rwa [hloc])
  rw [septicSpline_eqOn_elemCell hxr hN (padDirichletDofs N c) k hmem, elemEval_def, hloc,
    collocMatrix_mulVec_apply]
  simp only [elemLocalVec_apply]

/-- Entrywise evaluation of `(collocScaledSecondDerivMatrix N h ξ).mulVec c` at row
`collocRowEquiv (k, i)`. -/
theorem collocScaledSecondDerivMatrix_mulVec_apply (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ)
    (c : Fin (6 * N) → ℝ) (k : Fin N) (i : Fin 6) :
    (collocScaledSecondDerivMatrix N h ξ).mulVec c (collocRowEquiv (k, i)) =
      ∑ m : Fin 8,
        padDirichletDofs N c (elemDofIndex k m) * (septicBasisSecondDeriv h m).eval (ξ i) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [collocScaledSecondDerivMatrix_apply, Equiv.symm_apply_apply]
  exact mulVec_colloc_sum_helper (septicBasisSecondDeriv h) ξ c k i

/-- When `x_l ≠ x_r`, `(collocScaledSecondDerivMatrix N h ξ).mulVec c (collocRowEquiv (k, i))`
equals `h ^ 2 * elemEvalSecondDeriv x_l x_r (padDirichletDofs N c) k (x_k + h * ξ i)`. -/
theorem collocScaledSecondDerivMatrix_mulVec_eq_elemEval {x_l x_r : ℝ}
    (hxr : x_l ≠ x_r) {N : ℕ} (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ) (k : Fin N)
    (i : Fin 6) :
    (collocScaledSecondDerivMatrix N (meshStep x_l x_r N) ξ).mulVec c (collocRowEquiv (k, i)) =
      (meshStep x_l x_r N) ^ 2 *
        elemEvalSecondDeriv x_l x_r (padDirichletDofs N c) k
          (meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hh_ne : meshStep x_l x_r N ≠ 0 := meshStep_ne_zero hxr hN
  have hloc : localCoord x_l x_r N k (meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i) =
      ξ i := by
    rw [localCoord_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_ne]
  rw [elemEvalSecondDeriv_def, hloc, mul_div_cancel₀ _ (pow_ne_zero 2 hh_ne),
    collocScaledSecondDerivMatrix_mulVec_apply]
  simp only [elemLocalVec_apply]

/-- When `x_l < x_r`, `0 < N`, and `ξ i ∈ (0, 1)`, `(collocScaledSecondDerivMatrix N h ξ).mulVec c`
at `(k, i)` equals `h ^ 2 * deriv (deriv (septicSpline x_l x_r hN (padDirichletDofs N c)))` at
`x_k + h * ξ i`. -/
theorem collocScaledSecondDerivMatrix_mulVec_eq_septicSpline {x_l x_r : ℝ}
    (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ) (k : Fin N)
    {i : Fin 6} (hξi : ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    (collocScaledSecondDerivMatrix N (meshStep x_l x_r N) ξ).mulVec c (collocRowEquiv (k, i)) =
      (meshStep x_l x_r N) ^ 2 *
        deriv (deriv (septicSpline x_l x_r hN (padDirichletDofs N c)))
          (meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i) := by
  set x : ℝ := meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i
  have hh_ne : meshStep x_l x_r N ≠ 0 := meshStep_ne_zero hxr.ne hN
  have hloc : localCoord x_l x_r N k x = ξ i := by
    dsimp only [x]
    rw [localCoord_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_ne]
  have hx_Ioo_elem : x ∈ Set.Ioo (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1)) :=
    (localCoord_mem_Ioo_iff hxr k x).mp (hloc ▸ hξi)
  have hmono := meshNode_mono hxr.le N
  have hx_Ioo_dom : x ∈ Set.Ioo x_l x_r := by
    refine ⟨lt_of_le_of_lt ?_ hx_Ioo_elem.1, lt_of_lt_of_le hx_Ioo_elem.2 ?_⟩
    · simpa [meshNode_zero] using hmono (Nat.zero_le k.val)
    · simpa [meshNode_last x_l x_r hN] using hmono k.isLt
  have hd_eq : deriv (septicSpline x_l x_r hN (padDirichletDofs N c)) =ᶠ[nhds x]
      elemEvalDeriv x_l x_r (padDirichletDofs N c) k := by
    filter_upwards [Ioo_mem_nhds hx_Ioo_elem.1 hx_Ioo_elem.2,
      Ioo_mem_nhds hx_Ioo_dom.1 hx_Ioo_dom.2] with y hy_elem hy_dom
    rw [deriv_septicSpline_of_mem_Ioo hxr hN (padDirichletDofs N c) hy_dom,
      septicSplineDeriv_eqOn_elemCell hxr hN (padDirichletDofs N c) k
        ((mem_elemCell_iff x_l x_r N k y).mpr ⟨hy_elem.1.le, hy_elem.2.le⟩)]
  rw [collocScaledSecondDerivMatrix_mulVec_eq_elemEval hxr.ne ξ c k i,
    ← deriv_elemEvalDeriv x_l x_r (padDirichletDofs N c) k x, Filter.EventuallyEq.deriv_eq hd_eq]

/-- Vector form of `(cnLeftMatrix N dt α h ξ).mulVec c`. -/
theorem cnLeftMatrix_mulVec (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ) :
    (cnLeftMatrix N dt α h ξ).mulVec c =
      (1 / dt) • (collocMatrix N h ξ).mulVec c -
        (α ^ 2 / (2 * h ^ 2)) • (collocScaledSecondDerivMatrix N h ξ).mulVec c := by
  ext r
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [cnLeftMatrix_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.mulVec_apply_eq_sum]

/-- Entrywise evaluation of `(cnLeftMatrix N dt α h ξ).mulVec c`. -/
theorem cnLeftMatrix_mulVec_apply (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ)
    (r : Fin (6 * N)) :
    (cnLeftMatrix N dt α h ξ).mulVec c r =
      (1 / dt) * (collocMatrix N h ξ).mulVec c r -
        (α ^ 2 / (2 * h ^ 2)) * (collocScaledSecondDerivMatrix N h ξ).mulVec c r := by
  rw [cnLeftMatrix_mulVec]
  rfl

/-- Vector form of `(cnRightMatrix N dt α h ξ).mulVec c`. -/
theorem cnRightMatrix_mulVec (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ) :
    (cnRightMatrix N dt α h ξ).mulVec c =
      (1 / dt) • (collocMatrix N h ξ).mulVec c +
        (α ^ 2 / (2 * h ^ 2)) • (collocScaledSecondDerivMatrix N h ξ).mulVec c := by
  ext r
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [cnRightMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.mulVec_apply_eq_sum]

/-- Entrywise evaluation of `(cnRightMatrix N dt α h ξ).mulVec c`. -/
theorem cnRightMatrix_mulVec_apply (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ) (c : Fin (6 * N) → ℝ)
    (r : Fin (6 * N)) :
    (cnRightMatrix N dt α h ξ).mulVec c r =
      (1 / dt) * (collocMatrix N h ξ).mulVec c r +
        (α ^ 2 / (2 * h ^ 2)) * (collocScaledSecondDerivMatrix N h ξ).mulVec c r := by
  rw [cnRightMatrix_mulVec]
  rfl

/-- Algebraic equivalence between the Crank–Nicolson collocation system `L c1 = R c0` and the
midpoint-weighted difference form
`(1 / dt) • W (c1 - c0) = (α ^ 2 / h ^ 2) • B (thetaWeight 0 c0 c1)`. -/
theorem cnLeftMatrix_mulVec_eq_cnRightMatrix_iff (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    (c0 c1 : Fin (6 * N) → ℝ) :
    (cnLeftMatrix N dt α h ξ).mulVec c1 = (cnRightMatrix N dt α h ξ).mulVec c0 ↔
      (1 / dt) • (collocMatrix N h ξ).mulVec (c1 - c0) =
        (α ^ 2 / h ^ 2) •
          (collocScaledSecondDerivMatrix N h ξ).mulVec (thetaWeight 0 c0 c1) := by
  have htheta :
      (α ^ 2 / h ^ 2) •
          (collocScaledSecondDerivMatrix N h ξ).mulVec (thetaWeight 0 c0 c1) =
        (α ^ 2 / (2 * h ^ 2)) •
          ((collocScaledSecondDerivMatrix N h ξ).mulVec c0 +
            (collocScaledSecondDerivMatrix N h ξ).mulVec c1) := by
    rw [thetaWeight_zero, Matrix.mulVec_smul, Matrix.mulVec_add, smul_smul]
    congr 1
    ring
  rw [htheta, cnLeftMatrix_mulVec, cnRightMatrix_mulVec, Matrix.mulVec_sub, smul_sub,
    sub_eq_iff_eq_add]
  constructor
  · intro heq
    ext r
    have hr := congrFun heq r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    linarith
  · intro heq
    ext r
    have hr := congrFun heq r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    linarith

private lemma elemDofIndex_ne_dirichletToFull_of_dist_gt {N : ℕ} {r c : Fin (6 * N)}
    (hdist : 6 < Nat.dist r.val c.val) (m : Fin 8) :
    elemDofIndex (collocRowEquiv.symm r).1 m ≠ dirichletToFull c := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [elemDofIndex_val, collocRowEquiv_symm_apply_fst, dirichletToFull_val] at hval
  dsimp only at hval
  have hr_div : 6 * (r.val / 6) + r.val % 6 = r.val := Nat.div_add_mod r.val 6
  have hr_mod : r.val % 6 < 6 := Nat.mod_lt r.val (by decide)
  have hm : m.val < 8 := m.isLt
  have hc : c.val < 6 * N := c.isLt
  have hdiv : r.val / 6 < N := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.dist_eq_max_sub_min] at hdist
  split_ifs at hval <;> omega

/-- `collocMatrix` is $13$-banded: entries vanish whenever `6 < Nat.dist r.val c.val`. -/
theorem collocMatrix_eq_zero_of_dist_gt (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ)
    {r c : Fin (6 * N)} (hdist : 6 < Nat.dist r.val c.val) :
    collocMatrix N h ξ r c = 0 := by
  rw [collocMatrix_apply]
  exact Finset.sum_eq_zero fun m _ ↦
    ite_eq_right (elemDofIndex_ne_dirichletToFull_of_dist_gt hdist m)

/-- `collocScaledSecondDerivMatrix` is $13$-banded: entries vanish whenever
`6 < Nat.dist r.val c.val`. -/
theorem collocScaledSecondDerivMatrix_eq_zero_of_dist_gt (N : ℕ) (h : ℝ) (ξ : Fin 6 → ℝ)
    {r c : Fin (6 * N)} (hdist : 6 < Nat.dist r.val c.val) :
    collocScaledSecondDerivMatrix N h ξ r c = 0 := by
  rw [collocScaledSecondDerivMatrix_apply]
  exact Finset.sum_eq_zero fun m _ ↦
    ite_eq_right (elemDofIndex_ne_dirichletToFull_of_dist_gt hdist m)

/-- `cnLeftMatrix` is $13$-banded: entries vanish whenever `6 < Nat.dist r.val c.val`. -/
theorem cnLeftMatrix_eq_zero_of_dist_gt (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    {r c : Fin (6 * N)} (hdist : 6 < Nat.dist r.val c.val) :
    cnLeftMatrix N dt α h ξ r c = 0 := by
  rw [cnLeftMatrix_apply, collocMatrix_eq_zero_of_dist_gt N h ξ hdist,
    collocScaledSecondDerivMatrix_eq_zero_of_dist_gt N h ξ hdist, mul_zero, mul_zero, sub_self]

/-- `cnRightMatrix` is $13$-banded: entries vanish whenever `6 < Nat.dist r.val c.val`. -/
theorem cnRightMatrix_eq_zero_of_dist_gt (N : ℕ) (dt α h : ℝ) (ξ : Fin 6 → ℝ)
    {r c : Fin (6 * N)} (hdist : 6 < Nat.dist r.val c.val) :
    cnRightMatrix N dt α h ξ r c = 0 := by
  rw [cnRightMatrix_apply, collocMatrix_eq_zero_of_dist_gt N h ξ hdist,
    collocScaledSecondDerivMatrix_eq_zero_of_dist_gt N h ξ hdist, mul_zero, mul_zero, add_zero]

/-! ### Section 2: Universal Invertibility of `collocMatrix` -/

private lemma nodalPoly_endpoint_signs {ξ : Fin 6 → ℝ} (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    let q : ℝ[X] := ∏ i : Fin 6, (X - C (ξ i))
    0 < q.eval 0 ∧ q.derivative.eval 0 < 0 ∧ 0 < q.eval 1 ∧ 0 < q.derivative.eval 1 := by
  intro q
  have hq0 : q.eval 0 = ∏ i : Fin 6, ξ i := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg]
    norm_num
  have hq0_pos : 0 < q.eval 0 := by
    rw [hq0]
    exact Finset.prod_pos fun i _ ↦ (hξ_Ioo i).1
  have hq1_pos : 0 < q.eval 1 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hξ_Ioo i).2
  have hq_deriv :
      q.derivative = ∑ i : Fin 6, ∏ j ∈ Finset.univ.erase i, (X - C (ξ j)) := by
    dsimp only [q]
    rw [derivative_prod_finset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hqd0_neg : q.derivative.eval 0 < 0 := by
    rw [hq_deriv, eval_finsetSum]
    have heval : (∑ i : Fin 6, (∏ j ∈ Finset.univ.erase i, (X - C (ξ j))).eval 0) =
        -(∑ i : Fin 6, ∏ j ∈ Finset.univ.erase i, ξ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg]
      have hcard : (Finset.univ.erase i).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      norm_num
    rw [heval, neg_lt_zero]
    exact Finset.sum_pos
      (fun i _ ↦ Finset.prod_pos fun j _ ↦ (hξ_Ioo j).1) Finset.univ_nonempty
  have hqd1_pos : 0 < q.derivative.eval 1 := by
    rw [hq_deriv, eval_finsetSum]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hξ_Ioo j).2
  exact ⟨hq0_pos, hqd0_neg, hq1_pos, hqd1_pos⟩

private lemma eq_linear_mul_nodal_of_roots {p : ℝ[X]} (hp_deg : p.natDegree ≤ 7)
    {ξ : Fin 6 → ℝ} (hξ_inj : Function.Injective ξ) (hp_root : ∀ i : Fin 6, p.eval (ξ i) = 0) :
    ∃ lam mu : ℝ,
      p = (C lam * (1 - X) + C mu * X) * ∏ i : Fin 6, (X - C (ξ i)) := by
  let q : ℝ[X] := ∏ i : Fin 6, (X - C (ξ i))
  have hdvd : q ∣ p :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hξ_inj)
      fun i ↦ dvd_iff_isRoot.mpr (hp_root i)
  rcases hdvd with ⟨r, hp_eq⟩
  have hq_monic : q.Monic := monic_prod_X_sub_C ξ Finset.univ
  have hq_deg : q.natDegree = 6 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (ξ i))]
    simp
  have hr_deg : r.natDegree ≤ 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hmul_deg := natDegree_mul hq_monic.ne_zero hr0
      rw [← hp_eq, hq_deg] at hmul_deg
      omega
  have hr_eq : r = C (r.eval 0) * (1 - X) + C (r.eval 1) * X := by
    have hr_sum : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      conv_lhs => rw [r.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr_deg)]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hr0 : r.eval 0 = r.coeff 0 := by
      simpa using congrArg (eval 0) hr_sum
    have hr1 : r.eval 1 = r.coeff 0 + r.coeff 1 := by
      simpa using congrArg (eval 1) hr_sum
    calc
      r = C (r.coeff 0) + C (r.coeff 1) * X := hr_sum
      _ = C (r.coeff 0) * (1 - X) + C (r.coeff 0 + r.coeff 1) * X := by
        simp only [map_add]
        ring
      _ = C (r.eval 0) * (1 - X) + C (r.eval 1) * X := by rw [hr0, hr1]
  refine ⟨r.eval 0, r.eval 1, ?_⟩
  rw [hp_eq, mul_comm q r, ← hr_eq]

private lemma linear_mul_nodal_endpoint_step {p q : ℝ[X]} {lam mu : ℝ}
    (hp : p = (C lam * (1 - X) + C mu * X) * q)
    (hq0 : 0 < q.eval 0) (hqd0 : q.derivative.eval 0 < 0)
    (hq1 : 0 < q.eval 1) (hqd1 : 0 < q.derivative.eval 1) :
    (0 ≤ p.eval 0 → 0 < p.derivative.eval 0 → 0 < p.eval 1 ∧ 0 < p.derivative.eval 1) ∧
      (p.eval 0 = 0 → p.derivative.eval 0 = 0 → p = 0) := by
  let L : ℝ[X] := C lam * (1 - X) + C mu * X
  have hpL : p = L * q := hp
  have hL0 : L.eval 0 = lam := by simp [L]
  have hL1 : L.eval 1 = mu := by simp [L]
  have hLd : L.derivative = C (mu - lam) := by
    simp only [L, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_one, derivative_X, mul_one, map_sub]
    ring
  have hp0 : p.eval 0 = lam * q.eval 0 := by rw [hpL, eval_mul, hL0]
  have hp1 : p.eval 1 = mu * q.eval 1 := by rw [hpL, eval_mul, hL1]
  have hpd0 : p.derivative.eval 0 = (mu - lam) * q.eval 0 + lam * q.derivative.eval 0 := by
    rw [hpL, derivative_mul, eval_add, eval_mul, eval_mul, hLd, eval_C, hL0]
  have hpd1 : p.derivative.eval 1 = (mu - lam) * q.eval 1 + mu * q.derivative.eval 1 := by
    rw [hpL, derivative_mul, eval_add, eval_mul, eval_mul, hLd, eval_C, hL1]
  constructor
  · intro h0 hd0
    rw [hp0] at h0
    rw [hpd0] at hd0
    have hlam : 0 ≤ lam := nonneg_of_mul_nonneg_left h0 hq0
    have hlam_qd : lam * q.derivative.eval 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hqd0.le
    have hdiff_mul : 0 < (mu - lam) * q.eval 0 := by linarith
    have hdiff : 0 < mu - lam := pos_of_mul_pos_left hdiff_mul hq0.le
    have hmu : 0 < mu := by linarith
    rw [hp1, hpd1]
    exact ⟨mul_pos hmu hq1, add_pos (mul_pos hdiff hq1) (mul_pos hmu hqd1)⟩
  · intro h0 hd0
    rw [hp0] at h0
    have hlam : lam = 0 := (mul_eq_zero.mp h0).resolve_right hq0.ne'
    rw [hpd0, hlam, sub_zero, zero_mul, add_zero] at hd0
    have hmu : mu = 0 := (mul_eq_zero.mp hd0).resolve_right hq0.ne'
    simp [hpL, L, hlam, hmu]

private def elemHermitePoly {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ) (k : Fin N) : ℝ[X] :=
  ∑ m : Fin 8, a (elemDofIndex k m) • septicBasis h m

private lemma natDegree_elemHermitePoly_le {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    (elemHermitePoly h a k).natDegree ≤ 7 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_
  exact (natDegree_smul_le _ _).trans (natDegree_septicBasis_le h m)

private lemma elemHermitePoly_eval_zero {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    (elemHermitePoly h a k).eval 0 = a (elemDofIndex k 0) := by
  simp [elemHermitePoly, eval_finsetSum]

private lemma elemHermitePoly_deriv_eval_zero {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) :
    (elemHermitePoly h a k).derivative.eval 0 = h * a (elemDofIndex k 1) := by
  simp only [elemHermitePoly, derivative_sum, derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, septicBasis_deriv_eval_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [mul_comm]

private lemma elemHermitePoly_eval_one {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    (elemHermitePoly h a k).eval 1 = a (elemDofIndex k 6) := by
  simp [elemHermitePoly, eval_finsetSum]

private lemma elemHermitePoly_deriv_eval_one {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) :
    (elemHermitePoly h a k).derivative.eval 1 = h * a (elemDofIndex k 7) := by
  simp only [elemHermitePoly, derivative_sum, derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, septicBasis_deriv_eval_one, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [mul_comm]

private lemma elemHermitePoly_neg {N : ℕ} (h : ℝ) (a : Fin (6 * N + 2) → ℝ) (k : Fin N) :
    elemHermitePoly h (-a) k = -(elemHermitePoly h a k) := by
  simp [elemHermitePoly, Finset.sum_neg_distrib]

private lemma elemHermitePoly_deriv_eval_zero_nonpos_of_colloc_zero {N : ℕ} (h : ℝ)
    {ξ : Fin 6 → ℝ} (hξ_inj : Function.Injective ξ) (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1)
    {a : Fin (6 * N + 2) → ℝ} (ha0 : a 0 = 0) (ha6N : a ⟨6 * N, by omega⟩ = 0)
    (hcolloc : ∀ (k : Fin N) (i : Fin 6), (elemHermitePoly h a k).eval (ξ i) = 0)
    (hN : 0 < N) :
    (elemHermitePoly h a ⟨0, hN⟩).derivative.eval 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hq0, hqd0, hq1, hqd1⟩ := nodalPoly_endpoint_signs hξ_Ioo
  have hstep : ∀ (j : ℕ) (hj : j < N),
      0 < (elemHermitePoly h a ⟨j, hj⟩).eval 1 ∧
        0 < (elemHermitePoly h a ⟨j, hj⟩).derivative.eval 1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨lam, mu, hp_eq⟩ := eq_linear_mul_nodal_of_roots
        (natDegree_elemHermitePoly_le h a ⟨0, hj⟩) hξ_inj (hcolloc ⟨0, hj⟩)
      have h0_eq : (elemHermitePoly h a ⟨0, hj⟩).eval 0 = 0 := by
        rw [elemHermitePoly_eval_zero, elemDofIndex_zero_zero hj, ha0]
      exact (linear_mul_nodal_endpoint_step hp_eq hq0 hqd0 hq1 hqd1).1 h0_eq.ge hlt
    | succ j ih =>
      intro hj
      have hj_lt : j < N := Nat.lt_of_succ_lt hj
      obtain ⟨hprev_val, hprev_deriv⟩ := ih hj_lt
      obtain ⟨lam, mu, hp_eq⟩ := eq_linear_mul_nodal_of_roots
        (natDegree_elemHermitePoly_le h a ⟨j + 1, hj⟩) hξ_inj (hcolloc ⟨j + 1, hj⟩)
      have hcurr_val : 0 ≤ (elemHermitePoly h a ⟨j + 1, hj⟩).eval 0 := by
        rw [elemHermitePoly_eval_zero, ← elemDofIndex_six ⟨j, hj_lt⟩ hj,
          ← elemHermitePoly_eval_one h a ⟨j, hj_lt⟩]
        exact hprev_val.le
      have hcurr_deriv : 0 < (elemHermitePoly h a ⟨j + 1, hj⟩).derivative.eval 0 := by
        rw [elemHermitePoly_deriv_eval_zero, ← elemDofIndex_seven ⟨j, hj_lt⟩ hj,
          ← elemHermitePoly_deriv_eval_one h a ⟨j, hj_lt⟩]
        exact hprev_deriv
      exact (linear_mul_nodal_endpoint_step hp_eq hq0 hqd0 hq1 hqd1).1 hcurr_val hcurr_deriv
  have hlast := (hstep (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)).1
  rw [elemHermitePoly_eval_one, elemDofIndex_last_six hN, ha6N] at hlast
  exact lt_irrefl 0 hlast

/-- Universal injectivity of `(collocMatrix N h ξ).mulVec` for every `N : ℕ`, every `h ≠ 0`,
and every `6`-tuple `ξ` of pairwise distinct nodes in `(0, 1)`. -/
theorem collocMatrix_mulVec_injective {N : ℕ} {h : ℝ} (hh : h ≠ 0) {ξ : Fin 6 → ℝ}
    (hξ_inj : Function.Injective ξ) (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (collocMatrix N h ξ).mulVec := by
  by_cases hN0 : N = 0
  · subst hN0
    intro c1 c2 _
    ext j
    have : j.val < 6 * 0 := j.isLt
    omega
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  intro c1 c2 h12
  rw [← sub_eq_zero]
  have hc : (collocMatrix N h ξ).mulVec (c1 - c2) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  generalize c1 - c2 = c at hc ⊢
  let a : Fin (6 * N + 2) → ℝ := padDirichletDofs N c
  have hcolloc : ∀ (k : Fin N) (i : Fin 6), (elemHermitePoly h a k).eval (ξ i) = 0 := by
    intro k i
    have hrow := congrFun hc (collocRowEquiv (k, i))
    rw [collocMatrix_mulVec_apply] at hrow
    simpa [elemHermitePoly, eval_finsetSum, a] using hrow
  have hcolloc_neg : ∀ (k : Fin N) (i : Fin 6), (elemHermitePoly h (-a) k).eval (ξ i) = 0 := by
    intro k i
    rw [elemHermitePoly_neg, eval_neg, hcolloc k i, neg_zero]
  have hnonpos : (elemHermitePoly h a ⟨0, hN⟩).derivative.eval 0 ≤ 0 :=
    elemHermitePoly_deriv_eval_zero_nonpos_of_colloc_zero h hξ_inj hξ_Ioo
      (padDirichletDofs_zero_left N c) (padDirichletDofs_zero_right N c) hcolloc hN
  have hnonneg : 0 ≤ (elemHermitePoly h a ⟨0, hN⟩).derivative.eval 0 := by
    have hneg_nonpos := elemHermitePoly_deriv_eval_zero_nonpos_of_colloc_zero h hξ_inj hξ_Ioo
      (by simp [a]) (by simp [a]) hcolloc_neg hN
    rw [elemHermitePoly_neg, derivative_neg, eval_neg] at hneg_nonpos
    linarith
  have hd0_zero : (elemHermitePoly h a ⟨0, hN⟩).derivative.eval 0 = 0 :=
    le_antisymm hnonpos hnonneg
  obtain ⟨hq0, hqd0, hq1, hqd1⟩ := nodalPoly_endpoint_signs hξ_Ioo
  have hpoly_zero : ∀ (j : ℕ) (hj : j < N), elemHermitePoly h a ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨lam, mu, hp_eq⟩ := eq_linear_mul_nodal_of_roots
        (natDegree_elemHermitePoly_le h a ⟨0, hj⟩) hξ_inj (hcolloc ⟨0, hj⟩)
      have h0_eq : (elemHermitePoly h a ⟨0, hj⟩).eval 0 = 0 := by
        rw [elemHermitePoly_eval_zero, elemDofIndex_zero_zero hj]
        exact padDirichletDofs_zero_left N c
      exact (linear_mul_nodal_endpoint_step hp_eq hq0 hqd0 hq1 hqd1).2 h0_eq hd0_zero
    | succ j ih =>
      intro hj
      have hj_lt : j < N := Nat.lt_of_succ_lt hj
      have hprev : elemHermitePoly h a ⟨j, hj_lt⟩ = 0 := ih hj_lt
      obtain ⟨lam, mu, hp_eq⟩ := eq_linear_mul_nodal_of_roots
        (natDegree_elemHermitePoly_le h a ⟨j + 1, hj⟩) hξ_inj (hcolloc ⟨j + 1, hj⟩)
      have hcurr_val : (elemHermitePoly h a ⟨j + 1, hj⟩).eval 0 = 0 := by
        rw [elemHermitePoly_eval_zero, ← elemDofIndex_six ⟨j, hj_lt⟩ hj,
          ← elemHermitePoly_eval_one h a ⟨j, hj_lt⟩, hprev, eval_zero]
      have hcurr_deriv : (elemHermitePoly h a ⟨j + 1, hj⟩).derivative.eval 0 = 0 := by
        rw [elemHermitePoly_deriv_eval_zero, ← elemDofIndex_seven ⟨j, hj_lt⟩ hj,
          ← elemHermitePoly_deriv_eval_one h a ⟨j, hj_lt⟩, hprev, derivative_zero, eval_zero]
      exact (linear_mul_nodal_endpoint_step hp_eq hq0 hqd0 hq1 hqd1).2 hcurr_val hcurr_deriv
  have ha_zero : ∀ (k : Fin N) (m : Fin 8), a (elemDofIndex k m) = 0 := fun k m ↦
    (Fintype.linearIndependent_iff.mp (linearIndependent_septicBasis hh))
      (fun m ↦ a (elemDofIndex k m)) (hpoly_zero k.val k.isLt) m
  ext j
  rw [← padDirichletDofs_apply_dirichletToFull c j]
  change a (dirichletToFull j) = 0
  by_cases hj : j.val < 6 * N - 1
  · let k : Fin N := ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩
    let m : Fin 8 := ⟨j.val % 6 + 1, by omega⟩
    have hidx : dirichletToFull j = elemDofIndex k m := by
      ext; rw [dirichletToFull_val, ite_eq_left hj, elemDofIndex_val]; dsimp only [k, m]; omega
    rw [hidx]
    exact ha_zero k m
  · let k : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hidx : dirichletToFull j = elemDofIndex k 7 := by
      ext; rw [dirichletToFull_val, ite_eq_right hj, elemDofIndex_val]; dsimp only [k]; omega
    rw [hidx]
    exact ha_zero k 7

/-- Universal invertibility of `collocMatrix N h ξ` as a matrix unit for every `N : ℕ`, `h ≠ 0`,
and every injective node family `ξ : Fin 6 → (0, 1)`. -/
theorem isUnit_collocMatrix {N : ℕ} {h : ℝ} (hh : h ≠ 0) {ξ : Fin 6 → ℝ}
    (hξ_inj : Function.Injective ξ) (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (collocMatrix N h ξ) := by
  exact Matrix.mulVec_injective_iff_isUnit.mp (collocMatrix_mulVec_injective hh hξ_inj hξ_Ioo)

/-- Nonvanishing determinant (`IsUnit det`) of `collocMatrix N h ξ` for every `N : ℕ`, `h ≠ 0`,
and every injective node family `ξ : Fin 6 → (0, 1)`. -/
theorem isUnit_det_collocMatrix {N : ℕ} {h : ℝ} (hh : h ≠ 0) {ξ : Fin 6 → ℝ}
    (hξ_inj : Function.Injective ξ) (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (collocMatrix N h ξ).det := by
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_collocMatrix hh hξ_inj hξ_Ioo)

/-- Unique solvability of `(collocMatrix N h ξ).mulVec c = b` for every right-hand side `b` when
`h ≠ 0` and `ξ` is injective in `(0, 1)`. -/
theorem existsUnique_collocMatrix_mulVec (N : ℕ) {h : ℝ} (hh : h ≠ 0) {ξ : Fin 6 → ℝ}
    (hξ_inj : Function.Injective ξ) (hξ_Ioo : ∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1)
    (b : Fin (6 * N) → ℝ) :
    ∃! c : Fin (6 * N) → ℝ, (collocMatrix N h ξ).mulVec c = b := by
  have hu : IsUnit (collocMatrix N h ξ) := isUnit_collocMatrix hh hξ_inj hξ_Ioo
  exact (Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,
      Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩) b

/-! ### Section 3: 6-Point Gauss–Legendre Remainder, IBP Energy, and Crank–Nicolson Contraction -/

/-- Monic degree-$6$ nodal polynomial whose roots are the $6$-point Gauss–Legendre nodes on
`[0, 1]`. -/
def gl6NodalPoly : ℝ[X] :=
  ∏ i : Fin 6, (Polynomial.X - Polynomial.C (Quadrature.gaussLegendreUnitNodes 5 i))

/-- Definitional expansion of `PaperLib.NumericalAnalysis.HermiteCollocation.gl6NodalPoly`. -/
theorem gl6NodalPoly_def :
    gl6NodalPoly =
      ∏ i : Fin 6, (Polynomial.X - Polynomial.C (Quadrature.gaussLegendreUnitNodes 5 i)) := by rfl

private lemma gl6NodalPoly_monic : gl6NodalPoly.Monic := by
  rw [gl6NodalPoly_def]
  exact monic_prod_X_sub_C (Quadrature.gaussLegendreUnitNodes 5) Finset.univ

private lemma natDegree_gl6NodalPoly : gl6NodalPoly.natDegree = 6 := by
  rw [gl6NodalPoly_def, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

private lemma gl6NodalPoly_eval_node (i : Fin 6) :
    gl6NodalPoly.eval (Quadrature.gaussLegendreUnitNodes 5 i) = 0 := by
  rw [gl6NodalPoly_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  exact continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma integral_gl6NodalPoly_sq_pos :
    0 < ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2 := by
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (gl6NodalPoly.eval x) ^ 2 := fun x _ ↦ sq_nonneg _
  have hzero_ne : gl6NodalPoly.eval 0 ≠ 0 := by
    rw [gl6NodalPoly_def, eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    have hi := (Quadrature.gaussLegendreUnitNodes_mem_Ioo 5 i).1
    simp [hi.ne']
  have hpos0 : 0 < (gl6NodalPoly.eval 0) ^ 2 := sq_pos_of_ne_zero hzero_ne
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const
    ((poly_eval_continuous gl6NodalPoly).pow 2).continuousOn
    (fun x hx ↦ hnonneg x (Set.Ioc_subset_Icc_self hx))
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hpos0⟩

/-- Exact degree-$12$ quadrature remainder identity for the $6$-point Gauss–Legendre rule on
`[0, 1]`. -/
theorem integral_sub_gaussLegendre6_eq_coeff_twelve (F : ℝ[X]) (hF : F.natDegree ≤ 12) :
    (∫ x in (0 : ℝ)..1, F.eval x) -
        (Quadrature.gaussLegendreUnitRule 5).eval (fun x ↦ F.eval x) =
      F.coeff 12 * ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2 := by
  let Q : ℝ[X] := gl6NodalPoly ^ 2
  have hQ_monic : Q.Monic := gl6NodalPoly_monic.pow 2
  have hQ_deg : Q.natDegree = 12 := by
    dsimp only [Q]
    rw [sq, natDegree_mul gl6NodalPoly_monic.ne_zero gl6NodalPoly_monic.ne_zero,
      natDegree_gl6NodalPoly]
  let R : ℝ[X] := F %ₘ Q
  let K : ℝ[X] := F /ₘ Q
  have hdiv : R + Q * K = F := modByMonic_add_div F Q
  have hR_deg : R.natDegree ≤ 11 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hlt := degree_modByMonic_lt F hQ_monic
      rw [degree_eq_natDegree hR0, degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hK_deg : K.natDegree = 0 := by
    dsimp only [K]
    rw [natDegree_divByMonic F hQ_monic, hQ_deg]
    omega
  have hK_eq_C : K = C (K.coeff 0) := eq_C_of_natDegree_eq_zero hK_deg
  have hK_coeff : K.coeff 0 = F.coeff 12 := by
    have h12 := congrArg (fun p : ℝ[X] ↦ p.coeff 12) hdiv
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hR_deg), zero_add,
      hK_eq_C, mul_comm, coeff_C_mul] at h12
    conv_lhs at h12 => rw [← hQ_deg]
    rw [hQ_monic.coeff_natDegree, mul_one] at h12
    exact h12
  have hF_split : F = R + C (F.coeff 12) * gl6NodalPoly ^ 2 := by
    calc
      F = R + Q * K := hdiv.symm
      _ = R + K * Q := by ring
      _ = R + C (F.coeff 12) * gl6NodalPoly ^ 2 := by rw [hK_eq_C, hK_coeff]
  have hquad_eq :
      (Quadrature.gaussLegendreUnitRule 5).eval (fun x ↦ F.eval x) =
        (Quadrature.gaussLegendreUnitRule 5).eval (fun x ↦ R.eval x) := by
    refine (Quadrature.gaussLegendreUnitRule 5).eval_congr fun i ↦ ?_
    conv_lhs => rw [hF_split]
    simp [gl6NodalPoly_eval_node i]
  have hR_exact :
      (Quadrature.gaussLegendreUnitRule 5).eval (fun x ↦ R.eval x) =
        ∫ x in (0 : ℝ)..1, R.eval x :=
    Quadrature.isExactOfDegree_gaussLegendreUnitRule 5 R (by omega)
  have hint_eq :
      ∫ x in (0 : ℝ)..1, F.eval x =
        (∫ x in (0 : ℝ)..1, R.eval x) +
          F.coeff 12 * ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2 := by
    have hfun : ∀ x : ℝ, F.eval x = R.eval x + F.coeff 12 * (gl6NodalPoly.eval x) ^ 2 := by
      intro x
      conv_lhs => rw [hF_split]
      simp
    simp_rw [hfun]
    have h1 : IntervalIntegrable (fun x ↦ R.eval x) MeasureTheory.volume 0 1 :=
      (poly_eval_continuous R).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x ↦ F.coeff 12 * (gl6NodalPoly.eval x) ^ 2)
        MeasureTheory.volume 0 1 :=
      (((poly_eval_continuous gl6NodalPoly).pow 2).const_mul (F.coeff 12)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  linarith

private lemma coeff_twelve_mul_of_natDegree_le {p q : ℝ[X]} (hp : p.natDegree ≤ 7)
    (hq : q.natDegree ≤ 5) :
    (p * q).coeff 12 = p.coeff 7 * q.coeff 5 := by
  rw [coeff_mul, Finset.sum_eq_single (7, 5)]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = 12 := Finset.mem_antidiagonal.mp hab
    have hne' : a = 7 → b ≠ 5 := by simpa using hne
    by_cases ha : 7 < a
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · have hb : 5 < b := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr rfl)

/-- Exact $6$-point Gauss–Legendre integration-by-parts energy identity for every polynomial `p` of
degree at most `7`. -/
theorem gaussLegendre6_neg_mul_secondDeriv_eq (p : ℝ[X]) (hp : p.natDegree ≤ 7) :
    (Quadrature.gaussLegendreUnitRule 5).eval
        (fun x ↦ -(p.eval x * p.derivative.derivative.eval x)) =
      p.eval 0 * p.derivative.eval 0 - p.eval 1 * p.derivative.eval 1 +
        (∫ x in (0 : ℝ)..1, (p.derivative.eval x) ^ 2) +
        42 * (p.coeff 7) ^ 2 * ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2 := by
  let F : ℝ[X] := -(p * p.derivative.derivative)
  have hp2_deg : p.derivative.derivative.natDegree ≤ 5 := by
    have h1 : p.derivative.natDegree ≤ 6 := (natDegree_derivative_le p).trans (by omega)
    exact (natDegree_derivative_le p.derivative).trans (by omega)
  have hF_deg : F.natDegree ≤ 12 := by
    dsimp only [F]
    rw [natDegree_neg]
    exact natDegree_mul_le.trans (by omega)
  have hF_coeff : F.coeff 12 = -(42 * (p.coeff 7) ^ 2) := by
    dsimp only [F]
    rw [coeff_neg, coeff_twelve_mul_of_natDegree_le hp hp2_deg, coeff_derivative, coeff_derivative]
    norm_num
    ring
  have hrem := integral_sub_gaussLegendre6_eq_coeff_twelve F hF_deg
  rw [hF_coeff] at hrem
  have hF_eval : ∀ x : ℝ, F.eval x = -(p.eval x * p.derivative.derivative.eval x) := by
    intro x
    simp [F]
  simp_rw [hF_eval] at hrem
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ p.eval x) (u' := fun x ↦ p.derivative.eval x)
    (v := fun x ↦ p.derivative.eval x) (v' := fun x ↦ p.derivative.derivative.eval x)
    (fun x _ ↦ p.hasDerivAt x) (fun x _ ↦ p.derivative.hasDerivAt x)
    ((poly_eval_continuous p.derivative).intervalIntegrable 0 1)
    ((poly_eval_continuous p.derivative.derivative).intervalIntegrable 0 1)
  have hneg_int :
      (∫ x in (0 : ℝ)..1, -(p.eval x * p.derivative.derivative.eval x)) =
        p.eval 0 * p.derivative.eval 0 - p.eval 1 * p.derivative.eval 1 +
          ∫ x in (0 : ℝ)..1, (p.derivative.eval x) ^ 2 := by
    rw [intervalIntegral.integral_neg, hibp]
    simp_rw [sq]
    ring
  linarith

/-- Weighted discrete $L^2$ inner product over all `6 * N` collocation points using the strictly
positive $6$-point Gauss–Legendre weights. -/
def collocWeightedInner (N : ℕ) (y z : Fin (6 * N) → ℝ) : ℝ :=
  ∑ r : Fin (6 * N),
    (Quadrature.gaussLegendreUnitRule 5).weights (collocRowEquiv.symm r).2 * y r * z r

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.collocWeightedInner`. -/
theorem collocWeightedInner_def (N : ℕ) (y z : Fin (6 * N) → ℝ) :
    collocWeightedInner N y z =
      ∑ r : Fin (6 * N),
        (Quadrature.gaussLegendreUnitRule 5).weights (collocRowEquiv.symm r).2 * y r * z r := by
  rfl

/-- Weighted discrete $L^2$ squared norm `collocWeightedInner N y y`. -/
def collocWeightedNormSq (N : ℕ) (y : Fin (6 * N) → ℝ) : ℝ :=
  collocWeightedInner N y y

/-- Definitional expansion of
`PaperLib.NumericalAnalysis.HermiteCollocation.collocWeightedNormSq`. -/
theorem collocWeightedNormSq_def (N : ℕ) (y : Fin (6 * N) → ℝ) :
    collocWeightedNormSq N y = collocWeightedInner N y y := by rfl

@[simp, grind =]
theorem collocWeightedInner_zero_left (N : ℕ) (z : Fin (6 * N) → ℝ) :
    collocWeightedInner N 0 z = 0 := by simp [collocWeightedInner_def]

@[simp, grind =]
theorem collocWeightedInner_zero_right (N : ℕ) (y : Fin (6 * N) → ℝ) :
    collocWeightedInner N y 0 = 0 := by simp [collocWeightedInner_def]

@[simp, grind =]
theorem collocWeightedNormSq_zero (N : ℕ) :
    collocWeightedNormSq N 0 = 0 := by simp [collocWeightedNormSq_def]

/-- Element-by-element expansion of `collocWeightedInner` over `Fin N × Fin 6`. -/
theorem collocWeightedInner_eq_sum_prod (N : ℕ) (y z : Fin (6 * N) → ℝ) :
    collocWeightedInner N y z =
      ∑ k : Fin N, ∑ i : Fin 6,
        (Quadrature.gaussLegendreUnitRule 5).weights i *
          y (collocRowEquiv (k, i)) * z (collocRowEquiv (k, i)) := by
  rw [collocWeightedInner_def]
  have heq := Fintype.sum_equiv collocRowEquiv
    (fun p : Fin N × Fin 6 ↦
      (Quadrature.gaussLegendreUnitRule 5).weights p.2 *
        y (collocRowEquiv p) * z (collocRowEquiv p))
    (fun r : Fin (6 * N) ↦
      (Quadrature.gaussLegendreUnitRule 5).weights (collocRowEquiv.symm r).2 * y r * z r)
    fun p ↦ by simp only [Equiv.symm_apply_apply]
  rw [← heq, Fintype.sum_prod_type]

/-- Symmetry of `collocWeightedInner`. -/
theorem collocWeightedInner_comm (N : ℕ) (y z : Fin (6 * N) → ℝ) :
    collocWeightedInner N y z = collocWeightedInner N z y := by
  rw [collocWeightedInner_def, collocWeightedInner_def]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Scalar homogeneity on the left in `collocWeightedInner`. -/
theorem collocWeightedInner_smul_left (N : ℕ) (s : ℝ) (y z : Fin (6 * N) → ℝ) :
    collocWeightedInner N (s • y) z = s * collocWeightedInner N y z := by
  rw [collocWeightedInner_def, collocWeightedInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity on the right in `collocWeightedInner`. -/
theorem collocWeightedInner_smul_right (N : ℕ) (s : ℝ) (y z : Fin (6 * N) → ℝ) :
    collocWeightedInner N y (s • z) = s * collocWeightedInner N y z := by
  rw [collocWeightedInner_comm, collocWeightedInner_smul_left, collocWeightedInner_comm]

/-- Nonnegativity of `collocWeightedNormSq`. -/
theorem collocWeightedNormSq_nonneg (N : ℕ) (y : Fin (6 * N) → ℝ) :
    0 ≤ collocWeightedNormSq N y := by
  rw [collocWeightedNormSq_def, collocWeightedInner_def]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hw := Quadrature.isPositive_gaussLegendreUnitRule 5 (collocRowEquiv.symm r).2
  rw [mul_assoc, ← sq]; exact mul_nonneg hw.le (sq_nonneg _)

/-- Positive-definiteness of `collocWeightedNormSq`: `collocWeightedNormSq N y = 0 ↔ y = 0`. -/
theorem collocWeightedNormSq_eq_zero_iff (N : ℕ) (y : Fin (6 * N) → ℝ) :
    collocWeightedNormSq N y = 0 ↔ y = 0 := by
  constructor
  · intro hz
    rw [collocWeightedNormSq_def, collocWeightedInner_def, Finset.sum_eq_zero_iff_of_nonneg] at hz
    · ext r
      have hr := hz r (Finset.mem_univ r)
      have hw := Quadrature.isPositive_gaussLegendreUnitRule 5 (collocRowEquiv.symm r).2
      rw [mul_assoc, ← sq, mul_eq_zero] at hr
      rcases hr with hw0 | hy0
      · exact (hw.ne' hw0).elim
      · exact sq_eq_zero_iff.mp hy0
    · intro r _
      have hw := Quadrature.isPositive_gaussLegendreUnitRule 5 (collocRowEquiv.symm r).2
      rw [mul_assoc, ← sq]; exact mul_nonneg hw.le (sq_nonneg _)
  · rintro rfl; exact collocWeightedNormSq_zero N

/-- Crank–Nicolson discrete time-difference identity for `collocWeightedInner` and
`thetaWeight 0`. -/
theorem collocWeightedInner_sub_thetaWeight (N : ℕ) (y₀ y₁ : Fin (6 * N) → ℝ) :
    collocWeightedInner N (y₁ - y₀) (thetaWeight 0 y₀ y₁) =
      (1 / 2 : ℝ) * (collocWeightedNormSq N y₁ - collocWeightedNormSq N y₀) := by
  rw [collocWeightedInner_def, collocWeightedNormSq_def, collocWeightedNormSq_def,
    collocWeightedInner_def, collocWeightedInner_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [thetaWeight_zero]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Exact telescoping discrete integration-by-parts identity for
`collocWeightedInner N (W *ᵥ c) (-B *ᵥ c)` under homogeneous Dirichlet boundary conditions. -/
theorem collocWeightedInner_collocMatrix_neg_secondDeriv_eq (N : ℕ) (h : ℝ)
    (c : Fin (6 * N) → ℝ) :
    collocWeightedInner N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
        (-(collocScaledSecondDerivMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) =
      ∑ k : Fin N,
        ((∫ x in (0 : ℝ)..1,
            ((∑ m : Fin 8, padDirichletDofs N c (elemDofIndex k m) •
                septicBasis h m).derivative.eval x) ^ 2) +
          42 * ((∑ m : Fin 8, padDirichletDofs N c (elemDofIndex k m) •
              septicBasis h m).coeff 7) ^ 2 *
            ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2) := by
  let a : Fin (6 * N + 2) → ℝ := padDirichletDofs N c
  let p : Fin N → ℝ[X] := fun k ↦ elemHermitePoly h a k
  have hp_val : ∀ (k : Fin N) (i : Fin 6),
      (collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c (collocRowEquiv (k, i)) =
        (p k).eval (Quadrature.gaussLegendreUnitNodes 5 i) := fun k i ↦ by
    rw [collocMatrix_mulVec_apply]
    simp [p, elemHermitePoly, eval_finsetSum, a]
  have hp_d2 : ∀ (k : Fin N) (i : Fin 6),
      (collocScaledSecondDerivMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c
          (collocRowEquiv (k, i)) =
        (p k).derivative.derivative.eval (Quadrature.gaussLegendreUnitNodes 5 i) := fun k i ↦ by
    rw [collocScaledSecondDerivMatrix_mulVec_apply]
    simp_rw [septicBasisSecondDeriv_eq_iterate]
    simp [Function.iterate_succ_apply', p, elemHermitePoly, eval_finsetSum, a]
  rw [collocWeightedInner_eq_sum_prod]
  have hsplit : ∀ k : Fin N,
      (∑ i : Fin 6,
        (Quadrature.gaussLegendreUnitRule 5).weights i *
          (collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c
            (collocRowEquiv (k, i)) *
          (-(collocScaledSecondDerivMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
            (collocRowEquiv (k, i))) =
        (p k).eval 0 * (p k).derivative.eval 0 - (p k).eval 1 * (p k).derivative.eval 1 +
          ((∫ x in (0 : ℝ)..1, ((p k).derivative.eval x) ^ 2) +
            42 * ((p k).coeff 7) ^ 2 * ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2) := by
    intro k
    have hq :
        (∑ i : Fin 6,
          (Quadrature.gaussLegendreUnitRule 5).weights i *
            (collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c
              (collocRowEquiv (k, i)) *
            (-(collocScaledSecondDerivMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
              (collocRowEquiv (k, i))) =
          (Quadrature.gaussLegendreUnitRule 5).eval
            (fun x ↦ -((p k).eval x * (p k).derivative.derivative.eval x)) := by
      rw [Quadrature.UnitRule.eval_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.neg_apply, hp_val k i, hp_d2 k i, Quadrature.gaussLegendreUnitRule_nodes,
        smul_eq_mul]
      ring
    rw [hq, gaussLegendre6_neg_mul_secondDeriv_eq (p k) (natDegree_elemHermitePoly_le h a k)]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hbd : ∀ k : Fin N,
      (p k).eval 0 * (p k).derivative.eval 0 - (p k).eval 1 * (p k).derivative.eval 1 =
        h * a ⟨6 * k.val, by omega⟩ * a ⟨6 * k.val + 1, by omega⟩ -
          h * a ⟨6 * (k.val + 1), by omega⟩ * a ⟨6 * (k.val + 1) + 1, by omega⟩ := by
    intro k
    have hp0 : (p k).eval 0 = a ⟨6 * k.val, by omega⟩ := by
      rw [elemHermitePoly_eval_zero]
      exact congrArg a (Fin.ext (by simp))
    have hpd0 : (p k).derivative.eval 0 = h * a ⟨6 * k.val + 1, by omega⟩ := by
      rw [elemHermitePoly_deriv_eval_zero]
      exact congrArg (h * a ·) (Fin.ext (by simp))
    have hp1 : (p k).eval 1 = a ⟨6 * (k.val + 1), by omega⟩ := by
      rw [elemHermitePoly_eval_one]
      exact congrArg a (Fin.ext (by simp; omega))
    have hpd1 : (p k).derivative.eval 1 = h * a ⟨6 * (k.val + 1) + 1, by omega⟩ := by
      rw [elemHermitePoly_deriv_eval_one]
      exact congrArg (h * a ·) (Fin.ext (by simp; omega))
    rw [hp0, hpd0, hp1, hpd1]
    ring
  have htel :
      ∑ k : Fin N,
        ((p k).eval 0 * (p k).derivative.eval 0 - (p k).eval 1 * (p k).derivative.eval 1) = 0 := by
    let F : ℕ → ℝ := fun j ↦
      if hj : j ≤ N then h * a ⟨6 * j, by omega⟩ * a ⟨6 * j + 1, by omega⟩ else 0
    have hterm : ∀ k : Fin N,
        (p k).eval 0 * (p k).derivative.eval 0 - (p k).eval 1 * (p k).derivative.eval 1 =
          F k.val - F (k.val + 1) := fun k ↦ by
      rw [hbd k]
      dsimp only [F]
      rw [dite_eq_left k.isLt.le, dite_eq_left (Nat.succ_le_of_lt k.isLt)]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ F j - F (j + 1)) N, Finset.sum_range_sub' F N]
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [dite_eq_left (Nat.zero_le N)]
      have ha0 : a ⟨6 * 0, by omega⟩ = 0 := by simp [a]
      rw [ha0, mul_zero, zero_mul]
    have hFN : F N = 0 := by
      dsimp only [F]
      rw [dite_eq_left le_rfl]
      have haN : a ⟨6 * N, by omega⟩ = 0 := padDirichletDofs_zero_right N c
      rw [haN, mul_zero, zero_mul]
    rw [hF0, hFN, sub_self]
  rw [htel, zero_add]
  rfl

/-- Nonnegativity of `collocWeightedInner N (W *ᵥ c) (-B *ᵥ c)` under homogeneous Dirichlet
boundary conditions. -/
theorem collocWeightedInner_collocMatrix_neg_secondDeriv_nonneg (N : ℕ) (h : ℝ)
    (c : Fin (6 * N) → ℝ) :
    0 ≤ collocWeightedInner N
      ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
      (-(collocScaledSecondDerivMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) := by
  rw [collocWeightedInner_collocMatrix_neg_secondDeriv_eq]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) integral_gl6NodalPoly_sq_pos.le

/-- Positivity-definiteness of the weighted discrete $L^2$ norm composed with `collocMatrix` at the
$6$-point Gauss–Legendre nodes for every `h ≠ 0`. -/
theorem collocWeightedNormSq_collocMatrix_eq_zero_iff (N : ℕ) {h : ℝ} (hh : h ≠ 0)
    (c : Fin (6 * N) → ℝ) :
    collocWeightedNormSq N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) = 0 ↔
      c = 0 := by
  rw [collocWeightedNormSq_eq_zero_iff]
  constructor
  · intro hc
    exact collocMatrix_mulVec_injective hh (Quadrature.injective_gaussLegendreUnitNodes 5)
      (Quadrature.gaussLegendreUnitNodes_mem_Ioo 5) (by simpa using hc)
  · rintro rfl
    simp

/-- Unconditional invertibility (`IsUnit`) of the Crank–Nicolson left-hand-side collocation
matrix `cnLeftMatrix` at the $6$-point Gauss–Legendre nodes for all `N : ℕ`, `0 < dt`, `α : ℝ`,
and `h ≠ 0`. -/
theorem isUnit_cnLeftMatrix_gaussLegendre (N : ℕ) {dt α h : ℝ} (hdt : 0 < dt) (hh : h ≠ 0) :
    IsUnit (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro c1 c2 h12
  rw [← sub_eq_zero]
  have hc : (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec (c1 - c2) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  generalize c1 - c2 = c at hc ⊢
  let ξ := Quadrature.gaussLegendreUnitNodes 5
  let W := collocMatrix N h ξ
  let B := collocScaledSecondDerivMatrix N h ξ
  have heq : (1 / dt) • W.mulVec c = (α ^ 2 / (2 * h ^ 2)) • B.mulVec c := by
    rw [cnLeftMatrix_mulVec] at hc
    exact sub_eq_zero.mp hc
  have hinner := congrArg (collocWeightedInner N (W.mulVec c)) heq
  rw [collocWeightedInner_smul_right, ← collocWeightedNormSq_def] at hinner
  have hrhs :
      collocWeightedInner N (W.mulVec c) ((α ^ 2 / (2 * h ^ 2)) • B.mulVec c) =
        -(α ^ 2 / (2 * h ^ 2)) * collocWeightedInner N (W.mulVec c) (-B.mulVec c) := by
    have hsmul :
        (α ^ 2 / (2 * h ^ 2)) • B.mulVec c = (-(α ^ 2 / (2 * h ^ 2))) • (-B.mulVec c) := by
      ext r
      simp
    rw [hsmul, collocWeightedInner_smul_right]
  rw [hrhs] at hinner
  have hnonneg_ibp := collocWeightedInner_collocMatrix_neg_secondDeriv_nonneg N h c
  have hcoeff_nonneg : 0 ≤ α ^ 2 / (2 * h ^ 2) := by positivity
  have hle_zero : (1 / dt) * collocWeightedNormSq N (W.mulVec c) ≤ 0 := by
    rw [hinner]
    nlinarith
  have hinv_pos : 0 < 1 / dt := one_div_pos.mpr hdt
  have hnorm_nonneg := collocWeightedNormSq_nonneg N (W.mulVec c)
  have hnorm_zero : collocWeightedNormSq N (W.mulVec c) = 0 := by
    nlinarith
  exact (collocWeightedNormSq_collocMatrix_eq_zero_iff N hh c).mp hnorm_zero

/-- Nonvanishing determinant (`IsUnit det`) of `cnLeftMatrix` at the $6$-point Gauss–Legendre
nodes for all `N : ℕ`, `0 < dt`, `α : ℝ`, and `h ≠ 0`. -/
theorem isUnit_det_cnLeftMatrix_gaussLegendre (N : ℕ) {dt α h : ℝ} (hdt : 0 < dt)
    (hh : h ≠ 0) :
    IsUnit (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).det := by
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cnLeftMatrix_gaussLegendre N hdt hh)

/-- Unique solvability of the Crank–Nicolson linear system at each time step for all `N : ℕ`,
`0 < dt`, `α : ℝ`, and `h ≠ 0`. -/
theorem existsUnique_cnLeftMatrix_gaussLegendre_mulVec (N : ℕ) {dt α h : ℝ} (hdt : 0 < dt)
    (hh : h ≠ 0) (b : Fin (6 * N) → ℝ) :
    ∃! c : Fin (6 * N) → ℝ,
      (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec c = b := by
  have hu := isUnit_cnLeftMatrix_gaussLegendre (α := α) N hdt hh
  exact (Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,
      Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩) b

/-- Single-step discrete $L^2$ contraction for Crank–Nicolson $6$-point Gauss–Legendre septic
Hermite collocation (`0 < dt`). -/
theorem crankNicolson_gaussLegendre_l2_contraction {N : ℕ} {dt α h : ℝ} (hdt : 0 < dt)
    {cPrev cNext : Fin (6 * N) → ℝ}
    (hstep :
      (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec cNext =
        (cnRightMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec cPrev) :
    collocWeightedNormSq N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec cNext) ≤
      collocWeightedNormSq N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec cPrev) := by
  let ξ := Quadrature.gaussLegendreUnitNodes 5
  let W := collocMatrix N h ξ
  let B := collocScaledSecondDerivMatrix N h ξ
  let cAvg : Fin (6 * N) → ℝ := thetaWeight 0 cPrev cNext
  rw [cnLeftMatrix_mulVec_eq_cnRightMatrix_iff] at hstep
  have hinner := congrArg (fun v ↦ collocWeightedInner N v (W.mulVec cAvg)) hstep
  have hW_avg :
      W.mulVec cAvg = thetaWeight 0 (W.mulVec cPrev) (W.mulVec cNext) := by
    dsimp only [cAvg]
    rw [thetaWeight_zero, thetaWeight_zero,
      Matrix.mulVec_smul, Matrix.mulVec_add]
  have hW_sub : W.mulVec (cNext - cPrev) = W.mulVec cNext - W.mulVec cPrev := by
    rw [Matrix.mulVec_sub]
  have hlhs :
      collocWeightedInner N ((1 / dt) • W.mulVec (cNext - cPrev)) (W.mulVec cAvg) =
        (1 / (2 * dt)) *
          (collocWeightedNormSq N (W.mulVec cNext) -
            collocWeightedNormSq N (W.mulVec cPrev)) := by
    rw [collocWeightedInner_smul_left, hW_sub, hW_avg, collocWeightedInner_sub_thetaWeight]
    ring
  have hrhs :
      collocWeightedInner N ((α ^ 2 / h ^ 2) • B.mulVec cAvg) (W.mulVec cAvg) =
        -(α ^ 2 / h ^ 2) * collocWeightedInner N (W.mulVec cAvg) (-B.mulVec cAvg) := by
    have hsmul : (α ^ 2 / h ^ 2) • B.mulVec cAvg = (-(α ^ 2 / h ^ 2)) • (-B.mulVec cAvg) := by
      ext r
      simp
    rw [hsmul, collocWeightedInner_smul_left, collocWeightedInner_comm]
  rw [hlhs, hrhs] at hinner
  have hnonneg_ibp := collocWeightedInner_collocMatrix_neg_secondDeriv_nonneg N h cAvg
  have hcoeff_nonneg : 0 ≤ α ^ 2 / h ^ 2 := by positivity
  have hle_zero :
      (1 / (2 * dt)) *
          (collocWeightedNormSq N (W.mulVec cNext) -
            collocWeightedNormSq N (W.mulVec cPrev)) ≤ 0 := by
    rw [hinner]
    nlinarith
  have hpos : 0 < 1 / (2 * dt) := one_div_pos.mpr (by linarith)
  nlinarith

/-- Multi-step discrete $L^2$ contraction for Crank–Nicolson $6$-point Gauss–Legendre septic
Hermite collocation over `n` time steps (`0 < dt`). -/
theorem crankNicolson_gaussLegendre_l2_contraction_iter {N : ℕ} {dt α h : ℝ} (hdt : 0 < dt)
    (c : ℕ → Fin (6 * N) → ℝ) (n : ℕ)
    (hsteps : ∀ k < n,
      (cnLeftMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec (c (k + 1)) =
        (cnRightMatrix N dt α h (Quadrature.gaussLegendreUnitNodes 5)).mulVec (c k)) :
    collocWeightedNormSq N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec (c n)) ≤
      collocWeightedNormSq N
        ((collocMatrix N h (Quadrature.gaussLegendreUnitNodes 5)).mulVec (c 0)) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hprev := ih (fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk))
    have hstep := crankNicolson_gaussLegendre_l2_contraction hdt (hsteps n (Nat.lt_succ_self n))
    exact hstep.trans hprev

/-! ### Section 4: Non-Vacuity Example and Boundary-Necessity Counterexample -/

/-- One-element (`N = 1, h = 1, dt = 1, α = 1`) non-vacuity example showing simultaneous
nonvanishing state `c ≠ 0`, invertibility of `W` and `L`, strict positivity of the weighted
$L^2$ norm, and strict positivity of the discrete Dirichlet integration-by-parts energy. -/
example :
    ∃ c : Fin 6 → ℝ,
      c ≠ 0 ∧
      c 0 = 1 ∧
      (∀ j : Fin 6, j ≠ 0 → c j = 0) ∧
      IsUnit (collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)) ∧
      IsUnit (cnLeftMatrix 1 1 1 1 (Quadrature.gaussLegendreUnitNodes 5)) ∧
      0 < collocWeightedNormSq 1
        ((collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) ∧
      0 < collocWeightedInner 1
        ((collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
        (-(collocScaledSecondDerivMatrix 1 1
          (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) := by
  let c : Fin 6 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hc0 : c 0 = 1 := ite_eq_left rfl
  have hcj : ∀ j : Fin 6, j ≠ 0 → c j = 0 := fun j hj ↦ ite_eq_right hj
  have hc_ne : c ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [hc0] at this
  have hW_unit : IsUnit (collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)) :=
    isUnit_collocMatrix one_ne_zero (Quadrature.injective_gaussLegendreUnitNodes 5)
      (Quadrature.gaussLegendreUnitNodes_mem_Ioo 5)
  have hL_unit : IsUnit (cnLeftMatrix 1 1 1 1 (Quadrature.gaussLegendreUnitNodes 5)) :=
    isUnit_cnLeftMatrix_gaussLegendre (α := 1) 1 zero_lt_one one_ne_zero
  have hnorm_pos :
      0 < collocWeightedNormSq 1
        ((collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) := by
    refine lt_of_le_of_ne (collocWeightedNormSq_nonneg 1 _) ?_
    intro h0
    exact hc_ne ((collocWeightedNormSq_collocMatrix_eq_zero_iff 1 one_ne_zero c).mp h0.symm)
  have hibp_pos :
      0 < collocWeightedInner 1
        ((collocMatrix 1 1 (Quadrature.gaussLegendreUnitNodes 5)).mulVec c)
        (-(collocScaledSecondDerivMatrix 1 1
          (Quadrature.gaussLegendreUnitNodes 5)).mulVec c) := by
    rw [collocWeightedInner_collocMatrix_neg_secondDeriv_eq, Fin.sum_univ_one]
    have hp_eq :
        (∑ m : Fin 8, padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) m) • septicBasis 1 m) =
          septicRefBasis 1 := by
      rw [Fin.sum_univ_eight]
      have hpad0 : padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) 0) = 0 := by
        have h0 : (0 : Fin 1) = ⟨0, zero_lt_one⟩ := rfl
        rw [h0, elemDofIndex_zero_zero zero_lt_one, padDirichletDofs_zero_left]
      have hpad1 : padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) 1) = 1 := by
        have hdir : elemDofIndex (0 : Fin 1) 1 = dirichletToFull 0 := by
          ext; simp [elemDofIndex_val, dirichletToFull_val]
        rw [hdir, padDirichletDofs_apply_dirichletToFull, hc0]
      have hpad6 : padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) 6) = 0 := by
        have heq : elemDofIndex (0 : Fin 1) 6 = ⟨6 * 1, by omega⟩ := by
          ext; simp [elemDofIndex_val]
        rw [heq, padDirichletDofs_zero_right]
      have hpad7 : padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) 7) = 0 := by
        have hdir : elemDofIndex (0 : Fin 1) 7 = dirichletToFull 5 := by
          ext; simp [elemDofIndex_val, dirichletToFull_val]
        rw [hdir, padDirichletDofs_apply_dirichletToFull, hcj 5 (by decide)]
      have hpad_mid : ∀ (m : Fin 8) (j : Fin 6), m.val = j.val + 1 → j.val < 5 → j ≠ 0 →
          padDirichletDofs 1 c (elemDofIndex (0 : Fin 1) m) = 0 := by
        intro m j hm hj5 hj
        have hdir : elemDofIndex (0 : Fin 1) m = dirichletToFull j := by
          ext; rw [elemDofIndex_val, dirichletToFull_val, ite_eq_left hj5]; simp [hm]
        rw [hdir, padDirichletDofs_apply_dirichletToFull, hcj j hj]
      rw [hpad0, hpad1, hpad_mid 2 1 rfl (by decide) (by decide),
        hpad_mid 3 2 rfl (by decide) (by decide), hpad_mid 4 3 rfl (by decide) (by decide),
        hpad_mid 5 4 rfl (by decide) (by decide), hpad6, hpad7]
      simp
    rw [hp_eq, coeff_seven_septicRefBasis]
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, ((septicRefBasis 1).derivative.eval x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hcoeff_pos :
        0 < 42 * ((![20, 10, 2, 1 / 6, 1 / 6, -2, -20, 10] : Fin 8 → ℝ) 1) ^ 2 *
          ∫ x in (0 : ℝ)..1, (gl6NodalPoly.eval x) ^ 2 := by
      have hq := integral_gl6NodalPoly_sq_pos; norm_num; exact hq
    linarith
  exact ⟨c, hc_ne, hc0, hcj, hW_unit, hL_unit, hnorm_pos, hibp_pos⟩

/-- Boundary-necessity counterexample: without homogeneous Dirichlet boundary conditions, the
$6$-point Gauss–Legendre integration-by-parts energy can be strictly negative (e.g., `p = 1 + X ^ 2`
satisfies `p.natDegree ≤ 7`, `p.eval 0 ≠ 0`, and quadrature energy `≤ -2`). -/
theorem exists_gl_ibp_energy_neg_without_dirichlet :
    ∃ p : ℝ[X],
      p.natDegree ≤ 7 ∧
      p.eval 0 ≠ 0 ∧
      (Quadrature.gaussLegendreUnitRule 5).eval
        (fun x ↦ -(p.eval x * p.derivative.derivative.eval x)) ≤ -2 := by
  let p : ℝ[X] := 1 + X ^ 2
  have hp_deg : p.natDegree ≤ 7 :=
    (natDegree_add_le 1 (X ^ 2)).trans (max_le (by simp) (by simp))
  have hp0 : p.eval 0 ≠ 0 := by simp [p]
  let F : ℝ[X] := -(2 * (1 + X ^ 2))
  have hF_deg : F.natDegree ≤ 11 := by
    have h2 : (2 * (1 + X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
      refine natDegree_mul_le.trans ?_
      have h1 : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := (natDegree_add_le 1 (X ^ 2)).trans (by simp)
      simp only [natDegree_ofNat, zero_add]
      exact h1
    dsimp only [F]; rw [natDegree_neg]; exact h2.trans (by decide)
  have hcongr :
      (Quadrature.gaussLegendreUnitRule 5).eval
          (fun x ↦ -(p.eval x * p.derivative.derivative.eval x)) =
        (Quadrature.gaussLegendreUnitRule 5).eval (fun x ↦ F.eval x) := by
    refine (Quadrature.gaussLegendreUnitRule 5).eval_congr fun i ↦ ?_
    simp [F, p]; ring
  refine ⟨p, hp_deg, hp0, ?_⟩
  rw [hcongr, Quadrature.isExactOfDegree_gaussLegendreUnitRule 5 F hF_deg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -2 * t - (2 / 3 : ℝ) * t ^ 3) (F.eval x) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_id x).const_mul (-2)).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))
    refine h1.congr_deriv ?_
    simp [F]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((poly_eval_continuous F).intervalIntegrable 0 1)]
  norm_num

end PaperLib.NumericalAnalysis.HermiteCollocation
