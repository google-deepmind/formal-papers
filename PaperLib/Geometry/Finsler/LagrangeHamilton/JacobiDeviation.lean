module

public import PaperLib.Geometry.Finsler.LagrangeHamilton.Hamilton
public import PaperLib.Geometry.Finsler.LagrangeHamilton.Lagrange
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Kosambi–Cartan–Chern Invariants, Covariant Deviation, and Jacobi Stability

Kosambi–Cartan–Chern (KCC) geometric invariants of second-order semispray systems
`q''^i + 2 G^i(q, q') = 0` on `EuclideanSpace ℝ (Fin n)`: the first KCC invariant and its adapted
horizontal derivative matrix, the KCC covariant derivative along a trajectory, the second KCC
deviation curvature matrix and second covariant variation theorem, the torsion–first-invariant
connection decomposition, complex-eigenvalue Jacobi stability, Routh–Hurwitz criteria, universal
rest-state Jacobi instability of least-squares Lagrangians, canonical harmonic-oscillator
benchmarks, and the tangent–cotangent Cartan `d`-torsion bridge between `leastSquaresLagrangian`
and `leastSquaresHamiltonian`.

## Main definitions

- `kccFirstInvariant`, `kccHorizDerivMatrix`, `kccCovDeriv`, `kccDeviationMatrix`.
- `IsJacobiStableMatrix`, `IsJacobiStableAt`, `IsJacobiStableOn`, `IsJacobiStable`.
- `harmonicOscillatorSemispray`, `dampedOscillatorSemispray`.

## Main results

- **First KCC invariant & adapted horizontal derivative**:
  `kccFirstInvariant_leastSquaresLagrangian`,
  `kccFirstInvariant_leastSquaresLagrangian_eq_conn_sub`,
  `kccHorizDerivMatrix_leastSquaresLagrangian`,
  `kccHorizDerivMatrix_leastSquaresLagrangian_of_eq_zero`.
- **KCC covariant derivative, deviation matrix & second variation**:
  `contDiffAt_kccCovDeriv`, `contDiffAt_kccCovDeriv_lagrangianNonlinearConn`,
  `kccCovDeriv_kccCovDeriv_eq_mulVec`, `kccCovDeriv_lagrangianNonlinearConn_eq_mulVec`,
  `kccDeviationMatrix_eq_torsion_sub_kccHorizDerivMatrix`,
  `kccDeviationMatrix_leastSquaresLagrangian_eq`,
  `kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero`,
  `trace_kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero`,
  `trace_kccDeviationMatrix_leastSquaresLagrangian_nonneg_of_eq_zero`.
- **Jacobi stability, Routh–Hurwitz & canonical benchmarks**:
  `isJacobiStableMatrix_iff_charpoly_roots`, `trace_neg_of_isJacobiStableMatrix`,
  `not_isJacobiStableMatrix_of_trace_nonneg`, `isJacobiStableMatrix_fin_two_iff`,
  `not_isJacobiStableAt_leastSquaresLagrangian_of_eq_zero`,
  `not_isJacobiStable_leastSquaresLagrangian_of_eq_zero`,
  `kccDeviationMatrix_leastSquaresLagrangian_symmLinear`,
  `not_isJacobiStableAt_leastSquaresLagrangian_symmLinear`,
  `isJacobiStableMatrix_neg_smul_one`,
  `kccDeviationMatrix_harmonicOscillatorSemispray`,
  `isJacobiStable_harmonicOscillatorSemispray`,
  `kccDeviationMatrix_dampedOscillatorSemispray`,
  `isJacobiStable_dampedOscillatorSemispray_iff`.
- **Tangent–cotangent connection & `d`-torsion bridge**:
  `jacobianMatrix_eq_half_hamiltonianNonlinearConn_sub_lagrangianNonlinearConn`,
  `sum_sq_jacobianMatrix_eq_hamiltonianNonlinearConn_add_yangMillsEnergy`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_smul_partialDeriv`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_mul_lagrangianDTorsion`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_eq_two_mul_lagrangianDTorsion`.

## References

- D. D. Kosambi, *Parallelism and path-spaces*, Math. Z. 37(1) (1933), 608–618,
  DOI `10.1007/bf01474602`.
- Z. Shen, *Differential Geometry of Spray and Finsler Spaces*, Springer Netherlands, 2001,
  DOI `10.1007/978-94-015-9727-2`, ISBN `9789048156733`.
- P. L. Antonelli (ed.), *Handbook of Finsler Geometry*, Springer Netherlands, 2003,
  DOI `10.1007/978-94-007-0942-3`, ISBN `9789401037471`.
- C. G. Böhmer, T. Harko, and S. V. Sabau, *Jacobi stability analysis of dynamical
  systems—applications in gravitation and cosmology*, Adv. Theor. Math. Phys. 16(4) (2012),
  1145–1196, DOI `10.4310/atmp.2012.v16.n4.a2`.
* Ana-Maria Boldeanu, Mircea Neagu, *Lagrange-Hamilton geometry applied to a Lotka-Volterra
  dynamical system*, arXiv:2510.09843 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix Polynomial
open scoped ContDiff Topology

namespace PaperLib.LagrangeHamilton

private abbrev coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i

private theorem single_coord {n : ℕ} (k i : Fin n) :
    (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.single]

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

private theorem differentiableAt_partialDeriv_coord {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (a b : Fin n) :
    DifferentiableAt ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w a) z b) x := by
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
  have hcoord : ContDiffAt ℝ 2 (fun w ↦ X w a) x := (coordCLM a).contDiff.contDiffAt.comp x hX
  exact ev.differentiableAt.comp x ((hcoord.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero)

private theorem sum_sq_matrix_symmetrize {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (J i j) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ((J i j) ^ 2 + (J j i) ^ 2) := by
  have hcomm : ∑ i : Fin n, ∑ j : Fin n, (J i j) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (J j i) ^ 2 :=
    Finset.sum_comm
  have hadd : ∑ i : Fin n, ∑ j : Fin n, ((J i j) ^ 2 + (J j i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (J i j) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, (J j i) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
  linarith [hcomm, hadd]

/-! ### 1. First KCC Invariant and Adapted Horizontal Derivative -/

section FirstKCCInvariant

variable {n : ℕ}

/-- The *first Kosambi–Cartan–Chern (KCC) invariant* `𝓔(x, y) = 2 G(x, y) - N(x, y) y` associated
to a semispray `G` and nonlinear connection `N` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def kccFirstInvariant
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • G x y - WithLp.toLp 2 ((N x y).mulVec y.ofLp)

/-- Definitional formula for `PaperLib.LagrangeHamilton.kccFirstInvariant`. -/
theorem kccFirstInvariant_def
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    kccFirstInvariant G N x y = (2 : ℝ) • G x y - WithLp.toLp 2 ((N x y).mulVec y.ofLp) := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.kccFirstInvariant`. -/
@[grind =]
theorem kccFirstInvariant_apply
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    kccFirstInvariant G N x y i = 2 * G x y i - ∑ j : Fin n, N x y i j * y j := by
  simp [kccFirstInvariant_def, Matrix.mulVec, dotProduct]

/-- The adapted horizontal derivative matrix `(δE^i / δx^j)_{i,j}` of a tangent-space vector field
`E` with respect to a nonlinear connection `N`. -/
noncomputable def kccHorizDerivMatrix
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ horizDeriv N (fun p ↦ E p.1 p.2 i) x y j

/-- Definitional formula for `PaperLib.LagrangeHamilton.kccHorizDerivMatrix`. -/
theorem kccHorizDerivMatrix_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    kccHorizDerivMatrix N E x y =
      Matrix.of fun i j ↦ horizDeriv N (fun p ↦ E p.1 p.2 i) x y j := by rfl

/-- Entrywise evaluation of `PaperLib.LagrangeHamilton.kccHorizDerivMatrix`. -/
@[grind =]
theorem kccHorizDerivMatrix_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kccHorizDerivMatrix N E x y i j = horizDeriv N (fun p ↦ E p.1 p.2 i) x y j := by rfl

/-- **First KCC Invariant of `leastSquaresLagrangian`.** When `X` is differentiable at `x`,
`𝓔_X^i(x, y) = -(1 / 2) ∑_j (J_{ij}(x) - J_{ji}(x)) y^j - ∑_j J_{ji}(x) X^j(x)`. -/
theorem kccFirstInvariant_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y i =
      -(1 / 2 : ℝ) * ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) *
            y j -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * X x j := by
  rw [kccFirstInvariant_apply, lagrangianSemispray_leastSquaresLagrangian hX y i,
    lagrangianNonlinearConn_leastSquaresLagrangian hX y]
  have hconn : ∑ j : Fin n,
      (-(1 / 2 : ℝ) •
        (FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ)) i j * y j =
      -(1 / 2 : ℝ) * ∑ j : Fin n,
        (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) * y j :=
    by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hconn]; ring

/-- Connection-form expression `𝓔_X^i(x, y) = ∑_j N_X(x)_{ij} y^j - ∑_j J_{ji}(x) X^j(x)` for the
first KCC invariant of `leastSquaresLagrangian X`. -/
theorem kccFirstInvariant_leastSquaresLagrangian_eq_conn_sub
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y i =
      ∑ j : Fin n,
          lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y i j * y j -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * X x j := by
  rw [kccFirstInvariant_leastSquaresLagrangian hX y i,
    lagrangianNonlinearConn_leastSquaresLagrangian hX y, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring

/-- **Adapted Horizontal Derivative of the First KCC Invariant for `leastSquaresLagrangian`.**
When `X` is `C²` at `x`, `δ𝓔_X^i / δx^j` expands into the exact four-term second-jet and
Jacobian identity. -/
theorem kccHorizDerivMatrix_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kccHorizDerivMatrix
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))
        (kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))))
        x y i j =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i j k -
            FinslerGeometry.partialDeriv2 X x k i j) * y k -
        ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
        ∑ k : Fin n,
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j -
        (1 / 4 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) := by
  let G_X := lagrangianSemispray (leastSquaresLagrangian X)
  let N_X := lagrangianNonlinearConn G_X
  let E_X := kccFirstInvariant G_X N_X
  let J := FinslerGeometry.jacobianMatrix X x
  have hXd : DifferentiableAt ℝ X x := hX.differentiableAt two_ne_zero
  rw [kccHorizDerivMatrix_apply, horizDeriv_apply]
  have hpos : posPartial (fun p ↦ E_X p.1 p.2 i) x y j =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i j k -
            FinslerGeometry.partialDeriv2 X x k i j) * y k -
        ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
        ∑ k : Fin n, J k i * J k j := by
    have hev : (fun z ↦ E_X z y i) =ᶠ[𝓝 x] fun z ↦
        -(1 / 2 : ℝ) * ∑ k : Fin n,
            (FinslerGeometry.partialDeriv (fun w ↦ X w i) z k -
              FinslerGeometry.partialDeriv (fun w ↦ X w k) z i) * y k -
          ∑ k : Fin n, FinslerGeometry.partialDeriv (fun w ↦ X w k) z i * coordCLM k (X z) := by
      filter_upwards [hX.eventually (by simp)] with z hz
      have hzd : DifferentiableAt ℝ X z := hz.differentiableAt two_ne_zero
      rw [kccFirstInvariant_leastSquaresLagrangian hzd y i]
      simp only [FinslerGeometry.jacobianMatrix_eq_partialDeriv hzd, PiLp.proj_apply]
    have hd1 : HasFDerivAt
        (fun z ↦ ∑ k : Fin n,
          (FinslerGeometry.partialDeriv (fun w ↦ X w i) z k -
            FinslerGeometry.partialDeriv (fun w ↦ X w k) z i) * y k)
        (∑ k : Fin n, y k •
          (fderiv ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w i) z k) x -
            fderiv ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w k) z i) x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        ((differentiableAt_partialDeriv_coord hX i k).hasFDerivAt.fun_sub
          (differentiableAt_partialDeriv_coord hX k i).hasFDerivAt).mul_const (y k)
    have hd2 : HasFDerivAt
        (fun z ↦ ∑ k : Fin n,
          FinslerGeometry.partialDeriv (fun w ↦ X w k) z i * coordCLM k (X z))
        (∑ k : Fin n,
          (coordCLM k (X x) •
              fderiv ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w k) z i) x +
            FinslerGeometry.partialDeriv (fun w ↦ X w k) x i •
              ((coordCLM k).comp (fderiv ℝ X x)))) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hXk : HasFDerivAt (fun z ↦ coordCLM k (X z)) ((coordCLM k).comp (fderiv ℝ X x)) x :=
        (coordCLM k).hasFDerivAt.comp x hXd.hasFDerivAt
      simpa [add_comm] using (differentiableAt_partialDeriv_coord hX k i).hasFDerivAt.fun_mul hXk
    have hdf := (hd1.const_mul (-(1 / 2 : ℝ))).fun_sub hd2
    rw [posPartial_apply, FinslerGeometry.partialDeriv_apply, hev.fderiv_eq, hdf.fderiv]
    simp only [sub_apply, smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, smul_eq_mul, ← FinslerGeometry.partialDeriv_apply,
      FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX,
      ← FinslerGeometry.jacobianMatrix_eq_partialDeriv hXd,
      ← FinslerGeometry.jacobianMatrix_apply, FinslerGeometry.partialDeriv2_comm hX i _ j]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, y k *
        (FinslerGeometry.partialDeriv2 X x i j k - FinslerGeometry.partialDeriv2 X x k i j) =
        ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i j k - FinslerGeometry.partialDeriv2 X x k i j) *
            y k := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∑ k : Fin n, X x k * FinslerGeometry.partialDeriv2 X x k i j =
        ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]; ring
  have hvel : ∀ k : Fin n, velPartial (fun p ↦ E_X p.1 p.2 i) x y k =
      -(1 / 2 : ℝ) * (J i k - J k i) := by
    intro k
    have hfun : (fun v ↦ E_X x v i) = fun v ↦
        -(1 / 2 : ℝ) * ∑ r : Fin n, (J i r - J r i) * coordCLM r v -
          ∑ r : Fin n, J r i * X x r := by
      ext v; exact kccFirstInvariant_leastSquaresLagrangian hXd v i
    have hlin : HasFDerivAt (fun v ↦ ∑ r : Fin n, (J i r - J r i) * coordCLM r v)
        (∑ r : Fin n, (J i r - J r i) • coordCLM r) y :=
      HasFDerivAt.fun_sum fun r _ ↦ (coordCLM r).hasFDerivAt.const_mul (J i r - J r i)
    have hd := (hlin.const_mul (-(1 / 2 : ℝ))).sub_const (∑ r : Fin n, J r i * X x r)
    rw [velPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    simp
  have hsum : ∑ k : Fin n, N_X x y k j * velPartial (fun p ↦ E_X p.1 p.2 i) x y k =
      (1 / 4 : ℝ) * ∑ k : Fin n, (J k j - J j k) * (J i k - J k i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hvel k]
    have hN : N_X x y k j = -(1 / 2 : ℝ) * (J k j - J j k) := by
      change lagrangianNonlinearConn G_X x y k j = _
      rw [lagrangianNonlinearConn_leastSquaresLagrangian hXd y]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, J]
    rw [hN]; ring
  rw [hpos, hsum]

/-- **Equilibrium Formula for `kccHorizDerivMatrix` of `leastSquaresLagrangian`.** At an
equilibrium `X x = 0` where `X` is `C²` at `x`, with `J := jacobianMatrix X x`, the adapted
horizontal derivative matrix of `𝓔_X` at `(x, 0)` equals `-(Jᵀ * J) - (1 / 4) • ((J - Jᵀ) ^ 2)`. -/
theorem kccHorizDerivMatrix_leastSquaresLagrangian_of_eq_zero
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    kccHorizDerivMatrix
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))
        (kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))))
        x 0 =
      -((FinslerGeometry.jacobianMatrix X x)ᵀ * FinslerGeometry.jacobianMatrix X x) -
        (1 / 4 : ℝ) •
          ((FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ) *
            (FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ)) := by
  ext i j
  rw [kccHorizDerivMatrix_leastSquaresLagrangian hX 0 i j, hX0]
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end FirstKCCInvariant

/-! ### 2. KCC Covariant Derivative, Deviation Curvature, and Second Covariant Variation -/

section DeviationEquation

variable {n : ℕ}

private theorem hasDerivAt_comp_prod_euclidean
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {q y : ℝ → EuclideanSpace ℝ (Fin n)} {q' y' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (q t, y t))
    (hq : HasDerivAt q q' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ f (q s, y s))
      (∑ k : Fin n, posPartial f (q t) (y t) k * q' k +
        ∑ k : Fin n, velPartial f (q t) (y t) k * y' k) t := by
  have hcomp : HasDerivAt (fun s ↦ f (q s, y s)) (fderiv ℝ f (q t, y t) (q', y')) t :=
    hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hy)
  refine hcomp.congr_deriv ?_
  have hsplit : (q', y') = (q', 0) + (0, y') := by ext <;> simp
  rw [hsplit, map_add]
  have hpos_eq : ∀ k : Fin n,
      fderiv ℝ f (q t, y t) (EuclideanSpace.single k 1, 0) = posPartial f (q t) (y t) k := by
    intro k
    have hinl := (hasFDerivAt_id (𝕜 := ℝ) (q t)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (y t) (q t))
    have hc := (hf.hasFDerivAt.comp (q t) hinl).fderiv
    rw [posPartial_apply, FinslerGeometry.partialDeriv_apply]
    change _ = fderiv ℝ (f ∘ fun z ↦ (id z, y t)) (q t) (EuclideanSpace.single k 1)
    rw [hc]; rfl
  have hvel_eq : ∀ k : Fin n,
      fderiv ℝ f (q t, y t) (0, EuclideanSpace.single k 1) = velPartial f (q t) (y t) k := by
    intro k
    have hinr := (hasFDerivAt_const (𝕜 := ℝ) (q t) (y t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (y t))
    have hc := (hf.hasFDerivAt.comp (y t) hinr).fderiv
    rw [velPartial_apply, FinslerGeometry.partialDeriv_apply]
    change _ = fderiv ℝ (f ∘ Prod.mk (q t)) (y t) (EuclideanSpace.single k 1)
    rw [hc]; rfl
  have h1 : fderiv ℝ f (q t, y t) (q', 0) = ∑ k : Fin n, posPartial f (q t) (y t) k * q' k := by
    have hq_sum : (q', (0 : EuclideanSpace ℝ (Fin n))) =
        ∑ k : Fin n, q' k • (EuclideanSpace.single k 1, 0) := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      simpa [Prod.fst_sum] using euclideanSpace_eq_sum_single q'
    rw [hq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hpos_eq k, mul_comm]
  have h2 : fderiv ℝ f (q t, y t) (0, y') = ∑ k : Fin n, velPartial f (q t) (y t) k * y' k := by
    have hy_sum : ((0 : EuclideanSpace ℝ (Fin n)), y') =
        ∑ k : Fin n, y' k • (0, EuclideanSpace.single k 1) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simpa [Prod.snd_sum] using euclideanSpace_eq_sum_single y'
    rw [hy_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hvel_eq k, mul_comm]
  rw [h1, h2]

private theorem contDiffAt_lagrangianNonlinearConn_of_contDiffAt
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) p) (i j : Fin n) :
    ContDiffAt ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lagrangianNonlinearConn G q.1 q.2 i j) p := by
  let ev_j : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (coordCLM i).comp (ContinuousLinearMap.apply ℝ _ (0, EuclideanSpace.single j 1))
  have hev : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lagrangianNonlinearConn G q.1 q.2 i j) =ᶠ[𝓝 p]
      fun q ↦ ev_j (fderiv ℝ (Function.uncurry G) q) := by
    filter_upwards [hG.eventually (by simp)] with q hq
    have hqd : DifferentiableAt ℝ (Function.uncurry G) q := hq.differentiableAt two_ne_zero
    have hinr := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
    have hcomp := (coordCLM i).hasFDerivAt.comp q.2 (hqd.hasFDerivAt.comp q.2 hinr)
    rw [lagrangianNonlinearConn_apply, FinslerGeometry.partialDeriv_apply]
    change fderiv ℝ (⇑(coordCLM i) ∘ Function.uncurry G ∘ fun v ↦ (q.1, id v)) q.2
      (EuclideanSpace.single j 1) = _
    rw [hcomp.fderiv]; rfl
  exact (ev_j.contDiff.contDiffAt.comp p (hG.fderiv_right (m := 1) le_rfl)).congr_of_eventuallyEq
    hev

private theorem differentiableAt_lagrangianNonlinearConn_of_contDiffAt
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) p) (i j : Fin n) :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lagrangianNonlinearConn G q.1 q.2 i j) p :=
  (contDiffAt_lagrangianNonlinearConn_of_contDiffAt hG i j).differentiableAt one_ne_zero

/-- The *KCC covariant derivative* `(Dξ / dt)(t) = ξ'(t) + N(q(t), y(t)) ξ(t)` of a variation
field `ξ` along a tangent trajectory `(q, y)` with respect to a nonlinear connection `N`. -/
noncomputable def kccCovDeriv
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (q y ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv ξ t + WithLp.toLp 2 ((N (q t) (y t)).mulVec (ξ t).ofLp)

/-- Definitional formula for `PaperLib.LagrangeHamilton.kccCovDeriv`. -/
theorem kccCovDeriv_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (q y ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kccCovDeriv N q y ξ t =
      deriv ξ t + WithLp.toLp 2 ((N (q t) (y t)).mulVec (ξ t).ofLp) := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.kccCovDeriv`. -/
@[grind =]
theorem kccCovDeriv_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (q y ξ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    kccCovDeriv N q y ξ t i = deriv ξ t i + ∑ j : Fin n, N (q t) (y t) i j * ξ t j := by
  simp [kccCovDeriv_def, Matrix.mulVec, dotProduct]

/-- `C¹` regularity of the KCC covariant derivative `kccCovDeriv N q (deriv q) ξ` at `t` when `N`
is entrywise `C¹` at `(q t, deriv q t)` and `q, ξ` are `C²` at `t`. -/
theorem contDiffAt_kccCovDeriv
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {q ξ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hN : ∀ i j : Fin n, ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N p.1 p.2 i j)
      (q t, deriv q t))
    (hq : ContDiffAt ℝ 2 q t) (hξ : ContDiffAt ℝ 2 ξ t) :
    ContDiffAt ℝ 1 (kccCovDeriv N q (deriv q) ξ) t := by
  have hsum_single : kccCovDeriv N q (deriv q) ξ = fun s ↦
      ∑ i : Fin n, kccCovDeriv N q (deriv q) ξ s i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun s ↦ euclideanSpace_eq_sum_single (kccCovDeriv N q (deriv q) ξ s)
  rw [hsum_single]
  have hpath : ContDiffAt ℝ 1 (fun s ↦ (q s, deriv q s)) t :=
    (hq.of_le one_le_two).prodMk (hq.derivWithin (m := 1) le_rfl)
  have hdξ : ContDiffAt ℝ 1 (deriv ξ) t := hξ.derivWithin (m := 1) le_rfl
  refine ContDiffAt.sum fun i _ ↦
    (?_ : ContDiffAt ℝ 1 (fun s ↦ kccCovDeriv N q (deriv q) ξ s i) t).smul contDiffAt_const
  have hcoord : (fun s ↦ kccCovDeriv N q (deriv q) ξ s i) =
      fun s ↦ coordCLM i (deriv ξ s) + ∑ j : Fin n, N (q s) (deriv q s) i j * coordCLM j (ξ s) :=
    funext fun s ↦ kccCovDeriv_apply N q (deriv q) ξ s i
  rw [hcoord]
  have h1 : ContDiffAt ℝ 1 (fun s ↦ coordCLM i (deriv ξ s)) t :=
    (coordCLM i).contDiff.contDiffAt.comp t hdξ
  refine h1.add (ContDiffAt.sum fun j _ ↦ ?_)
  have hNj : ContDiffAt ℝ 1 (fun s ↦ N (q s) (deriv q s) i j) t := by
    change ContDiffAt ℝ 1 ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      N p.1 p.2 i j) ∘ fun s ↦ (q s, deriv q s)) t
    exact (hN i j).comp t hpath
  have hξj : ContDiffAt ℝ 1 (fun s ↦ coordCLM j (ξ s)) t :=
    (coordCLM j).contDiff.contDiffAt.comp t (hξ.of_le one_le_two)
  exact hNj.mul hξj

/-- Along a `C²` semispray `G` and `C²` curves `q, ξ` at `t`, the KCC covariant derivative
`kccCovDeriv (lagrangianNonlinearConn G) q (deriv q) ξ` is `C¹` at `t`. -/
theorem contDiffAt_kccCovDeriv_lagrangianNonlinearConn
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q ξ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) (q t, deriv q t))
    (hq : ContDiffAt ℝ 2 q t) (hξ : ContDiffAt ℝ 2 ξ t) :
    ContDiffAt ℝ 1 (kccCovDeriv (lagrangianNonlinearConn G) q (deriv q) ξ) t :=
  contDiffAt_kccCovDeriv (contDiffAt_lagrangianNonlinearConn_of_contDiffAt hG) hq hξ

/-- The *deviation curvature matrix* (*second KCC invariant*) `P(x, y)` associated to a semispray
`G` and nonlinear connection `N`. -/
noncomputable def kccDeviationMatrix
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -2 * posPartial (fun p ↦ G p.1 p.2 i) x y j -
      2 * ∑ k : Fin n, G x y k * velPartial (fun p ↦ N p.1 p.2 i j) x y k +
      ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) x y k * y k +
      ∑ k : Fin n, N x y i k * N x y k j

/-- Definitional formula for `PaperLib.LagrangeHamilton.kccDeviationMatrix`. -/
theorem kccDeviationMatrix_def
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    kccDeviationMatrix G N x y = Matrix.of fun i j ↦
      -2 * posPartial (fun p ↦ G p.1 p.2 i) x y j -
        2 * ∑ k : Fin n, G x y k * velPartial (fun p ↦ N p.1 p.2 i j) x y k +
        ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) x y k * y k +
        ∑ k : Fin n, N x y i k * N x y k j := by rfl

/-- Entrywise evaluation of `PaperLib.LagrangeHamilton.kccDeviationMatrix`. -/
@[grind =]
theorem kccDeviationMatrix_apply
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kccDeviationMatrix G N x y i j =
      -2 * posPartial (fun p ↦ G p.1 p.2 i) x y j -
        2 * ∑ k : Fin n, G x y k * velPartial (fun p ↦ N p.1 p.2 i j) x y k +
        ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) x y k * y k +
        ∑ k : Fin n, N x y i k * N x y k j := by rfl

/-- **Second Covariant Variation Theorem (Jacobi–KCC Deviation Equation).** Along a trajectory
`(q, y)` satisfying `q'(t) = y(t)` and `y'(t) = -2 G(q(t), y(t))`, with `N` entrywise
differentiable at `(q t, y t)`, every `C²` variation `ξ` solving the linearized semispray equation
at `t` satisfies `(D²ξ / dt²)(t) = P(q(t), y(t)) ξ(t)`. -/
theorem kccCovDeriv_kccCovDeriv_eq_mulVec
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {q y ξ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hq : HasDerivAt q (y t) t)
    (hy : HasDerivAt y ((-2 : ℝ) • G (q t) (y t)) t)
    (hN : ∀ i j : Fin n, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N p.1 p.2 i j) (q t, y t))
    (hξ : ContDiffAt ℝ 2 ξ t)
    (hlin : ∀ i : Fin n, deriv (deriv ξ) t i +
      2 * ∑ j : Fin n, posPartial (fun p ↦ G p.1 p.2 i) (q t) (y t) j * ξ t j +
      2 * ∑ j : Fin n, N (q t) (y t) i j * deriv ξ t j = 0) :
    kccCovDeriv N q y (kccCovDeriv N q y ξ) t =
      WithLp.toLp 2 ((kccDeviationMatrix G N (q t) (y t)).mulVec (ξ t).ofLp) := by
  let dN (i j : Fin n) : ℝ :=
    ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) (q t) (y t) k * y t k -
      2 * ∑ k : Fin n, G (q t) (y t) k * velPartial (fun p ↦ N p.1 p.2 i j) (q t) (y t) k
  have hξ1 : HasDerivAt ξ (deriv ξ t) t := (hξ.differentiableAt two_ne_zero).hasDerivAt
  have hξ2 : HasDerivAt (deriv ξ) (deriv (deriv ξ) t) t :=
    ((hξ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hcov_deriv : HasDerivAt (kccCovDeriv N q y ξ)
      (WithLp.toLp 2 fun i ↦ deriv (deriv ξ) t i +
        ∑ j : Fin n, (dN i j * ξ t j + N (q t) (y t) i j * deriv ξ t j)) t := by
    have hcoord : ∀ i : Fin n, HasDerivAt (fun s ↦ kccCovDeriv N q y ξ s i)
        (deriv (deriv ξ) t i +
          ∑ j : Fin n, (dN i j * ξ t j + N (q t) (y t) i j * deriv ξ t j)) t := fun i ↦ by
      have hdξ_i := (coordCLM i).hasFDerivAt.comp_hasDerivAt t hξ2
      have hsum_i : HasDerivAt (fun s ↦ ∑ j : Fin n, N (q s) (y s) i j * ξ s j)
          (∑ j : Fin n, (dN i j * ξ t j + N (q t) (y t) i j * deriv ξ t j)) t := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hN_ij : HasDerivAt (fun s ↦ N (q s) (y s) i j) (dN i j) t :=
          (hasDerivAt_comp_prod_euclidean (hN i j) hq hy).congr_deriv (by
            simp only [dN, PiLp.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
        exact hN_ij.mul ((coordCLM j).hasFDerivAt.comp_hasDerivAt t hξ1)
      rw [show (fun s ↦ kccCovDeriv N q y ξ s i) =
        fun s ↦ deriv ξ s i + ∑ j : Fin n, N (q s) (y s) i j * ξ s j from
        funext fun s ↦ kccCovDeriv_apply N q y ξ s i]
      exact hdξ_i.add hsum_i
    rw [show kccCovDeriv N q y ξ = fun s ↦
      ∑ i : Fin n, kccCovDeriv N q y ξ s i • EuclideanSpace.single i (1 : ℝ) from
      funext fun s ↦ euclideanSpace_eq_sum_single (kccCovDeriv N q y ξ s)]
    refine (HasDerivAt.fun_sum fun i _ ↦
      (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))).congr_deriv ?_
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  ext i
  rw [kccCovDeriv_apply, hcov_deriv.deriv]
  simp only [kccCovDeriv_apply, Matrix.mulVec, dotProduct, kccDeviationMatrix_apply]
  have h1 : ∑ k : Fin n, N (q t) (y t) i k *
      (deriv ξ t k + ∑ j : Fin n, N (q t) (y t) k j * ξ t j) =
      ∑ j : Fin n, N (q t) (y t) i j * deriv ξ t j +
        ∑ j : Fin n, (∑ k : Fin n, N (q t) (y t) i k * N (q t) (y t) k j) * ξ t j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact congrArg _ Finset.sum_comm
  rw [h1]
  have h2 : ∑ j : Fin n, (dN i j * ξ t j + N (q t) (y t) i j * deriv ξ t j) =
      ∑ j : Fin n, dN i j * ξ t j + ∑ j : Fin n, N (q t) (y t) i j * deriv ξ t j :=
    Finset.sum_add_distrib
  have h3 : ∑ j : Fin n,
      (-2 * posPartial (fun p ↦ G p.1 p.2 i) (q t) (y t) j -
        2 * ∑ k : Fin n, G (q t) (y t) k * velPartial (fun p ↦ N p.1 p.2 i j) (q t) (y t) k +
        ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) (q t) (y t) k * y t k +
        ∑ k : Fin n, N (q t) (y t) i k * N (q t) (y t) k j) * ξ t j =
      -2 * ∑ j : Fin n, posPartial (fun p ↦ G p.1 p.2 i) (q t) (y t) j * ξ t j +
        ∑ j : Fin n, dN i j * ξ t j +
        ∑ j : Fin n, (∑ k : Fin n, N (q t) (y t) i k * N (q t) (y t) k j) * ξ t j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [dN]; ring
  change deriv (deriv ξ) t i + _ + _ = _
  linarith [hlin i, h2, h3]

/-- Specialization of `kccCovDeriv_kccCovDeriv_eq_mulVec` along a `C²` semispray `G` with canonical
nonlinear connection `N = lagrangianNonlinearConn G` and velocity curve `y = deriv q` for a `C³`
solution `q` of `q''(t) = -2 G(q(t), q'(t))`. -/
theorem kccCovDeriv_lagrangianNonlinearConn_eq_mulVec
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q ξ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) (q t, deriv q t))
    (hq : ContDiffAt ℝ 3 q t)
    (hode : deriv (deriv q) t = (-2 : ℝ) • G (q t) (deriv q t))
    (hξ : ContDiffAt ℝ 2 ξ t)
    (hlin : ∀ i : Fin n, deriv (deriv ξ) t i +
      2 * ∑ j : Fin n, posPartial (fun p ↦ G p.1 p.2 i) (q t) (deriv q t) j * ξ t j +
      2 * ∑ j : Fin n, lagrangianNonlinearConn G (q t) (deriv q t) i j * deriv ξ t j = 0) :
    kccCovDeriv (lagrangianNonlinearConn G) q (deriv q)
        (kccCovDeriv (lagrangianNonlinearConn G) q (deriv q) ξ) t =
      WithLp.toLp 2
        ((kccDeviationMatrix G (lagrangianNonlinearConn G) (q t) (deriv q t)).mulVec (ξ t).ofLp) :=
  by
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hq2 : HasDerivAt (deriv q) ((-2 : ℝ) • G (q t) (deriv q t)) t := by
    rw [← hode]
    exact ((hq.derivWithin (m := 2) (by norm_num)).differentiableAt two_ne_zero).hasDerivAt
  exact kccCovDeriv_kccCovDeriv_eq_mulVec hq1 hq2
    (differentiableAt_lagrangianNonlinearConn_of_contDiffAt hG) hξ hlin

private theorem kccDeviationMatrix_eq_torsion_sub_of_diff
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hGx : DifferentiableAt ℝ (fun z ↦ G z y) x)
    (hGy : DifferentiableAt ℝ (fun v ↦ G x v) y)
    (hNx : ∀ i k : Fin n, DifferentiableAt ℝ (fun z ↦ lagrangianNonlinearConn G z y i k) x)
    (hN_indep : ∀ v, lagrangianNonlinearConn G x v = lagrangianNonlinearConn G x y)
    (i j : Fin n) :
    kccDeviationMatrix G (lagrangianNonlinearConn G) x y i j =
      ∑ k : Fin n, lagrangianDTorsion (lagrangianNonlinearConn G) x y i j k * y k -
        kccHorizDerivMatrix (lagrangianNonlinearConn G)
          (kccFirstInvariant G (lagrangianNonlinearConn G)) x y i j := by
  set N := lagrangianNonlinearConn G
  set E := kccFirstInvariant G N
  have hvel_N : ∀ a b k : Fin n, velPartial (fun p ↦ N p.1 p.2 a b) x y k = 0 := fun a b k ↦
    velPartial_eq_zero_of_const_vel (fun v ↦ by dsimp only; rw [hN_indep v]) k
  have htor : ∀ k : Fin n, lagrangianDTorsion N x y i j k =
      posPartial (fun p ↦ N p.1 p.2 i j) x y k - posPartial (fun p ↦ N p.1 p.2 i k) x y j := by
    intro k
    rw [lagrangianDTorsion_apply,
      horizDeriv_eq_posPartial_of_const_vel N (fun v ↦ by dsimp only; rw [hN_indep v]) k,
      horizDeriv_eq_posPartial_of_const_vel N (fun v ↦ by dsimp only; rw [hN_indep v]) j]
  have hGxi : DifferentiableAt ℝ (fun z ↦ G z y i) x := by
    change DifferentiableAt ℝ (⇑(coordCLM i) ∘ fun z ↦ G z y) x
    exact (coordCLM i).differentiableAt.comp x hGx
  have hGyi : DifferentiableAt ℝ (fun v ↦ G x v i) y := by
    change DifferentiableAt ℝ (⇑(coordCLM i) ∘ fun v ↦ G x v) y
    exact (coordCLM i).differentiableAt.comp y hGy
  have hpos_E : posPartial (fun p ↦ E p.1 p.2 i) x y j =
      2 * posPartial (fun p ↦ G p.1 p.2 i) x y j -
        ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i k) x y j * y k := by
    have hfun : (fun z ↦ E z y i) = fun z ↦ 2 * G z y i - ∑ k : Fin n, N z y i k * y k := by
      ext z; exact kccFirstInvariant_apply G N z y i
    have hd1 : HasFDerivAt (fun z ↦ 2 * G z y i) ((2 : ℝ) • fderiv ℝ (fun z ↦ G z y i) x) x :=
      hGxi.hasFDerivAt.const_mul 2
    have hd2 : HasFDerivAt (fun z ↦ ∑ k : Fin n, N z y i k * y k)
        (∑ k : Fin n, y k • fderiv ℝ (fun z ↦ N z y i k) x) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hNx i k).hasFDerivAt.mul_const (y k)
    rw [posPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, (hd1.fun_sub hd2).fderiv]
    simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, posPartial_apply,
      FinslerGeometry.partialDeriv_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hvel_E : ∀ r : Fin n, velPartial (fun p ↦ E p.1 p.2 i) x y r = N x y i r := by
    intro r
    have hfun : (fun v ↦ E x v i) =
        fun v ↦ 2 * G x v i - ∑ k : Fin n, N x y i k * coordCLM k v := by
      ext v; rw [kccFirstInvariant_apply, hN_indep v]; rfl
    have hd1 : HasFDerivAt (fun v ↦ 2 * G x v i) ((2 : ℝ) • fderiv ℝ (fun v ↦ G x v i) y) y :=
      hGyi.hasFDerivAt.const_mul 2
    have hd2 : HasFDerivAt (fun v ↦ ∑ k : Fin n, N x y i k * coordCLM k v)
        (∑ k : Fin n, N x y i k • coordCLM k) y :=
      HasFDerivAt.fun_sum fun k _ ↦ (coordCLM k).hasFDerivAt.const_mul (N x y i k)
    rw [velPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, (hd1.fun_sub hd2).fderiv]
    simp only [sub_apply, smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul, single_coord,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hNr : fderiv ℝ (fun v ↦ G x v i) y (EuclideanSpace.single r 1) = N x y i r := by
      rw [← FinslerGeometry.partialDeriv_apply, ← lagrangianNonlinearConn_apply]
    rw [hNr]; ring
  rw [kccDeviationMatrix_apply, kccHorizDerivMatrix_apply, horizDeriv_apply, hpos_E]
  simp only [hvel_N i j, mul_zero, Finset.sum_const_zero, sub_zero, htor, hvel_E]
  have hcomm : ∑ r : Fin n, N x y r j * N x y i r = ∑ k : Fin n, N x y i k * N x y k j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsplit : ∑ k : Fin n,
      (posPartial (fun p ↦ N p.1 p.2 i j) x y k - posPartial (fun p ↦ N p.1 p.2 i k) x y j) * y k =
      ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i j) x y k * y k -
        ∑ k : Fin n, posPartial (fun p ↦ N p.1 p.2 i k) x y j * y k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith [hcomm, hsplit]

/-- **Torsion–First-Invariant Decomposition of `kccDeviationMatrix`.** When `G` is jointly `C²` at
`(x, y)` and its canonical nonlinear connection `N = lagrangianNonlinearConn G` is velocity
independent along the fiber over `x`,
`P^i_j(x, y) = ∑_k R^i_{jk}(x, y) y^k - (δ𝓔^i / δx^j)(x, y)`. -/
theorem kccDeviationMatrix_eq_torsion_sub_kccHorizDerivMatrix
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) (x, y))
    (hN : ∀ v, lagrangianNonlinearConn G x v = lagrangianNonlinearConn G x y)
    (i j : Fin n) :
    kccDeviationMatrix G (lagrangianNonlinearConn G) x y i j =
      ∑ k : Fin n, lagrangianDTorsion (lagrangianNonlinearConn G) x y i j k * y k -
        kccHorizDerivMatrix (lagrangianNonlinearConn G)
          (kccFirstInvariant G (lagrangianNonlinearConn G)) x y i j := by
  have hGd : DifferentiableAt ℝ (Function.uncurry G) (x, y) := hG.differentiableAt two_ne_zero
  have hGx : DifferentiableAt ℝ (fun z ↦ G z y) x := by
    change DifferentiableAt ℝ (Function.uncurry G ∘ fun z ↦ (z, y)) x
    exact hGd.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
  have hGy : DifferentiableAt ℝ (fun v ↦ G x v) y := by
    change DifferentiableAt ℝ (Function.uncurry G ∘ fun v ↦ (x, v)) y
    exact hGd.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have hNx : ∀ a b : Fin n, DifferentiableAt ℝ (fun z ↦ lagrangianNonlinearConn G z y a b) x := by
    intro a b
    change DifferentiableAt ℝ
      ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lagrangianNonlinearConn G p.1 p.2 a b) ∘ fun z ↦ (z, y)) x
    exact (differentiableAt_lagrangianNonlinearConn_of_contDiffAt hG a b).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))
  exact kccDeviationMatrix_eq_torsion_sub_of_diff hGx hGy hNx hN i j

/-- **Torsion–First-Invariant Decomposition for `leastSquaresLagrangian`.** When `X` is `C²` at
`x`, the deviation curvature matrix of `leastSquaresLagrangian X` decomposes into Cartan `d`-torsion
minus the adapted horizontal derivative of the first KCC invariant. -/
theorem kccDeviationMatrix_leastSquaresLagrangian_eq
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y i j =
      ∑ k : Fin n,
          lagrangianDTorsion
            (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))
            x y i j k * y k -
        kccHorizDerivMatrix
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))
          (kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
            (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))))
          x y i j := by
  let G_X := lagrangianSemispray (leastSquaresLagrangian X)
  have hXd : DifferentiableAt ℝ X x := hX.differentiableAt two_ne_zero
  have hevX : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ X z := by
    filter_upwards [hX.eventually (by simp)] with z hz; exact hz.differentiableAt two_ne_zero
  have hGx : DifferentiableAt ℝ (fun z ↦ G_X z y) x := by
    have hcoord : ∀ k : Fin n, DifferentiableAt ℝ (fun z ↦ G_X z y k) x := fun k ↦ by
      have hev : (fun z ↦ G_X z y k) =ᶠ[𝓝 x] fun z ↦ -(1 / 2 : ℝ) *
          (∑ r : Fin n, (FinslerGeometry.partialDeriv (fun w ↦ X w k) z r -
              FinslerGeometry.partialDeriv (fun w ↦ X w r) z k) * y r +
            ∑ r : Fin n, FinslerGeometry.partialDeriv (fun w ↦ X w r) z k * coordCLM r (X z)) := by
        filter_upwards [hevX] with z hz
        rw [lagrangianSemispray_leastSquaresLagrangian hz y k]
        simp only [FinslerGeometry.jacobianMatrix_eq_partialDeriv hz, PiLp.proj_apply]
      have hd1 := DifferentiableAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        ((differentiableAt_partialDeriv_coord hX k r).sub
          (differentiableAt_partialDeriv_coord hX r k)).mul_const (y r)
      have hd2 := DifferentiableAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        (differentiableAt_partialDeriv_coord hX r k).mul ((coordCLM r).differentiableAt.comp x hXd)
      exact ((hd1.add hd2).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq hev
    rw [show (fun z ↦ G_X z y) = fun z ↦ ∑ k : Fin n, G_X z y k • EuclideanSpace.single k (1 : ℝ)
      from funext fun z ↦ euclideanSpace_eq_sum_single (G_X z y)]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hcoord k).smul_const (EuclideanSpace.single k 1)
  have hGy : DifferentiableAt ℝ (fun v ↦ G_X x v) y := by
    let J := FinslerGeometry.jacobianMatrix X x
    have hcoord : ∀ k : Fin n, DifferentiableAt ℝ (fun v ↦ G_X x v k) y := fun k ↦ by
      rw [show (fun v ↦ G_X x v k) = fun v ↦ -(1 / 2 : ℝ) *
        (∑ r : Fin n, (J k r - J r k) * coordCLM r v + ∑ r : Fin n, J r k * X x r) from
        funext fun v ↦ lagrangianSemispray_leastSquaresLagrangian hXd v k]
      exact (((DifferentiableAt.fun_sum fun r _ ↦
        (coordCLM r).differentiableAt.const_mul (J k r - J r k)).add_const _).const_mul _)
    rw [show (fun v ↦ G_X x v) = fun v ↦ ∑ k : Fin n, G_X x v k • EuclideanSpace.single k (1 : ℝ)
      from funext fun v ↦ euclideanSpace_eq_sum_single (G_X x v)]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hcoord k).smul_const (EuclideanSpace.single k 1)
  have hNx : ∀ a b : Fin n, DifferentiableAt ℝ (fun z ↦ lagrangianNonlinearConn G_X z y a b) x :=
    fun a b ↦ by
      have hev : (fun z ↦ lagrangianNonlinearConn G_X z y a b) =ᶠ[𝓝 x] fun z ↦ -(1 / 2 : ℝ) *
          (FinslerGeometry.partialDeriv (fun w ↦ X w a) z b -
            FinslerGeometry.partialDeriv (fun w ↦ X w b) z a) := by
        filter_upwards [hevX] with z hz
        rw [lagrangianNonlinearConn_leastSquaresLagrangian hz y]
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
          FinslerGeometry.jacobianMatrix_eq_partialDeriv hz]
      exact (((differentiableAt_partialDeriv_coord hX a b).sub
        (differentiableAt_partialDeriv_coord hX b a)).const_mul _).congr_of_eventuallyEq hev
  exact kccDeviationMatrix_eq_torsion_sub_of_diff hGx hGy hNx
    (fun v ↦ lagrangianNonlinearConn_leastSquaresLagrangian_indep hXd v y) i j

/-- **Rest-State Equilibrium Deviation Matrix of `leastSquaresLagrangian`.** At an equilibrium
`X x = 0` where `X` is `C²` at `x`, with `J := jacobianMatrix X x`, the KCC deviation matrix at
`(x, 0)` equals `Jᵀ * J + (1 / 4) • ((J - Jᵀ) * (J - Jᵀ))`. -/
theorem kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0 =
      (FinslerGeometry.jacobianMatrix X x)ᵀ * FinslerGeometry.jacobianMatrix X x +
        (1 / 4 : ℝ) •
          ((FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ) *
            (FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ)) := by
  have hmat : kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0 =
      -kccHorizDerivMatrix
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))
        (kccFirstInvariant (lagrangianSemispray (leastSquaresLagrangian X))
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))))
        x 0 := by
    ext i j
    rw [kccDeviationMatrix_leastSquaresLagrangian_eq hX 0 i j]
    simp
  rw [hmat, kccHorizDerivMatrix_leastSquaresLagrangian_of_eq_zero hX hX0]
  ext i j
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Symmetric-Strain Trace Identity at Rest Equilibria.** At an equilibrium `X x = 0` where `X`
is `C²` at `x`, with `J := jacobianMatrix X x`, the trace of the KCC deviation matrix at `(x, 0)`
equals the sum of squares `(1 / 4) ∑_i ∑_j (J_{ij} + J_{ji})²`. -/
theorem trace_kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    Matrix.trace
        (kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0) =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (FinslerGeometry.jacobianMatrix X x i j + FinslerGeometry.jacobianMatrix X x j i) ^ 2 := by
  let J := FinslerGeometry.jacobianMatrix X x
  rw [kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero hX hX0]
  change Matrix.trace (Jᵀ * J + (1 / 4 : ℝ) • ((J - Jᵀ) * (J - Jᵀ))) =
    (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (J i j + J j i) ^ 2
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have htr1 : Matrix.trace (Jᵀ * J) = ∑ i : Fin n, ∑ j : Fin n, (J i j) ^ 2 := by
    rw [Matrix.trace, ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have htr2 : Matrix.trace ((J - Jᵀ) * (J - Jᵀ)) =
      -∑ i : Fin n, ∑ j : Fin n, (J i j - J j i) ^ 2 := by
    rw [Matrix.trace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.transpose_apply]; ring
  rw [htr1, htr2, sum_sq_matrix_symmetrize J, mul_neg, ← sub_eq_add_neg, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Universal Trace Nonnegativity at Least-Squares Rest States.** At every `C²` equilibrium
`X x = 0`, the trace of the KCC deviation matrix at `(x, 0)` is nonnegative. -/
theorem trace_kccDeviationMatrix_leastSquaresLagrangian_nonneg_of_eq_zero
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    0 ≤ Matrix.trace
      (kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0) := by
  rw [trace_kccDeviationMatrix_leastSquaresLagrangian_of_eq_zero hX hX0]
  positivity

end DeviationEquation

/-! ### 3. Jacobi Stability, Spectral & Routh–Hurwitz Criteria, and Canonical Benchmarks -/

section JacobiStability

variable {n : ℕ}

private theorem multiset_sum_nonpos {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons]
    linarith [hs a (Multiset.mem_cons_self a t), ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]

/-- A real `n × n` matrix `M` is *Jacobi stable* if every complex eigenvalue of its complexification
`M.map (algebraMap ℝ ℂ)` has strictly negative real part. -/
def IsJacobiStableMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ → μ.re < 0

/-- Definitional formula for `PaperLib.LagrangeHamilton.IsJacobiStableMatrix`. -/
theorem isJacobiStableMatrix_def (M : Matrix (Fin n) (Fin n) ℝ) :
    IsJacobiStableMatrix M =
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ → μ.re < 0) := by rfl

/-- Characterization of `PaperLib.LagrangeHamilton.IsJacobiStableMatrix`. -/
@[grind =]
theorem isJacobiStableMatrix_iff {M : Matrix (Fin n) (Fin n) ℝ} :
    IsJacobiStableMatrix M ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ → μ.re < 0 :=
  Iff.rfl

/-- Pointwise *Jacobi stability* of a deviation matrix field `P` at `(x, y)`. -/
def IsJacobiStableAt
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsJacobiStableMatrix (P x y)

/-- Definitional formula for `PaperLib.LagrangeHamilton.IsJacobiStableAt`. -/
theorem isJacobiStableAt_def
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsJacobiStableAt P x y = IsJacobiStableMatrix (P x y) := by rfl

/-- Characterization of `PaperLib.LagrangeHamilton.IsJacobiStableAt`. -/
@[simp, grind =]
theorem isJacobiStableAt_iff
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    IsJacobiStableAt P x y ↔ IsJacobiStableMatrix (P x y) := Iff.rfl

/-- *Jacobi stability on a subset* `S` of `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def IsJacobiStableOn
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, IsJacobiStableAt P p.1 p.2

/-- Definitional formula for `PaperLib.LagrangeHamilton.IsJacobiStableOn`. -/
theorem isJacobiStableOn_def
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsJacobiStableOn P S = (∀ p ∈ S, IsJacobiStableAt P p.1 p.2) := by rfl

/-- Characterization of `PaperLib.LagrangeHamilton.IsJacobiStableOn`. -/
@[grind =]
theorem isJacobiStableOn_iff
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsJacobiStableOn P S ↔ ∀ p ∈ S, IsJacobiStableMatrix (P p.1 p.2) := by
  simp [IsJacobiStableOn]

/-- Global *Jacobi stability* of a deviation matrix field `P` across the entire tangent space. -/
def IsJacobiStable
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x y, IsJacobiStableAt P x y

/-- Definitional formula for `PaperLib.LagrangeHamilton.IsJacobiStable`. -/
theorem isJacobiStable_def
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsJacobiStable P = (∀ x y, IsJacobiStableAt P x y) := by rfl

/-- Characterization of `PaperLib.LagrangeHamilton.IsJacobiStable`. -/
@[grind =]
theorem isJacobiStable_iff
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} :
    IsJacobiStable P ↔ ∀ x y, IsJacobiStableMatrix (P x y) := by
  simp [IsJacobiStable]

/-- **Characteristic-Polynomial Characterization of Jacobi Stability.** `M` is Jacobi stable if and
only if every complex root of `(M.map (algebraMap ℝ ℂ)).charpoly` has strictly negative real
part. -/
theorem isJacobiStableMatrix_iff_charpoly_roots (M : Matrix (Fin n) (Fin n) ℝ) :
    IsJacobiStableMatrix M ↔ ∀ μ : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0 := by
  rw [isJacobiStableMatrix_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    show Matrix.toLin' (M.map (algebraMap ℝ ℂ)) = (M.map (algebraMap ℝ ℂ)).mulVecLin from rfl,
    Matrix.charpoly_mulVecLin]

/-- **Trace Obstruction to Jacobi Stability.** In positive dimension `[NeZero n]`, every Jacobi
stable real matrix `M` has strictly negative trace `Matrix.trace M < 0`. -/
theorem trace_neg_of_isJacobiStableMatrix [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsJacobiStableMatrix M) : Matrix.trace M < 0 := by
  let Mc : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  have hroots_lt : ∀ μ ∈ Mc.charpoly.roots, μ.re < 0 := fun μ hμ ↦
    (isJacobiStableMatrix_iff_charpoly_roots M).mp hM μ
      ((Polynomial.mem_roots Mc.charpoly_monic.ne_zero).mp hμ)
  have hcard : Mc.charpoly.roots.card = n := by
    rw [(IsAlgClosed.splits Mc.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : (Mc.charpoly.roots.map Complex.re) ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    rw [Multiset.card_map, hcard, Multiset.card_zero] at hc
    exact NeZero.ne n hc
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
  have hsum_neg : (Mc.charpoly.roots.map Complex.re).sum < 0 := by
    rw [← Multiset.cons_erase hr, Multiset.sum_cons]
    have herase : ((Mc.charpoly.roots.map Complex.re).erase μ.re).sum ≤ 0 := by
      refine multiset_sum_nonpos fun x hx ↦ ?_
      obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_erase hx)
      exact (hroots_lt ν hν).le
    linarith [hroots_lt μ hμ]
  have htr_c : Mc.trace = Complex.ofReal (Matrix.trace M) := by
    simp [Mc, Matrix.trace]
  have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have htr_re : Matrix.trace M = (Mc.charpoly.roots.map Complex.re).sum := by
    have h1 := congrArg Complex.re (Matrix.trace_eq_sum_roots_charpoly Mc)
    rw [htr_c, Complex.ofReal_re, hre_sum] at h1
    exact h1
  rwa [htr_re]

/-- Any real `n × n` matrix (`[NeZero n]`) with nonnegative trace is Jacobi unstable. -/
theorem not_isJacobiStableMatrix_of_trace_nonneg [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (htr : 0 ≤ Matrix.trace M) : ¬ IsJacobiStableMatrix M :=
  fun hstab ↦ not_lt_of_ge htr (trace_neg_of_isJacobiStableMatrix hstab)

/-- **Planar Routh–Hurwitz Criterion.** A `2 × 2` real matrix `M` is Jacobi stable if and only if
`Matrix.trace M < 0` and `0 < M.det`. -/
theorem isJacobiStableMatrix_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsJacobiStableMatrix M ↔ Matrix.trace M < 0 ∧ 0 < M.det := by
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℝ ℂ)
  let τ : ℝ := Matrix.trace M
  let Δ : ℝ := M.det
  have heval : ∀ μ : ℂ, Mc.charpoly.IsRoot μ ↔
      μ ^ 2 - Complex.ofReal τ * μ + Complex.ofReal Δ = 0 := by
    intro μ
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hdet : (Matrix.scalar (Fin 2) μ - Mc).det =
        μ ^ 2 - Complex.ofReal τ * μ + Complex.ofReal Δ := by
      rw [Matrix.det_fin_two]
      simp only [τ, Δ, Matrix.trace_fin_two, Matrix.det_fin_two, Mc, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.map_apply,
        Complex.coe_algebraMap, zero_sub, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul]
      ring
    rw [hdet]
  rw [isJacobiStableMatrix_iff_charpoly_roots]
  constructor
  · intro hroots
    have htr : τ < 0 :=
      trace_neg_of_isJacobiStableMatrix ((isJacobiStableMatrix_iff_charpoly_roots M).mpr hroots)
    refine ⟨htr, ?_⟩
    have hdeg : Mc.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; decide
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root Mc.charpoly hdeg
    have hquad := (heval μ).mp hμ
    have hre_eq := congrArg Complex.re hquad
    have him_eq := congrArg Complex.im hquad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.zero_im, zero_mul, sub_zero] at hre_eq him_eq
    by_cases hbim : μ.im = 0
    · let ν : ℂ := Complex.ofReal (τ - μ.re)
      have hν_root : Mc.charpoly.IsRoot ν := by
        rw [heval]
        have hreal : μ.re * μ.re - τ * μ.re + Δ = 0 := by simpa [hbim] using hre_eq
        have halg : (τ - μ.re) ^ 2 - τ * (τ - μ.re) + Δ = μ.re * μ.re - τ * μ.re + Δ := by ring
        have hzero : (τ - μ.re) ^ 2 - τ * (τ - μ.re) + Δ = 0 := halg.trans hreal
        simpa [ν] using congrArg Complex.ofReal hzero
      have hμ_neg : μ.re < 0 := hroots μ hμ
      have hν_neg : τ - μ.re < 0 := by simpa [ν] using hroots ν hν_root
      have hdet_prod : Δ = (-μ.re) * (-(τ - μ.re)) := by
        have hreal : μ.re * μ.re - τ * μ.re + Δ = 0 := by simpa [hbim] using hre_eq
        linarith
      rw [show M.det = Δ from rfl, hdet_prod]
      exact mul_pos (neg_pos.mpr hμ_neg) (neg_pos.mpr hν_neg)
    · have hfac : μ.im * (2 * μ.re - τ) = 0 := by linarith
      have hre_half : 2 * μ.re - τ = 0 := (mul_eq_zero.mp hfac).resolve_left hbim
      have hpos_im : 0 < μ.im ^ 2 := sq_pos_of_ne_zero hbim
      change 0 < Δ
      nlinarith
  · rintro ⟨htr, hdet⟩ μ hμ
    have hquad := (heval μ).mp hμ
    have hre_eq := congrArg Complex.re hquad
    have him_eq := congrArg Complex.im hquad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.zero_im, zero_mul, sub_zero] at hre_eq him_eq
    by_cases hbim : μ.im = 0
    · have hreal : μ.re * μ.re - τ * μ.re + Δ = 0 := by simpa [hbim] using hre_eq
      by_contra hge
      push Not at hge
      nlinarith [htr, hdet]
    · have hfac : μ.im * (2 * μ.re - τ) = 0 := by linarith
      have hre_half : 2 * μ.re - τ = 0 := (mul_eq_zero.mp hfac).resolve_left hbim
      linarith [htr]

/-- **Universal Rest-State Jacobi Instability of Least-Squares Lagrangians.** In positive dimension
`[NeZero n]`, if `X` is `C²` at an equilibrium `x` (`X x = 0`), the rest state `(x, 0)` is never
Jacobi stable for `leastSquaresLagrangian X`. -/
theorem not_isJacobiStableAt_leastSquaresLagrangian_of_eq_zero [NeZero n]
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    ¬ IsJacobiStableAt
      (kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))) x 0 := by
  rw [isJacobiStableAt_iff]
  exact not_isJacobiStableMatrix_of_trace_nonneg
    (trace_kccDeviationMatrix_leastSquaresLagrangian_nonneg_of_eq_zero hX hX0)

/-- Any `C²` equilibrium `X x = 0` in dimension `n ≥ 1` obstructs global Jacobi stability of the
least-squares Lagrangian `leastSquaresLagrangian X`. -/
theorem not_isJacobiStable_leastSquaresLagrangian_of_eq_zero [NeZero n]
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (hX0 : X x = 0) :
    ¬ IsJacobiStable
      (kccDeviationMatrix (lagrangianSemispray (leastSquaresLagrangian X))
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)))) :=
  fun hstab ↦ not_isJacobiStableAt_leastSquaresLagrangian_of_eq_zero hX hX0 (hstab x 0)

/-- For a symmetric linear vector field `X(x) = A x` (`A.IsSymm`), the deviation matrix of
`leastSquaresLagrangian` equals `A * A` at every tangent state `(x, y)`. -/
theorem kccDeviationMatrix_leastSquaresLagrangian_symmLinear
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    kccDeviationMatrix
        (lagrangianSemispray
          (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)))
        (lagrangianNonlinearConn
          (lagrangianSemispray
            (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp))))
        x y = A * A := by
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, ∑ j : Fin n, A i j • (coordCLM j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hXL : X = L := by
    ext z i; simp [X, L, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have hX2 : ContDiffAt ℝ 2 X x := by rw [hXL]; exact L.contDiff.contDiffAt
  have hJ : ∀ z : EuclideanSpace ℝ (Fin n), FinslerGeometry.jacobianMatrix X z = A := by
    intro z; ext i j
    rw [FinslerGeometry.jacobianMatrix_apply, hXL, L.fderiv]
    simp [L, EuclideanSpace.single, Pi.single_apply]
  have hp2 : ∀ a b c : Fin n, FinslerGeometry.partialDeriv2 X x a b c = 0 := by
    intro a b c
    have hcoord : (fun z ↦ X z a) = ⇑((coordCLM a).comp L) := by ext z; rw [hXL]; rfl
    have hf1 : fderiv ℝ (fun z ↦ X z a) = fun _ ↦ (coordCLM a).comp L := by
      ext z v; rw [hcoord, ((coordCLM a).comp L).fderiv]
    rw [FinslerGeometry.partialDeriv2_apply, hf1, fderiv_const_apply]; rfl
  ext i j
  rw [kccDeviationMatrix_leastSquaresLagrangian_eq hX2 y i j]
  simp only [lagrangianDTorsion_leastSquaresLagrangian hX2 y,
    kccHorizDerivMatrix_leastSquaresLagrangian hX2 y, hp2, hJ x, sub_self, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_sub]
  have hskew : ∀ k : Fin n, (A k j - A j k) * (A i k - A k i) = 0 := by
    intro k
    have hkj : A k j = A j k := by simpa using congrFun (congrFun hA j) k
    rw [hkj, sub_self, zero_mul]
  simp only [hskew, Finset.sum_const_zero, mul_zero, sub_zero, neg_neg, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hki : A k i = A i k := by simpa using congrFun (congrFun hA i) k
  rw [hki]

/-- In positive dimension `[NeZero n]`, the least-squares Lagrangian of any symmetric linear vector
field `X(x) = A x` (`A.IsSymm`) is Jacobi unstable at every tangent state `(x, y)`. -/
theorem not_isJacobiStableAt_leastSquaresLagrangian_symmLinear [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ¬ IsJacobiStableAt
      (kccDeviationMatrix
        (lagrangianSemispray
          (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)))
        (lagrangianNonlinearConn
          (lagrangianSemispray
            (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)))))
      x y := by
  rw [isJacobiStableAt_iff, kccDeviationMatrix_leastSquaresLagrangian_symmLinear hA x y]
  refine not_isJacobiStableMatrix_of_trace_nonneg ?_
  have htr : Matrix.trace (A * A) = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
    rw [hji, sq]
  rw [htr]; positivity

/-- **Negative Scalar Multiples of the Identity Are Jacobi Stable.** For `0 < c`, the matrix
`-c • 1` has complex spectrum `{-c}` (or `∅` when `n = 0`) and is Jacobi stable. -/
theorem isJacobiStableMatrix_neg_smul_one {c : ℝ} (hc : 0 < c) :
    IsJacobiStableMatrix (-c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  have hmap : ((-c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)) =
      Complex.ofReal (-c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have heq := congrFun hv.apply_eq_smul i
  rw [show Matrix.toLin' ((-c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)) =
      ((-c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)).mulVecLin from rfl,
    Matrix.mulVecLin_apply, hmap, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul] at heq
  have hμ_eq : μ = Complex.ofReal (-c) := mul_right_cancel₀ hi heq.symm
  rw [hμ_eq, Complex.ofReal_re]
  linarith

/-- Isotropic harmonic-oscillator semispray `G(x, y) = (ω₀² / 2) • x` associated to the
second-order system `q'' + ω₀² q = 0` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def harmonicOscillatorSemispray (ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun _ ↦ (ω₀ ^ 2 / 2 : ℝ) • x

/-- Definitional formula for `PaperLib.LagrangeHamilton.harmonicOscillatorSemispray`. -/
theorem harmonicOscillatorSemispray_def (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    harmonicOscillatorSemispray ω₀ x y = (ω₀ ^ 2 / 2) • x := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.harmonicOscillatorSemispray`. -/
@[grind =]
theorem harmonicOscillatorSemispray_apply (ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    harmonicOscillatorSemispray ω₀ x y i = ω₀ ^ 2 / 2 * x i := by
  simp [harmonicOscillatorSemispray_def]

/-- Isotropic damped harmonic-oscillator semispray `G(x, y) = γ • y + (ω₀² / 2) • x` associated to
`q'' + 2 γ q' + ω₀² q = 0` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def dampedOscillatorSemispray (γ ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  γ • y + (ω₀ ^ 2 / 2) • x

/-- Definitional formula for `PaperLib.LagrangeHamilton.dampedOscillatorSemispray`. -/
theorem dampedOscillatorSemispray_def (γ ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    dampedOscillatorSemispray γ ω₀ x y = γ • y + (ω₀ ^ 2 / 2) • x := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.dampedOscillatorSemispray`. -/
@[grind =]
theorem dampedOscillatorSemispray_apply (γ ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dampedOscillatorSemispray γ ω₀ x y i = γ * y i + ω₀ ^ 2 / 2 * x i := by
  simp [dampedOscillatorSemispray_def]

/-- Canonical nonlinear connection `γ • 1` of `dampedOscillatorSemispray γ ω₀`. -/
theorem lagrangianNonlinearConn_dampedOscillatorSemispray (γ ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn (dampedOscillatorSemispray γ ω₀) x y =
      γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [lagrangianNonlinearConn_apply]
  have hfun : (fun v ↦ dampedOscillatorSemispray γ ω₀ x v i) =
      fun v ↦ γ * coordCLM i v + ω₀ ^ 2 / 2 * x i := by
    ext v; simp [dampedOscillatorSemispray_apply]
  have hd : HasFDerivAt (fun v ↦ γ * coordCLM i v + ω₀ ^ 2 / 2 * x i) (γ • coordCLM i) y :=
    ((coordCLM i).hasFDerivAt.const_mul γ).add_const _
  rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, single_coord, Matrix.smul_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Deviation curvature matrix `(γ² - ω₀²) • 1` of `dampedOscillatorSemispray γ ω₀`. -/
theorem kccDeviationMatrix_dampedOscillatorSemispray (γ ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    kccDeviationMatrix (dampedOscillatorSemispray γ ω₀)
        (lagrangianNonlinearConn (dampedOscillatorSemispray γ ω₀)) x y =
      (γ ^ 2 - ω₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hN : lagrangianNonlinearConn (dampedOscillatorSemispray γ ω₀) =
      fun _ _ ↦ γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext u v i j; rw [lagrangianNonlinearConn_dampedOscillatorSemispray]
  rw [hN]
  ext i j
  rw [kccDeviationMatrix_apply]
  have hposG : posPartial (fun p ↦ dampedOscillatorSemispray γ ω₀ p.1 p.2 i) x y j =
      if i = j then ω₀ ^ 2 / 2 else 0 := by
    have hfun : (fun z ↦ dampedOscillatorSemispray γ ω₀ z y i) =
        fun z ↦ γ * y i + ω₀ ^ 2 / 2 * coordCLM i z := by
      ext z; simp [dampedOscillatorSemispray_apply]
    have hd : HasFDerivAt (fun z ↦ γ * y i + ω₀ ^ 2 / 2 * coordCLM i z)
        ((ω₀ ^ 2 / 2) • coordCLM i) x :=
      ((coordCLM i).hasFDerivAt.const_mul (ω₀ ^ 2 / 2)).const_add _
    rw [posPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    simp
  have hsq : ∑ k : Fin n,
      (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) k j =
      ((γ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    rw [← Matrix.mul_apply, smul_mul_smul_comm, one_mul, sq]
  have hsum1 : ∑ k : Fin n, dampedOscillatorSemispray γ ω₀ x y k *
      velPartial (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) x y k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [velPartial_apply, FinslerGeometry.partialDeriv_apply]
  have hsum2 : ∑ k : Fin n,
      posPartial (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) x y k * y k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [posPartial_apply, FinslerGeometry.partialDeriv_apply]
  rw [hposG, hsum1, hsum2, hsq]
  simp only [mul_zero, sub_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Deviation curvature matrix `-ω₀² • 1` of the undamped `harmonicOscillatorSemispray ω₀`. -/
theorem kccDeviationMatrix_harmonicOscillatorSemispray (ω₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    kccDeviationMatrix (harmonicOscillatorSemispray ω₀)
        (lagrangianNonlinearConn (harmonicOscillatorSemispray ω₀)) x y =
      -ω₀ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have heq : harmonicOscillatorSemispray ω₀ = dampedOscillatorSemispray (n := n) 0 ω₀ := by
    ext u v i; simp [harmonicOscillatorSemispray_apply, dampedOscillatorSemispray_apply]
  rw [heq, kccDeviationMatrix_dampedOscillatorSemispray]
  simp [neg_smul]

/-- **Positive Witness: Global Jacobi Stability of the Harmonic Oscillator.** For every `ω₀ ≠ 0`,
`harmonicOscillatorSemispray ω₀` has constant negative-definite deviation matrix `-ω₀² • 1` and is
globally Jacobi stable. -/
theorem isJacobiStable_harmonicOscillatorSemispray {ω₀ : ℝ} (hω : ω₀ ≠ 0) :
    IsJacobiStable
      (kccDeviationMatrix (harmonicOscillatorSemispray (n := n) ω₀)
        (lagrangianNonlinearConn (harmonicOscillatorSemispray (n := n) ω₀))) := by
  rw [isJacobiStable_iff]
  intro x y
  rw [kccDeviationMatrix_harmonicOscillatorSemispray]
  exact isJacobiStableMatrix_neg_smul_one (sq_pos_of_ne_zero hω)

/-- **Underdamped Jacobi Stability Characterization.** In positive dimension `[NeZero n]`, for
`0 ≤ γ` and `0 < ω₀`, the isotropic damped harmonic oscillator is globally Jacobi stable if and
only if `γ < ω₀`. -/
theorem isJacobiStable_dampedOscillatorSemispray_iff [NeZero n] {γ ω₀ : ℝ}
    (hγ : 0 ≤ γ) (hω : 0 < ω₀) :
    IsJacobiStable
        (kccDeviationMatrix (dampedOscillatorSemispray (n := n) γ ω₀)
          (lagrangianNonlinearConn (dampedOscillatorSemispray (n := n) γ ω₀))) ↔
      γ < ω₀ := by
  rw [isJacobiStable_iff]
  constructor
  · intro hstab
    have htr := trace_neg_of_isJacobiStableMatrix (hstab 0 0)
    rw [kccDeviationMatrix_dampedOscillatorSemispray, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at htr
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hdiff : γ ^ 2 - ω₀ ^ 2 < 0 := by nlinarith [hn]
    nlinarith
  · intro hlt x y
    rw [kccDeviationMatrix_dampedOscillatorSemispray]
    have hneg : (γ ^ 2 - ω₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        -(ω₀ ^ 2 - γ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hneg]
    exact isJacobiStableMatrix_neg_smul_one (by nlinarith)

end JacobiStability

/-! ### 4. Tangent–Cotangent Nonlinear Connection and Cartan `d`-Torsion Bridge -/

section TangentCotangentBridge

variable {n : ℕ}

/-- **Orthogonal Jacobian Reconstruction (`J = (1 / 2) N_H - N_L`).** When `X` is differentiable at
`x`, half the symmetric Hamiltonian nonlinear connection minus the skew-symmetric Lagrangian
nonlinear connection recovers `jacobianMatrix X x`. -/
theorem jacobianMatrix_eq_half_hamiltonianNonlinearConn_sub_lagrangianNonlinearConn
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y p : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.jacobianMatrix X x =
      (1 / 2 : ℝ) • hamiltonianNonlinearConn (leastSquaresHamiltonian X) x p -
        lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y := by
  rw [hamiltonianNonlinearConn_leastSquaresHamiltonian hX p,
    lagrangianNonlinearConn_leastSquaresLagrangian hX y]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-- **Frobenius–Yang–Mills Orthogonal Norm Decomposition.** When `X` is differentiable at `x`, the
squared Frobenius norm of `jacobianMatrix X x` splits into `(1 / 4)` times the squared Frobenius
norm of `hamiltonianNonlinearConn` plus `2 * yangMillsEnergy`. -/
theorem sum_sq_jacobianMatrix_eq_hamiltonianNonlinearConn_add_yangMillsEnergy
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y p : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, (FinslerGeometry.jacobianMatrix X x i j) ^ 2 =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (hamiltonianNonlinearConn (leastSquaresHamiltonian X) x p i j) ^ 2 +
        2 * yangMillsEnergy
          (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y := by
  let J := FinslerGeometry.jacobianMatrix X x
  have hrhs : (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (hamiltonianNonlinearConn (leastSquaresHamiltonian X) x p i j) ^ 2 +
      2 * yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ((J i j) ^ 2 + (J j i) ^ 2) := by
    rw [hamiltonianNonlinearConn_leastSquaresHamiltonian hX p,
      yangMillsEnergy_leastSquaresLagrangian hX y, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.transpose_apply, J]; ring
  exact (sum_sq_matrix_symmetrize J).trans hrhs.symm

/-- **Hamiltonian–Lagrangian Connection Derivative Bridge (`R_k = -2 ∂_k N_X`).** When `X` is `C²`
at `x`, the `k`-th Hamiltonian Cartan `d`-torsion matrix of `leastSquaresHamiltonian X` equals `-2`
times the `k`-th base partial derivative of the Lagrangian nonlinear connection of
`leastSquaresLagrangian X`. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_smul_partialDeriv
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hamiltonianDTorsion (hamiltonianNonlinearConn (leastSquaresHamiltonian X)) x p k =
      (-2 : ℝ) • Matrix.of fun i j ↦ FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z 0 i j)
        x k := by
  ext i j
  rw [hamiltonianDTorsion_leastSquaresHamiltonian_apply hX p k i j, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX 0 i j k,
    FinslerGeometry.partialDeriv2_comm hX i k j,
    FinslerGeometry.partialDeriv2_comm hX j k i]
  ring

/-- **Entrywise `d`-Torsion Duality (`R_k(x, p)_{ij} = -2 R^k_{ji}(x, 0)`).** When `X` is `C²` at
`x`, the `(i, j)` entry of the `k`-th Hamiltonian Cartan `d`-torsion matrix equals `-2` times the
Lagrangian Cartan `d`-torsion component `R^k_{ji}(x, 0)`. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_mul_lagrangianDTorsion
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (p : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    hamiltonianDTorsion (hamiltonianNonlinearConn (leastSquaresHamiltonian X)) x p k i j =
      -2 * lagrangianDTorsion
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0 k j i := by
  rw [hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_smul_partialDeriv hX p k,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← lagrangianDTorsion_leastSquaresLagrangian_eq_partialDeriv hX 0 i j k]

/-- Skew-symmetric counterpart `R_k(x, p)_{ij} = 2 R^k_{ij}(x, 0)` of
`hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_mul_lagrangianDTorsion`. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_eq_two_mul_lagrangianDTorsion
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (p : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    hamiltonianDTorsion (hamiltonianNonlinearConn (leastSquaresHamiltonian X)) x p k i j =
      2 * lagrangianDTorsion
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x 0 k i j := by
  rw [hamiltonianDTorsion_leastSquaresHamiltonian_eq_neg_two_mul_lagrangianDTorsion hX p k i j,
    lagrangianDTorsion_swap]
  ring

end TangentCotangentBridge

end PaperLib.LagrangeHamilton
