module

public import PaperLib.Geometry.Finsler.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hamiltonian Geometry of First-Order Dynamical Systems and Least-Squares Duals

Cotangent coordinate calculus, canonical Hamiltonian nonlinear connections, adapted horizontal
derivatives, horizontal Lie brackets, and Cartan `d`-torsions on `EuclideanSpace ℝ (Fin n)`,
together with the least-squares Hamiltonian dual to a vector field `X`, its Fenchel–Legendre
duality and `TauCeti.legendreHamiltonian` equivalence, trajectory regularity and energy
conservation, closed-form connection and torsion identities, and gradient and planar benchmarks.

## Main declarations

- **Cotangent calculus, nonlinear connection, horizontal bracket & Cartan `d`-torsions**:
  `cotangentPosPartial`, `cotangentMomPartial`, `cotangentMixedPartial`,
  `hamiltonianNonlinearConn`, `hamiltonianNonlinearConn_isSymm`, `cotangentHorizDeriv`,
  `cotangentHorizDeriv_eq_cotangentPosPartial`, `cotangentHorizDeriv_fst`, `hamiltonianDTorsion`,
  `transpose_hamiltonianDTorsion`, `hamiltonianDTorsion_diag`, `cotangentHorizDeriv_commutator`.
- **Least-squares Hamiltonian, Fenchel–Legendre duality & `TauCeti` trajectory equivalence**:
  `leastSquaresHamiltonian`, `leastSquaresHamiltonian_eq_sum`,
  `leastSquaresHamiltonian_eq_sub_norm_sq`, `leastSquaresMomentum`,
  `bijective_leastSquaresMomentum`, `leastSquaresVelocity`, `leastSquaresVelocityCoord`,
  `bijective_leastSquaresVelocityCoord`, `linearLegendreMap_leastSquares`,
  `leastSquaresVelocity_linearLegendreMap`, `linearLegendreMap_leastSquaresVelocity`,
  `leastSquaresHamiltonian_eq_legendreCoord`, `leastSquaresHamiltonian_leastSquaresMomentum`,
  `inner_sub_leastSquaresLagrangian_eq_sub_sq`, `inner_sub_leastSquaresLagrangian_le`,
  `inner_sub_leastSquaresLagrangian_eq_iff`, `isGreatest_inner_sub_leastSquaresLagrangian`,
  `legendreHamiltonian_leastSquares`, `legendreHamiltonian_leastSquares_toDual`,
  `fderiv_leastSquaresHamiltonian_pos`, `fderiv_leastSquaresHamiltonian_momentum`,
  `hasFDerivAt_legendreHamiltonian_leastSquares`, `hamiltonianVectorField_leastSquares`,
  `hasDerivAt_hamiltonianVectorField_leastSquares_iff`,
  `hasDerivAt_leastSquaresMomentum_iff_eulerLagrange`,
  `eulerLagrange_of_hasDerivAt_leastSquaresHamiltonian`,
  `hasDerivAt_zero_momentum_hamiltonianVectorField_iff`, `hasDerivAt_zero_momentum_of_hasDerivAt`,
  `contDiffOn_two_of_solves_leastSquaresHamiltonian`, `leastSquaresMomentum_deriv_of_hasDerivAt`,
  `eulerLagrange_deriv_of_hasDerivAt_leastSquaresHamiltonian`,
  `leastSquaresHamiltonian_eq_const_of_hamiltonianVectorField`,
  `leastSquaresHamiltonian_eq_const_of_hasDerivAt`, `momentum_eq_zero_iff_deriv_eq_of_hasDerivAt`.
- **Closed-form connection, torsion & benchmarks**: `cotangentMomPartial_leastSquaresHamiltonian`,
  `toLp_cotangentMomPartial_leastSquaresHamiltonian`,
  `partialDeriv_cotangentMomPartial_leastSquaresHamiltonian`,
  `cotangentPosPartial_leastSquaresHamiltonian`, `cotangentMixedPartial_leastSquaresHamiltonian`,
  `hamiltonianNonlinearConn_leastSquaresHamiltonian`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_apply`,
  `hamiltonianDTorsion_leastSquaresHamiltonian`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_affine`,
  `hamiltonianNonlinearConn_leastSquaresHamiltonian_gradient`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_gradient`, `planarLinearShear`,
  `hamiltonianNonlinearConn_planarLinearShear_ne_zero`, `hamiltonianDTorsion_planarLinearShear`,
  `planarQuadraticShear`, `hamiltonianDTorsion_planarQuadraticShear_zero_apply`,
  `hamiltonianDTorsion_planarQuadraticShear_ne_zero`,
  `hamiltonianNonlinearConn_leastSquaresHamiltonian_planarRotation`,
  `hamiltonianDTorsion_leastSquaresHamiltonian_planarRotation`.

## References

- R. Miron, D. Hrimiuc, H. Shimada, and S. V. Sabău, *The Geometry of Hamilton and Lagrange
  Spaces*, Springer Netherlands, 2002, DOI: `10.1007/0-306-47135-3`.
- R. Abraham and J. E. Marsden, *Foundations of Mechanics*, AMS Chelsea Publishing, 2008,
  DOI: `10.1090/chel/364`.
- C. Udrişte, *Geometric Dynamics*, Springer Netherlands, 2000, DOI: `10.1007/978-94-011-4187-1`.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer New York, 1989,
  DOI: `10.1007/978-1-4757-2063-1`.
* Ana-Maria Boldeanu, Mircea Neagu, *Lagrange-Hamilton geometry applied to a Lotka-Volterra
  dynamical system*, arXiv:2510.09843 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix
open scoped Topology ContDiff InnerProductSpace

namespace PaperLib.LagrangeHamilton

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Cotangent Partial Derivatives, Canonical Nonlinear Connection, and Cartan d-Torsions -/

section CotangentCalculus

variable {n : ℕ}

private theorem inner_euclideanSpace (u v : Euc n) : ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]

private theorem inner_single_right (u : Euc n) (i : Fin n) :
    ⟪u, EuclideanSpace.single i 1⟫_ℝ = u i := by
  rw [inner_euclideanSpace]; simp [EuclideanSpace.single]

private theorem euclideanSpace_eq_sum_single (v : Euc n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

/-- The `j`-th base-position partial derivative `(∂f / ∂x^j)(x, p)` of a cotangent function `f`. -/
noncomputable def cotangentPosPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ f (z, p)) x j

/-- Definitional formula for `PaperLib.LagrangeHamilton.cotangentPosPartial`. -/
theorem cotangentPosPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    cotangentPosPartial f x p = fun j ↦ FinslerGeometry.partialDeriv (fun z ↦ f (z, p)) x j := by
  rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.cotangentPosPartial`. -/
@[grind =]
theorem cotangentPosPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cotangentPosPartial f x p j = FinslerGeometry.partialDeriv (fun z ↦ f (z, p)) x j := by rfl

/-- The `i`-th fiber-momentum partial derivative `(∂f / ∂p_i)(x, p)` of a cotangent function `f`. -/
noncomputable def cotangentMomPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun q ↦ f (x, q)) p i

/-- Definitional formula for `PaperLib.LagrangeHamilton.cotangentMomPartial`. -/
theorem cotangentMomPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    cotangentMomPartial f x p = fun i ↦ FinslerGeometry.partialDeriv (fun q ↦ f (x, q)) p i := by
  rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.cotangentMomPartial`. -/
@[grind =]
theorem cotangentMomPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cotangentMomPartial f x p i = FinslerGeometry.partialDeriv (fun q ↦ f (x, q)) p i := by rfl

/-- When `q ↦ f (x, q)` is constant along the cotangent fiber over `x`, all momentum partials
vanish at `(x, p)`. -/
theorem cotangentMomPartial_eq_zero_of_forall_eq
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : ∀ q, f (x, q) = f (x, p)) (i : Fin n) :
    cotangentMomPartial f x p i = 0 := by
  rw [cotangentMomPartial_apply, FinslerGeometry.partialDeriv_apply,
    show (fun q ↦ f (x, q)) = fun _ ↦ f (x, p) from funext hf, fderiv_const_apply, zero_apply]

/-- The mixed position-momentum partial derivative `(∂²f / ∂x^j ∂p_i)(x, p)`. -/
noncomputable def cotangentMixedPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j i : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ cotangentMomPartial f z p i) x j

/-- Definitional formula for `PaperLib.LagrangeHamilton.cotangentMixedPartial`. -/
theorem cotangentMixedPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) : cotangentMixedPartial f x p j =
      fun i ↦ FinslerGeometry.partialDeriv (fun z ↦ cotangentMomPartial f z p i) x j := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.cotangentMixedPartial`. -/
@[grind =]
theorem cotangentMixedPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j i : Fin n) : cotangentMixedPartial f x p j i =
      FinslerGeometry.partialDeriv (fun z ↦ cotangentMomPartial f z p i) x j := by rfl

/-- Canonical Hamiltonian nonlinear connection `N_{ij} = ∂²H/(∂x^j ∂p_i) + ∂²H/(∂x^i ∂p_j)`. -/
noncomputable def hamiltonianNonlinearConn
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ cotangentMixedPartial H x p j i + cotangentMixedPartial H x p i j

/-- Definitional formula for `PaperLib.LagrangeHamilton.hamiltonianNonlinearConn`. -/
theorem hamiltonianNonlinearConn_def (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : hamiltonianNonlinearConn H x p =
      Matrix.of fun i j ↦ cotangentMixedPartial H x p j i + cotangentMixedPartial H x p i j := by
  rfl

/-- Entrywise formula for `PaperLib.LagrangeHamilton.hamiltonianNonlinearConn`. -/
@[grind =]
theorem hamiltonianNonlinearConn_apply (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : hamiltonianNonlinearConn H x p i j =
      cotangentMixedPartial H x p j i + cotangentMixedPartial H x p i j := by rfl

/-- `hamiltonianNonlinearConn H x p` is symmetric for every `H` and `(x, p)`. -/
theorem hamiltonianNonlinearConn_isSymm
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : (hamiltonianNonlinearConn H x p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, hamiltonianNonlinearConn_apply]; exact add_comm _ _

/-- Transposing `hamiltonianNonlinearConn H x p` leaves it unchanged. -/
theorem transpose_hamiltonianNonlinearConn
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    (hamiltonianNonlinearConn H x p)ᵀ = hamiltonianNonlinearConn H x p :=
  (hamiltonianNonlinearConn_isSymm H x p).eq

/-- Adapted horizontal derivative `(δ*f / δx^j)(x, p) = ∂f/∂x^j - ∑_r N_{rj} ∂f/∂p_r`. -/
noncomputable def cotangentHorizDeriv
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  cotangentPosPartial f x p j - ∑ r : Fin n, N x p r j * cotangentMomPartial f x p r

/-- Definitional formula for `PaperLib.LagrangeHamilton.cotangentHorizDeriv`. -/
theorem cotangentHorizDeriv_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : cotangentHorizDeriv N f x p = fun j ↦
      cotangentPosPartial f x p j - ∑ r : Fin n, N x p r j * cotangentMomPartial f x p r := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.cotangentHorizDeriv`. -/
@[grind =]
theorem cotangentHorizDeriv_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) : cotangentHorizDeriv N f x p j =
      cotangentPosPartial f x p j - ∑ r : Fin n, N x p r j * cotangentMomPartial f x p r := by rfl

/-- When `f` is independent of the momentum fiber over `x`, `cotangentHorizDeriv N f x p j` reduces
to `cotangentPosPartial f x p j`. -/
theorem cotangentHorizDeriv_eq_cotangentPosPartial
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : ∀ q, f (x, q) = f (x, p)) (j : Fin n) :
    cotangentHorizDeriv N f x p j = cotangentPosPartial f x p j := by
  rw [cotangentHorizDeriv_apply, Finset.sum_eq_zero fun r _ ↦ by
    rw [cotangentMomPartial_eq_zero_of_forall_eq hf r, mul_zero], sub_zero]

/-- On `q ↦ g q.1`, `cotangentHorizDeriv N` reduces to `FinslerGeometry.partialDeriv g x j`. -/
theorem cotangentHorizDeriv_fst
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cotangentHorizDeriv N (fun q ↦ g q.1) x p j = FinslerGeometry.partialDeriv g x j := by
  rw [cotangentHorizDeriv_eq_cotangentPosPartial N (fun _ ↦ rfl), cotangentPosPartial_apply]

/-- The `k`-th Hamiltonian Cartan `d`-torsion matrix `R_k` with entries
`δ* N_{ki} / δx^j - δ* N_{kj} / δx^i`. -/
noncomputable def hamiltonianDTorsion
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k i) x p j -
    cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i

/-- Definitional formula for `PaperLib.LagrangeHamilton.hamiltonianDTorsion`. -/
theorem hamiltonianDTorsion_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k : Fin n) : hamiltonianDTorsion N x p k =
      Matrix.of fun i j ↦ cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k i) x p j -
        cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i := by rfl

/-- Entrywise formula for `PaperLib.LagrangeHamilton.hamiltonianDTorsion`. -/
@[grind =]
theorem hamiltonianDTorsion_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : hamiltonianDTorsion N x p k i j =
      cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k i) x p j -
        cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i := by rfl

/-- Every Hamiltonian Cartan `d`-torsion matrix `hamiltonianDTorsion N x p k` is skew-symmetric. -/
theorem transpose_hamiltonianDTorsion
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (hamiltonianDTorsion N x p k)ᵀ = -hamiltonianDTorsion N x p k := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, hamiltonianDTorsion_apply]; ring

/-- Swapping `(i, j)` negates `hamiltonianDTorsion N x p k i j`. -/
theorem hamiltonianDTorsion_swap
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    hamiltonianDTorsion N x p k j i = -hamiltonianDTorsion N x p k i j := by
  simp only [hamiltonianDTorsion_apply]; ring

/-- Every diagonal entry of `hamiltonianDTorsion N x p k` vanishes. -/
theorem hamiltonianDTorsion_diag
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (k i : Fin n) : hamiltonianDTorsion N x p k i i = 0 := by
  rw [hamiltonianDTorsion_apply, sub_self]

private theorem cotangentPosPartial_eq_fderiv_inl {f : Euc n × Euc n → ℝ} {x p : Euc n}
    (hf : DifferentiableAt ℝ f (x, p)) (j : Fin n) :
    cotangentPosPartial f x p j = fderiv ℝ f (x, p) (EuclideanSpace.single j 1, 0) := by
  have hinl : HasFDerivAt (fun z ↦ (z, p)) (ContinuousLinearMap.inl ℝ (Euc n) (Euc n)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
  rw [cotangentPosPartial_apply, FinslerGeometry.partialDeriv_apply,
    show (fun z ↦ f (z, p)) = f ∘ fun z ↦ (z, p) from rfl, (hf.hasFDerivAt.comp x hinl).fderiv]; rfl

private theorem cotangentMomPartial_eq_fderiv_inr {f : Euc n × Euc n → ℝ} {x p : Euc n}
    (hf : DifferentiableAt ℝ f (x, p)) (r : Fin n) :
    cotangentMomPartial f x p r = fderiv ℝ f (x, p) (0, EuclideanSpace.single r 1) := by
  have hinr : HasFDerivAt (fun q ↦ (x, q)) (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) p :=
    (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
  rw [cotangentMomPartial_apply, FinslerGeometry.partialDeriv_apply,
    show (fun q ↦ f (x, q)) = f ∘ fun q ↦ (x, q) from rfl, (hf.hasFDerivAt.comp p hinr).fderiv]; rfl

private noncomputable def cotangentHorizLiftVec (N : Euc n → Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x p : Euc n) (i : Fin n) : Euc n × Euc n :=
  (EuclideanSpace.single i 1, 0) - ∑ r : Fin n, N x p r i • ((0 : Euc n), EuclideanSpace.single r 1)

private theorem cotangentHorizDeriv_eq_fderiv_horizLiftVec
    (N : Euc n → Euc n → Matrix (Fin n) (Fin n) ℝ) {f : Euc n × Euc n → ℝ} {x p : Euc n}
    (hf : DifferentiableAt ℝ f (x, p)) (i : Fin n) :
    cotangentHorizDeriv N f x p i = fderiv ℝ f (x, p) (cotangentHorizLiftVec N x p i) := by
  rw [cotangentHorizDeriv_apply, cotangentHorizLiftVec, map_sub, map_sum,
    cotangentPosPartial_eq_fderiv_inl hf]
  simp only [map_smul, smul_eq_mul, cotangentMomPartial_eq_fderiv_inr hf]

private theorem cotangentHorizDeriv_cotangentHorizDeriv_apply
    {N : Euc n → Euc n → Matrix (Fin n) (Fin n) ℝ} {f : Euc n × Euc n → ℝ} {x p : Euc n} {j : Fin n}
    (hN : ∀ k, DifferentiableAt ℝ (fun q : Euc n × Euc n ↦ N q.1 q.2 k j) (x, p))
    (hf : ContDiffAt ℝ 2 f (x, p)) (i : Fin n) :
    cotangentHorizDeriv N (fun q ↦ cotangentHorizDeriv N f q.1 q.2 j) x p i =
      fderiv ℝ (fderiv ℝ f) (x, p)
          (cotangentHorizLiftVec N x p i) (cotangentHorizLiftVec N x p j) -
        ∑ k : Fin n,
          cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i * cotangentMomPartial f x p k := by
  have hev : ∀ᶠ w in 𝓝 (x, p), DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt two_ne_zero
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let evPos : (Euc n × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1, (0 : Euc n))
  let evMom (k : Fin n) : (Euc n × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), EuclideanSpace.single k 1)
  have hd_pos := (evPos.hasFDerivAt.comp (x, p) hdf.hasFDerivAt).congr_of_eventuallyEq
    (hev.mono fun w hw ↦ cotangentPosPartial_eq_fderiv_inl hw j)
  have hd_mom := fun k : Fin n ↦
    ((evMom k).hasFDerivAt.comp (x, p) hdf.hasFDerivAt).congr_of_eventuallyEq
      (hev.mono fun w hw ↦ cotangentMomPartial_eq_fderiv_inr hw k)
  have hd_g : HasFDerivAt (fun q ↦ cotangentHorizDeriv N f q.1 q.2 j) _ (x, p) :=
    hd_pos.fun_sub (HasFDerivAt.fun_sum fun k _ ↦ (hN k).hasFDerivAt.fun_mul (hd_mom k))
  rw [cotangentHorizDeriv_eq_fderiv_horizLiftVec N hd_g.differentiableAt i, hd_g.fderiv]
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, sum_apply, add_apply,
    smul_apply, smul_eq_mul, evPos, evMom, ContinuousLinearMap.apply_apply,
    ← cotangentHorizDeriv_eq_fderiv_horizLiftVec N (hN _) i]
  have hrhs : fderiv ℝ (fderiv ℝ f) (x, p)
      (cotangentHorizLiftVec N x p i) (cotangentHorizLiftVec N x p j) =
      fderiv ℝ (fderiv ℝ f) (x, p) (cotangentHorizLiftVec N x p i) (EuclideanSpace.single j 1, 0) -
        ∑ k : Fin n, N x p k j * fderiv ℝ (fderiv ℝ f) (x, p)
          (cotangentHorizLiftVec N x p i) (0, EuclideanSpace.single k 1) := by
    let L := fderiv ℝ (fderiv ℝ f) (x, p) (cotangentHorizLiftVec N x p i)
    change L (cotangentHorizLiftVec N x p j) = _
    rw [cotangentHorizLiftVec, map_sub, map_sum]; simp only [map_smul, smul_eq_mul]; rfl
  rw [hrhs, Finset.sum_add_distrib]
  simp_rw [show ∀ k : Fin n, cotangentMomPartial f x p k *
      cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i =
      cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k j) x p i * cotangentMomPartial f x p k from
    fun _ ↦ mul_comm _ _]; ring

/-- **Cotangent Horizontal Lie Bracket Identity.** If every entry of `N` is differentiable at
`(x, p)` and `f` is `C²` at `(x, p)`, `(δ*/δx^i)(δ*f/δx^j) - (δ*/δx^j)(δ*f/δx^i)` equals
`∑_k R_k(x, p)_{ij} (∂f/∂p_k)(x, p)`. -/
theorem cotangentHorizDeriv_commutator
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hN : ∀ k l, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N q.1 q.2 k l) (x, p))
    (hf : ContDiffAt ℝ 2 f (x, p)) (i j : Fin n) :
    cotangentHorizDeriv N (fun q ↦ cotangentHorizDeriv N f q.1 q.2 j) x p i -
        cotangentHorizDeriv N (fun q ↦ cotangentHorizDeriv N f q.1 q.2 i) x p j =
      ∑ k : Fin n, hamiltonianDTorsion N x p k i j * cotangentMomPartial f x p k := by
  rw [cotangentHorizDeriv_cotangentHorizDeriv_apply (fun k ↦ hN k j) hf i,
    cotangentHorizDeriv_cotangentHorizDeriv_apply (fun k ↦ hN k i) hf j,
    hf.isSymmSndFDerivAt (by simp) (cotangentHorizLiftVec N x p i) (cotangentHorizLiftVec N x p j),
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hamiltonianDTorsion_apply]; ring

end CotangentCalculus

/-! ### 2. Least-Squares Hamiltonian and Legendre Duality Bridge to `TauCeti` -/

section LeastSquaresHamiltonian

variable {n : ℕ}

/-- The least-squares Hamiltonian `H_X(x, p) = (1 / 4) ‖p‖² + ⟪X x, p⟫_ℝ` associated to a vector
field `X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leastSquaresHamiltonian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 4 : ℝ) * ‖q.2‖ ^ 2 + ⟪X q.1, q.2⟫_ℝ

/-- Definitional formula for `PaperLib.LagrangeHamilton.leastSquaresHamiltonian`. -/
theorem leastSquaresHamiltonian_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    leastSquaresHamiltonian X = fun q ↦ (1 / 4 : ℝ) * ‖q.2‖ ^ 2 + ⟪X q.1, q.2⟫_ℝ := by rfl

/-- Pointwise evaluation of `PaperLib.LagrangeHamilton.leastSquaresHamiltonian`. -/
@[grind =]
theorem leastSquaresHamiltonian_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    leastSquaresHamiltonian X q = (1 / 4 : ℝ) * ‖q.2‖ ^ 2 + ⟪X q.1, q.2⟫_ℝ := by rfl

/-- Coordinate expansion `H_X(x, p) = (1 / 4) ∑_i p_i² + ∑_k X^k(x) p_k` of
`leastSquaresHamiltonian`. -/
theorem leastSquaresHamiltonian_eq_sum (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) : leastSquaresHamiltonian X (x, p) =
      (1 / 4 : ℝ) * ∑ i : Fin n, (p i) ^ 2 + ∑ k : Fin n, X x k * p k := by
  rw [leastSquaresHamiltonian_apply, EuclideanSpace.real_norm_sq_eq, inner_euclideanSpace]

/-- Along the zero-momentum section `p = 0`, `leastSquaresHamiltonian` vanishes identically. -/
theorem leastSquaresHamiltonian_zero_right (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : leastSquaresHamiltonian X (x, 0) = 0 := by
  simp [leastSquaresHamiltonian_apply]

/-- Square-completion identity `H_X(x, p) = (1 / 4) ‖p + 2 • X x‖² - ‖X x‖²` for
`leastSquaresHamiltonian`. -/
theorem leastSquaresHamiltonian_eq_sub_norm_sq
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) :
    leastSquaresHamiltonian X (x, p) =
      (1 / 4 : ℝ) * ‖p + (2 : ℝ) • X x‖ ^ 2 - ‖X x‖ ^ 2 := by
  rw [leastSquaresHamiltonian_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_smul_right, real_inner_comm p (X x)]; ring

/-- Velocity-to-momentum map `p = 2 • (y - X x)` for the least-squares Lagrangian
`L_X(x, y) = ‖y - X x‖²`. -/
noncomputable def leastSquaresMomentum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • (y - X x)

/-- Definitional formula for `PaperLib.LagrangeHamilton.leastSquaresMomentum`. -/
theorem leastSquaresMomentum_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : leastSquaresMomentum X x y = (2 : ℝ) • (y - X x) := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.leastSquaresMomentum`. -/
@[grind =]
theorem leastSquaresMomentum_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    leastSquaresMomentum X x y r = 2 * (y r - X x r) := by simp [leastSquaresMomentum]

/-- Inverse momentum-to-velocity map `w(x, α) = (1 / 2) • α♯ + X x` on the `StrongDual` cotangent
space `EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def leastSquaresVelocity
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm z.2 + X z.1

/-- Definitional formula for `PaperLib.LagrangeHamilton.leastSquaresVelocity`. -/
theorem leastSquaresVelocity_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    leastSquaresVelocity X = fun z ↦
      (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm z.2 + X z.1 := by
  rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.leastSquaresVelocity`. -/
@[grind =]
theorem leastSquaresVelocity_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    leastSquaresVelocity X z =
      (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm z.2 + X z.1 := by
  rfl

/-- Coordinate momentum-to-velocity map `y = (1 / 2) • p + X x` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leastSquaresVelocityCoord
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • p + X x

/-- Definitional formula for `PaperLib.LagrangeHamilton.leastSquaresVelocityCoord`. -/
theorem leastSquaresVelocityCoord_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) : leastSquaresVelocityCoord X x p = (1 / 2 : ℝ) • p + X x := by
  rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.leastSquaresVelocityCoord`. -/
@[grind =]
theorem leastSquaresVelocityCoord_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    leastSquaresVelocityCoord X x p i = (1 / 2 : ℝ) * p i + X x i := by
  simp [leastSquaresVelocityCoord]

/-- Compatibility between `leastSquaresVelocity` and `leastSquaresVelocityCoord` under Riesz
duality `InnerProductSpace.toDual`. -/
theorem leastSquaresVelocity_toDual (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) :
    leastSquaresVelocity X (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p) =
      leastSquaresVelocityCoord X x p := by
  simp [leastSquaresVelocity_apply, leastSquaresVelocityCoord_def]

/-- `leastSquaresVelocityCoord` is a left inverse to `leastSquaresMomentum` on every fiber. -/
theorem leastSquaresVelocityCoord_leastSquaresMomentum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresVelocityCoord X x (leastSquaresMomentum X x y) = y := by
  ext i; simp only [leastSquaresVelocityCoord_apply, leastSquaresMomentum_apply]; ring

/-- `leastSquaresMomentum` is a left inverse to `leastSquaresVelocityCoord` on every fiber. -/
theorem leastSquaresMomentum_leastSquaresVelocityCoord
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMomentum X x (leastSquaresVelocityCoord X x p) = p := by
  ext i; simp only [leastSquaresMomentum_apply, leastSquaresVelocityCoord_apply]; ring

/-- For each base point `x`, `leastSquaresMomentum X x` is a bijection on the fiber
`EuclideanSpace ℝ (Fin n)`. -/
theorem bijective_leastSquaresMomentum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Function.Bijective (leastSquaresMomentum X x) :=
  Function.bijective_iff_has_inverse.mpr ⟨leastSquaresVelocityCoord X x,
    leastSquaresVelocityCoord_leastSquaresMomentum X x,
    leastSquaresMomentum_leastSquaresVelocityCoord X x⟩

/-- For each base point `x`, `leastSquaresVelocityCoord X x` is a bijection on the fiber
`EuclideanSpace ℝ (Fin n)`. -/
theorem bijective_leastSquaresVelocityCoord
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Function.Bijective (leastSquaresVelocityCoord X x) :=
  Function.bijective_iff_has_inverse.mpr ⟨leastSquaresMomentum X x,
    leastSquaresMomentum_leastSquaresVelocityCoord X x,
    leastSquaresVelocityCoord_leastSquaresMomentum X x⟩

private theorem fderiv_leastSquares_snd (X : Euc n → Euc n) (x y : Euc n) :
    fderiv ℝ (fun v ↦ ‖v - X x‖ ^ 2) y =
      InnerProductSpace.toDual ℝ (Euc n) (leastSquaresMomentum X x y) := by
  have hsub : HasFDerivAt (fun v ↦ v - X x) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).sub_const (X x)
  have hsq := (hasStrictFDerivAt_norm_sq (y - X x)).hasFDerivAt.comp y hsub
  rw [show (fun v ↦ ‖v - X x‖ ^ 2) = (fun z ↦ ‖z‖ ^ 2) ∘ fun v ↦ v - X x from rfl, hsq.fderiv]
  ext u; simp [leastSquaresMomentum_def]

/-- **Legendre Map of the Least-Squares Lagrangian.** `TauCeti.linearLegendreMap` of
`L_X(x, y) = ‖y - X x‖²` equals `(x, toDual (leastSquaresMomentum X x y))`. -/
theorem linearLegendreMap_leastSquares (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.linearLegendreMap (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (x, y) =
      (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (leastSquaresMomentum X x y)) :=
  Prod.ext (TauCeti.linearLegendreMap_fst _ _)
    ((TauCeti.linearLegendreMap_snd _ _).trans (fderiv_leastSquares_snd X x y))

/-- `leastSquaresVelocity` recovers the velocity from `TauCeti.linearLegendreMap` for `L_X`. -/
theorem leastSquaresVelocity_linearLegendreMap
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresVelocity X (TauCeti.linearLegendreMap (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (x, y)) = y := by
  rw [linearLegendreMap_leastSquares, leastSquaresVelocity_toDual,
    leastSquaresVelocityCoord_leastSquaresMomentum]

private theorem fderiv_leastSquares_leastSquaresVelocity (X : Euc n → Euc n)
    (z : Euc n × StrongDual ℝ (Euc n)) :
    fderiv ℝ (fun v ↦ ‖v - X z.1‖ ^ 2) (leastSquaresVelocity X z) = z.2 := by
  rw [fderiv_leastSquares_snd, leastSquaresMomentum_def, leastSquaresVelocity_apply,
    add_sub_cancel_right, smul_smul]; norm_num

/-- `TauCeti.linearLegendreMap` of `(z.1, leastSquaresVelocity X z)` recovers `z`. -/
theorem linearLegendreMap_leastSquaresVelocity
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    TauCeti.linearLegendreMap (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (z.1, leastSquaresVelocity X z) = z :=
  Prod.ext (TauCeti.linearLegendreMap_fst _ _)
    ((TauCeti.linearLegendreMap_snd _ _).trans (fderiv_leastSquares_leastSquaresVelocity X z))

/-- **Fenchel–Legendre Quadratic-Defect Identity.** For every `(x, p, y)`,
`⟪p, y⟫_ℝ - ‖y - X x‖² = H_X(x, p) - ‖y - w(x, p)‖²` with `w = leastSquaresVelocityCoord X`. -/
theorem inner_sub_leastSquaresLagrangian_eq_sub_sq
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p y : EuclideanSpace ℝ (Fin n)) :
    ⟪p, y⟫_ℝ - ‖y - X x‖ ^ 2 =
      leastSquaresHamiltonian X (x, p) - ‖y - leastSquaresVelocityCoord X x p‖ ^ 2 := by
  have hy : y = (y - X x) + X x := (sub_add_cancel y (X x)).symm
  have hw : y - leastSquaresVelocityCoord X x p = (y - X x) - (1 / 2 : ℝ) • p := by
    rw [leastSquaresVelocityCoord_def, sub_add_eq_sub_sub, sub_right_comm]
  rw [leastSquaresHamiltonian_apply, hw, norm_sub_sq_real (y - X x) ((1 / 2 : ℝ) • p), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, real_inner_comm y p]
  conv_lhs => arg 1; rw [hy, inner_add_left]
  dsimp only; ring

/-- **Fenchel–Young Inequality for `leastSquaresHamiltonian`.** -/
theorem inner_sub_leastSquaresLagrangian_le
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p y : EuclideanSpace ℝ (Fin n)) :
    ⟪p, y⟫_ℝ - ‖y - X x‖ ^ 2 ≤ leastSquaresHamiltonian X (x, p) := by
  rw [inner_sub_leastSquaresLagrangian_eq_sub_sq]; exact sub_le_self _ (sq_nonneg _)

/-- Equality in `inner_sub_leastSquaresLagrangian_le` holds iff
`y = leastSquaresVelocityCoord X x p`. -/
theorem inner_sub_leastSquaresLagrangian_eq_iff
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p y : EuclideanSpace ℝ (Fin n)) :
    ⟪p, y⟫_ℝ - ‖y - X x‖ ^ 2 = leastSquaresHamiltonian X (x, p) ↔
      y = leastSquaresVelocityCoord X x p := by
  rw [inner_sub_leastSquaresLagrangian_eq_sub_sq, sub_eq_self, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- **Variational Maximum Characterization of `leastSquaresHamiltonian`.** -/
theorem isGreatest_inner_sub_leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) :
    IsGreatest (Set.range fun y ↦ ⟪p, y⟫_ℝ - ‖y - X x‖ ^ 2) (leastSquaresHamiltonian X (x, p)) :=
  ⟨⟨leastSquaresVelocityCoord X x p, (inner_sub_leastSquaresLagrangian_eq_iff X x p _).mpr rfl⟩,
    by rintro _ ⟨y, rfl⟩; exact inner_sub_leastSquaresLagrangian_le X x p y⟩

/-- **Coordinate Legendre Identity in Momentum Variables.** -/
theorem leastSquaresHamiltonian_eq_legendreCoord
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p : EuclideanSpace ℝ (Fin n)) :
    leastSquaresHamiltonian X (x, p) = ∑ r : Fin n, p r * leastSquaresVelocityCoord X x p r -
      ‖leastSquaresVelocityCoord X x p - X x‖ ^ 2 := by
  rw [← (inner_sub_leastSquaresLagrangian_eq_iff X x p _).mpr rfl, inner_euclideanSpace]

/-- **Coordinate Legendre Identity Along the Momentum Map.** -/
theorem leastSquaresHamiltonian_leastSquaresMomentum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresHamiltonian X (x, (2 : ℝ) • (y - X x)) =
      ∑ r : Fin n, (2 * (y r - X x r)) * y r - ‖y - X x‖ ^ 2 := by
  have heq := ((inner_sub_leastSquaresLagrangian_eq_iff X x (leastSquaresMomentum X x y) y).mpr
    (leastSquaresVelocityCoord_leastSquaresMomentum X x y).symm).symm
  rw [← leastSquaresMomentum_def, heq, inner_euclideanSpace]; simp [leastSquaresMomentum_apply]

/-- **Legendre Transform Bridge to `TauCeti.legendreHamiltonian`.** On the `StrongDual` cotangent
space, `TauCeti.legendreHamiltonian` of `L_X(x, y) = ‖y - X x‖²` with velocity solver
`leastSquaresVelocity X` agrees with `leastSquaresHamiltonian X` via Riesz duality. -/
theorem legendreHamiltonian_leastSquares
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    TauCeti.legendreHamiltonian (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (leastSquaresVelocity X) z =
      leastSquaresHamiltonian X
        (z.1, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm z.2) := by
  set p := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm z.2
  have hz2 : z.2 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p :=
    (LinearIsometryEquiv.apply_symm_apply _ z.2).symm
  rw [TauCeti.legendreHamiltonian_apply, leastSquaresVelocity_apply, leastSquaresHamiltonian_apply]
  change z.2 ((1 / 2 : ℝ) • p + X z.1) - ‖(1 / 2 : ℝ) • p + X z.1 - X z.1‖ ^ 2 =
    (1 / 4 : ℝ) * ‖p‖ ^ 2 + ⟪X z.1, p⟫_ℝ
  rw [hz2, InnerProductSpace.toDual_apply_apply, add_sub_cancel_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm p (X z.1), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Evaluating `TauCeti.legendreHamiltonian` at `(x, InnerProductSpace.toDual _ p)` produces
`leastSquaresHamiltonian X (x, p)`. -/
theorem legendreHamiltonian_leastSquares_toDual
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p : EuclideanSpace ℝ (Fin n)) :
    TauCeti.legendreHamiltonian (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (leastSquaresVelocity X)
        (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p) =
      leastSquaresHamiltonian X (x, p) := by
  rw [legendreHamiltonian_leastSquares, LinearIsometryEquiv.symm_apply_apply]

private theorem differentiableAt_leastSquaresVelocity {X : Euc n → Euc n}
    {z : Euc n × StrongDual ℝ (Euc n)} (hX : DifferentiableAt ℝ X z.1) :
    DifferentiableAt ℝ (leastSquaresVelocity X) z := by
  have h1 := (((InnerProductSpace.toDual ℝ
    (Euc n)).symm.toContinuousLinearMap.differentiableAt).comp z
    differentiableAt_snd).const_smul (1 / 2 : ℝ)
  exact h1.add (hX.comp z differentiableAt_fst)

private theorem differentiableAt_leastSquaresLagrangian {X : Euc n → Euc n} {q : Euc n × Euc n}
    (hX : DifferentiableAt ℝ X q.1) : DifferentiableAt ℝ (fun r : Euc n × Euc n ↦ ‖r.2 - X r.1‖ ^ 2)
      q := by
  have hsub := differentiableAt_snd.sub (hX.comp q differentiableAt_fst)
  rw [show (fun r : Euc n × Euc n ↦ ‖r.2 - X r.1‖ ^ 2) =
    (fun u ↦ ‖u‖ ^ 2) ∘ (Prod.snd - X ∘ Prod.fst) by ext r; simp]
  exact (hasStrictFDerivAt_norm_sq (q.2 - X q.1)).differentiableAt.comp q hsub

private theorem hasFDerivAt_leastSquaresHamiltonian_fst {X : Euc n → Euc n} {x : Euc n}
    (hX : DifferentiableAt ℝ X x) (p : Euc n) :
    HasFDerivAt (fun z ↦ leastSquaresHamiltonian X (z, p))
      ((innerSL ℝ p).comp (fderiv ℝ X x)) x := by
  rw [show (fun z ↦ leastSquaresHamiltonian X (z, p)) =
    fun z ↦ (1 / 4 : ℝ) * ‖p‖ ^ 2 + innerSL ℝ p (X z) by
    ext z; simp [leastSquaresHamiltonian_apply, real_inner_comm]]
  exact ((innerSL ℝ p).hasFDerivAt.comp x hX.hasFDerivAt).const_add ((1 / 4 : ℝ) * ‖p‖ ^ 2)

/-- Base-position Fréchet derivative of `leastSquaresHamiltonian X` at a differentiable point `x`
of `X`. -/
theorem fderiv_leastSquaresHamiltonian_pos
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ leastSquaresHamiltonian X (z, p)) x = (innerSL ℝ p).comp (fderiv ℝ X x) :=
  (hasFDerivAt_leastSquaresHamiltonian_fst hX p).fderiv

/-- Fiber-momentum Fréchet derivative of `leastSquaresHamiltonian X` at `(x, p)`. -/
theorem fderiv_leastSquaresHamiltonian_momentum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun q ↦ leastSquaresHamiltonian X (x, q)) p =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (leastSquaresVelocityCoord X x p) := by
  have hd := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 4 : ℝ)).add
    (innerSL ℝ (X x)).hasFDerivAt
  rw [show (fun q ↦ leastSquaresHamiltonian X (x, q)) =
    (fun q ↦ (1 / 4 : ℝ) * ‖q‖ ^ 2) + ⇑(innerSL ℝ (X x)) by
      ext q; simp [leastSquaresHamiltonian_apply], hd.fderiv]; ext w
  simp only [add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, leastSquaresVelocityCoord_def, inner_add_left,
    real_inner_smul_left]; ring

private theorem fderiv_leastSquares_fst_velocityCoord {X : Euc n → Euc n} {x : Euc n}
    (hX : DifferentiableAt ℝ X x) (p : Euc n) :
    fderiv ℝ (fun q ↦ ‖leastSquaresVelocityCoord X x p - X q‖ ^ 2) x =
      InnerProductSpace.toDual ℝ (Euc n)
        (WithLp.toLp 2 fun j ↦ -cotangentPosPartial (leastSquaresHamiltonian X) x p j) := by
  have hsub := (hasFDerivAt_const (leastSquaresVelocityCoord X x p) x).sub hX.hasFDerivAt
  have hsq := (hasStrictFDerivAt_norm_sq
    (leastSquaresVelocityCoord X x p - X x)).hasFDerivAt.comp x hsub
  rw [show (fun q ↦ ‖leastSquaresVelocityCoord X x p - X q‖ ^ 2) =
    (fun z ↦ ‖z‖ ^ 2) ∘ ((fun _ ↦ leastSquaresVelocityCoord X x p) - X) by ext q; simp, hsq.fderiv]
  have hv : leastSquaresVelocityCoord X x p - X x = (1 / 2 : ℝ) • p := by
    rw [leastSquaresVelocityCoord_def, add_sub_cancel_right]
  have hpos : ∀ j : Fin n, cotangentPosPartial (leastSquaresHamiltonian X) x p j =
      ⟪p, fderiv ℝ X x (EuclideanSpace.single j 1)⟫_ℝ := fun j ↦ by
    rw [cotangentPosPartial_apply, FinslerGeometry.partialDeriv_apply,
      (hasFDerivAt_leastSquaresHamiltonian_fst hX p).fderiv]; rfl
  ext u; rw [hv, zero_sub, ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left, inner_neg_right,
    InnerProductSpace.toDual_apply_apply, inner_euclideanSpace (WithLp.toLp 2 _) u]
  conv_lhs => rw [euclideanSpace_eq_sum_single u]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hpos]
  rw [show (2 : ℝ) * (1 / 2 * -∑ x_1 : Fin n, u x_1 *
      ⟪p, (fderiv ℝ X x) (EuclideanSpace.single x_1 1)⟫_ℝ) =
      -∑ j : Fin n, u j * ⟪p, (fderiv ℝ X x) (EuclideanSpace.single j 1)⟫_ℝ by ring,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Fréchet derivative of `TauCeti.legendreHamiltonian` for the least-squares Lagrangian at a
differentiable point of `X`, specialized from `TauCeti.hasFDerivAt_legendreHamiltonian`. -/
theorem hasFDerivAt_legendreHamiltonian_leastSquares
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    (hX : DifferentiableAt ℝ X z.1) :
    HasFDerivAt
      (TauCeti.legendreHamiltonian (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (leastSquaresVelocity X))
      ((-fderiv ℝ (fun q ↦ ‖leastSquaresVelocity X z - X q‖ ^ 2) z.1).coprod
        (ContinuousLinearMap.apply ℝ ℝ (leastSquaresVelocity X z))) z :=
  TauCeti.hasFDerivAt_legendreHamiltonian (differentiableAt_leastSquaresVelocity hX)
    (differentiableAt_leastSquaresLagrangian hX) (fderiv_leastSquares_leastSquaresVelocity X z)

/-- **Hamiltonian Vector Field of the Least-Squares System.** At `(x, toDual p)` where `X` is
differentiable at `x`, the canonical symplectic Hamiltonian vector field equals
`((1 / 2) • p + X x, toDual (-∂_x H_X(x, p)))`. -/
theorem hamiltonianVectorField_leastSquares
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (p : EuclideanSpace ℝ (Fin n)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (fun q ↦ ‖q.2 - X q.1‖ ^ 2) (leastSquaresVelocity X))
        (x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p) =
      (leastSquaresVelocityCoord X x p, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 fun j ↦ -cotangentPosPartial (leastSquaresHamiltonian X) x p j)) := by
  let z : Euc n × StrongDual ℝ (Euc n) := (x, InnerProductSpace.toDual ℝ (Euc n) p)
  rw [TauCeti.hamiltonianVectorField_legendreHamiltonian
    (differentiableAt_leastSquaresVelocity (z := z) hX)
    (differentiableAt_leastSquaresLagrangian (q := (x, leastSquaresVelocity X z)) hX)
    (fderiv_leastSquares_leastSquaresVelocity X z)]
  simp only [z, leastSquaresVelocity_toDual, fderiv_leastSquares_fst_velocityCoord hX p]

private theorem hasDerivAt_toDual_iff {p : ℝ → Euc n} {p' : Euc n} {t : ℝ} :
    HasDerivAt (fun s ↦ InnerProductSpace.toDual ℝ (Euc n) (p s))
      (InnerProductSpace.toDual ℝ (Euc n) p') t ↔ HasDerivAt p p' t := by
  let Φ := (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h⟩
  have heq : p =ᶠ[𝓝 t] (⇑Φ.symm.toContinuousLinearMap ∘
      fun s ↦ InnerProductSpace.toDual ℝ (Euc n) (p s)) :=
    Filter.Eventually.of_forall fun s ↦ (LinearIsometryEquiv.symm_apply_apply _ (p s)).symm
  simpa [Φ] using
    (Φ.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq heq

/-- **Equivalence of Hamilton's Coordinate Equations with `hamiltonianVectorField`.** -/
theorem hasDerivAt_hamiltonianVectorField_leastSquares_iff
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X (q t)) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (p s)))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (p t))) t ↔
      HasDerivAt q ((1 / 2 : ℝ) • p t + X (q t)) t ∧ HasDerivAt p (WithLp.toLp 2 fun j ↦
        -cotangentPosPartial (leastSquaresHamiltonian X) (q t) (p t) j) t := by
  rw [hamiltonianVectorField_leastSquares hX (p t), leastSquaresVelocityCoord_def]
  exact ⟨fun h ↦ ⟨h.fst, hasDerivAt_toDual_iff.mp h.snd⟩,
    fun h ↦ h.1.prodMk (hasDerivAt_toDual_iff.mpr h.2)⟩

/-- **Euler–Lagrange vs. Hamilton Equations for Least-Squares Dynamics.** -/
theorem hasDerivAt_leastSquaresMomentum_iff_eulerLagrange
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q v : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X (q t)) :
    HasDerivAt (fun s ↦ (q s, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (leastSquaresMomentum X (q s) (v s))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X))
          (q t, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (leastSquaresMomentum X (q t) (v t)))) t ↔
      HasDerivAt q (v t) t ∧ HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ ‖u - X (q s)‖ ^ 2) (v s))
        (fderiv ℝ (fun y ↦ ‖v t - X y‖ ^ 2) (q t)) t := by
  rw [show (fun s ↦ (q s, InnerProductSpace.toDual ℝ (Euc n) (leastSquaresMomentum X (q s) (v s))))
      = fun s ↦ TauCeti.linearLegendreMap (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (q s, v s) by
    ext s <;> simp [linearLegendreMap_leastSquares], ← linearLegendreMap_leastSquares X (q t) (v t)]
  exact TauCeti.hasDerivAt_linearLegendreMap_iff
    (differentiableAt_leastSquaresVelocity (by simpa using hX))
    (differentiableAt_leastSquaresLagrangian hX) (leastSquaresVelocity_linearLegendreMap X (q t) _)

/-- Every integral curve `γ` of the least-squares Hamiltonian vector field at `t` projects to a
solution of the Euler–Lagrange equation with velocity `leastSquaresVelocity X ∘ γ`. -/
theorem eulerLagrange_of_hasDerivAt_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))} {t : ℝ}
    (hγ : HasDerivAt γ (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X)) (γ t)) t)
    (hX : DifferentiableAt ℝ X (γ t).1) :
    HasDerivAt (fun s ↦ (γ s).1) (leastSquaresVelocity X (γ t)) t ∧
      TauCeti.linearLegendreMap (fun r ↦ ‖r.2 - X r.1‖ ^ 2)
          ((γ t).1, leastSquaresVelocity X (γ t)) = γ t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ ‖u - X (γ s).1‖ ^ 2) (leastSquaresVelocity X (γ s)))
        (fderiv ℝ (fun y ↦ ‖leastSquaresVelocity X (γ t) - X y‖ ^ 2) (γ t).1) t :=
  TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField hγ
    (differentiableAt_leastSquaresVelocity hX) (differentiableAt_leastSquaresLagrangian hX)
    (Filter.Eventually.of_forall fun s ↦ fderiv_leastSquares_leastSquaresVelocity X (γ s))

/-- **Zero-Momentum Embedding of First-Order Trajectories.** `s ↦ (q s, 0)` solves Hamilton's
equations at `t` if and only if `q'(t) = X(q(t))`. -/
theorem hasDerivAt_zero_momentum_hamiltonianVectorField_iff
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X (q t)) :
    HasDerivAt (fun s ↦ (q s, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X))
          (q t, 0)) t ↔ HasDerivAt q (X (q t)) t := by
  simp_rw [show (0 : StrongDual ℝ (Euc n)) = InnerProductSpace.toDual ℝ (Euc n) 0 from
    (map_zero _).symm]
  rw [hasDerivAt_hamiltonianVectorField_leastSquares_iff (p := fun _ ↦ 0) hX, smul_zero, zero_add,
    show (WithLp.toLp 2 fun j ↦ -cotangentPosPartial (leastSquaresHamiltonian X) (q t) 0 j) = 0 by
      ext j
      simp [cotangentPosPartial_apply, leastSquaresHamiltonian_apply,
        FinslerGeometry.partialDeriv_apply]]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hasDerivAt_const t 0⟩⟩

/-- Any trajectory `q'(t) = X(q(t))` lifts via `(q(t), 0)` to Hamilton's equations. -/
theorem hasDerivAt_zero_momentum_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : HasDerivAt q (X (q t)) t) :
    HasDerivAt (fun s ↦ (q s, (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))))
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X))
        (q t, 0)) t :=
  (hasDerivAt_zero_momentum_hamiltonianVectorField_iff hX).mpr hq

/-- **`C²` Regularity Upgrade Along Hamiltonian Trajectories.** On `I ⊆ ℝ` with `UniqueDiffOn ℝ I`,
if `X` is `C¹` and `q, p` are `C¹` on `I` with `derivWithin q I t = (1 / 2) • p t + X (q t)`, then
`q` is `C²` on `I`. -/
theorem contDiffOn_two_of_solves_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hX : ContDiff ℝ 1 X)
    (hq : ContDiffOn ℝ 1 q I) (hp : ContDiffOn ℝ 1 p I)
    (hq' : ∀ t ∈ I, derivWithin q I t = (1 / 2 : ℝ) • p t + X (q t)) :
    ContDiffOn ℝ 2 q I := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hI]
  exact ⟨hq.differentiableOn one_ne_zero, by simp,
    ((hp.const_smul (1 / 2 : ℝ)).add (hX.comp_contDiffOn hq)).congr hq'⟩

/-- When `HasDerivAt q ((1 / 2) • p t + X (q t)) t`, `p t` equals
`leastSquaresMomentum X (q t) (deriv q t)`. -/
theorem leastSquaresMomentum_deriv_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • p t + X (q t)) t) :
    p t = leastSquaresMomentum X (q t) (deriv q t) := by
  rw [hq.deriv, ← leastSquaresVelocityCoord_def, leastSquaresMomentum_leastSquaresVelocityCoord]

/-- Along `(q, p)` solving `q' = (1 / 2) • p + X(q)` near `t` and `p'_k = -(∂H_X / ∂x^k)(q, p)` at
`t`, `p t = leastSquaresMomentum X (q t) (deriv q t)` and `q` solves Euler–Lagrange at `t`. -/
theorem eulerLagrange_deriv_of_hasDerivAt_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hX : DifferentiableAt ℝ X (q t))
    (hq : ∀ᶠ s in 𝓝 t, HasDerivAt q ((1 / 2 : ℝ) • p s + X (q s)) s)
    (hp : HasDerivAt p
      (-WithLp.toLp 2 fun k ↦ cotangentPosPartial (leastSquaresHamiltonian X) (q t) (p t) k) t) :
    p t = leastSquaresMomentum X (q t) (deriv q t) ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ ‖u - X (q s)‖ ^ 2) (deriv q s))
        (fderiv ℝ (fun y ↦ ‖deriv q t - X y‖ ^ 2) (q t)) t := by
  have hqt := hq.self_of_nhds
  have hpt := leastSquaresMomentum_deriv_of_hasDerivAt hqt
  refine ⟨hpt, ?_⟩
  have hev : (fun s ↦ (q s, InnerProductSpace.toDual ℝ (Euc n)
      (leastSquaresMomentum X (q s) (deriv q s)))) =ᶠ[𝓝 t]
      fun s ↦ (q s, InnerProductSpace.toDual ℝ (Euc n) (p s)) :=
    hq.mono fun s hs ↦ by dsimp only; rw [← leastSquaresMomentum_deriv_of_hasDerivAt hs]
  have hham' := ((hasDerivAt_hamiltonianVectorField_leastSquares_iff hX).mpr
    ⟨hqt, hp⟩).congr_of_eventuallyEq hev
  rw [hpt] at hham'; exact ((hasDerivAt_leastSquaresMomentum_iff_eulerLagrange hX).mp hham').2

/-- **Symplectic Conservation of `leastSquaresHamiltonian`.** -/
theorem leastSquaresHamiltonian_eq_const_of_hamiltonianVectorField
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × StrongDual ℝ (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hI : Convex ℝ I) (hX : ∀ t ∈ I, DifferentiableAt ℝ X (γ t).1)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (fun r ↦ ‖r.2 - X r.1‖ ^ 2) (leastSquaresVelocity X)) (γ t))
      I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    leastSquaresHamiltonian X
        ((γ s).1, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (γ s).2) =
      leastSquaresHamiltonian X
        ((γ t).1, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (γ t).2) := by
  rw [← legendreHamiltonian_leastSquares X (γ s), ← legendreHamiltonian_leastSquares X (γ t)]
  exact
    TauCeti.strongDualCotangentSymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      hI.isPreconnected hγ
      (fun r hr ↦ (hasFDerivAt_legendreHamiltonian_leastSquares (hX r hr)).differentiableAt) ht hs

/-- **Conservation of `leastSquaresHamiltonian` Along Solutions.** On any convex `I ⊆ ℝ`, if `X` is
differentiable along `q` and `(q, p)` solves Hamilton's equations on `I`, `H_X(q t, p t)` is
constant on `I`. -/
theorem leastSquaresHamiltonian_eq_const_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : Convex ℝ I) (hX : ∀ t ∈ I, DifferentiableAt ℝ X (q t))
    (hq : ∀ t ∈ I, HasDerivAt q ((1 / 2 : ℝ) • p t + X (q t)) t)
    (hp : ∀ t ∈ I, HasDerivAt p
      (-WithLp.toLp 2 fun k ↦ cotangentPosPartial (leastSquaresHamiltonian X) (q t) (p t) k) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    leastSquaresHamiltonian X (q s, p s) = leastSquaresHamiltonian X (q t, p t) := by
  have hγ := fun r (hr : r ∈ I) ↦ ((hasDerivAt_hamiltonianVectorField_leastSquares_iff
    (hX r hr)).mpr ⟨hq r hr, hp r hr⟩).hasDerivWithinAt (s := I)
  simpa using leastSquaresHamiltonian_eq_const_of_hamiltonianVectorField hI hX hγ hs ht

/-- Along `(q, p)` on `I` satisfying `HasDerivAt q ((1 / 2) • p t + X (q t)) t`, `p = 0` on `I`
if and only if `deriv q t = X (q t)` on `I`. -/
theorem momentum_eq_zero_iff_deriv_eq_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hq : ∀ t ∈ I, HasDerivAt q ((1 / 2 : ℝ) • p t + X (q t)) t) :
    (∀ t ∈ I, p t = 0) ↔ ∀ t ∈ I, deriv q t = X (q t) := by
  refine forall₂_congr fun t ht ↦ ?_
  rw [(hq t ht).deriv, add_eq_right, smul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]

end LeastSquaresHamiltonian

/-! ### 3. Closed-Form Nonlinear Connection and Cartan d-Torsions for `leastSquaresHamiltonian` -/

section LeastSquaresConnectionTorsion

variable {n : ℕ}

/-- **Momentum Partial of `leastSquaresHamiltonian`.**
`(∂H_X / ∂p_i)(x, p) = (1 / 2) p_i + X^i(x)`. -/
theorem cotangentMomPartial_leastSquaresHamiltonian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cotangentMomPartial (leastSquaresHamiltonian X) x p i = (1 / 2 : ℝ) * p i + X x i := by
  rw [cotangentMomPartial_apply, FinslerGeometry.partialDeriv_apply,
    fderiv_leastSquaresHamiltonian_momentum, InnerProductSpace.toDual_apply_apply,
    inner_single_right, leastSquaresVelocityCoord_apply]

/-- Vector form of `cotangentMomPartial_leastSquaresHamiltonian`. -/
theorem toLp_cotangentMomPartial_leastSquaresHamiltonian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x p : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (cotangentMomPartial (leastSquaresHamiltonian X) x p) =
      leastSquaresVelocityCoord X x p := by
  ext i; rw [WithLp.ofLp_toLp, cotangentMomPartial_leastSquaresHamiltonian,
    leastSquaresVelocityCoord_apply]

/-- Constant fiber Hessian `(∂²H_X / ∂p_j ∂p_i)(x, p) = (1 / 2) δ_{ij}` of
`leastSquaresHamiltonian`. -/
theorem partialDeriv_cotangentMomPartial_leastSquaresHamiltonian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    FinslerGeometry.partialDeriv
        (fun q ↦ cotangentMomPartial (leastSquaresHamiltonian X) x q i) p j =
      if i = j then (1 / 2 : ℝ) else 0 := by
  let pi : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := (pi.hasFDerivAt (x := p).const_mul (1 / 2 : ℝ)).add_const (X x i)
  rw [FinslerGeometry.partialDeriv_apply,
    show (fun q ↦ cotangentMomPartial (leastSquaresHamiltonian X) x q i) =
      fun q ↦ (1 / 2 : ℝ) * pi q + X x i from
      funext fun q ↦ cotangentMomPartial_leastSquaresHamiltonian X x q i, hd.fderiv]
  simp [pi, EuclideanSpace.single]

/-- **Position Partial of `leastSquaresHamiltonian`.** When `X` is differentiable at `x`,
`(∂H_X / ∂x^j)(x, p) = ∑_k J_{kj}(x) p_k`. -/
theorem cotangentPosPartial_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (p : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cotangentPosPartial (leastSquaresHamiltonian X) x p j =
      ∑ k : Fin n, FinslerGeometry.jacobianMatrix X x k j * p k := by
  rw [cotangentPosPartial_apply, FinslerGeometry.partialDeriv_apply,
    (hasFDerivAt_leastSquaresHamiltonian_fst hX p).fderiv, ContinuousLinearMap.coe_comp,
    Function.comp_apply, innerSL_apply_apply, inner_euclideanSpace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [FinslerGeometry.jacobianMatrix_apply, mul_comm]

private theorem cotangentMixedPartial_leastSquaresHamiltonian_eq_partialDeriv
    (X : Euc n → Euc n) (x p : Euc n) (j i : Fin n) :
    cotangentMixedPartial (leastSquaresHamiltonian X) x p j i =
      FinslerGeometry.partialDeriv (fun z ↦ X z i) x j := by
  rw [cotangentMixedPartial_apply, show (fun z ↦
      cotangentMomPartial (leastSquaresHamiltonian X) z p i) =
      fun z ↦ (1 / 2 : ℝ) * p i + X z i from
    funext fun z ↦ cotangentMomPartial_leastSquaresHamiltonian X z p i,
    FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply, fderiv_const_add]

/-- **Mixed Partial of `leastSquaresHamiltonian`.** `(∂²H_X / ∂x^j ∂p_i)(x, p) = J_{ij}(x)`. -/
theorem cotangentMixedPartial_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (p : EuclideanSpace ℝ (Fin n)) (j i : Fin n) :
    cotangentMixedPartial (leastSquaresHamiltonian X) x p j i =
      FinslerGeometry.jacobianMatrix X x i j :=
  (cotangentMixedPartial_leastSquaresHamiltonian_eq_partialDeriv X x p j i).trans
    (FinslerGeometry.jacobianMatrix_eq_partialDeriv hX i j).symm

private theorem hamiltonianNonlinearConn_leastSquaresHamiltonian_eq_partialDeriv
    (X : Euc n → Euc n) (x p : Euc n) (i j : Fin n) :
    hamiltonianNonlinearConn (leastSquaresHamiltonian X) x p i j =
      FinslerGeometry.partialDeriv (fun z ↦ X z i) x j +
        FinslerGeometry.partialDeriv (fun z ↦ X z j) x i := by
  rw [hamiltonianNonlinearConn_apply, cotangentMixedPartial_leastSquaresHamiltonian_eq_partialDeriv,
    cotangentMixedPartial_leastSquaresHamiltonian_eq_partialDeriv]

/-- **Closed-Form Hamiltonian Nonlinear Connection (`N = J + Jᵀ`).** -/
theorem hamiltonianNonlinearConn_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (p : EuclideanSpace ℝ (Fin n)) :
    hamiltonianNonlinearConn (leastSquaresHamiltonian X) x p =
      FinslerGeometry.jacobianMatrix X x + (FinslerGeometry.jacobianMatrix X x)ᵀ := by
  ext i j; simp only [hamiltonianNonlinearConn_apply, Matrix.add_apply, Matrix.transpose_apply,
    cotangentMixedPartial_leastSquaresHamiltonian hX]

private theorem differentiableAt_partialDeriv_coord {X : Euc n → Euc n} {x : Euc n}
    (hX : ContDiffAt ℝ 2 X x) (a b : Fin n) :
    DifferentiableAt ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w a) z b) x := by
  let pr : Euc n →L[ℝ] ℝ := EuclideanSpace.proj a
  let ev : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
  exact ev.differentiableAt.comp x
    (((pr.contDiff.contDiffAt.comp x hX).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

/-- **Entrywise Second-Partial Formula for `hamiltonianDTorsion`.** When `X` is `C²` at `x`,
`R_{kij}(x, p) = (∂_k ∂_j X^i)(x) - (∂_k ∂_i X^j)(x)`, independent of `p`. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_apply
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (p : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    hamiltonianDTorsion (hamiltonianNonlinearConn (leastSquaresHamiltonian X)) x p k i j =
      FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x j k i := by
  let N := hamiltonianNonlinearConn (leastSquaresHamiltonian X)
  have hterm : ∀ a b : Fin n, cotangentHorizDeriv N (fun q ↦ N q.1 q.2 k a) x p b =
      FinslerGeometry.partialDeriv2 X x k a b + FinslerGeometry.partialDeriv2 X x a k b := by
    intro a b
    have hconst : ∀ q, N x q k a = N x p k a := fun q ↦ by
      simp only [N, hamiltonianNonlinearConn_leastSquaresHamiltonian_eq_partialDeriv]
    rw [cotangentHorizDeriv_eq_cotangentPosPartial N hconst, cotangentPosPartial_apply,
      show (fun z ↦ N z p k a) = fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w k) z a +
        FinslerGeometry.partialDeriv (fun w ↦ X w a) z k from funext fun z ↦
        hamiltonianNonlinearConn_leastSquaresHamiltonian_eq_partialDeriv X z p k a,
      FinslerGeometry.partialDeriv_apply,
      fderiv_fun_add (differentiableAt_partialDeriv_coord hX k a)
        (differentiableAt_partialDeriv_coord hX a k), add_apply,
      ← FinslerGeometry.partialDeriv_apply, ← FinslerGeometry.partialDeriv_apply,
      FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX k a b,
      FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX a k b]
  rw [hamiltonianDTorsion_apply, hterm i j, hterm j i,
    FinslerGeometry.partialDeriv2_comm hX k i j]; ring

/-- **Matrix Formula for `hamiltonianDTorsion` (`R_k = ∂_k (J - Jᵀ)`).** -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hamiltonianDTorsion (hamiltonianNonlinearConn (leastSquaresHamiltonian X)) x p k =
      Matrix.of fun i j ↦ FinslerGeometry.partialDeriv
        (fun z ↦ (FinslerGeometry.jacobianMatrix X z - (FinslerGeometry.jacobianMatrix X z)ᵀ) i j)
        x k := by
  ext i j; rw [hamiltonianDTorsion_leastSquaresHamiltonian_apply hX p k i j, Matrix.of_apply]
  have hfg : (fun z ↦
      (FinslerGeometry.jacobianMatrix X z - (FinslerGeometry.jacobianMatrix X z)ᵀ) i j) =ᶠ[𝓝 x]
      fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w i) z j -
        FinslerGeometry.partialDeriv (fun w ↦ X w j) z i :=
    ((hX.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero).mono fun z hz ↦ by
      simp only [Matrix.sub_apply, Matrix.transpose_apply,
        FinslerGeometry.jacobianMatrix_eq_partialDeriv hz]
  have hsub := ((differentiableAt_partialDeriv_coord hX i j).hasFDerivAt.fun_sub
    (differentiableAt_partialDeriv_coord hX j i).hasFDerivAt).fderiv
  rw [FinslerGeometry.partialDeriv_apply, hfg.fderiv_eq, hsub, sub_apply,
    ← FinslerGeometry.partialDeriv_apply, ← FinslerGeometry.partialDeriv_apply,
    FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX i j k,
    FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX j i k,
    FinslerGeometry.partialDeriv2_comm hX i j k, FinslerGeometry.partialDeriv2_comm hX j i k]

/-- For any affine vector field `x ↦ A x + b`, every Hamiltonian Cartan `d`-torsion matrix
vanishes identically. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_affine
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b x p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn (leastSquaresHamiltonian fun z ↦ A z + b)) x p k = 0 := by
  have hX : ContDiffAt ℝ 2 (fun z ↦ A z + b) x := (A.contDiff.add contDiff_const).contDiffAt
  have hp2 : ∀ a c d : Fin n, FinslerGeometry.partialDeriv2 (fun z ↦ A z + b) x a c d = 0 := by
    intro a c d; let pr : Euc n →L[ℝ] ℝ := EuclideanSpace.proj a
    have hf1 : fderiv ℝ (fun z ↦ (pr.comp A) z + b a) = fun _ ↦ pr.comp A := by
      ext z v; rw [fderiv_add_const, (pr.comp A).fderiv]
    rw [FinslerGeometry.partialDeriv2_apply,
      show (fun z ↦ (A z + b) a) = fun z ↦ (pr.comp A) z + b a from rfl, hf1, fderiv_const_apply]
    rfl
  ext i j; rw [hamiltonianDTorsion_leastSquaresHamiltonian_apply hX p k i j, hp2, hp2, sub_self,
    Matrix.zero_apply]

private theorem partialDeriv_gradient_eq_fderiv2 {V : Euc n → ℝ} {x : Euc n}
    (hV : ContDiffAt ℝ 2 V x) (a b : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.partialDeriv V z a) x b =
      fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
  let ev : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
  have hdf := (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [FinslerGeometry.partialDeriv_apply,
    show (fun z ↦ FinslerGeometry.partialDeriv V z a) = ev ∘ fderiv ℝ V from rfl,
    (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv]; rfl

/-- **Gradient-Field Hamiltonian Connection (`N = 2 ∇²V`).** When `V` is `C²` at `x`, the canonical
Hamiltonian nonlinear connection of `X = ∇V` records twice the coordinate Hessian of `V` at `x`. -/
theorem hamiltonianNonlinearConn_leastSquaresHamiltonian_gradient
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x)
    (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hamiltonianNonlinearConn
        (leastSquaresHamiltonian fun z ↦ WithLp.toLp 2 fun r ↦ FinslerGeometry.partialDeriv V z r)
        x p i j =
      2 * FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.partialDeriv V z i) x j := by
  rw [hamiltonianNonlinearConn_leastSquaresHamiltonian_eq_partialDeriv]
  dsimp only [WithLp.ofLp_toLp]
  rw [partialDeriv_gradient_eq_fderiv2 hV i j, partialDeriv_gradient_eq_fderiv2 hV j i,
    hV.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]; ring

/-- **Gradient-Field Cotangent Frobenius Integrability (`R_k = 0`).** When `V` is `C³` at `x`,
every Hamiltonian Cartan `d`-torsion matrix of the gradient field `X = ∇V` vanishes at `(x, p)`. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_gradient
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 3 V x)
    (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn
          (leastSquaresHamiltonian fun z ↦
            WithLp.toLp 2 fun r ↦ FinslerGeometry.partialDeriv V z r))
        x p k = 0 := by
  let X : Euc n → Euc n := fun z ↦ WithLp.toLp 2 fun r ↦ FinslerGeometry.partialDeriv V z r
  let T : (Euc n →L[ℝ] ℝ) →L[ℝ] Euc n := ∑ r : Fin n,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)).smulRight
      (EuclideanSpace.single r 1)
  have hXT : X = T ∘ fderiv ℝ V := by
    ext z r; simp [X, T, EuclideanSpace.single, Pi.single_apply, FinslerGeometry.partialDeriv_apply]
  have hX : ContDiffAt ℝ 2 X x :=
    hXT ▸ T.contDiff.contDiffAt.comp x (hV.fderiv_right (m := 2) le_rfl)
  have hsymm_pd : ∀ a b : Fin n,
      (fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w a) z b) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w b) z a := fun a b ↦
    ((hV.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)).mono fun z hz ↦ by
      dsimp only [X, WithLp.ofLp_toLp]
      rw [partialDeriv_gradient_eq_fderiv2 hz a b, partialDeriv_gradient_eq_fderiv2 hz b a]
      exact hz.isSymmSndFDerivAt (by simp) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
  have hp2_swap : ∀ a b c : Fin n,
      FinslerGeometry.partialDeriv2 X x a b c = FinslerGeometry.partialDeriv2 X x b a c :=
    fun a b c ↦ by
      rw [← FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX a b c,
        ← FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX b a c,
        FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply,
        (hsymm_pd a b).fderiv_eq]
  ext i j
  rw [hamiltonianDTorsion_leastSquaresHamiltonian_apply hX p k i j, hp2_swap i k j, hp2_swap j k i,
    FinslerGeometry.partialDeriv2_comm hX k i j, sub_self, Matrix.zero_apply]

end LeastSquaresConnectionTorsion

/-! ### 4. Concrete Planar Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Linear planar shear vector field `X(x₀, x₁) = (x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarLinearShear
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x 1 • EuclideanSpace.single 0 1

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarLinearShear`. -/
theorem planarLinearShear_def :
    planarLinearShear = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 • EuclideanSpace.single 0 1 := by rfl

/-- Zeroth coordinate of `planarLinearShear x`. -/
@[simp, grind =]
theorem planarLinearShear_zero (x : EuclideanSpace ℝ (Fin 2)) : planarLinearShear x 0 = x 1 := by
  simp [planarLinearShear, EuclideanSpace.single]

/-- First coordinate of `planarLinearShear x`. -/
@[simp, grind =]
theorem planarLinearShear_one (x : EuclideanSpace ℝ (Fin 2)) : planarLinearShear x 1 = 0 := by
  simp [planarLinearShear, EuclideanSpace.single]

/-- For `planarLinearShear`, `hamiltonianNonlinearConn` is nonzero at every `(x, p)`. -/
theorem hamiltonianNonlinearConn_planarLinearShear_ne_zero (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianNonlinearConn (leastSquaresHamiltonian planarLinearShear) x p ≠ 0 := by
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)
  intro h0; have hentry := congrFun (congrFun h0 0) 1
  rw [show planarLinearShear = L from rfl,
    hamiltonianNonlinearConn_leastSquaresHamiltonian L.differentiableAt p, Matrix.add_apply,
    Matrix.transpose_apply, FinslerGeometry.jacobianMatrix_apply,
    FinslerGeometry.jacobianMatrix_apply, L.fderiv] at hentry
  simp [L, EuclideanSpace.single] at hentry

/-- For `planarLinearShear`, every Hamiltonian Cartan `d`-torsion matrix vanishes. -/
theorem hamiltonianDTorsion_planarLinearShear (x p : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn (leastSquaresHamiltonian planarLinearShear)) x p k = 0 := by
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)
  rw [show planarLinearShear = fun z ↦ L z + 0 by
    ext z i; fin_cases i <;> simp [L, EuclideanSpace.single]]
  exact hamiltonianDTorsion_leastSquaresHamiltonian_affine L 0 x p k

/-- Quadratic planar coupling field `X(x₀, x₁) = (x₀ x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarQuadraticShear (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (x 0 * x 1) • EuclideanSpace.single 0 1

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarQuadraticShear`. -/
theorem planarQuadraticShear_def : planarQuadraticShear =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 * x 1) • EuclideanSpace.single 0 1 := by rfl

/-- Zeroth coordinate of `planarQuadraticShear x`. -/
@[simp, grind =]
theorem planarQuadraticShear_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticShear x 0 = x 0 * x 1 := by simp [planarQuadraticShear, EuclideanSpace.single]

/-- First coordinate of `planarQuadraticShear x`. -/
@[simp, grind =]
theorem planarQuadraticShear_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticShear x 1 = 0 := by simp [planarQuadraticShear, EuclideanSpace.single]

/-- For `planarQuadraticShear`, `R_0(x, p)_{01} = 1` at every `(x, p)`. -/
theorem hamiltonianDTorsion_planarQuadraticShear_zero_apply (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn (leastSquaresHamiltonian planarQuadraticShear)) x p 0 0 1 =
      1 := by
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsmooth : ContDiff ℝ ∞ planarQuadraticShear :=
    (p0.contDiff.mul p1.contDiff).smul contDiff_const
  rw [hamiltonianDTorsion_leastSquaresHamiltonian_apply (hsmooth.contDiffAt.of_le (by simp))
    p 0 0 1]
  have hf0 : fderiv ℝ (fun y ↦ planarQuadraticShear y 0) = fun y ↦ p0 y • p1 + p1 y • p0 := by
    ext y v; rw [show (fun z ↦ planarQuadraticShear z 0) = ⇑p0 * ⇑p1 by ext z; simp [p0, p1],
      (p0.hasFDerivAt.mul p1.hasFDerivAt).fderiv]
  let T : Euc 2 →L[ℝ] Euc 2 →L[ℝ] ℝ := p0.smulRight p1 + p1.smulRight p0
  have hd2_0 : FinslerGeometry.partialDeriv2 planarQuadraticShear x 0 0 1 = 1 := by
    rw [FinslerGeometry.partialDeriv2_apply, hf0, show (fun y : Euc 2 ↦ p0 y • p1 + p1 y • p0) = T
      from rfl, T.fderiv]; simp [T, p0, p1, EuclideanSpace.single]
  have hd2_1 : FinslerGeometry.partialDeriv2 planarQuadraticShear x 1 0 0 = 0 := by
    rw [FinslerGeometry.partialDeriv2_apply, show (fun y ↦ planarQuadraticShear y 1) = fun _ ↦ 0
      by ext y; simp]; simp
  rw [hd2_0, hd2_1, sub_zero]

/-- For `planarQuadraticShear`, the `0`-th Hamiltonian Cartan `d`-torsion matrix is nonzero. -/
theorem hamiltonianDTorsion_planarQuadraticShear_ne_zero (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn (leastSquaresHamiltonian planarQuadraticShear)) x p 0 ≠ 0 := by
  intro h0; have hentry := congrFun (congrFun h0 0) 1
  rw [hamiltonianDTorsion_planarQuadraticShear_zero_apply, Matrix.zero_apply] at hentry
  exact one_ne_zero hentry

private noncomputable def planarRotationCLM (c : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  -(c • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)) +
    c • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- For any planar uniform rotation `x ↦ (-c x₁, c x₀)`, the canonical Hamiltonian nonlinear
connection vanishes identically on the cotangent space. -/
theorem hamiltonianNonlinearConn_leastSquaresHamiltonian_planarRotation
    (c : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianNonlinearConn
        (leastSquaresHamiltonian fun z : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![-c * z 1, c * z 0])
        x p = 0 := by
  have hL : (fun z : Euc 2 ↦ WithLp.toLp 2 ![-c * z 1, c * z 0]) = planarRotationCLM c := by
    ext z i; fin_cases i <;> simp [planarRotationCLM, EuclideanSpace.single]
  rw [hL, hamiltonianNonlinearConn_leastSquaresHamiltonian (planarRotationCLM c).differentiableAt p]
  ext i j; rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply,
    FinslerGeometry.jacobianMatrix_apply, FinslerGeometry.jacobianMatrix_apply,
    (planarRotationCLM c).fderiv]
  fin_cases i <;> fin_cases j <;> simp [planarRotationCLM, EuclideanSpace.single]

/-- For any planar uniform rotation `x ↦ (-c x₁, c x₀)`, every Hamiltonian Cartan `d`-torsion
matrix vanishes identically. -/
theorem hamiltonianDTorsion_leastSquaresHamiltonian_planarRotation
    (c : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    hamiltonianDTorsion
        (hamiltonianNonlinearConn
          (leastSquaresHamiltonian fun z : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 ![-c * z 1, c * z 0]))
        x p k = 0 := by
  rw [show (fun z : Euc 2 ↦ WithLp.toLp 2 ![-c * z 1, c * z 0]) = fun z ↦ planarRotationCLM c z + 0
    by ext z i; fin_cases i <;> simp [planarRotationCLM, EuclideanSpace.single]]
  exact hamiltonianDTorsion_leastSquaresHamiltonian_affine (planarRotationCLM c) 0 x p k

end PlanarWitnesses

end PaperLib.LagrangeHamilton
