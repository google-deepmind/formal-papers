module

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Moving Least Squares Generating Functions and Quasi-Interpolation

This module develops the domain-agnostic linear-algebraic and approximation-theoretic foundations
of moving least squares (MLS) quasi-interpolation on an arbitrary domain `α`, together with
multivariate polynomial specializations on `EuclideanSpace ℝ (Fin d)`:

1. **Core MLS operators & centered Euclidean linear basis**: `basisMatrix`, `targetVec`,
   `weightMatrix`, discrete weighted $L^2$ Gram matrix `gramMatrix` ($G = A W A^\top$),
   `multipliers`, `factorVec`, Backus–Gilbert `generatingVec` ($\Psi = w \odot \mathcal{L}$) and
   `backusGilbertEnergy`, `quasiInterp`, `lebesgueConst`, standard MLS `stdError` and `stdCoeff`,
   and `centeredLinearBasis` spanning `RadialBasis.euclideanPolySubspace d 1`.
2. **Gram positive definiteness & polynomial unisolvency**: symmetry, bilinear/quadratic forms,
   positive semidefiniteness for `0 ≤ w`, equivalence between `PosDef`, `IsUnit`, and linear
   independence on `{i : ι // 0 < w i}`, and `RadialBasis.IsPolyUnisolventOn` characterizations.
3. **Backus–Gilbert KKT system, constrained minimization & masked weights**: identification with
   `Matrix.weightedMinNormSol`, unique KKT solvability and constrained `backusGilbertEnergy`
   minimization for `0 < w`, zero-weight masking, discrete moment exactness $A \Psi(X) = P(X)$,
   and restriction to `{i : ι // 0 < w i}`.
4. **Standard MLS normal equations & equivalence with Backus–Gilbert MLS**: Pythagorean residual
   decomposition, unique global minimization of `stdError`, and the exact algebraic identity
   `∑ j, stdCoeff p x w g j * p j X = quasiInterp p x w g X`.
5. **Invariance, reproduction, fixed-point & Taylor error bounds**: $\mathrm{GL}_\kappa$ basis
   invariance; exact reproduction on `Submodule.span ℝ (Set.range p)`; the fixed-point theorem
   `factorVec = 1` (even at zero-weight nodes) and `generatingVec = w` when `1 ∈ span(range p)`
   and `A *ᵥ w = P(X)` plus sharpness when `1 ∉ span(range p)`; Lebesgue quasi-optimality;
   $O(R^{\mathrm{deg}+1})$ Taylor error bounds on $\mathbb{R}^d$; and `Fin 2` / `Fin 3` witnesses.

## Main declarations

* Core definitions: `MovingLeastSquares.basisMatrix`, `MovingLeastSquares.targetVec`,
  `MovingLeastSquares.weightMatrix`, `MovingLeastSquares.gramMatrix`,
  `MovingLeastSquares.multipliers`, `MovingLeastSquares.factorVec`,
  `MovingLeastSquares.generatingVec`, `MovingLeastSquares.backusGilbertEnergy`,
  `MovingLeastSquares.quasiInterp`, `MovingLeastSquares.lebesgueConst`,
  `MovingLeastSquares.stdError`, `MovingLeastSquares.stdCoeff`,
  `MovingLeastSquares.centeredLinearBasis`.
* Centered basis & Gram theory: `MovingLeastSquares.targetVec_centeredLinearBasis`,
  `MovingLeastSquares.linearIndependent_centeredLinearBasis`,
  `MovingLeastSquares.span_range_centeredLinearBasis`,
  `MovingLeastSquares.gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose`,
  `MovingLeastSquares.isSymm_gramMatrix`, `MovingLeastSquares.posSemidef_gramMatrix`,
  `MovingLeastSquares.posDef_gramMatrix_iff_linearIndependent`,
  `MovingLeastSquares.posDef_gramMatrix_iff_isUnit`,
  `MovingLeastSquares.posDef_gramMatrix_basis_iff_isPolyUnisolventOn`,
  `MovingLeastSquares.posDef_gramMatrix_monomial_iff_isPolyUnisolventOn`,
  `MovingLeastSquares.posDef_gramMatrix_centeredLinearBasis_iff_isPolyUnisolventOn`.
* Backus–Gilbert, standard MLS, invariance, fixed-point & error bounds:
  `MovingLeastSquares.generatingVec_eq_weightedMinNormSol`,
  `MovingLeastSquares.kkt_backusGilbert_iff`, `MovingLeastSquares.existsUnique_kkt_backusGilbert`,
  `MovingLeastSquares.backusGilbertEnergy_eq_add`, `MovingLeastSquares.isLeast_backusGilbertEnergy`,
  `MovingLeastSquares.eq_generatingVec_iff_backusGilbertEnergy_eq`,
  `MovingLeastSquares.generatingVec_eq_zero_of_weight_eq_zero`,
  `MovingLeastSquares.basisMatrix_mulVec_generatingVec`,
  `MovingLeastSquares.generatingVec_posSupport_eq`, `MovingLeastSquares.isLeast_stdError`,
  `MovingLeastSquares.eq_stdCoeff_iff_stdError_eq`,
  `MovingLeastSquares.sum_stdCoeff_mul_eq_quasiInterp`,
  `MovingLeastSquares.factorVec_basisChange`, `MovingLeastSquares.generatingVec_basisChange`,
  `MovingLeastSquares.quasiInterp_basisChange`,
  `MovingLeastSquares.quasiInterp_eq_self_of_mem_span`,
  `MovingLeastSquares.fixedPoint_of_transpose_basisMatrix_mulVec_eq_one`,
  `MovingLeastSquares.fixedPoint_of_one_mem_span`,
  `MovingLeastSquares.generatingVec_eq_self_iff_one_mem_range_transpose`,
  `MovingLeastSquares.generatingVec_ne_self_of_one_notMem_span_witness`,
  `MovingLeastSquares.abs_quasiInterp_sub_le_of_mem_span`,
  `MovingLeastSquares.abs_quasiInterp_sub_le_sup'_of_mem_span`,
  `MovingLeastSquares.abs_quasiInterp_sub_le_taylor_closedBall`,
  `MovingLeastSquares.abs_quasiInterp_sub_le_taylor_ball`,
  `MovingLeastSquares.masked_oneSided_fin_three_witness`,
  `MovingLeastSquares.zeroWeight_fixedPoint_fin_three_witness`,
  `MovingLeastSquares.not_posDef_gramMatrix_collinear_fin_three_witness`.

## References

* Rahul Bale, Amneet Pal Singh Bhalla, Boyce E. Griffith, Makoto Tsubokura, *A one-sided direct
  forcing immersed boundary method using moving least squares*, arXiv:2104.07738 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Matrix
open scoped Matrix ContDiff

namespace MovingLeastSquares

/-! ### 1. Core Moving Least Squares Operators and Centered Euclidean Linear Basis -/

section CoreDefs

variable {α κ ι : Type*}

/-- Basis evaluation matrix $A_{j,i} = p_j(x_i)$ for basis `p` and nodes `x`. -/
def basisMatrix (p : κ → α → ℝ) (x : ι → α) : Matrix κ ι ℝ := Matrix.of fun j i ↦ p j (x i)

/-- Definitional formula for `MovingLeastSquares.basisMatrix`. -/
theorem basisMatrix_def (p : κ → α → ℝ) (x : ι → α) :
    basisMatrix p x = Matrix.of fun j i ↦ p j (x i) := rfl

/-- Entry evaluation of `MovingLeastSquares.basisMatrix`. -/
@[simp, grind =] theorem basisMatrix_apply (p : κ → α → ℝ) (x : ι → α) (j : κ) (i : ι) :
    basisMatrix p x j i = p j (x i) := rfl

/-- Target evaluation vector $P_j(X) = p_j(X)$ of basis functions `p` at evaluation point `X`. -/
def targetVec (p : κ → α → ℝ) (X : α) : κ → ℝ := fun j ↦ p j X

/-- Definitional formula for `MovingLeastSquares.targetVec`. -/
theorem targetVec_def (p : κ → α → ℝ) (X : α) : targetVec p X = fun j ↦ p j X := rfl

/-- Entry evaluation of `MovingLeastSquares.targetVec`. -/
@[simp, grind =] theorem targetVec_apply (p : κ → α → ℝ) (X : α) (j : κ) :
    targetVec p X j = p j X := rfl

/-- Diagonal nodal weight matrix $W = \mathrm{diag}(w)$ for weights `w : ι → ℝ`. -/
def weightMatrix [DecidableEq ι] (w : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal w

/-- Definitional formula for `MovingLeastSquares.weightMatrix`. -/
theorem weightMatrix_def [DecidableEq ι] (w : ι → ℝ) : weightMatrix w = Matrix.diagonal w := rfl

/-- Diagonal entry of `MovingLeastSquares.weightMatrix`. -/
@[simp, grind =] theorem weightMatrix_apply_same [DecidableEq ι] (w : ι → ℝ) (i : ι) :
    weightMatrix w i i = w i := by simp [weightMatrix]

/-- Off-diagonal entry of `MovingLeastSquares.weightMatrix`. -/
theorem weightMatrix_apply_ne [DecidableEq ι] (w : ι → ℝ) {i i' : ι} (h : i ≠ i') :
    weightMatrix w i i' = 0 := Matrix.diagonal_apply_ne _ h

/-- Discrete weighted $L^2$ Gram matrix $G_{j,k} = \sum_{i \in \iota} p_j(x_i) p_k(x_i) w_i$. -/
def gramMatrix [Fintype ι] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ∑ i, p j (x i) * p k (x i) * w i

/-- Definitional formula for `MovingLeastSquares.gramMatrix`. -/
theorem gramMatrix_def [Fintype ι] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    gramMatrix p x w = Matrix.of fun j k ↦ ∑ i, p j (x i) * p k (x i) * w i := rfl

/-- Entry evaluation of `MovingLeastSquares.gramMatrix`. -/
@[simp, grind =] theorem gramMatrix_apply [Fintype ι] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ)
    (j k : κ) : gramMatrix p x w j k = ∑ i, p j (x i) * p k (x i) * w i := rfl

/-- Matrix factorization $G = A W A^\top$ of the discrete weighted Gram matrix. -/
theorem gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose [Fintype ι] [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    gramMatrix p x w = basisMatrix p x * weightMatrix w * (basisMatrix p x)ᵀ := by
  ext j k; rw [gramMatrix_apply, weightMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.mul_diagonal, basisMatrix_apply, Matrix.transpose_apply, basisMatrix_apply]; ring

/-- Backus–Gilbert inverse-weighted quadratic energy
$\mathcal{E}_w(\Psi) = \frac{1}{2} \sum_{i \in \iota} \Psi_i^2 / w_i$. -/
noncomputable def backusGilbertEnergy [Fintype ι] (w : ι → ℝ) (Ψ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (Ψ i) ^ 2 / w i

/-- Definitional formula for `MovingLeastSquares.backusGilbertEnergy`. -/
theorem backusGilbertEnergy_def [Fintype ι] (w : ι → ℝ) (Ψ : ι → ℝ) :
    backusGilbertEnergy w Ψ = (1 / 2 : ℝ) * ∑ i, (Ψ i) ^ 2 / w i := rfl

/-- `MovingLeastSquares.backusGilbertEnergy` vanishes at zero. -/
@[simp, grind =] theorem backusGilbertEnergy_zero [Fintype ι] (w : ι → ℝ) :
    backusGilbertEnergy w 0 = 0 := by simp [backusGilbertEnergy]

/-- Standard MLS discrete weighted squared-residual functional
$J_{\mathrm{std}}(c) = \sum_{i \in \iota} w_i (\sum_{j \in \kappa} p_j(x_i) c_j - g(x_i))^2$. -/
def stdError [Fintype ι] [Fintype κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (c : κ → ℝ) : ℝ :=
  ∑ i, w i * (∑ j, p j (x i) * c j - g (x i)) ^ 2

/-- Definitional formula for `MovingLeastSquares.stdError`. -/
theorem stdError_def [Fintype ι] [Fintype κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (c : κ → ℝ) :
    stdError p x w g c = ∑ i, w i * (∑ j, p j (x i) * c j - g (x i)) ^ 2 := rfl

end CoreDefs

section CoreOperators

variable {α κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Lagrange multiplier vector $\lambda(X) = G^{-1} P(X)$ for Backus–Gilbert MLS. -/
noncomputable def multipliers (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) : κ → ℝ :=
  (gramMatrix p x w)⁻¹ *ᵥ targetVec p X

/-- Definitional formula for `MovingLeastSquares.multipliers`. -/
theorem multipliers_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    multipliers p x w X = (gramMatrix p x w)⁻¹ *ᵥ targetVec p X := rfl

/-- Factor vector $\mathcal{L}(X) = A^\top \lambda(X)$ for Backus–Gilbert MLS. -/
noncomputable def factorVec (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) : ι → ℝ :=
  (basisMatrix p x)ᵀ *ᵥ multipliers p x w X

/-- Definitional formula for `MovingLeastSquares.factorVec`. -/
theorem factorVec_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    factorVec p x w X = (basisMatrix p x)ᵀ *ᵥ multipliers p x w X := rfl

/-- Component evaluation of `MovingLeastSquares.factorVec`. -/
@[simp, grind =] theorem factorVec_apply (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α)
    (i : ι) : factorVec p x w X i = ∑ j, p j (x i) * multipliers p x w X j := by
  simp [factorVec, Matrix.mulVec, dotProduct]

/-- Backus–Gilbert generating vector $\Psi(X) = w \odot \mathcal{L}(X)$ with components
$\Psi_i(X) = w_i \mathcal{L}_i(X)$. -/
noncomputable def generatingVec (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) : ι → ℝ :=
  fun i ↦ w i * factorVec p x w X i

/-- Definitional formula for `MovingLeastSquares.generatingVec`. -/
theorem generatingVec_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec p x w X = fun i ↦ w i * factorVec p x w X i := rfl

/-- Component evaluation of `MovingLeastSquares.generatingVec`. -/
@[simp, grind =] theorem generatingVec_apply (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α)
    (i : ι) : generatingVec p x w X i = w i * factorVec p x w X i := rfl

/-- Hadamard-product representation `generatingVec p x w X = w * factorVec p x w X`. -/
theorem generatingVec_eq_hadamard (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec p x w X = w * factorVec p x w X := rfl

/-- Moving least squares quasi-interpolant $\mathcal{P} g(X) = \sum_{i} g(x_i) \Psi_i(X)$. -/
noncomputable def quasiInterp (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) : ℝ :=
  ∑ i, g (x i) * generatingVec p x w X i

/-- Definitional formula for `MovingLeastSquares.quasiInterp`. -/
theorem quasiInterp_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    quasiInterp p x w g X = ∑ i, g (x i) * generatingVec p x w X i := rfl

/-- `MovingLeastSquares.quasiInterp` vanishes on the zero function. -/
@[simp, grind =] theorem quasiInterp_zero (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    quasiInterp p x w 0 X = 0 := by simp [quasiInterp]

/-- Additivity of `MovingLeastSquares.quasiInterp` in the data function. -/
@[simp, grind =] theorem quasiInterp_add (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g₁ g₂ : α → ℝ)
    (X : α) : quasiInterp p x w (g₁ + g₂) X = quasiInterp p x w g₁ X + quasiInterp p x w g₂ X := by
  simp [quasiInterp, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `MovingLeastSquares.quasiInterp` in the data function. -/
@[simp, grind =] theorem quasiInterp_sub (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g₁ g₂ : α → ℝ)
    (X : α) : quasiInterp p x w (g₁ - g₂) X = quasiInterp p x w g₁ X - quasiInterp p x w g₂ X := by
  simp [quasiInterp, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `MovingLeastSquares.quasiInterp` in the data function. -/
@[simp, grind =] theorem quasiInterp_smul (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (a : ℝ)
    (g : α → ℝ) (X : α) : quasiInterp p x w (a • g) X = a * quasiInterp p x w g X := by
  simp [quasiInterp, Finset.mul_sum, mul_assoc]

/-- Nodal congruence: `quasiInterp` depends on `g` solely through its nodal values `g (x i)`. -/
theorem quasiInterp_congr_nodes (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) {g₁ g₂ : α → ℝ}
    (h : ∀ i, g₁ (x i) = g₂ (x i)) (X : α) :
    quasiInterp p x w g₁ X = quasiInterp p x w g₂ X :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Pointwise MLS Lebesgue constant $\Lambda(X) = \sum_{i \in \iota} |\Psi_i(X)|$. -/
noncomputable def lebesgueConst (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) : ℝ :=
  ∑ i, |generatingVec p x w X i|

/-- Definitional formula for `MovingLeastSquares.lebesgueConst`. -/
theorem lebesgueConst_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    lebesgueConst p x w X = ∑ i, |generatingVec p x w X i| := rfl

/-- Standard MLS normal-equation coefficient vector $c^*(X; g) = G^{-1} A (w \odot g_x)$. -/
noncomputable def stdCoeff (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) : κ → ℝ :=
  (gramMatrix p x w)⁻¹ *ᵥ (basisMatrix p x *ᵥ fun i ↦ w i * g (x i))

/-- Definitional formula for `MovingLeastSquares.stdCoeff`. -/
theorem stdCoeff_def (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) :
    stdCoeff p x w g = (gramMatrix p x w)⁻¹ *ᵥ (basisMatrix p x *ᵥ fun i ↦ w i * g (x i)) := rfl

/-- Matrix-product form `stdCoeff p x w g = G⁻¹ *ᵥ ((A * W) *ᵥ (g ∘ x))`. -/
theorem stdCoeff_eq_inv_gramMatrix_mul_basisMatrix_mul_weightMatrix [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) :
    stdCoeff p x w g =
      (gramMatrix p x w)⁻¹ *ᵥ ((basisMatrix p x * weightMatrix w) *ᵥ fun i ↦ g (x i)) := by
  have hdiag : (weightMatrix w *ᵥ fun i ↦ g (x i)) = fun i ↦ w i * g (x i) := by
    ext i; exact Matrix.mulVec_diagonal w (fun j ↦ g (x j)) i
  rw [stdCoeff_def, ← Matrix.mulVec_mulVec, hdiag]

end CoreOperators

section CenteredLinearBasis

/-- Centered Euclidean affine basis $b^{(X)} = (1, y_0 - X_0, \dots, y_{d-1} - X_{d-1})$ on
`EuclideanSpace ℝ (Fin d)` indexed by `Fin (d + 1)`. -/
def centeredLinearBasis (d : ℕ) (X : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun j y ↦ y j - X j)

/-- Definitional formula for `MovingLeastSquares.centeredLinearBasis`. -/
theorem centeredLinearBasis_def (d : ℕ) (X : EuclideanSpace ℝ (Fin d)) :
    centeredLinearBasis d X = Fin.cases (fun _ ↦ 1) (fun j y ↦ y j - X j) := rfl

/-- Zeroth element `b^{(X)}_0(y) = 1` of `MovingLeastSquares.centeredLinearBasis`. -/
@[simp, grind =] theorem centeredLinearBasis_zero (d : ℕ) (X y : EuclideanSpace ℝ (Fin d)) :
    centeredLinearBasis d X 0 y = 1 := rfl

/-- Coordinate-difference element `b^{(X)}_{j+1}(y) = y_j - X_j` of `centeredLinearBasis`. -/
@[simp, grind =] theorem centeredLinearBasis_succ (d : ℕ) (X : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    centeredLinearBasis d X j.succ y = y j - X j := rfl

/-- First coordinate-difference element `b^{(X)}_1(y) = y_0 - X_0` in dimension `d + 1`. -/
@[simp, grind =] theorem centeredLinearBasis_one (d : ℕ) (X y : EuclideanSpace ℝ (Fin (d + 1))) :
    centeredLinearBasis (d + 1) X 1 y = y 0 - X 0 := rfl

/-- At its expansion center `X`, `targetVec (centeredLinearBasis d X) X` is `Pi.single 0 1`. -/
@[simp, grind =] theorem targetVec_centeredLinearBasis (d : ℕ) (X : EuclideanSpace ℝ (Fin d)) :
    targetVec (centeredLinearBasis d X) X = Pi.single 0 1 := by
  ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k

/-- `centeredLinearBasis d X` is linearly independent over `ℝ`. -/
theorem linearIndependent_centeredLinearBasis (d : ℕ) (X : EuclideanSpace ℝ (Fin d)) :
    LinearIndependent ℝ (centeredLinearBasis d X) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hX : (∑ k : Fin (d + 1), c k • centeredLinearBasis d X k) X = 0 := by rw [hc]; rfl
  rw [Finset.sum_apply, Fin.sum_univ_succ] at hX
  simp only [Pi.smul_apply, centeredLinearBasis_zero, smul_eq_mul, mul_one,
    centeredLinearBasis_succ, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at hX
  intro k; refine Fin.cases hX (fun j ↦ ?_) k
  have hj : (∑ r : Fin (d + 1), c r • centeredLinearBasis d X r)
      (X + EuclideanSpace.single j 1) = 0 := by rw [hc]; rfl
  rw [Finset.sum_apply, Fin.sum_univ_succ] at hj
  simp only [Pi.smul_apply, centeredLinearBasis_zero, smul_eq_mul, mul_one, hX, zero_add,
    centeredLinearBasis_succ, PiLp.add_apply, add_sub_cancel_left] at hj
  simpa using hj

/-- The span of `centeredLinearBasis d X` equals `RadialBasis.euclideanPolySubspace d 1`. -/
theorem span_range_centeredLinearBasis (d : ℕ) (X : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ (Set.range (centeredLinearBasis d X)) =
      RadialBasis.euclideanPolySubspace d 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    refine Fin.cases (RadialBasis.const_mem_euclideanPolySubspace d 1 1) (fun j ↦ ?_) k
    rw [show centeredLinearBasis d X j.succ =
        RadialBasis.euclideanMonomial d (Pi.single j 1) - fun _ ↦ X j by ext y; simp]
    exact (RadialBasis.euclideanPolySubspace d 1).sub_mem
      (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp))
      (RadialBasis.const_mem_euclideanPolySubspace d 1 (X j))
  · rw [RadialBasis.euclideanPolySubspace_def, Submodule.span_le]; rintro _ ⟨α, rfl⟩; dsimp only
    by_cases hα0 : α.val = 0
    · rw [hα0, show RadialBasis.euclideanMonomial d 0 = centeredLinearBasis d X 0 from
        funext fun _ ↦ by simp]
      exact Submodule.subset_span ⟨0, rfl⟩
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, α.val j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hα0 (funext hall)
      have hsingle : α.val = Pi.single j₀ 1 := by
        have hle1 : α.val j₀ ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans α.property
        ext j; by_cases hj : j = j₀
        · subst hj; simp [show α.val j = 1 by omega]
        · have hle := (Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j) (Finset.mem_univ j₀) hj).trans α.property
          simp [Pi.single_eq_of_ne hj, show α.val j = 0 by omega]
      rw [show RadialBasis.euclideanMonomial d α.val =
          centeredLinearBasis d X j₀.succ + X j₀ • centeredLinearBasis d X 0 by
        ext y; rw [hsingle, RadialBasis.euclideanMonomial_single_one]; simp]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨j₀.succ, rfl⟩)
        (Submodule.smul_mem _ (X j₀) (Submodule.subset_span ⟨0, rfl⟩))

end CenteredLinearBasis

/-! ### 2. Gram Matrix Symmetry, Positive Definiteness, and Polynomial Unisolvency -/

section GramPosDef

variable {α κ ι : Type*} [Fintype ι]

/-- Symmetry of the discrete weighted Gram matrix `gramMatrix p x w`. -/
theorem isSymm_gramMatrix (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    (gramMatrix p x w).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, gramMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isHermitian_gramMatrix (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    (gramMatrix p x w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_gramMatrix p x w

private lemma gramMatrix_mulVec_apply_eq_sum [Fintype κ] (p : κ → α → ℝ) (x : ι → α)
    (w : ι → ℝ) (v : κ → ℝ) (j : κ) :
    (gramMatrix p x w *ᵥ v) j = ∑ i, p j (x i) * w i * ∑ k, p k (x i) * v k := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix_apply]
  calc ∑ k, (∑ i, p j (x i) * p k (x i) * w i) * v k
      = ∑ k, ∑ i, p j (x i) * w i * (p k (x i) * v k) := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i, p j (x i) * w i * ∑ k, p k (x i) * v k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Bilinear-form expansion of `c ⬝ᵥ (gramMatrix p x w *ᵥ d)`. -/
theorem dotProduct_gramMatrix_mulVec [Fintype κ] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ)
    (c d : κ → ℝ) :
    c ⬝ᵥ (gramMatrix p x w *ᵥ d) =
      ∑ i, w i * (∑ j, c j * p j (x i)) * (∑ k, d k * p k (x i)) := by
  calc c ⬝ᵥ (gramMatrix p x w *ᵥ d)
      = ∑ j, c j * ∑ i, p j (x i) * w i * ∑ k, p k (x i) * d k :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [gramMatrix_mulVec_apply_eq_sum]
    _ = ∑ j, ∑ i, (w i * (c j * p j (x i))) * ∑ k, d k * p k (x i) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show ∑ k, p k (x i) * d k = ∑ k, d k * p k (x i) from
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
    _ = ∑ i, w i * (∑ j, c j * p j (x i)) * (∑ k, d k * p k (x i)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]

/-- Quadratic-form expansion of `c ⬝ᵥ (gramMatrix p x w *ᵥ c)`. -/
theorem dotProduct_gramMatrix_mulVec_self [Fintype κ] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ)
    (c : κ → ℝ) : c ⬝ᵥ (gramMatrix p x w *ᵥ c) = ∑ i, w i * (∑ j, c j * p j (x i)) ^ 2 := by
  rw [dotProduct_gramMatrix_mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For nonnegative weights `0 ≤ w i`, `gramMatrix p x w` is symmetric positive semidefinite. -/
theorem posSemidef_gramMatrix [Finite κ] (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (gramMatrix p x w).PosSemidef := by
  cases nonempty_fintype κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_gramMatrix p x w) fun c ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_mulVec_self]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- **Strict positive definiteness characterization.** For `0 ≤ w i`, `(gramMatrix p x w).PosDef`
holds iff `p` restricted to `{i : ι // 0 < w i}` is linearly independent over `ℝ`. -/
theorem posDef_gramMatrix_iff_linearIndependent [Finite κ] (p : κ → α → ℝ) (x : ι → α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix p x w).PosDef ↔
      LinearIndependent ℝ (fun j (i : {i : ι // 0 < w i}) ↦ p j (x i.val)) := by
  cases nonempty_fintype κ
  rw [Matrix.posDef_iff_dotProduct_mulVec, Fintype.linearIndependent_iff]
  refine ⟨fun ⟨_, hpos⟩ c hc ↦ ?_,
    fun hli ↦ ⟨isHermitian_gramMatrix p x w, fun c hc ↦ ?_⟩⟩
  · by_contra hc_ne
    have hpos_c := hpos (fun h0 ↦ hc_ne (congrFun h0))
    rw [star_trivial, dotProduct_gramMatrix_mulVec_self] at hpos_c
    refine hpos_c.ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
    rcases (hw i).eq_or_lt with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul]
    · have hi0 : ∑ j, c j * p j (x i) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨i, hwi_pos⟩
      rw [hi0, sq, zero_mul, mul_zero]
  · have hex : ∃ i : {i : ι // 0 < w i}, ∑ j, c j * p j (x i.val) ≠ 0 := by
      by_contra hall; push Not at hall; refine hc (funext (hli c ?_))
      ext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall i
    obtain ⟨⟨i₀, hi₀⟩, hne⟩ := hex; dsimp only at hne
    rw [star_trivial, dotProduct_gramMatrix_mulVec_self]
    exact lt_of_lt_of_le (mul_pos hi₀ (sq_pos_of_ne_zero hne))
      (Finset.single_le_sum (f := fun i ↦ w i * (∑ j, c j * p j (x i)) ^ 2)
        (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (Finset.mem_univ i₀))

/-- For nonnegative weights `0 ≤ w i`, `(gramMatrix p x w).PosDef ↔ IsUnit (gramMatrix p x w)`. -/
theorem posDef_gramMatrix_iff_isUnit [Fintype κ] [DecidableEq κ] (p : κ → α → ℝ) (x : ι → α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix p x w).PosDef ↔ IsUnit (gramMatrix p x w) := by
  refine ⟨Matrix.PosDef.isUnit, fun hunit ↦ ?_⟩
  rw [posDef_gramMatrix_iff_linearIndependent p x hw, Fintype.linearIndependent_iff]
  intro c hc
  have hGc : gramMatrix p x w *ᵥ c = 0 := by
    ext k; rw [gramMatrix_mulVec_apply_eq_sum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases (hw i).eq_or_lt with hwi0 | hwi_pos
    · rw [← hwi0, mul_zero, zero_mul]
    · have hi0 : ∑ j, p j (x i) * c j = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
          congrFun hc ⟨i, hwi_pos⟩
      rw [hi0, mul_zero]
  exact congrFun
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit (hGc.trans (Matrix.mulVec_zero _).symm))

/-- **Multivariate polynomial unisolvency characterization.** For any `ℝ`-basis `B` of
`RadialBasis.euclideanPolySubspace d deg` and `0 ≤ w i`, `(gramMatrix B x w).PosDef` holds iff
`{i : ι // 0 < w i}` satisfies `RadialBasis.IsPolyUnisolventOn d deg`. -/
theorem posDef_gramMatrix_basis_iff_isPolyUnisolventOn {d deg : ℕ} [Finite κ]
    (B : Module.Basis κ ℝ (RadialBasis.euclideanPolySubspace d deg))
    (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix (fun j ↦ (B j : EuclideanSpace ℝ (Fin d) → ℝ)) x w).PosDef ↔
      RadialBasis.IsPolyUnisolventOn d deg (fun i : {i : ι // 0 < w i} ↦ x i.val) := by
  cases nonempty_fintype κ
  rw [posDef_gramMatrix_iff_linearIndependent _ x hw, Fintype.linearIndependent_iff,
    RadialBasis.isPolyUnisolventOn_iff]
  refine ⟨fun hli q hq hvan ↦ ?_, fun huni c hc ↦ ?_⟩
  · let c : κ → ℝ := B.repr ⟨q, hq⟩
    have hq_eval : ∀ z, ∑ j, c j * (B j : EuclideanSpace ℝ (Fin d) → ℝ) z = q z := fun z ↦ by
      have h := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace d deg))
        (B.sum_repr ⟨q, hq⟩)
      simpa only [Submodule.subtype_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrFun h z
    have hc0 : c = 0 := funext <| hli c <| by
      ext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq_eval, Pi.zero_apply] using
        hvan i
    ext z; rw [← hq_eval z]; simp [hc0]
  · let q : RadialBasis.euclideanPolySubspace d deg := ∑ j, c j • B j
    have hq0 : (q : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := huni q.val q.property fun i ↦ by
      simpa only [q, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i
    exact Fintype.linearIndependent_iff.mp B.linearIndependent c (Subtype.ext hq0)

/-- Canonical monomial-basis specialization of `posDef_gramMatrix_basis_iff_isPolyUnisolventOn`. -/
theorem posDef_gramMatrix_monomial_iff_isPolyUnisolventOn (d deg : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix
      (fun α : MvPolynomial.PrincipalLattice d deg ↦ RadialBasis.euclideanMonomial d α.val)
      x w).PosDef ↔
      RadialBasis.IsPolyUnisolventOn d deg (fun i : {i : ι // 0 < w i} ↦ x i.val) := by
  simpa only [RadialBasis.coe_euclideanPolyBasis] using
    posDef_gramMatrix_basis_iff_isPolyUnisolventOn (RadialBasis.euclideanPolyBasis d deg) x hw

/-- Centered affine-basis specialization of `posDef_gramMatrix_basis_iff_isPolyUnisolventOn`. -/
theorem posDef_gramMatrix_centeredLinearBasis_iff_isPolyUnisolventOn (d : ℕ)
    (X : EuclideanSpace ℝ (Fin d)) (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix (centeredLinearBasis d X) x w).PosDef ↔
      RadialBasis.IsPolyUnisolventOn d 1 (fun i : {i : ι // 0 < w i} ↦ x i.val) := by
  let B : Module.Basis (Fin (d + 1)) ℝ (RadialBasis.euclideanPolySubspace d 1) :=
    (Module.Basis.span (linearIndependent_centeredLinearBasis d X)).map
      (LinearEquiv.ofEq _ _ (span_range_centeredLinearBasis d X))
  have hB : (fun j ↦ (B j : EuclideanSpace ℝ (Fin d) → ℝ)) = centeredLinearBasis d X := by
    ext j y; simp only [B, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
    exact congrFun
      (congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_centeredLinearBasis d X) j))
      y
  simpa only [hB] using posDef_gramMatrix_basis_iff_isPolyUnisolventOn B x hw

end GramPosDef

/-! ### 3. Backus–Gilbert KKT System, Constrained Energy Optimality, and Masked Weights -/

section WeightMatrixProps

variable {ι : Type*} [DecidableEq ι]

/-- Positive definiteness of `weightMatrix w` is equivalent to `∀ i, 0 < w i`. -/
theorem posDef_weightMatrix_iff [Finite ι] {w : ι → ℝ} :
    (weightMatrix w).PosDef ↔ ∀ i, 0 < w i := by
  cases nonempty_fintype ι; exact Matrix.posDef_diagonal_iff

/-- For strictly positive weights `0 < w i`, `(weightMatrix w)⁻¹ = weightMatrix (w⁻¹)`. -/
theorem inv_weightMatrix_of_pos [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    (weightMatrix w)⁻¹ = weightMatrix (fun i ↦ (w i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [weightMatrix_def, weightMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := ι) (α := ℝ) with i
  exact mul_inv_cancel₀ (hw i).ne'

/-- For `0 < w i`, `backusGilbertEnergy w Ψ = 1 / 2 * (Ψ ⬝ᵥ ((weightMatrix w)⁻¹ *ᵥ Ψ))`. -/
theorem backusGilbertEnergy_eq_quadForm [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (Ψ : ι → ℝ) : backusGilbertEnergy w Ψ = (1 / 2 : ℝ) * (Ψ ⬝ᵥ ((weightMatrix w)⁻¹ *ᵥ Ψ)) := by
  rw [backusGilbertEnergy_def, inv_weightMatrix_of_pos hw, weightMatrix_def]; congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end WeightMatrixProps

section MaskedGram

variable {α κ ι : Type*} [Fintype ι]

private lemma sum_subtype_eq_sum_of_notMem_eq_zero {s : Set ι} [Fintype s]
    (f : ι → ℝ) (hf : ∀ i, i ∉ s → f i = 0) : (∑ i : s, f i.val) = ∑ i : ι, f i := by
  classical
  let S : Finset ι := (Finset.univ : Finset s).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (∑ i : s, f i.val) = ∑ i ∈ S, f i :=
    (Finset.sum_map (Finset.univ : Finset s) ⟨Subtype.val, Subtype.val_injective⟩ f).symm
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ hf i fun his ↦ hiS ?_
  exact Finset.mem_map.mpr ⟨⟨i, his⟩, Finset.mem_univ _, rfl⟩

/-- Restricting to any subset `s : Set ι` containing all nonzero weights preserves `gramMatrix`. -/
theorem gramMatrix_subtype_eq_of_eq_zero (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ}
    {s : Set ι} [Fintype s] (hs : ∀ i, i ∉ s → w i = 0) :
    gramMatrix p (fun i : s ↦ x i.val) (fun i : s ↦ w i.val) = gramMatrix p x w := by
  ext j k; simp only [gramMatrix_apply]
  exact sum_subtype_eq_sum_of_notMem_eq_zero (fun i ↦ p j (x i) * p k (x i) * w i)
    fun i hi ↦ by rw [hs i hi, mul_zero]

/-- For `0 ≤ w i`, restricting to `{i : ι // 0 < w i}` preserves `gramMatrix`. -/
theorem gramMatrix_posSupport_eq (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    [Fintype {i : ι // 0 < w i}] :
    gramMatrix p (fun i : {i : ι // 0 < w i} ↦ x i.val) (fun i ↦ w i.val) = gramMatrix p x w :=
  gramMatrix_subtype_eq_of_eq_zero (s := {i : ι | 0 < w i}) p x fun i hi ↦
    le_antisymm (not_lt.mp hi) (hw i)

end MaskedGram

section BackusGilbert

variable {α κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Matrix-vector product representation `generatingVec = weightMatrix w *ᵥ factorVec`. -/
theorem generatingVec_eq_weightMatrix_mulVec [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec p x w X = weightMatrix w *ᵥ factorVec p x w X := by
  ext i; rw [generatingVec_apply, weightMatrix_def, Matrix.mulVec_diagonal]

/-- Explicit matrix representation `generatingVec p x w X = (W * Aᵀ * G⁻¹) *ᵥ P(X)`. -/
theorem generatingVec_eq_weightMatrix_mul_transpose_mul_inv_gramMatrix [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec p x w X =
      (weightMatrix w * (basisMatrix p x)ᵀ * (gramMatrix p x w)⁻¹) *ᵥ targetVec p X := by
  rw [generatingVec_eq_weightMatrix_mulVec, factorVec_def, multipliers_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact agreement between `MovingLeastSquares.generatingVec` and
`Matrix.weightedMinNormSol (weightMatrix w) (basisMatrix p x) (targetVec p X)`. -/
theorem generatingVec_eq_weightedMinNormSol [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec p x w X =
      Matrix.weightedMinNormSol (weightMatrix w) (basisMatrix p x) (targetVec p X) := by
  rw [generatingVec_eq_weightMatrix_mul_transpose_mul_inv_gramMatrix,
    Matrix.weightedMinNormSol_def, gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose]

/-- **Backus–Gilbert KKT stationarity equivalence.** When `0 < w i` and `IsUnit (gramMatrix p x w)`,
`(Ψ, lam)` solves `W⁻¹ *ᵥ Ψ - Aᵀ *ᵥ lam = 0` and `A *ᵥ Ψ = P(X)` iff
`Ψ = generatingVec p x w X` and `lam = multipliers p x w X`. -/
theorem kkt_backusGilbert_iff [DecidableEq ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (gramMatrix p x w)) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    ((weightMatrix w)⁻¹ *ᵥ Ψ - (basisMatrix p x)ᵀ *ᵥ lam = 0 ∧
        basisMatrix p x *ᵥ Ψ = targetVec p X) ↔
      Ψ = generatingVec p x w X ∧ lam = multipliers p x w X := by
  have hW : (weightMatrix w).PosDef := posDef_weightMatrix_iff.mpr hw
  have hCW : IsUnit (basisMatrix p x * weightMatrix w * (basisMatrix p x)ᵀ) := by
    rwa [← gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose]
  have hblock :
      ((weightMatrix w)⁻¹ *ᵥ Ψ - (basisMatrix p x)ᵀ *ᵥ lam = 0 ∧
          basisMatrix p x *ᵥ Ψ = targetVec p X) ↔
        Matrix.fromBlocks (weightMatrix w)⁻¹ (basisMatrix p x)ᵀ (basisMatrix p x)
            (0 : Matrix κ κ ℝ) *ᵥ Sum.elim Ψ (-lam) =
          Sum.elim (0 : ι → ℝ) (targetVec p X) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_neg,
      Matrix.zero_mulVec, ← sub_eq_add_neg]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> simp [congrFun h₁, congrFun h₂],
      fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
        funext fun j ↦ by simpa using congrFun h (Sum.inr j)⟩⟩
  rw [hblock, Matrix.kkt_mulVec_iff hW hCW 0 (targetVec p X) Ψ (-lam)]
  simp only [Matrix.mulVec_zero, add_zero, sub_zero, zero_sub, Matrix.mulVec_neg,
    ← gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose,
    ← generatingVec_eq_weightedMinNormSol, neg_eq_iff_eq_neg, neg_neg, multipliers_def]

/-- Unique solvability of the Backus–Gilbert KKT stationarity system when `0 < w i` and
`IsUnit (gramMatrix p x w)`. -/
theorem existsUnique_kkt_backusGilbert [DecidableEq ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (gramMatrix p x w)) (X : α) :
    ∃! z : (ι → ℝ) × (κ → ℝ),
      (weightMatrix w)⁻¹ *ᵥ z.1 - (basisMatrix p x)ᵀ *ᵥ z.2 = 0 ∧
        basisMatrix p x *ᵥ z.1 = targetVec p X := by
  refine ⟨(generatingVec p x w X, multipliers p x w X),
    (kkt_backusGilbert_iff hw hG X _ _).mpr ⟨rfl, rfl⟩, fun ⟨Ψ, lam⟩ hz ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (kkt_backusGilbert_iff hw hG X Ψ lam).mp hz; rfl

/-- **Pythagorean decomposition for Backus–Gilbert energy** over feasible `Ψ` (`A *ᵥ Ψ = P(X)`). -/
theorem backusGilbertEnergy_eq_add
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (gramMatrix p x w)) (X : α) {Ψ : ι → ℝ}
    (hΨ : basisMatrix p x *ᵥ Ψ = targetVec p X) :
    backusGilbertEnergy w Ψ =
      backusGilbertEnergy w (generatingVec p x w X) +
        backusGilbertEnergy w (Ψ - generatingVec p x w X) := by
  classical
  have hW : (weightMatrix w).PosDef := posDef_weightMatrix_iff.mpr hw
  have hCW : IsUnit (basisMatrix p x * weightMatrix w * (basisMatrix p x)ᵀ) := by
    rwa [← gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose]
  have hpinv : Matrix.weightedMinNormSolPinv (weightMatrix w) (basisMatrix p x) (targetVec p X) =
      generatingVec p x w X := by
    rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW,
      generatingVec_eq_weightedMinNormSol]
  have hpyth := Matrix.weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add hW ⟨Ψ, hΨ⟩ hΨ
  dsimp only at hpyth; rw [hpinv] at hpyth
  rw [backusGilbertEnergy_eq_quadForm hw Ψ,
    backusGilbertEnergy_eq_quadForm hw (generatingVec p x w X),
    backusGilbertEnergy_eq_quadForm hw (Ψ - generatingVec p x w X), hpyth, mul_add]

/-- **Zero-weight masking.** At any node `i` with `w i = 0`, `generatingVec p x w X i = 0`. -/
theorem generatingVec_eq_zero_of_weight_eq_zero
    (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} {i : ι} (hw0 : w i = 0) (X : α) :
    generatingVec p x w X i = 0 := by rw [generatingVec_apply, hw0, zero_mul]

/-- **Discrete moment satisfaction.** Whenever `gramMatrix p x w` is invertible (allowing
arbitrary masked weights `w`), `basisMatrix p x *ᵥ generatingVec p x w X = targetVec p X`. -/
theorem basisMatrix_mulVec_generatingVec
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (gramMatrix p x w)) (X : α) :
    basisMatrix p x *ᵥ generatingVec p x w X = targetVec p X := by
  classical
  have hCW : IsUnit (basisMatrix p x * weightMatrix w * (basisMatrix p x)ᵀ) := by
    rwa [← gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose]
  rw [generatingVec_eq_weightedMinNormSol]
  exact Matrix.mulVec_weightedMinNormSol hCW (targetVec p X)

/-- **Constrained variational optimality (`IsLeast`) of `generatingVec`** for `0 < w i` and
invertible `gramMatrix p x w`. -/
theorem isLeast_backusGilbertEnergy
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (gramMatrix p x w)) (X : α) :
    IsLeast ((backusGilbertEnergy w) '' {Ψ : ι → ℝ | basisMatrix p x *ᵥ Ψ = targetVec p X})
      (backusGilbertEnergy w (generatingVec p x w X)) := by
  refine ⟨⟨generatingVec p x w X, basisMatrix_mulVec_generatingVec hG X, rfl⟩, ?_⟩
  rintro _ ⟨Ψ, hΨ, rfl⟩
  rw [backusGilbertEnergy_eq_add hw hG X hΨ, backusGilbertEnergy_def]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hw i).le))

/-- **Uniqueness of the Backus–Gilbert minimizer** among feasible `Ψ` (`A *ᵥ Ψ = P(X)`). -/
theorem eq_generatingVec_iff_backusGilbertEnergy_eq
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (gramMatrix p x w)) (X : α) {Ψ : ι → ℝ}
    (hΨ : basisMatrix p x *ᵥ Ψ = targetVec p X) :
    backusGilbertEnergy w Ψ = backusGilbertEnergy w (generatingVec p x w X) ↔
      Ψ = generatingVec p x w X := by
  classical
  have hW : (weightMatrix w).PosDef := posDef_weightMatrix_iff.mpr hw
  have hCW : IsUnit (basisMatrix p x * weightMatrix w * (basisMatrix p x)ᵀ) := by
    rwa [← gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose]
  have hpinv : Matrix.weightedMinNormSolPinv (weightMatrix w) (basisMatrix p x) (targetVec p X) =
      generatingVec p x w X := by
    rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW,
      generatingVec_eq_weightedMinNormSol]
  rw [backusGilbertEnergy_eq_quadForm hw Ψ,
    backusGilbertEnergy_eq_quadForm hw (generatingVec p x w X),
    mul_right_inj' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hiff := Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW ⟨Ψ, hΨ⟩ hΨ
  dsimp only at hiff; rwa [hpinv] at hiff

/-- Restricting `generatingVec p x w X` to any subset `s : Set ι` containing all nonzero weights
recovers the generating vector computed on `s`. -/
theorem generatingVec_subtype_eq_of_eq_zero
    (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} {s : Set ι} [Fintype s]
    (hs : ∀ i, i ∉ s → w i = 0) (X : α) :
    (fun i : s ↦ generatingVec p x w X i.val) =
      generatingVec p (fun i : s ↦ x i.val) (fun i : s ↦ w i.val) X := by
  ext i
  simp only [generatingVec_apply, factorVec_apply, multipliers_def,
    gramMatrix_subtype_eq_of_eq_zero p x hs]

/-- Restricting to any subset `s : Set ι` containing all nonzero weights preserves `quasiInterp`. -/
theorem quasiInterp_subtype_eq_of_eq_zero
    (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} {s : Set ι} [Fintype s]
    (hs : ∀ i, i ∉ s → w i = 0) (g : α → ℝ) (X : α) :
    quasiInterp p (fun i : s ↦ x i.val) (fun i : s ↦ w i.val) g X = quasiInterp p x w g X := by
  rw [quasiInterp_def, ← generatingVec_subtype_eq_of_eq_zero p x hs X, quasiInterp_def]
  exact sum_subtype_eq_sum_of_notMem_eq_zero (fun i ↦ g (x i) * generatingVec p x w X i)
    fun i hi ↦ by rw [generatingVec_eq_zero_of_weight_eq_zero p x (hs i hi) X, mul_zero]

/-- **Positive-support restriction of `generatingVec`** to `{i : ι // 0 < w i}` for `0 ≤ w i`. -/
theorem generatingVec_posSupport_eq
    (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    [Fintype {i : ι // 0 < w i}] (X : α) :
    (fun i : {i : ι // 0 < w i} ↦ generatingVec p x w X i.val) =
      generatingVec p (fun i : {i : ι // 0 < w i} ↦ x i.val) (fun i ↦ w i.val) X :=
  generatingVec_subtype_eq_of_eq_zero (s := {i : ι | 0 < w i}) p x
    (fun i hi ↦ le_antisymm (not_lt.mp hi) (hw i)) X

/-- For `0 ≤ w i`, `quasiInterp` agrees with the quasi-interpolant on `{i : ι // 0 < w i}`. -/
theorem quasiInterp_posSupport_eq
    (p : κ → α → ℝ) (x : ι → α) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    [Fintype {i : ι // 0 < w i}] (g : α → ℝ) (X : α) :
    quasiInterp p (fun i : {i : ι // 0 < w i} ↦ x i.val) (fun i ↦ w i.val) g X =
      quasiInterp p x w g X :=
  quasiInterp_subtype_eq_of_eq_zero (s := {i : ι | 0 < w i}) p x
    (fun i hi ↦ le_antisymm (not_lt.mp hi) (hw i)) g X

end BackusGilbert

/-! ### 4. Standard MLS Normal Equations and Equivalence with Backus–Gilbert MLS -/

section StandardEquiv

variable {α κ ι : Type*} [Fintype ι] [Fintype κ]

/-- **Normal-equation Pythagorean decomposition** of `stdError p x w g c` around any normal-equation
solution `cStar`. -/
theorem stdError_eq_add_of_normalEq {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} {g : α → ℝ}
    {cStar : κ → ℝ}
    (hc : gramMatrix p x w *ᵥ cStar = basisMatrix p x *ᵥ fun i ↦ w i * g (x i)) (c : κ → ℝ) :
    stdError p x w g c =
      stdError p x w g cStar + (c - cStar) ⬝ᵥ (gramMatrix p x w *ᵥ (c - cStar)) := by
  let δ : κ → ℝ := c - cStar
  let r : ι → ℝ := fun i ↦ ∑ j, p j (x i) * cStar j - g (x i)
  have hrc : ∀ i, ∑ j, p j (x i) * c j - g (x i) = r i + ∑ j, δ j * p j (x i) := fun i ↦ by
    have hsum : ∑ j, p j (x i) * c j = ∑ j, p j (x i) * cStar j + ∑ j, δ j * p j (x i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [δ]; ring
    dsimp [r]; linarith
  have hcross_j : ∀ j, ∑ i, w i * p j (x i) * r i = 0 := fun j ↦ by
    have hj := congrFun hc j; rw [gramMatrix_mulVec_apply_eq_sum] at hj
    simp only [Matrix.mulVec, dotProduct, basisMatrix_apply] at hj
    have hexp : ∑ i, w i * p j (x i) * r i =
        (∑ i, p j (x i) * w i * ∑ k, p k (x i) * cStar k) -
          ∑ i, p j (x i) * (w i * g (x i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [r]; ring
    rw [hexp, hj, sub_self]
  have hcross : ∑ i, 2 * w i * r i * (∑ j, δ j * p j (x i)) = 0 := by
    calc ∑ i, 2 * w i * r i * (∑ j, δ j * p j (x i))
        = ∑ i, ∑ j, 2 * δ j * (w i * p j (x i) * r i) := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j, 2 * δ j * ∑ i, w i * p j (x i) * r i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hcross_j j, mul_zero]
  rw [stdError_def, stdError_def, dotProduct_gramMatrix_mulVec_self]
  calc ∑ i, w i * (∑ j, p j (x i) * c j - g (x i)) ^ 2
      = ∑ i, (w i * (r i) ^ 2 + 2 * w i * r i * (∑ j, δ j * p j (x i)) +
          w i * (∑ j, δ j * p j (x i)) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrc i]; ring
    _ = (∑ i, w i * (r i) ^ 2) + ∑ i, w i * (∑ j, δ j * p j (x i)) ^ 2 := by
          simp only [Finset.sum_add_distrib, hcross, add_zero]

/-- When `gramMatrix p x w` is invertible, `c` solves `G *ᵥ c = A *ᵥ (w * (g ∘ x))` iff
`c = stdCoeff p x w g`. -/
theorem gramMatrix_mulVec_eq_iff_eq_stdCoeff [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (gramMatrix p x w))
    (g : α → ℝ) (c : κ → ℝ) :
    gramMatrix p x w *ᵥ c = basisMatrix p x *ᵥ (fun i ↦ w i * g (x i)) ↔
      c = stdCoeff p x w g := by
  have hdet : IsUnit (gramMatrix p x w).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  exact ⟨fun h ↦ by rw [stdCoeff_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec], fun h ↦ by rw [h, stdCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

/-- **Global minimization (`IsLeast`) of `stdError`** for `0 ≤ w i` and invertible `gramMatrix`. -/
theorem isLeast_stdError [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hG : IsUnit (gramMatrix p x w)) (g : α → ℝ) :
    IsLeast (Set.range (stdError p x w g)) (stdError p x w g (stdCoeff p x w g)) := by
  have hnorm := (gramMatrix_mulVec_eq_iff_eq_stdCoeff hG g _).mpr rfl
  refine ⟨⟨stdCoeff p x w g, rfl⟩, ?_⟩; rintro _ ⟨c, rfl⟩
  rw [stdError_eq_add_of_normalEq hnorm c, dotProduct_gramMatrix_mulVec_self]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))

/-- **Uniqueness of the standard MLS minimizer** for `0 ≤ w i` and invertible `gramMatrix`. -/
theorem eq_stdCoeff_iff_stdError_eq [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hG : IsUnit (gramMatrix p x w)) (g : α → ℝ) (c : κ → ℝ) :
    stdError p x w g c = stdError p x w g (stdCoeff p x w g) ↔ c = stdCoeff p x w g := by
  have hpos : (gramMatrix p x w).PosDef := (posDef_gramMatrix_iff_isUnit p x hw).mpr hG
  have hnorm := (gramMatrix_mulVec_eq_iff_eq_stdCoeff hG g _).mpr rfl
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := stdError_eq_add_of_normalEq hnorm c; rw [heq] at hdecomp
  have hzero : (c - stdCoeff p x w g) ⬝ᵥ (gramMatrix p x w *ᵥ (c - stdCoeff p x w g)) = 0 := by
    linarith
  by_contra hne
  exact (show 0 < (c - stdCoeff p x w g) ⬝ᵥ (gramMatrix p x w *ᵥ (c - stdCoeff p x w g)) by
    simpa using hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne' hzero

/-- **Exact algebraic equivalence between standard MLS and Backus–Gilbert MLS.** -/
theorem sum_stdCoeff_mul_eq_quasiInterp [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    (∑ j, stdCoeff p x w g j * p j X) = quasiInterp p x w g X := by
  have hGinv_symm : (gramMatrix p x w)⁻¹ᵀ = (gramMatrix p x w)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_gramMatrix p x w).eq]
  change stdCoeff p x w g ⬝ᵥ targetVec p X = quasiInterp p x w g X
  rw [dotProduct_comm, stdCoeff_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hGinv_symm, ← multipliers_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← factorVec_def, dotProduct, quasiInterp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [generatingVec_apply]; ring

end StandardEquiv

/-! ### 5. Basis-Change Invariance, Reproduction, and Weight-Reproducing Fixed Point -/

section BasisChangeMatrices

variable {α κ ι : Type*} [Fintype κ]

/-- Transformation of `basisMatrix` under `p' j y = ∑ k, M j k * p k y`. -/
theorem basisMatrix_basisChange (M : Matrix κ κ ℝ) (p : κ → α → ℝ) (x : ι → α) :
    basisMatrix (fun j y ↦ ∑ k, M j k * p k y) x = M * basisMatrix p x := by
  ext j i; simp [basisMatrix_apply, Matrix.mul_apply]

/-- Transformation of `targetVec` under `p' j y = ∑ k, M j k * p k y`. -/
theorem targetVec_basisChange (M : Matrix κ κ ℝ) (p : κ → α → ℝ) (X : α) :
    targetVec (fun j y ↦ ∑ k, M j k * p k y) X = M *ᵥ targetVec p X := by
  ext j; simp [targetVec_apply, Matrix.mulVec, dotProduct]

end BasisChangeMatrices

section GramBasisChange

variable {α κ ι : Type*} [Fintype ι] [Fintype κ]

/-- Congruence transformation of `gramMatrix` under `p' j y = ∑ k, M j k * p k y`. -/
theorem gramMatrix_basisChange (M : Matrix κ κ ℝ) (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    gramMatrix (fun j y ↦ ∑ k, M j k * p k y) x w = M * gramMatrix p x w * Mᵀ := by
  classical
  rw [gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose,
    gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose,
    basisMatrix_basisChange, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma exists_coeff_of_mem_span_range {p : κ → α → ℝ} {q : α → ℝ}
    (hq : q ∈ Submodule.span ℝ (Set.range p)) : ∃ c : κ → ℝ, q = ∑ j, c j • p j := by
  classical
  induction hq using Submodule.span_induction with
  | mem _ hu => obtain ⟨j₀, rfl⟩ := hu; exact ⟨Pi.single j₀ 1, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨c₁, rfl⟩ := hu; obtain ⟨c₂, rfl⟩ := hv
    exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ hu =>
    obtain ⟨c, rfl⟩ := hu; exact ⟨a • c, by simp [mul_smul, Finset.smul_sum]⟩

end GramBasisChange

section InvarianceAndReproduction

variable {α κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Invertibility of `gramMatrix` is invariant under invertible basis changes `IsUnit M`. -/
theorem isUnit_gramMatrix_basisChange {M : Matrix κ κ ℝ} (hM : IsUnit M)
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    IsUnit (gramMatrix (fun j y ↦ ∑ k, M j k * p k y) x w) ↔ IsUnit (gramMatrix p x w) := by
  rw [gramMatrix_basisChange, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [hdetM.mul_right_iff, hdetM.mul_left_iff]

private lemma inv_mul_gram_mul_transpose {M : Matrix κ κ ℝ} (hM : IsUnit M) (G : Matrix κ κ ℝ) :
    (M * G * Mᵀ)⁻¹ = (Mᵀ)⁻¹ * G⁻¹ * M⁻¹ := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hdetMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  by_cases hG : IsUnit G
  · have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG
    refine Matrix.inv_eq_right_inv ?_
    calc (M * G * Mᵀ) * ((Mᵀ)⁻¹ * G⁻¹ * M⁻¹)
        = M * G * (Mᵀ * (Mᵀ)⁻¹) * G⁻¹ * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M * (G * G⁻¹) * M⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdetMt, Matrix.mul_one, Matrix.mul_assoc M G G⁻¹]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hdetG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetM]
  · have hdetG0 : G.det = 0 := by
      by_contra hne
      exact hG ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hne))
    have hGinv0 : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit G (by simp [hdetG0])
    have hMGM0 : (M * G * Mᵀ)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [Matrix.det_mul, hdetG0])
    rw [hMGM0, hGinv0, Matrix.mul_zero, Matrix.zero_mul]

/-- Contragredient transformation of `multipliers` under an invertible basis change `IsUnit M`. -/
theorem multipliers_basisChange {M : Matrix κ κ ℝ} (hM : IsUnit M)
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    multipliers (fun j y ↦ ∑ k, M j k * p k y) x w X = (Mᵀ)⁻¹ *ᵥ multipliers p x w X := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [multipliers_def, gramMatrix_basisChange, targetVec_basisChange,
    inv_mul_gram_mul_transpose hM, Matrix.mulVec_mulVec,
    show (Mᵀ)⁻¹ * (gramMatrix p x w)⁻¹ * M⁻¹ * M =
        (Mᵀ)⁻¹ * (gramMatrix p x w)⁻¹ * (M⁻¹ * M) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hdetM, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← multipliers_def]

/-- **Basis-change invariance of `factorVec`** under any invertible matrix `M`. -/
theorem factorVec_basisChange {M : Matrix κ κ ℝ} (hM : IsUnit M)
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    factorVec (fun j y ↦ ∑ k, M j k * p k y) x w X = factorVec p x w X := by
  have hdetMt : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [factorVec_def, basisMatrix_basisChange, multipliers_basisChange hM, Matrix.transpose_mul,
    Matrix.mulVec_mulVec,
    show (basisMatrix p x)ᵀ * Mᵀ * (Mᵀ)⁻¹ = (basisMatrix p x)ᵀ * (Mᵀ * (Mᵀ)⁻¹) by
      simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hdetMt, Matrix.mul_one, factorVec_def]

/-- **Basis-change invariance of `generatingVec`** under any invertible matrix `M`. -/
theorem generatingVec_basisChange {M : Matrix κ κ ℝ} (hM : IsUnit M)
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    generatingVec (fun j y ↦ ∑ k, M j k * p k y) x w X = generatingVec p x w X := by
  ext i; rw [generatingVec_apply, factorVec_basisChange hM, generatingVec_apply]

/-- **Basis-change invariance of `quasiInterp`** under any invertible matrix `M`. -/
theorem quasiInterp_basisChange {M : Matrix κ κ ℝ} (hM : IsUnit M)
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    quasiInterp (fun j y ↦ ∑ k, M j k * p k y) x w g X = quasiInterp p x w g X := by
  simp only [quasiInterp_def, generatingVec_basisChange hM]

/-- **Exact reproduction on `Submodule.span ℝ (Set.range p)`** when `IsUnit (gramMatrix p x w)`. -/
theorem quasiInterp_eq_self_of_mem_span
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (gramMatrix p x w))
    {q : α → ℝ} (hq : q ∈ Submodule.span ℝ (Set.range p)) (X : α) :
    quasiInterp p x w q X = q X := by
  induction hq using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨j, rfl⟩ := hu
    simpa [quasiInterp_def, Matrix.mulVec, dotProduct, basisMatrix_apply, targetVec_apply] using
      congrFun (basisMatrix_mulVec_generatingVec hG X) j
  | zero => simp
  | add _ _ _ _ hu hv => simp [hu, hv]
  | smul _ _ _ hu => simp [hu]

/-- **Partition of unity.** If `1 ∈ Submodule.span ℝ (Set.range p)` and `gramMatrix p x w` is
invertible, then `∑ i, generatingVec p x w X i = 1`. -/
theorem sum_generatingVec_eq_one
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (gramMatrix p x w))
    (h1 : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p)) (X : α) :
    ∑ i, generatingVec p x w X i = 1 := by
  simpa [quasiInterp_def] using quasiInterp_eq_self_of_mem_span hG h1 X

/-- **Exact multivariate polynomial reproduction** on `RadialBasis.euclideanPolySubspace d deg`. -/
theorem quasiInterp_eq_self_of_mem_euclideanPolySubspace {d deg : ℕ}
    {p : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    (hspan : RadialBasis.euclideanPolySubspace d deg ≤ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (gramMatrix p x w)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ RadialBasis.euclideanPolySubspace d deg) (X : EuclideanSpace ℝ (Fin d)) :
    quasiInterp p x w q X = q X :=
  quasiInterp_eq_self_of_mem_span hG (hspan hq) X

/-- **Weight-reproducing fixed-point lemma.** If `IsUnit (gramMatrix p x w)`, `Aᵀ *ᵥ e = 1`, and
`A *ᵥ w = P(X)`, then `multipliers = e`, `factorVec = 1` everywhere (even at zero-weight nodes),
and `generatingVec = w`. -/
theorem fixedPoint_of_transpose_basisMatrix_mulVec_eq_one
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} {X : α} {e : κ → ℝ}
    (hG : IsUnit (gramMatrix p x w)) (he : (basisMatrix p x)ᵀ *ᵥ e = fun _ ↦ 1)
    (hw : basisMatrix p x *ᵥ w = targetVec p X) :
    multipliers p x w X = e ∧ factorVec p x w X = (fun _ ↦ 1) ∧ generatingVec p x w X = w := by
  have hGe : gramMatrix p x w *ᵥ e = targetVec p X := by
    rw [← hw]; ext j
    have he_i : ∀ i, ∑ k, p k (x i) * e k = 1 := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, basisMatrix_apply] using congrFun he i
    rw [gramMatrix_mulVec_apply_eq_sum]; simp [he_i, Matrix.mulVec, dotProduct, basisMatrix_apply]
  have hdet : IsUnit (gramMatrix p x w).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hmult : multipliers p x w X = e := by
    rw [multipliers_def, ← hGe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hfac : factorVec p x w X = fun _ ↦ 1 := by rw [factorVec_def, hmult, he]
  exact ⟨hmult, hfac, funext fun i ↦ by rw [generatingVec_apply, hfac, mul_one]⟩

/-- **Weight-reproducing fixed-point theorem (`1 ∈ span(range p)` form).** -/
theorem fixedPoint_of_one_mem_span
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} {X : α}
    (h1 : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (gramMatrix p x w)) (hw : basisMatrix p x *ᵥ w = targetVec p X) :
    (∃ e : κ → ℝ, (basisMatrix p x)ᵀ *ᵥ e = (fun _ ↦ 1) ∧ e ⬝ᵥ targetVec p X = 1 ∧
        multipliers p x w X = e) ∧
      factorVec p x w X = (fun _ ↦ 1) ∧ generatingVec p x w X = w ∧ ∑ i, w i = 1 := by
  obtain ⟨e, he_fun⟩ := exists_coeff_of_mem_span_range h1
  have he_A : (basisMatrix p x)ᵀ *ᵥ e = fun _ ↦ 1 := by
    ext i; have hi := (congrFun he_fun (x i)).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisMatrix_apply,
      mul_comm] using hi
  have he_P : e ⬝ᵥ targetVec p X = 1 := by
    have hX := (congrFun he_fun X).symm
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, targetVec_apply] using hX
  obtain ⟨hmult, hfac, hgen⟩ := fixedPoint_of_transpose_basisMatrix_mulVec_eq_one hG he_A hw
  exact ⟨⟨e, he_A, he_P, hmult⟩, hfac, hgen, hgen ▸ sum_generatingVec_eq_one hG h1 X⟩

/-- **Exact range characterization of weight reproduction** for strictly positive weights. -/
theorem generatingVec_eq_self_iff_one_mem_range_transpose
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} {X : α}
    (hw_pos : ∀ i, 0 < w i) (hG : IsUnit (gramMatrix p x w))
    (hw_rep : basisMatrix p x *ᵥ w = targetVec p X) :
    generatingVec p x w X = w ↔ ∃ e : κ → ℝ, (basisMatrix p x)ᵀ *ᵥ e = fun _ ↦ 1 := by
  refine ⟨fun hgen ↦ ⟨multipliers p x w X, ?_⟩, fun ⟨e, he⟩ ↦
    (fixedPoint_of_transpose_basisMatrix_mulVec_eq_one hG he hw_rep).2.2⟩
  rw [← factorVec_def]; ext i
  have hi := congrFun hgen i; rw [generatingVec_apply] at hi
  exact mul_left_cancel₀ (hw_pos i).ne' (hi.trans (mul_one (w i)).symm)

end InvarianceAndReproduction

/-! ### 6. Lebesgue Quasi-Optimality and Multivariate Taylor Error Bounds -/

section LebesgueAndTaylor

variable {α κ ι : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `lebesgueConst p x w X` is always nonnegative. -/
theorem lebesgueConst_nonneg (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    0 ≤ lebesgueConst p x w X := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Whenever `IsUnit (gramMatrix p x w)` and `1 ∈ Submodule.span ℝ (Set.range p)`,
`1 ≤ lebesgueConst p x w X`. -/
theorem one_le_lebesgueConst {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ}
    (hG : IsUnit (gramMatrix p x w))
    (h1 : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p)) (X : α) :
    1 ≤ lebesgueConst p x w X := by
  calc (1 : ℝ)
      = |∑ i, generatingVec p x w X i| := by rw [sum_generatingVec_eq_one hG h1 X, abs_one]
    _ ≤ ∑ i, |generatingVec p x w X i| := Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueConst p x w X := rfl

/-- If `IsUnit (gramMatrix p x w)`, `1 ∈ Submodule.span ℝ (Set.range p)`, and `0 ≤ Ψ_i(X)` for all
`i`, then `lebesgueConst p x w X = 1`. -/
theorem lebesgueConst_eq_one_of_nonneg {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ}
    (hG : IsUnit (gramMatrix p x w))
    (h1 : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range p)) {X : α}
    (hnonneg : ∀ i, 0 ≤ generatingVec p x w X i) :
    lebesgueConst p x w X = 1 := by
  rw [lebesgueConst_def]
  exact (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnonneg i)).trans
    (sum_generatingVec_eq_one hG h1 X)

/-- **Lebesgue quasi-optimality (active-node bound form).** -/
theorem abs_quasiInterp_sub_le_of_mem_span {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ}
    (hG : IsUnit (gramMatrix p x w)) {q : α → ℝ} (hq : q ∈ Submodule.span ℝ (Set.range p))
    (g : α → ℝ) (X : α) {M : ℝ} (hnode : ∀ i, w i ≠ 0 → |g (x i) - q (x i)| ≤ M) :
    |quasiInterp p x w g X - g X| ≤ |q X - g X| + lebesgueConst p x w X * M := by
  have hsplit : quasiInterp p x w g X - g X = (q X - g X) + quasiInterp p x w (g - q) X := by
    rw [quasiInterp_sub, quasiInterp_eq_self_of_mem_span hG hq X]; ring
  have hrem : |quasiInterp p x w (g - q) X| ≤ lebesgueConst p x w X * M := by
    rw [quasiInterp_def, lebesgueConst_def, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [Pi.sub_apply, abs_mul]
    by_cases hwi : w i = 0
    · rw [generatingVec_eq_zero_of_weight_eq_zero p x hwi X, abs_zero, mul_zero, zero_mul]
    · rw [mul_comm |generatingVec p x w X i| M]
      exact mul_le_mul_of_nonneg_right (hnode i hwi) (abs_nonneg _)
  exact (hsplit ▸ abs_add_le (q X - g X) (quasiInterp p x w (g - q) X)).trans
    (add_le_add le_rfl hrem)

/-- **Lebesgue quasi-optimality (`Finset.sup'` nodal-maximum form)** on a nonempty node set `ι`. -/
theorem abs_quasiInterp_sub_le_sup'_of_mem_span [Nonempty ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (gramMatrix p x w))
    {q : α → ℝ} (hq : q ∈ Submodule.span ℝ (Set.range p)) (g : α → ℝ) (X : α) :
    |quasiInterp p x w g X - g X| ≤
      |q X - g X| +
        lebesgueConst p x w X *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g (x i) - q (x i)|) :=
  abs_quasiInterp_sub_le_of_mem_span hG hq g X fun i _ ↦
    Finset.le_sup' (fun j ↦ |g (x j) - q (x j)|) (Finset.mem_univ i)

/-- **Multivariate $O(R^{\mathrm{deg}+1})$ Taylor error estimate on a closed ball.** -/
theorem abs_quasiInterp_sub_le_taylor_closedBall {d deg : ℕ}
    {p : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    (hspan : RadialBasis.euclideanPolySubspace d deg ≤ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (gramMatrix p x w)) {X : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ i, w i ≠ 0 → ‖x i - X‖ ≤ R)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : Metric.closedBall X R ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ (deg + 1) g U) :
    |quasiInterp p x w g X - g X| ≤
      lebesgueConst p x w X *
        (((d : ℝ) ^ (deg + 1) * R ^ (deg + 1) / ((deg + 1).factorial : ℝ)) *
          Shepard.derivSeminorm (deg + 1) (Metric.ball X R) g) := by
  have hle := abs_quasiInterp_sub_le_of_mem_span hG
    (hspan (Shepard.taylorPoly_mem_euclideanPolySubspace deg X g)) g X fun i hwi ↦
    Shepard.abs_sub_taylorPoly_le_closedBall hR hU hsub hg
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hsupp i hwi))
  simpa only [Shepard.taylorPoly_self, sub_self, abs_zero, zero_add] using hle

/-- **Multivariate $O(R^{\mathrm{deg}+1})$ Taylor error estimate on an open ball.** -/
theorem abs_quasiInterp_sub_le_taylor_ball {d deg : ℕ}
    {p : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    (hspan : RadialBasis.euclideanPolySubspace d deg ≤ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (gramMatrix p x w)) {X : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hsupp : ∀ i, w i ≠ 0 → ‖x i - X‖ < R)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : Metric.ball X R ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ (deg + 1) g U)
    (hbdd : ∀ u : Fin (deg + 1) → Fin d, BddAbove
      ((fun y ↦ |iteratedFDeriv ℝ (deg + 1) g y (fun r ↦ EuclideanSpace.single (u r) 1)|) ''
        Metric.ball X R)) :
    |quasiInterp p x w g X - g X| ≤
      lebesgueConst p x w X *
        (((d : ℝ) ^ (deg + 1) * R ^ (deg + 1) / ((deg + 1).factorial : ℝ)) *
          Shepard.derivSeminorm (deg + 1) (Metric.ball X R) g) := by
  have hle := abs_quasiInterp_sub_le_of_mem_span hG
    (hspan (Shepard.taylorPoly_mem_euclideanPolySubspace deg X g)) g X fun i hwi ↦
    Shepard.abs_sub_taylorPoly_le_ball hU hsub hg hbdd
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hsupp i hwi))
  simpa only [Shepard.taylorPoly_self, sub_self, abs_zero, zero_add] using hle

end LebesgueAndTaylor

/-! ### 7. Concrete `Fin 2` and `Fin 3` Positive, Masked, and Sharpness Witnesses -/

section Witnesses

/-- **Sharpness counterexample when `1 ∉ span(range p)`.** For `p 0 y = y` on `ℝ`, nodes
`x = ![1, 2]`, strictly positive weights `w = ![1, 1]`, and `X = 3`, `(gramMatrix p x w).PosDef`
and `basisMatrix p x *ᵥ w = targetVec p X` hold, yet `1 ∉ Submodule.span ℝ (Set.range p)`,
`generatingVec p x w X = ![3 / 5, 6 / 5] ≠ w`, and `factorVec p x w X ≠ fun _ ↦ 1`. -/
theorem generatingVec_ne_self_of_one_notMem_span_witness :
    let p : Fin 1 → ℝ → ℝ := fun _ y ↦ y
    let x : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![1, 1]
    let X : ℝ := 3
    (∀ i, 0 < w i) ∧ (gramMatrix p x w).PosDef ∧ IsUnit (gramMatrix p x w) ∧
      (fun _ : ℝ ↦ (1 : ℝ)) ∉ Submodule.span ℝ (Set.range p) ∧
      basisMatrix p x *ᵥ w = targetVec p X ∧ generatingVec p x w X = ![3 / 5, 6 / 5] ∧
      generatingVec p x w X ≠ w ∧ factorVec p x w X ≠ fun _ ↦ 1 := by
  intro p x w X
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hG_eq : gramMatrix p x w = Matrix.of ![![(5 : ℝ)]] := by
    ext j k; fin_cases j; fin_cases k
    simp [gramMatrix_apply, p, x, w, Fin.sum_univ_two]; norm_num
  have hG_unit : IsUnit (gramMatrix p x w) := by
    rw [Matrix.isUnit_iff_isUnit_det, hG_eq]; simp
  have hG_pos : (gramMatrix p x w).PosDef :=
    (posDef_gramMatrix_iff_isUnit p x fun i ↦ (hw_pos i).le).mpr hG_unit
  have hnot_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∉ Submodule.span ℝ (Set.range p) := by
    intro hmem; obtain ⟨c, hc⟩ := exists_coeff_of_mem_span_range hmem
    have h0 := congrFun hc 0; simp [p] at h0
  have hw_rep : basisMatrix p x *ᵥ w = targetVec p X := by
    ext j; fin_cases j
    simp [basisMatrix_apply, targetVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      p, x, w, X]; norm_num
  have hG_inv : (gramMatrix p x w)⁻¹ = Matrix.of ![![(1 / 5 : ℝ)]] := by
    rw [hG_eq]; refine Matrix.inv_eq_right_inv ?_
    ext j k; fin_cases j; fin_cases k; simp [Matrix.mul_apply]
  have hgen_eq : generatingVec p x w X = ![3 / 5, 6 / 5] := by
    ext i; fin_cases i <;>
      simp [generatingVec_apply, factorVec_apply, multipliers_def, hG_inv, Matrix.mulVec,
        dotProduct, targetVec_apply, p, x, w, X] <;> norm_num
  have hgen_ne : generatingVec p x w X ≠ w := by
    rw [hgen_eq]; intro h; have h0 := congrFun h 0; norm_num [w] at h0
  exact ⟨hw_pos, hG_pos, hG_unit, hnot_mem, hw_rep, hgen_eq, hgen_ne,
    fun h ↦ hgen_ne (funext fun i ↦ by rw [generatingVec_apply, h, mul_one])⟩

/-- **Masked one-sided affine MLS witness on `EuclideanSpace ℝ (Fin 1)`.** With `X = 0`,
`p = centeredLinearBasis 1 0`, nodes `x = ![-1, 1, 2]`, and masked nonnegative weights
`w = ![0, 1, 1]`, `(gramMatrix p x w).PosDef` holds with `G = ![![2, 3], ![3, 5]]`,
`generatingVec p x w 0 = ![0, 2, -1]`, and `lebesgueConst = 3 > 1`. -/
theorem masked_oneSided_fin_three_witness :
    let X : EuclideanSpace ℝ (Fin 1) := 0
    let p := centeredLinearBasis 1 X
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]
    let w : Fin 3 → ℝ := ![0, 1, 1]
    (∀ i, 0 ≤ w i) ∧ w 0 = 0 ∧ gramMatrix p x w = Matrix.of ![![2, 3], ![3, 5]] ∧
      (gramMatrix p x w).PosDef ∧ multipliers p x w X = ![5, -3] ∧
      factorVec p x w X = ![8, 2, -1] ∧ generatingVec p x w X = ![0, 2, -1] ∧
      generatingVec p x w X 2 < 0 ∧ basisMatrix p x *ᵥ generatingVec p x w X = targetVec p X ∧
      lebesgueConst p x w X = 3 := by
  intro X p x w
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hG : gramMatrix p x w = Matrix.of ![![(2 : ℝ), 3], ![3, 5]] := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [gramMatrix_apply, p, X, x, w, Fin.sum_univ_three] <;> norm_num
  have hG_inv : (gramMatrix p x w)⁻¹ = Matrix.of ![![(5 : ℝ), -3], ![-3, 2]] := by
    rw [hG]; refine Matrix.inv_eq_right_inv ?_
    ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hG_unit : IsUnit (gramMatrix p x w) := by
    rw [Matrix.isUnit_iff_isUnit_det, hG, Matrix.det_fin_two]; norm_num
  have hG_pos : (gramMatrix p x w).PosDef := (posDef_gramMatrix_iff_isUnit p x hw).mpr hG_unit
  have hmult : multipliers p x w X = ![5, -3] := by
    ext j; fin_cases j <;>
      simp [multipliers_def, hG_inv, p, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfac : factorVec p x w X = ![8, 2, -1] := by
    ext i; fin_cases i <;>
      simp [factorVec_apply, hmult, p, X, x, Fin.sum_univ_two] <;> norm_num
  have hgen : generatingVec p x w X = ![0, 2, -1] := by
    ext i; rw [generatingVec_apply, hfac]; fin_cases i <;> norm_num [w]
  have hleb : lebesgueConst p x w X = 3 := by
    rw [lebesgueConst_def, hgen, Fin.sum_univ_three]; norm_num
  exact ⟨hw, rfl, hG, hG_pos, hmult, hfac, hgen, by rw [hgen]; norm_num,
    basisMatrix_mulVec_generatingVec hG_unit X, hleb⟩

/-- **Zero-weight fixed-point witness on `EuclideanSpace ℝ (Fin 1)`.** For `x = ![-1, 0, 1]` and
`w = ![1 / 2, 0, 1 / 2]` (`w 1 = 0`), `gramMatrix p x w = 1`, `A *ᵥ w = P(0)`,
`factorVec p x w 0 = ![1, 1, 1]` (equal to `1` even at `i = 1`), and `generatingVec p x w 0 = w`. -/
theorem zeroWeight_fixedPoint_fin_three_witness :
    let X : EuclideanSpace ℝ (Fin 1) := 0
    let p := centeredLinearBasis 1 X
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 (-1), 0, EuclideanSpace.single 0 1]
    let w : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    w 1 = 0 ∧ gramMatrix p x w = 1 ∧ (gramMatrix p x w).PosDef ∧
      basisMatrix p x *ᵥ w = targetVec p X ∧ multipliers p x w X = ![1, 0] ∧
      factorVec p x w X = ![1, 1, 1] ∧ generatingVec p x w X = w := by
  intro X p x w
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hG : gramMatrix p x w = 1 := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [gramMatrix_apply, p, X, x, w, Fin.sum_univ_three] <;> norm_num
  have hG_unit : IsUnit (gramMatrix p x w) := by rw [hG]; exact isUnit_one
  have hG_pos : (gramMatrix p x w).PosDef := (posDef_gramMatrix_iff_isUnit p x hw).mpr hG_unit
  have hw_rep : basisMatrix p x *ᵥ w = targetVec p X := by
    ext j
    (fin_cases j <;>
      simp [basisMatrix_apply, p, X, x, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]);
    norm_num
  have he : (basisMatrix p x)ᵀ *ᵥ (![1, 0] : Fin 2 → ℝ) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [basisMatrix_apply, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨hmult, hfac, hgen⟩ :=
    fixedPoint_of_transpose_basisMatrix_mulVec_eq_one hG_unit he hw_rep
  have hfac_vec : (fun _ : Fin 3 ↦ (1 : ℝ)) = ![1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [hfac_vec] at hfac
  exact ⟨rfl, hG, hG_pos, hw_rep, hmult, hfac, hgen⟩

/-- **Collinear rank-deficient witness in `EuclideanSpace ℝ (Fin 2)`.** Three collinear nodes
`(0, 0), (1, 0), (2, 0)` with positive weights `w = ![1, 1, 1]` fail
`RadialBasis.IsPolyUnisolventOn 2 1` and give a singular Gram matrix for `centeredLinearBasis`. -/
theorem not_posDef_gramMatrix_collinear_fin_three_witness :
    let X : EuclideanSpace ℝ (Fin 2) := 0
    let p := centeredLinearBasis 2 X
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]
    let w : Fin 3 → ℝ := ![1, 1, 1]
    (∀ i, 0 < w i) ∧ Fintype.card (Fin 3) = (2 + 1).choose 1 ∧
      ¬ RadialBasis.IsPolyUnisolventOn 2 1 x ∧ ¬ (gramMatrix p x w).PosDef ∧
      ¬ IsUnit (gramMatrix p x w) := by
  intro X p x w
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hnot_uni : ¬ RadialBasis.IsPolyUnisolventOn 2 1 x := by
    intro huni
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    have hq_mem : q ∈ RadialBasis.euclideanPolySubspace 2 1 := by
      rw [show q = RadialBasis.euclideanMonomial 2 (Pi.single 1 1) from
        funext fun y ↦ (RadialBasis.euclideanMonomial_single_one 2 1 y).symm]
      exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
    have hq_van : ∀ i, q (x i) = 0 := fun i ↦ by fin_cases i <;> simp [q, x]
    have h1 : q (EuclideanSpace.single 1 1) = 0 := congrFun (huni q hq_mem hq_van) _
    simp [q] at h1
  have hnot_pos : ¬ (gramMatrix p x w).PosDef := by
    rw [posDef_gramMatrix_centeredLinearBasis_iff_isPolyUnisolventOn 2 X x hw]
    exact fun huni_sub ↦ hnot_uni fun q hq hvan ↦ huni_sub q hq fun i ↦ hvan i.val
  exact ⟨hw_pos, by decide, hnot_uni, hnot_pos,
    fun hunit ↦ hnot_pos ((posDef_gramMatrix_iff_isUnit p x hw).mpr hunit)⟩

end Witnesses

end MovingLeastSquares
