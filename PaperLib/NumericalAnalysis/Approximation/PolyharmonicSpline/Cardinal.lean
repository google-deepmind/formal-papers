module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Cardinal PHS Lagrange Basis, Bayona Schur Formula, and Cubic Kernel Laplacian

This module develops the foundational analytic and algebraic machinery for Polyharmonic Spline
RBF-FD approximations built over `PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline`:

1. **Cardinal PHS Lagrange basis (`RadialBasis`)**: cardinal coefficients `phsCardinalCoeffs`,
   cardinal functions `phsCardinalBasis`, Kronecker-delta nodal property, exact cardinal expansion
   of `polyharmonicInterpolant`, polynomial reproduction and partition of unity, continuity and
   off-diagonal smoothness, and functional duality $w_i = L(\psi_i)$.
2. **Bayona's Schur-complement representation (`RadialBasis`)**: pure-RBF cardinal vector
   `rbfPureCardinal`, Schur Gram matrix `bayonaGramMatrix`, weight matrix `bayonaWeightMatrix`,
   Schur invertibility of $P^T A^{-1} P$, and Bayona's explicit cardinal identity
   $\boldsymbol{\psi}(z) = (I - W P^T)\hat{\boldsymbol{\psi}}(z) + W \mathbf{p}(z)$.
3. **Global $C^2$ regularity and exact Euclidean Laplacian of radial cubics (`RadialBasis`)**:
   global $C^2$ regularity of $z \mapsto \|z - y\|^3$ (including at $z = y$) via
   `TauCeti.contDiff_norm_rpow_of_lt`, exact closed-form Laplacian
   $\Delta(\|\cdot - y\|^3)(x) = 3(d + 1)\|x - y\|$ everywhere on $\mathbb{R}^d$ via
   `TauCeti.laplacian_norm_rpow_of_two_lt`, global $C^2$ regularity of cubic PHS interpolants and
   cardinal functions, and vanishing of the Laplacian at the center for centered monomials of
   degree $\ne 2$.

## Main declarations

* `RadialBasis.phsCardinalCoeffs`, `RadialBasis.phsCardinalBasis`,
  `RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs`, `RadialBasis.phsCardinalBasis_node`,
  `RadialBasis.sum_phsCardinalCoeffs_mul_monomial_eq_zero`,
  `RadialBasis.phsCoeffs_eq_sum_mul_phsCardinalCoeffs`,
  `RadialBasis.polyharmonicInterpolant_eq_sum_cardinalBasis`,
  `RadialBasis.sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace`,
  `RadialBasis.sum_phsCardinalBasis_eq_one`, `RadialBasis.continuous_phsCardinalBasis`,
  `RadialBasis.contDiffAt_phsCardinalBasis`,
  `RadialBasis.rbfFunctionalWeights_eq_apply_phsCardinalBasis`.
* `RadialBasis.rbfPureCardinal`, `RadialBasis.bayonaGramMatrix`, `RadialBasis.bayonaWeightMatrix`,
  `RadialBasis.isUnit_bayonaGramMatrix`, `RadialBasis.phsCardinalBasis_eq_bayona_formula`.
* `RadialBasis.contDiff_polyharmonicKernel_three`,
  `RadialBasis.laplacian_polyharmonicKernel_three`,
  `RadialBasis.contDiff_polyharmonicInterpolant_three`,
  `RadialBasis.contDiff_phsCardinalBasis_three`, `RadialBasis.centeredMonomial`,
  `RadialBasis.centeredMonomial_mem_euclideanPolySubspace`,
  `RadialBasis.laplacian_euclideanMonomial_zero`, `RadialBasis.laplacian_centeredMonomial_self`.

## References

* Andrej Kolar-Požun, Mitja Jančič, Gregor Kosec, *A superconvergence result in the RBF-FD
  method*, arXiv:2404.03393 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace RadialBasis

/-! ### 1. Cardinal PHS Lagrange Basis -/

section CardinalBasis

/-- The saddle-point coefficient vector of the `i`-th cardinal PHS Lagrange function on stencil `x`,
solving `phsSaddleMatrix d ℓ deg x *ᵥ v = Sum.elim (Pi.single i 1) 0`. -/
noncomputable def phsCardinalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ :=
  (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0

/-- Definitional formula for `RadialBasis.phsCardinalCoeffs`. -/
theorem phsCardinalCoeffs_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsCardinalCoeffs d ℓ deg x i =
      (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0 := rfl

/-- The `i`-th cardinal polyharmonic spline Lagrange function $\psi_i(z)$ associated with stencil
`x`, taking value `1` at `x i` and `0` at `x j` for `j ≠ i` whenever the saddle-point matrix is
invertible. -/
noncomputable def phsCardinalBasis (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
    ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.val z

/-- Definitional formula for `RadialBasis.phsCardinalBasis`. -/
theorem phsCardinalBasis_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d ℓ deg x i z =
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.val z := rfl

/-- When `phsSaddleMatrix d ℓ deg x` is invertible, `phsCardinalCoeffs d ℓ deg x i` solves the
cardinal saddle-point equation. -/
theorem phsSaddleMatrix_mulVec_phsCardinalCoeffs {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i : ι) :
    phsSaddleMatrix d ℓ deg x *ᵥ phsCardinalCoeffs d ℓ deg x i = Sum.elim (Pi.single i 1) 0 := by
  rw [phsCardinalCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- **Kronecker-delta nodal property**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\psi_i(x_j) = \delta_{ij}$. -/
@[simp]
theorem phsCardinalBasis_node {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i j : ι) :
    phsCardinalBasis d ℓ deg x i (x j) = if j = i then 1 else 0 := by
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i =
      Sum.elim (fun k ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl k))
        (fun α ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr α)) := by
    ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  simpa [phsCardinalBasis_def, Pi.single_apply] using hsol.1 j

/-- Vanishing polynomial moments of the cardinal radial coefficients. -/
theorem sum_phsCardinalCoeffs_mul_monomial_eq_zero {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i : ι)
    (α : MvPolynomial.PrincipalLattice d deg) :
    ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * euclideanMonomial d α.val (x j) = 0 := by
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i =
      Sum.elim (fun k ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl k))
        (fun β ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr β)) := by
    ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  exact hsol.2 α

/-- Linear decomposition of `phsCoeffs` in terms of `phsCardinalCoeffs`. -/
theorem phsCoeffs_eq_sum_mul_phsCardinalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ι ⊕ MvPolynomial.PrincipalLattice d deg) :
    phsCoeffs d ℓ deg x f k = ∑ i, f (x i) * phsCardinalCoeffs d ℓ deg x i k := by
  have hrhs : Sum.elim (fun j ↦ f (x j)) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) =
      ∑ i, f (x i) •
        Sum.elim (Pi.single i (1 : ℝ)) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) := by
    ext j
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | inr α => simp
  rw [phsCoeffs_def, hrhs]
  have hlin : (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ
        ∑ i, f (x i) • Sum.elim (Pi.single i (1 : ℝ))
          (0 : MvPolynomial.PrincipalLattice d deg → ℝ) =
      ∑ i, f (x i) • phsCardinalCoeffs d ℓ deg x i := by
    change Matrix.mulVecLin (phsSaddleMatrix d ℓ deg x)⁻¹ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  rw [hlin]
  simp [Finset.sum_apply, smul_eq_mul]

/-- **Cardinal Lagrange representation of the PHS interpolant**: for any function `f`,
$\hat{f}(z) = \sum_i f(x_i) \psi_i(z)$. -/
theorem polyharmonicInterpolant_eq_sum_cardinalBasis (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x f z = ∑ i, f (x i) * phsCardinalBasis d ℓ deg x i z := by
  rw [polyharmonicInterpolant_def]
  simp_rw [phsCoeffs_eq_sum_mul_phsCardinalCoeffs, phsCardinalBasis_def, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Polynomial reproduction in cardinal form**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\sum_i p(x_i) \psi_i(z) = p(z)$ for every $p \in \Pi_{\mathrm{deg}}(\mathbb{R}^d)$. -/
theorem sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i, p (x i) * phsCardinalBasis d ℓ deg x i z = p z := by
  rw [← polyharmonicInterpolant_eq_sum_cardinalBasis]
  exact polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp z

/-- **Partition of unity**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\sum_i \psi_i(z) = 1$ everywhere. -/
theorem sum_phsCardinalBasis_eq_one {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsCardinalBasis d ℓ deg x i z = 1 := by
  simpa using sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace hunit
    (const_mem_euclideanPolySubspace d deg 1) z

/-- Global continuity of `phsCardinalBasis d ℓ deg x i` for every order $\ell \ge 1$. -/
theorem continuous_phsCardinalBasis {d ℓ deg : ℕ} (hℓ : 0 < ℓ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    Continuous (phsCardinalBasis d ℓ deg x i) := by
  rw [show phsCardinalBasis d ℓ deg x i = fun z ↦
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.val z from
    funext (phsCardinalBasis_def d ℓ deg x i)]
  refine (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_).add
    (continuous_finsetSum Finset.univ fun α _ ↦
      continuous_const.mul (contDiff_euclideanMonomial d α.val 0).continuous)
  exact (continuous_polyharmonicKernel hℓ).comp (continuous_id.prodMk continuous_const)

/-- Off-node $C^n$ smoothness of `phsCardinalBasis d ℓ deg x i` at every `z ∉ Set.range x`. -/
theorem contDiffAt_phsCardinalBasis {d ℓ deg : ℕ} (n : WithTop ℕ∞) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} (i : ι) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ Set.range x) :
    ContDiffAt ℝ n (phsCardinalBasis d ℓ deg x i) z := by
  rw [show phsCardinalBasis d ℓ deg x i = fun w ↦
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ w (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.val w from
    funext (phsCardinalBasis_def d ℓ deg x i)]
  refine (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_).add
    (ContDiffAt.sum fun α _ ↦
      contDiffAt_const.mul (contDiff_euclideanMonomial d α.val n).contDiffAt)
  exact contDiffAt_polyharmonicKernel ℓ n (fun h ↦ hz ⟨j, h.symm⟩)

/-- **Exact functional-weight duality on cardinal basis**: for every linear functional `L`,
the RBF functional weights equal $w_i = L(\psi_i)$. -/
theorem rbfFunctionalWeights_eq_apply_phsCardinalBasis {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ) (i : ι) :
    rbfFunctionalWeights d ℓ deg x
        (fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j))
        (fun α ↦ L (euclideanMonomial d α.val)) i =
      L (phsCardinalBasis d ℓ deg x i) := by
  let M := phsSaddleMatrix d ℓ deg x
  let mΦ : ι → ℝ := fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j)
  let mP : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ L (euclideanMonomial d α.val)
  let u : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := M⁻¹ *ᵥ Sum.elim mΦ mP
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := phsCardinalCoeffs d ℓ deg x i
  have hMu : M *ᵥ u = Sum.elim mΦ mP := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hMv : M *ᵥ v = Sum.elim (Pi.single i 1) 0 := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have hdual : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc
      u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [isSymm_phsSaddleMatrix d ℓ deg x]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [hMv, hMu] at hdual
  have hdot : u (Sum.inl i) =
      ∑ j, v (Sum.inl j) * mΦ j + ∑ α, v (Sum.inr α) * mP α := by
    simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hdual
  have hfun : phsCardinalBasis d ℓ deg x i =
      (∑ j, v (Sum.inl j) • fun z ↦ polyharmonicKernel ℓ z (x j)) +
        ∑ α, v (Sum.inr α) • euclideanMonomial d α.val := by
    ext z; simp [phsCardinalBasis_def, v, Finset.sum_apply]
  rw [rbfFunctionalWeights_def, hfun, map_add, map_sum, map_sum]
  simpa [u, mΦ, mP, map_smul, smul_eq_mul] using hdot

/-! ### 2. Bayona's Explicit Schur-Complement Cardinal Formula -/

/-- The pure-RBF cardinal vector $\hat{\boldsymbol{\psi}}(z) = A^{-1}\boldsymbol{\phi}(z)$. -/
noncomputable def rbfPureCardinal (ℓ : ℕ) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  (phsKernelMatrix ℓ x)⁻¹ *ᵥ fun j ↦ polyharmonicKernel ℓ z (x j)

/-- Definitional formula for `RadialBasis.rbfPureCardinal`. -/
theorem rbfPureCardinal_def (ℓ : ℕ) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    rbfPureCardinal ℓ x z =
      (phsKernelMatrix ℓ x)⁻¹ *ᵥ fun j ↦ polyharmonicKernel ℓ z (x j) := rfl

/-- The negative Schur-complement Gram matrix $G = P^T A^{-1} P$ in Bayona's formulation. -/
noncomputable def bayonaGramMatrix (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (MvPolynomial.PrincipalLattice d deg) (MvPolynomial.PrincipalLattice d deg) ℝ :=
  (polyEvalMatrix d deg x)ᵀ * (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x

/-- Definitional formula for `RadialBasis.bayonaGramMatrix`. -/
theorem bayonaGramMatrix_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    bayonaGramMatrix d ℓ deg x =
      (polyEvalMatrix d deg x)ᵀ * (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x := rfl

/-- Bayona's polynomial projection weight matrix $W = A^{-1} P (P^T A^{-1} P)^{-1}$. -/
noncomputable def bayonaWeightMatrix (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix ι (MvPolynomial.PrincipalLattice d deg) ℝ :=
  (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x * (bayonaGramMatrix d ℓ deg x)⁻¹

/-- Definitional formula for `RadialBasis.bayonaWeightMatrix`. -/
theorem bayonaWeightMatrix_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    bayonaWeightMatrix d ℓ deg x =
      (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x * (bayonaGramMatrix d ℓ deg x)⁻¹ := rfl

/-- **Schur-complement invertibility of $P^T A^{-1} P$**: whenever both `phsKernelMatrix ℓ x` and
`phsSaddleMatrix d ℓ deg x` are invertible, `bayonaGramMatrix d ℓ deg x` is invertible. -/
theorem isUnit_bayonaGramMatrix {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (phsKernelMatrix ℓ x)) (hM : IsUnit (phsSaddleMatrix d ℓ deg x)) :
    IsUnit (bayonaGramMatrix d ℓ deg x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (bayonaGramMatrix d ℓ deg x))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hGa : bayonaGramMatrix d ℓ deg x *ᵥ a = 0 := LinearMap.mem_ker.mp ha
  let A := phsKernelMatrix ℓ x
  let P := polyEvalMatrix d deg x
  let c : ι → ℝ := -(A⁻¹ *ᵥ (P *ᵥ a))
  have hMc : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim c a = 0 := by
    rw [phsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    have hL : (Sum.elim c a) ∘ Sum.inl = c := funext fun _ ↦ rfl
    have hR : (Sum.elim c a) ∘ Sum.inr = a := funext fun _ ↦ rfl
    rw [hL, hR]
    ext k
    cases k with
    | inl i =>
      change (A *ᵥ c + P *ᵥ a) i = 0
      have hAc : A *ᵥ c = -(P *ᵥ a) := by
        dsimp [c]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec]
      simp [hAc]
    | inr α =>
      change (Pᵀ *ᵥ c) α = 0
      have hPc : Pᵀ *ᵥ c = -(bayonaGramMatrix d ℓ deg x *ᵥ a) := by
        dsimp [c]
        rw [Matrix.mulVec_neg, bayonaGramMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [hPc, hGa]
  have hv0 : Sum.elim c a = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [hMc, Matrix.mulVec_zero])
  exact funext fun α ↦ congrFun hv0 (Sum.inr α)

/-- **Bayona's explicit cardinal-function formula**: whenever both `phsKernelMatrix ℓ x` and
`phsSaddleMatrix d ℓ deg x` are invertible,
$$\boldsymbol{\psi}(z) = (I - W P^T) \hat{\boldsymbol{\psi}}(z) + W \mathbf{p}(z).$$ -/
theorem phsCardinalBasis_eq_bayona_formula {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (phsKernelMatrix ℓ x)) (hM : IsUnit (phsSaddleMatrix d ℓ deg x))
    (z : EuclideanSpace ℝ (Fin d)) :
    (fun i ↦ phsCardinalBasis d ℓ deg x i z) =
      ((1 : Matrix ι ι ℝ) - bayonaWeightMatrix d ℓ deg x * (polyEvalMatrix d deg x)ᵀ) *ᵥ
          rbfPureCardinal ℓ x z +
        bayonaWeightMatrix d ℓ deg x *ᵥ fun α ↦ euclideanMonomial d α.val z := by
  let A := phsKernelMatrix ℓ x
  let P := polyEvalMatrix d deg x
  let G := bayonaGramMatrix d ℓ deg x
  let W := bayonaWeightMatrix d ℓ deg x
  let φ : ι → ℝ := fun j ↦ polyharmonicKernel ℓ z (x j)
  let pvec : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ euclideanMonomial d α.val z
  have hG : IsUnit G := isUnit_bayonaGramMatrix hA hM
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)
  have hPTW : Pᵀ * W = 1 := by
    dsimp [W]
    rw [bayonaWeightMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact hGGinv
  let ψB : ι → ℝ := ((1 : Matrix ι ι ℝ) - W * Pᵀ) *ᵥ rbfPureCardinal ℓ x z + W *ᵥ pvec
  let γB : MvPolynomial.PrincipalLattice d deg → ℝ :=
    G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z - pvec)
  have hsol : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim ψB γB = Sum.elim φ pvec := by
    rw [phsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    have hL : (Sum.elim ψB γB) ∘ Sum.inl = ψB := funext fun _ ↦ rfl
    have hR : (Sum.elim ψB γB) ∘ Sum.inr = γB := funext fun _ ↦ rfl
    rw [hL, hR]
    ext k
    cases k with
    | inl i =>
      change (A *ᵥ ψB + P *ᵥ γB) i = φ i
      have hAW : A * W = P * G⁻¹ := by
        dsimp [W]
        rw [bayonaWeightMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
      have hAψ : A *ᵥ ψB = φ - P *ᵥ (G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z)) +
          P *ᵥ (G⁻¹ *ᵥ pvec) := by
        dsimp [ψB]
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAW,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          rbfPureCardinal_def, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      have hPγ : P *ᵥ γB = P *ᵥ (G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z)) - P *ᵥ (G⁻¹ *ᵥ pvec) := by
        dsimp [γB]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hsum : A *ᵥ ψB + P *ᵥ γB = φ := by rw [hAψ, hPγ]; abel
      exact congrFun hsum i
    | inr α =>
      change (Pᵀ *ᵥ ψB) α = pvec α
      have hPψ : Pᵀ *ᵥ ψB = pvec := by
        dsimp [ψB]
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPTW, Matrix.one_mul,
          Matrix.one_mulVec, sub_self, zero_add]
      exact congrFun hPψ α
  have hinv : Sum.elim ψB γB = (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim φ pvec := by
    have hmul := congrArg ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ ·) hsol
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec] at hmul
    exact hmul
  ext i
  have heval := rbfFunctionalWeights_eq_apply_phsCardinalBasis hM (LinearMap.proj (R := ℝ) z) i
  have heq_w : rbfFunctionalWeights d ℓ deg x φ pvec i = ψB i := by
    rw [rbfFunctionalWeights_def, ← hinv]; rfl
  exact heval.symm.trans heq_w

end CardinalBasis

/-! ### 3. Global $C^2$ Regularity and Exact Euclidean Laplacian of Radial Cubics -/

section CubicLaplacian

/-- Global $C^2$ regularity of the cubic polyharmonic kernel `z ↦ polyharmonicKernel 3 z y`. -/
theorem contDiff_polyharmonicKernel_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    ContDiff ℝ 2 (fun z : E ↦ polyharmonicKernel 3 z y) := by
  have hfun : (fun z : E ↦ polyharmonicKernel 3 z y) = fun z ↦ ‖z - y‖ ^ (3 : ℝ) :=
    funext fun z ↦ by
      rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun]
  exact (TauCeti.contDiff_norm_rpow_of_lt (k := 2) (p := 3) (by norm_num)).comp
    (contDiff_id.sub contDiff_const)

/-- **Exact closed-form Euclidean Laplacian of the radial cubic kernel**: for every
`x y : EuclideanSpace ℝ (Fin d)` (including $x = y$),
$$\Delta(\|\cdot - y\|^3)(x) = 3 (d + 1) \|x - y\|.$$ -/
theorem laplacian_polyharmonicKernel_three {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel 3 z y) x =
      3 * ((d : ℝ) + 1) * ‖x - y‖ := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel 3 z y) =
      fun z ↦ ‖z - y‖ ^ (3 : ℝ) :=
    funext fun z ↦ by
      rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun]
  have htrans : Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ (3 : ℝ)) x =
      Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℝ)) (x - y) := by
    have h := congrFun
      (TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℝ)) (-y)) x
    simpa [sub_eq_add_neg] using h
  rw [htrans, TauCeti.laplacian_norm_rpow_of_two_lt (p := 3) (by norm_num),
    finrank_euclideanSpace_fin, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  ring

/-- Global $C^2$ regularity of the cubic PHS interpolant `polyharmonicInterpolant d 3`. -/
theorem contDiff_polyharmonicInterpolant_three {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ 2 (polyharmonicInterpolant d 3 deg x f) := by
  rw [show polyharmonicInterpolant d 3 deg x f = fun z ↦
      ∑ i, phsCoeffs d 3 deg x f (Sum.inl i) * polyharmonicKernel 3 z (x i) +
        ∑ α, phsCoeffs d 3 deg x f (Sum.inr α) * euclideanMonomial d α.val z from
    funext (polyharmonicInterpolant_def d 3 deg x f)]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel_three (x i))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.val 2))

/-- Global $C^2$ regularity of each cubic PHS cardinal basis function `phsCardinalBasis d 3`. -/
theorem contDiff_phsCardinalBasis_three {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    ContDiff ℝ 2 (phsCardinalBasis d 3 deg x i) := by
  rw [show phsCardinalBasis d 3 deg x i = fun z ↦
      ∑ j, phsCardinalCoeffs d 3 deg x i (Sum.inl j) * polyharmonicKernel 3 z (x j) +
        ∑ α, phsCardinalCoeffs d 3 deg x i (Sum.inr α) * euclideanMonomial d α.val z from
    funext (phsCardinalBasis_def d 3 deg x i)]
  refine (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel_three (x j))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.val 2))

/-- **Vanishing of the Laplacian at the origin for monomials of degree $\ne 2$**: if
$\sum_j \alpha_j \ne 2$, then $\Delta (z \mapsto z^\alpha)(0) = 0$. -/
theorem laplacian_euclideanMonomial_zero {d : ℕ} {α : Fin d → ℕ}
    (hdeg : ∑ j : Fin d, α j ≠ 2) :
    Δ (euclideanMonomial d α) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  classical
  let s : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hs_apply : ∀ k : Fin d, s k = α k := fun _ ↦ rfl
  have hfun : euclideanMonomial d α =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (x : Fin d → ℝ) (MvPolynomial.monomial s (1 : ℝ)) := by
    ext x
    rw [euclideanMonomial_def, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · rfl
    · intro j _; simp
  rw [hfun, MvPolynomial.laplacian_eval_euclidean]
  dsimp only
  rw [MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  let t : Fin d →₀ ℕ := s - Finsupp.single j 1 - Finsupp.single j 1
  have ht_apply : ∀ k : Fin d, t k = if k = j then α k - 2 else α k := fun k ↦ by
    simp only [t, Finsupp.tsub_apply, Finsupp.single_apply, hs_apply]
    split_ifs <;> omega
  by_cases hj : α j ≥ 2
  · have hsum_sub : ∑ k : Fin d, t k = (∑ k : Fin d, α k) - 2 := by
      simp_rw [ht_apply]
      have hsplit : ∑ k : Fin d, α k = α j + ∑ k ∈ Finset.univ.erase j, α k :=
        (Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)).symm
      have hsplit2 : ∑ k : Fin d, (if k = j then α k - 2 else α k) =
          (α j - 2) + ∑ k ∈ Finset.univ.erase j, α k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      omega
    have hpos : ∃ k : Fin d, t k ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : Fin d, t k = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
      rw [hsum_sub] at h0
      have hge : 2 ≤ ∑ k : Fin d, α k := le_trans hj
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      omega
    obtain ⟨k, hk⟩ := hpos
    change MvPolynomial.eval ((0 : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)
        (MvPolynomial.monomial t _) = 0
    rw [MvPolynomial.eval_monomial]
    have hzero : (t.prod fun i n ↦ ((0 : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) i ^ n) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (by simp [zero_pow hk])
    rw [hzero, mul_zero]
  · let s₁ : Fin d →₀ ℕ := s - Finsupp.single j 1
    have hs₁j : s₁ j = α j - 1 := by simp [s₁, Finsupp.tsub_apply, hs_apply]
    have hcase : s j = 0 ∨ s₁ j = 0 := by rw [hs_apply, hs₁j]; omega
    rw [MvPolynomial.eval_monomial]
    rcases hcase with h0 | h1
    · simp [h0]
    · simp [s₁] at h1; simp [h1]

/-- Centered monomial $p_{x_0, \alpha}(z) = (z - x_0)^\alpha$ around a base point `x₀`. -/
def centeredMonomial (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclideanMonomial d α (z - x₀)

/-- Definitional formula for `RadialBasis.centeredMonomial`. -/
theorem centeredMonomial_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    centeredMonomial d x₀ α z = euclideanMonomial d α (z - x₀) := rfl

/-- Centered monomials of total degree at most `deg` belong to `euclideanPolySubspace d deg`. -/
theorem centeredMonomial_mem_euclideanPolySubspace {d deg : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {α : Fin d → ℕ} (hα : ∑ j : Fin d, α j ≤ deg) :
    centeredMonomial d x₀ α ∈ euclideanPolySubspace d deg := by
  have hfun : centeredMonomial d x₀ α =
      fun z : EuclideanSpace ℝ (Fin d) ↦
        euclideanMonomial d α
          ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin d))) z + (-x₀)) := by
    ext z; simp [centeredMonomial_def, sub_eq_add_neg]
  rw [hfun]
  exact comp_linearMap_add_mem_euclideanPolySubspace
    (euclideanMonomial_mem_euclideanPolySubspace hα) LinearMap.id (-x₀)

/-- Vanishing of the Laplacian of a centered monomial at its center `x₀` for degree $\ne 2$. -/
theorem laplacian_centeredMonomial_self {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {α : Fin d → ℕ}
    (hdeg : ∑ j : Fin d, α j ≠ 2) :
    Δ (centeredMonomial d x₀ α) x₀ = 0 := by
  have h := congrFun (TauCeti.laplacian_comp_add_right (euclideanMonomial d α) (-x₀)) x₀
  have hfun : centeredMonomial d x₀ α = fun z ↦ euclideanMonomial d α (z + (-x₀)) := by
    ext z; simp [centeredMonomial_def, sub_eq_add_neg]
  rw [hfun, h, add_neg_cancel]
  exact laplacian_euclideanMonomial_zero hdeg

end CubicLaplacian

end RadialBasis
