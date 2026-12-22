module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Cardinal

/-!
# PHS RBF-FD Laplacian Weights, Scaling Laws, Bayona Series, and Global Error Equation

This module builds the RBF-FD discretization and error-analysis theory over
`PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Cardinal`:

1. **PHS RBF-FD Laplacian weights and exactness (`RadialBasis`)**: discrete Laplacian weights
   `phsLaplacianWeights` ($w_i = \Delta \psi_i(z_0)$), exactness on `polyharmonicInterpolant`
   and on `euclideanPolySubspace d deg`, and the zero-sum property $\sum_i w_i = 0$.
2. **Scaling, rigid-motion, and central-symmetry laws (`RadialBasis`)**: odd-order homothety
   invariance of `phsCardinalBasis` and `polyharmonicInterpolant`, exact $h^{-2}$ scaling of
   `phsLaplacianWeights`, rigid-motion and reindexing covariance, central-symmetry parity
   cancellation ($\sum_i w_i g(x_i) = 0$ for odd $g$), exact $h^{|\alpha|-2}$ stencil-refinement
   scaling, and exact $R^{|\alpha|}$ solution-dilation scaling.
3. **Bayona error series and global Dirichlet collocation system (`RadialBasis`)**: convergent
   series (`HasSum`) for Bayona's interpolation error formula and Laplacian truncation error
   formula $\Delta\hat{u}(z_0) - \Delta u(z_0) = \sum_k c_k (\mathbf{q}_k^T \cdot \mathbf{w})$,
   global Dirichlet collocation matrix `rbfFdGlobalMatrix` satisfying
   $A \mathbf{e}_{\mathrm{sol}} = \mathbf{e}_{\mathrm{op}}$, mean-$\ell_1$ stability bound, and
   an active 6-point quadratic-unisolvent cubic-PHS witness in $\mathbb{R}^2$.

## Main declarations

* `RadialBasis.phsLaplacianWeights`,
  `RadialBasis.phsLaplacianWeights_eq_laplacian_phsCardinalBasis`,
  `RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_polyharmonicInterpolant`,
  `RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace`,
  `RadialBasis.sum_phsLaplacianWeights_eq_zero`.
* `RadialBasis.polyharmonicKernel_smul_of_odd`, `RadialBasis.euclideanMonomial_smul`,
  `RadialBasis.isUnit_phsSaddleMatrix_smul_of_odd`, `RadialBasis.phsCardinalBasis_smul_of_odd`,
  `RadialBasis.polyharmonicInterpolant_smul_of_odd`, `RadialBasis.phsLaplacianWeights_smul`,
  `RadialBasis.phsCardinalBasis_comp_isometry_add`,
  `RadialBasis.phsLaplacianWeights_comp_isometry_add`, `RadialBasis.phsLaplacianWeights_add`,
  `RadialBasis.phsLaplacianWeights_comp_equiv`, `RadialBasis.phsLaplacianWeights_centralSymm`,
  `RadialBasis.sum_phsLaplacianWeights_mul_odd_eq_zero`,
  `RadialBasis.sum_phsLaplacianWeights_mul_centeredMonomial_smul`,
  `RadialBasis.sum_phsLaplacianWeights_mul_centeredMonomial_dilate`.
* `RadialBasis.hasSum_polyharmonicInterpolant_sub`,
  `RadialBasis.hasSum_polyharmonicInterpolant_sub_bayona`,
  `RadialBasis.hasSum_phsLaplacian_sub`, `RadialBasis.rbfFdGlobalMatrix`,
  `RadialBasis.rbfFdOpError`, `RadialBasis.rbfFdGlobalMatrix_mulVec_solError_eq_opError`,
  `RadialBasis.solError_eq_inv_mulVec_opError`, `RadialBasis.meanL1Error`,
  `RadialBasis.meanL1Error_mulVec_le`, `RadialBasis.sixPointStencilFinTwo`,
  `RadialBasis.isPolyUnisolventOn_sixPoint_fin_two_deg_two`,
  `RadialBasis.isUnit_phsSaddleMatrix_sixPoint_fin_two_deg_two`.

## References

* Andrej Kolar-Požun, Mitja Jančič, Gregor Kosec, *A superconvergence result in the RBF-FD
  method*, arXiv:2404.03393 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace RadialBasis

/-! ### 1. PHS RBF-FD Laplacian Weights and Polynomial Exactness -/

section LaplacianWeights

/-- The PHS RBF-FD Laplacian weights $w \in \mathbb{R}^\iota$ approximating $\Delta u(z_0)$ on
stencil `x`. -/
noncomputable def phsLaplacianWeights (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z₀ : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  rbfFunctionalWeights d ℓ deg x
    (fun j ↦ Δ (fun z ↦ polyharmonicKernel ℓ z (x j)) z₀)
    (fun α ↦ Δ (euclideanMonomial d α.val) z₀)

/-- Definitional formula for `RadialBasis.phsLaplacianWeights`. -/
theorem phsLaplacianWeights_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z₀ : EuclideanSpace ℝ (Fin d)) :
    phsLaplacianWeights d ℓ deg x z₀ =
      rbfFunctionalWeights d ℓ deg x
        (fun j ↦ Δ (fun z ↦ polyharmonicKernel ℓ z (x j)) z₀)
        (fun α ↦ Δ (euclideanMonomial d α.val) z₀) := rfl

private lemma laplacian_finset_sum_mul {d : ℕ} {κ : Type*} (s : Finset κ)
    (c : κ → ℝ) (g : κ → EuclideanSpace ℝ (Fin d) → ℝ) (z₀ : EuclideanSpace ℝ (Fin d))
    (hg : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) z₀) :
    Δ (fun z ↦ ∑ k ∈ s, c k * g k z) z₀ = ∑ k ∈ s, c k * Δ (g k) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp
  | @insert a s ha ih =>
    have hga : ContDiffAt ℝ 2 (g a) z₀ := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) z₀ := fun k hk ↦
      hg k (Finset.mem_insert_of_mem hk)
    have h1 : ContDiffAt ℝ 2 (c a • g a) z₀ := contDiffAt_const.smul hga
    have h2 : ContDiffAt ℝ 2 (fun z ↦ ∑ k ∈ s, c k * g k z) z₀ :=
      ContDiffAt.sum fun k hk ↦ contDiffAt_const.mul (hgs k hk)
    have hfun : (fun z ↦ ∑ k ∈ insert a s, c k * g k z) =
        (c a • g a) + fun z ↦ ∑ k ∈ s, c k * g k z := by
      ext z; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, h1.laplacian_add h2, InnerProductSpace.laplacian_smul (c a) hga, smul_eq_mul,
      ih hgs, Finset.sum_insert ha]

/-- **Cardinal-Laplacian identity for radial cubics**: when `phsSaddleMatrix d 3 deg x` is
invertible, each RBF-FD Laplacian weight satisfies $w_i = \Delta \psi_i(z_0)$. -/
theorem phsLaplacianWeights_eq_laplacian_phsCardinalBasis {d deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d 3 deg x)) (z₀ : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsLaplacianWeights d 3 deg x z₀ i = Δ (phsCardinalBasis d 3 deg x i) z₀ := by
  let M := phsSaddleMatrix d 3 deg x
  let mΦ : ι → ℝ := fun j ↦ Δ (fun z ↦ polyharmonicKernel 3 z (x j)) z₀
  let mP : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ Δ (euclideanMonomial d α.val) z₀
  let u : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := M⁻¹ *ᵥ Sum.elim mΦ mP
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := phsCardinalCoeffs d 3 deg x i
  have hMu : M *ᵥ u = Sum.elim mΦ mP := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hMv : M *ᵥ v = Sum.elim (Pi.single i 1) 0 := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have hdual : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc
      u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [isSymm_phsSaddleMatrix d 3 deg x]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [hMv, hMu] at hdual
  have hdot : phsLaplacianWeights d 3 deg x z₀ i =
      ∑ j, v (Sum.inl j) * mΦ j + ∑ α, v (Sum.inr α) * mP α := by
    simpa [phsLaplacianWeights_def, rbfFunctionalWeights_def, dotProduct, Fintype.sum_sum_type,
      Pi.single_apply, u, mΦ, mP] using hdual
  rw [hdot]
  have hsplit : phsCardinalBasis d 3 deg x i =
      fun z ↦ ∑ k ∈ (Finset.univ : Finset (ι ⊕ MvPolynomial.PrincipalLattice d deg)),
        v k * Sum.elim (fun j w ↦ polyharmonicKernel 3 w (x j))
          (fun α w ↦ euclideanMonomial d α.val w) k z := by
    ext z; simp [phsCardinalBasis_def, v, Fintype.sum_sum_type]
  rw [hsplit, laplacian_finset_sum_mul]
  · simp [Fintype.sum_sum_type, mΦ, mP]
  · intro k _
    cases k with
    | inl j => exact (contDiff_polyharmonicKernel_three (x j)).contDiffAt
    | inr α => exact (contDiff_euclideanMonomial d α.val 2).contDiffAt

/-- **Exact Laplacian of the cubic PHS interpolant**: when `phsSaddleMatrix d 3 deg x` is
invertible, $\sum_i w_i f(x_i) = \Delta(\hat{f})(z_0)$. -/
theorem sum_phsLaplacianWeights_mul_eq_laplacian_polyharmonicInterpolant {d deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d 3 deg x)) (z₀ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, phsLaplacianWeights d 3 deg x z₀ i * f (x i) =
      Δ (polyharmonicInterpolant d 3 deg x f) z₀ := by
  have hfun : polyharmonicInterpolant d 3 deg x f =
      fun z ↦ ∑ i ∈ Finset.univ, f (x i) * phsCardinalBasis d 3 deg x i z :=
    funext (polyharmonicInterpolant_eq_sum_cardinalBasis d 3 deg x f)
  rw [hfun, laplacian_finset_sum_mul _ _ _ _ fun i _ ↦
    (contDiff_phsCardinalBasis_three x i).contDiffAt]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [phsLaplacianWeights_eq_laplacian_phsCardinalBasis hunit z₀ i, mul_comm]

/-- **Polynomial exactness of cubic PHS RBF-FD Laplacian weights**: when `phsSaddleMatrix d 3 deg x`
is invertible, $\sum_i w_i p(x_i) = \Delta p(z_0)$ for every
$p \in \Pi_{\mathrm{deg}}(\mathbb{R}^d)$. -/
theorem sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace {d deg : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d 3 deg x)) (z₀ : EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    ∑ i, phsLaplacianWeights d 3 deg x z₀ i * p (x i) = Δ p z₀ := by
  rw [sum_phsLaplacianWeights_mul_eq_laplacian_polyharmonicInterpolant hunit z₀ p,
    funext (polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp)]

/-- **Zero-sum property of cubic PHS RBF-FD Laplacian weights**: $\sum_i w_i = 0$. -/
theorem sum_phsLaplacianWeights_eq_zero {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsLaplacianWeights d 3 deg x z₀ i = 0 := by
  have h := sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace hunit z₀
    (const_mem_euclideanPolySubspace d deg 1)
  have hconst : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) z₀ = 0 := by
    simp [TauCeti.laplacian_eq_traceL]
  simpa [hconst] using h

/-! ### 2. Scaling, Rigid-Motion, and Central-Symmetry Invariance -/

/-- Exact homogeneity of odd-order polyharmonic kernels under positive scaling. -/
theorem polyharmonicKernel_smul_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ} (hh : 0 < h) (z w : E) :
    polyharmonicKernel ℓ (h • z) (h • w) = h ^ ℓ * polyharmonicKernel ℓ z w := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, polyharmonicProfile_of_odd hℓ,
    polyharmonicProfile_of_odd hℓ, ← smul_sub, norm_smul, Real.norm_of_nonneg hh.le, mul_pow]

/-- Exact homogeneity of multivariate Euclidean monomials under scalar multiplication. -/
theorem euclideanMonomial_smul (d : ℕ) (α : Fin d → ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    euclideanMonomial d α (h • z) = h ^ (∑ j : Fin d, α j) * euclideanMonomial d α z := by
  simp only [euclideanMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Invertibility of the odd-order PHS saddle-point matrix is invariant under positive homothety. -/
theorem isUnit_phsSaddleMatrix_smul_of_odd {d ℓ deg : ℕ} (hℓ : Odd ℓ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ} (hh : 0 < h) :
    IsUnit (phsSaddleMatrix d ℓ deg (fun i ↦ h • x i)) ↔
      IsUnit (phsSaddleMatrix d ℓ deg x) := by
  let D : Matrix (ι ⊕ MvPolynomial.PrincipalLattice d deg)
      (ι ⊕ MvPolynomial.PrincipalLattice d deg) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ h ^ ℓ) (fun α ↦ h ^ (∑ j : Fin d, α.val j)))
  let D' : Matrix (ι ⊕ MvPolynomial.PrincipalLattice d deg)
      (ι ⊕ MvPolynomial.PrincipalLattice d deg) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun α ↦ h ^ (∑ j : Fin d, α.val j) * (h ^ ℓ)⁻¹))
  have hfact : phsSaddleMatrix d ℓ deg (fun i ↦ h • x i) =
      D * phsSaddleMatrix d ℓ deg x * D' := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [D, D', phsSaddleMatrix_def, phsKernelMatrix_apply,
          polyharmonicKernel_smul_of_odd hℓ hh]
      | inr α =>
        have hpow : h ^ ℓ ≠ 0 := pow_ne_zero ℓ hh.ne'
        simp only [D, D', Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr,
          phsSaddleMatrix_def, Matrix.fromBlocks_apply₁₂, polyEvalMatrix_apply,
          euclideanMonomial_smul]
        field_simp [hpow]
    | inr α =>
      cases b with
      | inl j =>
        simp [D, D', phsSaddleMatrix_def, polyEvalMatrix_apply, euclideanMonomial_smul]
      | inr β =>
        simp [D, D', phsSaddleMatrix_def]
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _; cases k <;> exact pow_ne_zero _ hh.ne'
  have hD'_det : IsUnit D'.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    cases k with
    | inl _ => exact one_ne_zero
    | inr _ => exact mul_ne_zero (pow_ne_zero _ hh.ne') (inv_ne_zero (pow_ne_zero ℓ hh.ne'))
  rw [hfact, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
    Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun ⟨⟨_, hM⟩, _⟩ ↦ hM, fun hM ↦ ⟨⟨hD_det, hM⟩, hD'_det⟩⟩

/-- **Exact scale-invariance of odd-order PHS cardinal functions**: $\psi_{h x, i}(h z) =
\psi_{x, i}(z)$ for odd $\ell$ and $h > 0$. -/
theorem phsCardinalBasis_smul_of_odd {d ℓ deg : ℕ} (hℓ : Odd ℓ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) {h : ℝ} (hh : 0 < h)
    (i : ι) (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d ℓ deg (fun j ↦ h • x j) i (h • z) = phsCardinalBasis d ℓ deg x i z := by
  let c : ι → ℝ := fun j ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl j)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr α)
  let c' : ι → ℝ := fun j ↦ (h ^ ℓ)⁻¹ * c j
  let a' : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ (h ^ (∑ j : Fin d, α.val j))⁻¹ * a α
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i = Sum.elim c a := by ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  have hsol' : phsSaddleMatrix d ℓ deg (fun j ↦ h • x j) *ᵥ Sum.elim c' a' =
      Sum.elim (Pi.single i 1) 0 := by
    rw [phsSaddleMatrix_mulVec_iff]
    refine ⟨fun j ↦ ?_, fun α ↦ ?_⟩
    · have h1 : ∀ k, c' k * polyharmonicKernel ℓ (h • x j) (h • x k) =
          c k * polyharmonicKernel ℓ (x j) (x k) := fun k ↦ by
        rw [polyharmonicKernel_smul_of_odd hℓ hh]
        have hpow : h ^ ℓ ≠ 0 := pow_ne_zero ℓ hh.ne'
        dsimp [c']; field_simp [hpow]
      have h2 : ∀ α : MvPolynomial.PrincipalLattice d deg,
          a' α * euclideanMonomial d α.val (h • x j) = a α * euclideanMonomial d α.val (x j) :=
        fun α ↦ by
          rw [euclideanMonomial_smul]
          have hpow : h ^ (∑ k : Fin d, α.val k) ≠ 0 := pow_ne_zero _ hh.ne'
          dsimp [a']; field_simp [hpow]
      simp_rw [h1, h2]; exact hsol.1 j
    · have h3 : ∑ j, c' j * euclideanMonomial d α.val (h • x j) =
          (h ^ ℓ)⁻¹ * h ^ (∑ k : Fin d, α.val k) * ∑ j, c j * euclideanMonomial d α.val (x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [euclideanMonomial_smul]; dsimp [c']; ring
      rw [h3, hsol.2 α, mul_zero]
  have hunit' : IsUnit (phsSaddleMatrix d ℓ deg (fun j ↦ h • x j)) :=
    (isUnit_phsSaddleMatrix_smul_of_odd hℓ hh).mpr hunit
  have hcoeffs' : phsCardinalCoeffs d ℓ deg (fun j ↦ h • x j) i = Sum.elim c' a' := by
    rw [phsCardinalCoeffs_def, ← hsol', Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit'), Matrix.one_mulVec]
  rw [phsCardinalBasis_def, hcoeffs', phsCardinalBasis_def]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyharmonicKernel_smul_of_odd hℓ hh]
    have hpow : h ^ ℓ ≠ 0 := pow_ne_zero ℓ hh.ne'
    dsimp [c', c]; field_simp [hpow]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [euclideanMonomial_smul]
    have hpow : h ^ (∑ k : Fin d, α.val k) ≠ 0 := pow_ne_zero _ hh.ne'
    dsimp [a', a]; field_simp [hpow]

/-- **Exact scale-invariance of the odd-order PHS interpolant**: for odd $\ell$ and $h > 0$,
$\hat{f}_{h x}(h z) = \hat{f}_x(z)$. -/
theorem polyharmonicInterpolant_smul_of_odd {d ℓ deg : ℕ} (hℓ : Odd ℓ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) {h : ℝ} (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg (fun j ↦ h • x j) (fun y ↦ f (h⁻¹ • y)) (h • z) =
      polyharmonicInterpolant d ℓ deg x f z := by
  rw [polyharmonicInterpolant_eq_sum_cardinalBasis, polyharmonicInterpolant_eq_sum_cardinalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
    phsCardinalBasis_smul_of_odd hℓ hunit hh i z]

/-- **Exact $h^{-2}$ homothety scaling of cubic PHS RBF-FD Laplacian weights**. -/
theorem phsLaplacianWeights_smul {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    {h : ℝ} (hh : 0 < h) (z₀ : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsLaplacianWeights d 3 deg (fun j ↦ h • x j) (h • z₀) i =
      (h ^ 2)⁻¹ * phsLaplacianWeights d 3 deg x z₀ i := by
  have hunit' : IsUnit (phsSaddleMatrix d 3 deg (fun j ↦ h • x j)) :=
    (isUnit_phsSaddleMatrix_smul_of_odd (by decide) hh).mpr hunit
  rw [phsLaplacianWeights_eq_laplacian_phsCardinalBasis hunit' (h • z₀) i,
    phsLaplacianWeights_eq_laplacian_phsCardinalBasis hunit z₀ i]
  have hfun : phsCardinalBasis d 3 deg x i =
      fun z ↦ phsCardinalBasis d 3 deg (fun j ↦ h • x j) i (h • z) :=
    funext fun z ↦ (phsCardinalBasis_smul_of_odd (by decide) hunit hh i z).symm
  have hlap := congrFun (TauCeti.laplacian_comp_smul_right h
    (phsCardinalBasis d 3 deg (fun j ↦ h • x j) i)) z₀
  rw [← hfun] at hlap
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  rw [hlap, smul_eq_mul]
  field_simp [hh2]

private lemma isUnit_phsSaddleMatrix_comp_isometry_add_aux {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    IsUnit (phsSaddleMatrix d ℓ deg (fun j ↦ Q (x j) + b)) := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun j ↦ Q (x j) + b
  have hker_iso : ∀ u w : EuclideanSpace ℝ (Fin d),
      polyharmonicKernel ℓ (Q u + b) (Q w + b) = polyharmonicKernel ℓ u w := fun u w ↦ by
    rw [polyharmonicKernel_def, polyharmonicKernel_def, add_sub_add_right_eq_sub, ← map_sub,
      Q.norm_map]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d ℓ deg x'))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : phsSaddleMatrix d ℓ deg x' *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let cv : ι → ℝ := fun j ↦ v (Sum.inl j)
  let av : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ v (Sum.inr α)
  have hvelim : v = Sum.elim cv av := by ext k; cases k <;> rfl
  rw [hvelim, show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
      Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
    by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
  let qv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ α, av α * euclideanMonomial d α.val y
  have hqv_mem : qv ∈ euclideanPolySubspace d deg := by
    have hfun : qv =
        ∑ α : MvPolynomial.PrincipalLattice d deg, av α • euclideanMonomial d α.val := by
      ext y; simp [qv, Finset.sum_apply]
    rw [hfun]
    exact (euclideanPolySubspace d deg).sum_mem fun α _ ↦
      (euclideanPolySubspace d deg).smul_mem (av α)
        (euclideanMonomial_mem_euclideanPolySubspace α.property)
  let qv0 : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ qv (Q u + b)
  have hqv0_mem : qv0 ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace hqv_mem Q.toLinearEquiv.toLinearMap b
  let av0 : MvPolynomial.PrincipalLattice d deg → ℝ :=
    (euclideanPolyBasis d deg).repr ⟨qv0, hqv0_mem⟩
  have hqv0_eval : ∀ u, ∑ α, av0 α * euclideanMonomial d α.val u = qv (Q u + b) := fun u ↦ by
    have hrepr := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
      ((euclideanPolyBasis d deg).sum_repr ⟨qv0, hqv0_mem⟩)
    simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrepr u
  have hmul0 : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim cv av0 = 0 := by
    rw [show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
        Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
      by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff]
    refine ⟨fun j ↦ ?_, fun α ↦ ?_⟩
    · simpa only [x', hker_iso, hqv0_eval (x j), qv] using hv0.1 j
    · have hmem : (fun y ↦ euclideanMonomial d α.val (Q.symm y + (-Q.symm b))) ∈
          euclideanPolySubspace d deg :=
        comp_linearMap_add_mem_euclideanPolySubspace
          (euclideanMonomial_mem_euclideanPolySubspace α.property)
          Q.symm.toLinearEquiv.toLinearMap (-Q.symm b)
      let r : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun y ↦ euclideanMonomial d α.val (Q.symm y + (-Q.symm b))
      have hr_exp : ∀ j, euclideanMonomial d α.val (x j) =
          ∑ β : MvPolynomial.PrincipalLattice d deg,
            (euclideanPolyBasis d deg).repr ⟨r, hmem⟩ β * euclideanMonomial d β.val (x' j) :=
        fun j ↦ by
          have hrepr := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
            ((euclideanPolyBasis d deg).sum_repr ⟨r, hmem⟩)
          have hev := congrFun hrepr (x' j)
          simp only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, x', map_add,
            LinearIsometryEquiv.symm_apply_apply, add_neg_cancel_right] at hev
          exact hev.symm
      calc
        ∑ j, cv j * euclideanMonomial d α.val (x j)
            = ∑ j, ∑ β, cv j * ((euclideanPolyBasis d deg).repr ⟨r, hmem⟩ β *
                euclideanMonomial d β.val (x' j)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hr_exp j, Finset.mul_sum]
        _ = ∑ β, (euclideanPolyBasis d deg).repr ⟨r, hmem⟩ β *
              ∑ j, cv j * euclideanMonomial d β.val (x' j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by simp [hv0.2]
  have hzero0 : Sum.elim cv av0 = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (by rw [hmul0, Matrix.mulVec_zero])
  have hcv0 : cv = 0 := funext fun j ↦ congrFun hzero0 (Sum.inl j)
  have hav0 : av0 = 0 := funext fun α ↦ congrFun hzero0 (Sum.inr α)
  have hqv_zero : qv = 0 := by
    ext y
    have h := hqv0_eval (Q.symm (y - b))
    simp only [map_sub, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel, hav0,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    exact h.symm
  have hav_zero : av = 0 := by
    have hlin : ∑ α : MvPolynomial.PrincipalLattice d deg,
        av α • euclideanMonomial d α.val = 0 := by
      ext y; simpa [qv, Finset.sum_apply] using congrFun hqv_zero y
    exact funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_euclideanMonomial d deg) av hlin)
  rw [hvelim, hcv0, hav_zero]; ext k; cases k <;> rfl

/-- **Rigid-motion invariance of PHS cardinal basis functions**:
$\psi_{Q x + b, i}(Q z + b) = \psi_{x, i}(z)$. -/
theorem phsCardinalBasis_comp_isometry_add {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (i : ι) (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d ℓ deg (fun j ↦ Q (x j) + b) i (Q z + b) =
      phsCardinalBasis d ℓ deg x i z := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun j ↦ Q (x j) + b
  have hker_iso : ∀ u v : EuclideanSpace ℝ (Fin d),
      polyharmonicKernel ℓ (Q u + b) (Q v + b) = polyharmonicKernel ℓ u v := fun u v ↦ by
    rw [polyharmonicKernel_def, polyharmonicKernel_def, add_sub_add_right_eq_sub, ← map_sub,
      Q.norm_map]
  let c : ι → ℝ := fun j ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl j)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr α)
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ α, a α * euclideanMonomial d α.val u
  have hp_mem : p ∈ euclideanPolySubspace d deg := by
    have hfun : p = ∑ α : MvPolynomial.PrincipalLattice d deg, a α • euclideanMonomial d α.val := by
      ext u; simp [p, Finset.sum_apply]
    rw [hfun]
    exact (euclideanPolySubspace d deg).sum_mem fun α _ ↦
      (euclideanPolySubspace d deg).smul_mem (a α)
        (euclideanMonomial_mem_euclideanPolySubspace α.property)
  let p' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p (Q.symm y + (-Q.symm b))
  have hp'_mem : p' ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace hp_mem Q.symm.toLinearEquiv.toLinearMap (-Q.symm b)
  let a' : MvPolynomial.PrincipalLattice d deg → ℝ :=
    (euclideanPolyBasis d deg).repr ⟨p', hp'_mem⟩
  have hp'_eval : ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ α, a' α * euclideanMonomial d α.val (Q u + b) = p u := fun u ↦ by
    have hrepr := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
      ((euclideanPolyBasis d deg).sum_repr ⟨p', hp'_mem⟩)
    have hev := congrFun hrepr (Q u + b)
    simp only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p', map_add,
      LinearIsometryEquiv.symm_apply_apply, add_neg_cancel_right] at hev
    exact hev
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i = Sum.elim c a := by ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  have hsol' : phsSaddleMatrix d ℓ deg x' *ᵥ Sum.elim c a' = Sum.elim (Pi.single i 1) 0 := by
    rw [phsSaddleMatrix_mulVec_iff]
    refine ⟨fun j ↦ ?_, fun α ↦ ?_⟩
    · simp only [x', hker_iso, hp'_eval (x j)]; exact hsol.1 j
    · have hmem : (fun u ↦ euclideanMonomial d α.val (Q u + b)) ∈ euclideanPolySubspace d deg :=
        comp_linearMap_add_mem_euclideanPolySubspace
          (euclideanMonomial_mem_euclideanPolySubspace α.property) Q.toLinearEquiv.toLinearMap b
      let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ euclideanMonomial d α.val (Q u + b)
      have hq_exp : ∀ j, q (x j) = ∑ β : MvPolynomial.PrincipalLattice d deg,
          (euclideanPolyBasis d deg).repr ⟨q, hmem⟩ β * euclideanMonomial d β.val (x j) :=
        fun j ↦ by
          have hrepr := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
            ((euclideanPolyBasis d deg).sum_repr ⟨q, hmem⟩)
          simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hrepr (x j)).symm
      calc
        ∑ j, c j * euclideanMonomial d α.val (x' j)
            = ∑ j, ∑ β, c j * ((euclideanPolyBasis d deg).repr ⟨q, hmem⟩ β *
                euclideanMonomial d β.val (x j)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [show euclideanMonomial d α.val (x' j) = q (x j) from rfl, hq_exp j,
                  Finset.mul_sum]
        _ = ∑ β, (euclideanPolyBasis d deg).repr ⟨q, hmem⟩ β *
              ∑ j, c j * euclideanMonomial d β.val (x j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by simp [hsol.2]
  have hunit' : IsUnit (phsSaddleMatrix d ℓ deg x') :=
    isUnit_phsSaddleMatrix_comp_isometry_add_aux hunit Q b
  have hcoeffs' : phsCardinalCoeffs d ℓ deg x' i = Sum.elim c a' := by
    rw [phsCardinalCoeffs_def, ← hsol', Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit'), Matrix.one_mulVec]
  change phsCardinalBasis d ℓ deg x' i (Q z + b) = phsCardinalBasis d ℓ deg x i z
  rw [phsCardinalBasis_def, hcoeffs', phsCardinalBasis_def]
  simp only [Sum.elim_inl, Sum.elim_inr, x', hker_iso, hp'_eval z, p, c, a]

/-- **Rigid-motion invariance of cubic PHS RBF-FD Laplacian weights**. -/
theorem phsLaplacianWeights_comp_isometry_add {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b z₀ : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsLaplacianWeights d 3 deg (fun j ↦ Q (x j) + b) (Q z₀ + b) i =
      phsLaplacianWeights d 3 deg x z₀ i := by
  let x' : ι → EuclideanSpace ℝ (Fin d) := fun j ↦ Q (x j) + b
  have hunit' : IsUnit (phsSaddleMatrix d 3 deg x') :=
    isUnit_phsSaddleMatrix_comp_isometry_add_aux hunit Q b
  rw [phsLaplacianWeights_eq_laplacian_phsCardinalBasis hunit' (Q z₀ + b) i,
    phsLaplacianWeights_eq_laplacian_phsCardinalBasis hunit z₀ i]
  have hfun : phsCardinalBasis d 3 deg x i =
      fun z ↦ phsCardinalBasis d 3 deg x' i (Q z + b) :=
    funext fun z ↦ (phsCardinalBasis_comp_isometry_add hunit Q b i z).symm
  rw [hfun]
  have h1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right Q
    (fun y ↦ phsCardinalBasis d 3 deg x' i (y + b))) z₀
  have h2 := congrFun (TauCeti.laplacian_comp_add_right (phsCardinalBasis d 3 deg x' i) b) (Q z₀)
  exact (h1.trans h2).symm

/-- **Translation invariance of cubic PHS RBF-FD Laplacian weights**. -/
theorem phsLaplacianWeights_add {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    (b z₀ : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsLaplacianWeights d 3 deg (fun j ↦ x j + b) (z₀ + b) i =
      phsLaplacianWeights d 3 deg x z₀ i :=
  phsLaplacianWeights_comp_isometry_add hunit (LinearIsometryEquiv.refl ℝ _) b z₀ i

/-- **Reindexing covariance of PHS RBF-FD Laplacian weights** under any bijection `e : ι ≃ ι`. -/
theorem phsLaplacianWeights_comp_equiv {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (e : ι ≃ ι) (z₀ : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsLaplacianWeights d ℓ deg (x ∘ e) z₀ i = phsLaplacianWeights d ℓ deg x z₀ (e i) := by
  let mΦ : ι → ℝ := fun j ↦ Δ (fun z ↦ polyharmonicKernel ℓ z (x j)) z₀
  let mP : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ Δ (euclideanMonomial d α.val) z₀
  let w := rbfFunctionalWeights d ℓ deg x mΦ mP
  let γ := rbfFunctionalPolyMultipliers d ℓ deg x mΦ mP
  have hsol := phsSaddleMatrix_mulVec_rbfFunctionalWeights hunit mΦ mP
  rw [phsSaddleMatrix_mulVec_eq_iff] at hsol
  have hsol' : phsSaddleMatrix d ℓ deg (x ∘ e) *ᵥ Sum.elim (w ∘ e) γ =
      Sum.elim (mΦ ∘ e) mP := by
    rw [phsSaddleMatrix_mulVec_eq_iff]
    refine ⟨fun j ↦ ?_, fun α ↦ ?_⟩
    · have h1 := e.sum_comp fun k ↦ w k * polyharmonicKernel ℓ (x (e j)) (x k)
      change (∑ k, w (e k) * polyharmonicKernel ℓ (x (e j)) (x (e k))) +
        ∑ α, γ α * euclideanMonomial d α.val (x (e j)) = mΦ (e j)
      rw [h1]; exact hsol.1 (e j)
    · have h2 := e.sum_comp fun k ↦ w k * euclideanMonomial d α.val (x k)
      change ∑ k, w (e k) * euclideanMonomial d α.val (x (e k)) = mP α
      rw [h2]; exact hsol.2 α
  have hunit' : IsUnit (phsSaddleMatrix d ℓ deg (x ∘ e)) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d ℓ deg (x ∘ e)))).mp ?_
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv0 : phsSaddleMatrix d ℓ deg (x ∘ e) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    let cv : ι → ℝ := fun j ↦ v (Sum.inl j)
    let av : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ v (Sum.inr α)
    have hvelim : v = Sum.elim cv av := by ext k; cases k <;> rfl
    rw [hvelim, show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
        Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
      by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
    have hmul0 : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim (cv ∘ e.symm) av = 0 := by
      rw [show (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
          Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) from
        by ext k; cases k <;> rfl, phsSaddleMatrix_mulVec_iff]
      refine ⟨fun j ↦ ?_, fun α ↦ ?_⟩
      · have hj := hv0.1 (e.symm j)
        rw [← e.sum_comp]
        simpa [Function.comp_apply] using hj
      · rw [← e.sum_comp]
        simpa [Function.comp_apply] using hv0.2 α
    have hmul0' : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim (cv ∘ e.symm) av =
        phsSaddleMatrix d ℓ deg x *ᵥ 0 := by rw [hmul0, Matrix.mulVec_zero]
    have hz : Sum.elim (cv ∘ e.symm) av = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit) hmul0'
    ext k
    cases k with
    | inl j =>
      have hj := congrFun hz (Sum.inl (e j))
      simpa [cv] using hj
    | inr α =>
      have hα := congrFun hz (Sum.inr α)
      simpa [av] using hα
  have hinv := congrArg ((phsSaddleMatrix d ℓ deg (x ∘ e))⁻¹ *ᵥ ·) hsol'
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit'),
    Matrix.one_mulVec] at hinv
  exact (congrFun hinv (Sum.inl i)).symm

/-- **Central-symmetry invariance of cubic PHS RBF-FD Laplacian weights**: if
$x(\sigma j) - z_0 = -(x(j) - z_0)$ for a bijection `σ : ι ≃ ι`, then $w_{\sigma i} = w_i$. -/
theorem phsLaplacianWeights_centralSymm {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    {z₀ : EuclideanSpace ℝ (Fin d)} (σ : ι ≃ ι)
    (hsymm : ∀ j, x (σ j) - z₀ = -(x j - z₀)) (i : ι) :
    phsLaplacianWeights d 3 deg x z₀ (σ i) = phsLaplacianWeights d 3 deg x z₀ i := by
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := fun v ↦ norm_neg v }
  have hxσ : x ∘ σ = fun j ↦ Q (x j) + (2 : ℝ) • z₀ := by
    funext j
    have h := hsymm j
    change x (σ j) = -x j + (2 : ℝ) • z₀
    calc
      x (σ j) = (x (σ j) - z₀) + z₀ := (sub_add_cancel _ _).symm
      _ = -(x j - z₀) + z₀ := by rw [h]
      _ = -x j + (z₀ + z₀) := by abel
      _ = -x j + (2 : ℝ) • z₀ := by rw [two_smul]
  have hzσ : Q z₀ + (2 : ℝ) • z₀ = z₀ := by
    change -z₀ + (2 : ℝ) • z₀ = z₀
    rw [two_smul]; abel
  have h1 := phsLaplacianWeights_comp_equiv hunit σ z₀ i
  have h2 := phsLaplacianWeights_comp_isometry_add hunit Q ((2 : ℝ) • z₀) z₀ i
  rw [← hxσ, hzσ] at h2
  exact h1.symm.trans h2

/-- **Parity cancellation on centrally symmetric stencils**: for any odd function $g$ around $z_0$
($g(z_0 - v) = -g(z_0 + v)$), $\sum_i w_i g(x_i) = 0$. -/
theorem sum_phsLaplacianWeights_mul_odd_eq_zero {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    {z₀ : EuclideanSpace ℝ (Fin d)} (σ : ι ≃ ι)
    (hsymm : ∀ j, x (σ j) - z₀ = -(x j - z₀))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ v, g (z₀ - v) = -g (z₀ + v)) :
    ∑ i, phsLaplacianWeights d 3 deg x z₀ i * g (x i) = 0 := by
  have hreidx : ∑ i, phsLaplacianWeights d 3 deg x z₀ i * g (x i) =
      -(∑ i, phsLaplacianWeights d 3 deg x z₀ i * g (x i)) := by
    conv_lhs => rw [← σ.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phsLaplacianWeights_centralSymm hunit σ hsymm i]
    have hxσ : x (σ i) = z₀ - (x i - z₀) := by
      calc
        x (σ i) = (x (σ i) - z₀) + z₀ := (sub_add_cancel _ _).symm
        _ = -(x i - z₀) + z₀ := by rw [hsymm i]
        _ = z₀ - (x i - z₀) := by abel
    have hxi : z₀ + (x i - z₀) = x i := by abel
    rw [hxσ, hodd (x i - z₀), hxi, mul_neg]
  linarith

/-- **Exact $h^{|\alpha| - 2}$ stencil-scaling law for centered monomial error terms**: under
$x_i(h) = z_0 + h \xi_i$ ($h > 0$),
$\sum_i w_i(h) (x_i(h) - z_0)^\alpha = h^{|\alpha| - 2} \sum_i w_i(1) \xi_i^\alpha$ for
$|\alpha| \ge 2$. -/
theorem sum_phsLaplacianWeights_mul_centeredMonomial_smul {d deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d 3 deg ξ))
    (z₀ : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    {α : Fin d → ℕ} (hα : 2 ≤ ∑ j : Fin d, α j) :
    ∑ i, phsLaplacianWeights d 3 deg (fun j ↦ z₀ + h • ξ j) z₀ i *
        centeredMonomial d z₀ α (z₀ + h • ξ i) =
      h ^ ((∑ j : Fin d, α j) - 2) *
        ∑ i, phsLaplacianWeights d 3 deg ξ 0 i * euclideanMonomial d α (ξ i) := by
  have hunit_h : IsUnit (phsSaddleMatrix d 3 deg (fun j ↦ h • ξ j)) :=
    (isUnit_phsSaddleMatrix_smul_of_odd (by decide) hh).mpr hunit
  have hw : ∀ i, phsLaplacianWeights d 3 deg (fun j ↦ z₀ + h • ξ j) z₀ i =
      (h ^ 2)⁻¹ * phsLaplacianWeights d 3 deg ξ 0 i := fun i ↦ by
    have htr := phsLaplacianWeights_add hunit_h z₀ 0 i
    simp only [zero_add] at htr
    have hcomm : (fun j ↦ h • ξ j + z₀) = fun j ↦ z₀ + h • ξ j := funext fun j ↦ add_comm _ _
    rw [hcomm] at htr
    have hsm := phsLaplacianWeights_smul hunit hh 0 i
    rw [smul_zero] at hsm
    exact htr.trans hsm
  have hpow : (h ^ 2)⁻¹ * h ^ (∑ j : Fin d, α j) = h ^ ((∑ j : Fin d, α j) - 2) := by
    have hsplit : ∑ j : Fin d, α j = 2 + ((∑ j : Fin d, α j) - 2) := (Nat.add_sub_of_le hα).symm
    conv_lhs => rw [hsplit, pow_add]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    field_simp [hh2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hw i, centeredMonomial_def, add_sub_cancel_left, euclideanMonomial_smul]
  calc
    (h ^ 2)⁻¹ * phsLaplacianWeights d 3 deg ξ 0 i *
        (h ^ (∑ j : Fin d, α j) * euclideanMonomial d α (ξ i))
        = ((h ^ 2)⁻¹ * h ^ (∑ j : Fin d, α j)) *
            (phsLaplacianWeights d 3 deg ξ 0 i * euclideanMonomial d α (ξ i)) := by ring
    _ = h ^ ((∑ j : Fin d, α j) - 2) *
          (phsLaplacianWeights d 3 deg ξ 0 i * euclideanMonomial d α (ξ i)) := by rw [hpow]

/-- **Exact $R^{|\alpha|}$ solution-dilation scaling law**: on a fixed stencil `x`, dilating the
test monomial by $R$ scales the discrete Laplacian term by $R^{|\alpha|}$. -/
theorem sum_phsLaplacianWeights_mul_centeredMonomial_dilate {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (z₀ : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (α : Fin d → ℕ) :
    ∑ i, phsLaplacianWeights d ℓ deg x z₀ i *
        centeredMonomial d z₀ α (z₀ + R • (x i - z₀)) =
      R ^ (∑ j : Fin d, α j) *
        ∑ i, phsLaplacianWeights d ℓ deg x z₀ i * centeredMonomial d z₀ α (x i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centeredMonomial_def, centeredMonomial_def, add_sub_cancel_left, euclideanMonomial_smul]
  ring

end LaplacianWeights

/-! ### 3. Bayona Error Series and Global Dirichlet Collocation Error Equation -/

section BayonaErrorSeries

/-- **Bayona's convergent series for the PHS interpolation error**: terms of degree
$\le \mathrm{deg}$ cancel identically, leaving the tail series starting at $s + 1$. -/
theorem hasSum_polyharmonicInterpolant_sub {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℕ → ℝ) (q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℕ) (hpoly : ∀ k ≤ s, q k ∈ euclideanPolySubspace d deg)
    (hu : ∀ z, HasSum (fun k ↦ c k * q k z) (u z))
    (z : EuclideanSpace ℝ (Fin d)) :
    HasSum
      (fun k ↦ c (k + (s + 1)) *
        ((∑ i, q (k + (s + 1)) (x i) * phsCardinalBasis d ℓ deg x i z) - q (k + (s + 1)) z))
      (polyharmonicInterpolant d ℓ deg x u z - u z) := by
  have hfull : HasSum
      (fun k ↦ c k * ((∑ i, q k (x i) * phsCardinalBasis d ℓ deg x i z) - q k z))
      (polyharmonicInterpolant d ℓ deg x u z - u z) := by
    have hsum_interp : HasSum
        (fun k ↦ ∑ i, (c k * q k (x i)) * phsCardinalBasis d ℓ deg x i z)
        (∑ i, u (x i) * phsCardinalBasis d ℓ deg x i z) :=
      hasSum_sum fun i _ ↦ (hu (x i)).mul_right (phsCardinalBasis d ℓ deg x i z)
    rw [polyharmonicInterpolant_eq_sum_cardinalBasis]
    refine (hsum_interp.sub (hu z)).congr_fun fun k ↦ ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hzero : ∀ k < s + 1,
      c k * ((∑ i, q k (x i) * phsCardinalBasis d ℓ deg x i z) - q k z) = 0 := fun k hk ↦ by
    have hp := hpoly k (Nat.lt_succ_iff.mp hk)
    rw [sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace hunit hp z, sub_self, mul_zero]
  rw [← hasSum_nat_add_iff' (s + 1)] at hfull
  have hfin : ∑ k ∈ Finset.range (s + 1),
      c k * ((∑ i, q k (x i) * phsCardinalBasis d ℓ deg x i z) - q k z) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_range.mp hk)
  simpa [hfin] using hfull

/-- **Bayona's explicit Schur-complement interpolation error series**: when both
`phsKernelMatrix ℓ x` and `phsSaddleMatrix d ℓ deg x` are invertible,
$$\hat{u}(z) - u(z) = \sum_{k=s+1}^\infty c_k\bigl(\mathbf{q}_k^T \hat{\boldsymbol{\psi}}(z) -
q_k(z) - \mathbf{q}_k^T W(P^T \hat{\boldsymbol{\psi}}(z) - \mathbf{p}(z))\bigr).$$ -/
theorem hasSum_polyharmonicInterpolant_sub_bayona {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (phsKernelMatrix ℓ x)) (hM : IsUnit (phsSaddleMatrix d ℓ deg x))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℕ → ℝ) (q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℕ) (hpoly : ∀ k ≤ s, q k ∈ euclideanPolySubspace d deg)
    (hu : ∀ z, HasSum (fun k ↦ c k * q k z) (u z))
    (z : EuclideanSpace ℝ (Fin d)) :
    HasSum
      (fun k ↦
        let qv : ι → ℝ := fun i ↦ q (k + (s + 1)) (x i)
        let ψhat := rbfPureCardinal ℓ x z
        let W := bayonaWeightMatrix d ℓ deg x
        let P := polyEvalMatrix d deg x
        let pvec : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ euclideanMonomial d α.val z
        c (k + (s + 1)) *
          (qv ⬝ᵥ ψhat - q (k + (s + 1)) z -
            qv ⬝ᵥ (W *ᵥ (Pᵀ *ᵥ ψhat - pvec))))
      (polyharmonicInterpolant d ℓ deg x u z - u z) := by
  have hbase := hasSum_polyharmonicInterpolant_sub hM c q s hpoly hu z
  have hcard := phsCardinalBasis_eq_bayona_formula hA hM z
  refine hbase.congr_fun fun k ↦ ?_
  dsimp only
  congr 1
  have hsum : ∑ i, q (k + (s + 1)) (x i) * phsCardinalBasis d ℓ deg x i z =
      (fun i ↦ q (k + (s + 1)) (x i)) ⬝ᵥ (fun i ↦ phsCardinalBasis d ℓ deg x i z) := rfl
  rw [hsum, hcard, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
    Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_mulVec]
  ring

/-- **Bayona's convergent series for the PHS RBF-FD Laplacian operator truncation error**:
$\Delta\hat{u}(z_0) - \Delta u(z_0) = \sum_{k=s+1}^\infty c_k (\mathbf{q}_k^T \cdot \mathbf{w})$. -/
theorem hasSum_phsLaplacian_sub {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d 3 deg x))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℕ → ℝ) (q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℕ) (hpoly : ∀ k ≤ s, q k ∈ euclideanPolySubspace d deg)
    (hu : ∀ i, HasSum (fun k ↦ c k * q k (x i)) (u (x i)))
    (z₀ : EuclideanSpace ℝ (Fin d))
    (hlap : Δ u z₀ = ∑ k ∈ Finset.range (s + 1), c k * Δ (q k) z₀) :
    HasSum
      (fun k ↦ c (k + (s + 1)) *
        ((fun i ↦ q (k + (s + 1)) (x i)) ⬝ᵥ phsLaplacianWeights d 3 deg x z₀))
      ((∑ i, phsLaplacianWeights d 3 deg x z₀ i * u (x i)) - Δ u z₀) := by
  have hsum_op : HasSum
      (fun k ↦ c k * ((fun i ↦ q k (x i)) ⬝ᵥ phsLaplacianWeights d 3 deg x z₀))
      (∑ i, phsLaplacianWeights d 3 deg x z₀ i * u (x i)) := by
    have h1 : HasSum
        (fun k ↦ ∑ i, phsLaplacianWeights d 3 deg x z₀ i * (c k * q k (x i)))
        (∑ i, phsLaplacianWeights d 3 deg x z₀ i * u (x i)) :=
      hasSum_sum fun i _ ↦ (hu i).mul_left (phsLaplacianWeights d 3 deg x z₀ i)
    refine h1.congr_fun fun k ↦ ?_
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hasSum_nat_add_iff' (s + 1)] at hsum_op
  have hprefix : ∑ k ∈ Finset.range (s + 1),
      c k * ((fun i ↦ q k (x i)) ⬝ᵥ phsLaplacianWeights d 3 deg x z₀) = Δ u z₀ := by
    rw [hlap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    have hdot : (fun i ↦ q k (x i)) ⬝ᵥ phsLaplacianWeights d 3 deg x z₀ =
        ∑ i, phsLaplacianWeights d 3 deg x z₀ i * q k (x i) := by
      simp [dotProduct, mul_comm]
    rw [hdot]
    exact sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace hunit z₀
      (hpoly k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simpa [hprefix] using hsum_op

/-! #### Global Dirichlet RBF-FD Collocation System and Error Equation -/

/-- Global sparse collocation matrix $A \in \mathbb{R}^{\kappa \times \kappa}$ for a Dirichlet
problem: interior rows hold local stencil weights `W i j`, boundary rows hold $\delta_{ij}$. -/
def rbfFdGlobalMatrix {κ : Type*} [DecidableEq κ] (isInterior : κ → Prop)
    [DecidablePred isInterior] (W : κ → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ if isInterior i then W i j else if i = j then 1 else 0

/-- Definitional formula for `RadialBasis.rbfFdGlobalMatrix`. -/
theorem rbfFdGlobalMatrix_def {κ : Type*} [DecidableEq κ] (isInterior : κ → Prop)
    [DecidablePred isInterior] (W : κ → κ → ℝ) (i j : κ) :
    rbfFdGlobalMatrix isInterior W i j =
      if isInterior i then W i j else if i = j then 1 else 0 := rfl

/-- Action of `rbfFdGlobalMatrix` on a nodal vector `v`. -/
@[simp, grind =]
theorem rbfFdGlobalMatrix_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (isInterior : κ → Prop) [DecidablePred isInterior] (W : κ → κ → ℝ) (v : κ → ℝ) (i : κ) :
    (rbfFdGlobalMatrix isInterior W *ᵥ v) i =
      if isInterior i then ∑ j, W i j * v j else v i := by
  simp only [Matrix.mulVec, dotProduct, rbfFdGlobalMatrix_def]
  split_ifs with hi
  · rfl
  · simp [ite_mul, one_mul, zero_mul]

/-- The discrete operator approximation error vector $\mathbf{e}_{\mathrm{op}}$:
$\sum_j W_{ij} u_j - f_i$ on interior nodes and $0$ on boundary nodes. -/
def rbfFdOpError {κ : Type*} [Fintype κ] (isInterior : κ → Prop) [DecidablePred isInterior]
    (W : κ → κ → ℝ) (uNode fNode : κ → ℝ) : κ → ℝ :=
  fun i ↦ if isInterior i then (∑ j, W i j * uNode j) - fNode i else 0

/-- Definitional formula for `RadialBasis.rbfFdOpError`. -/
theorem rbfFdOpError_def {κ : Type*} [Fintype κ] (isInterior : κ → Prop) [DecidablePred isInterior]
    (W : κ → κ → ℝ) (uNode fNode : κ → ℝ) (i : κ) :
    rbfFdOpError isInterior W uNode fNode i =
      if isInterior i then (∑ j, W i j * uNode j) - fNode i else 0 := rfl

/-- **Global error equation $A \mathbf{e}_{\mathrm{sol}} = \mathbf{e}_{\mathrm{op}}$**:
if `A *ᵥ uHat = rhs` with Dirichlet boundary data `uNode` and interior RHS `fNode`, then
`A *ᵥ (uNode - uHat) = rbfFdOpError isInterior W uNode fNode`. -/
theorem rbfFdGlobalMatrix_mulVec_solError_eq_opError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (isInterior : κ → Prop) [DecidablePred isInterior] (W : κ → κ → ℝ)
    (uNode fNode uHat : κ → ℝ)
    (hsol : rbfFdGlobalMatrix isInterior W *ᵥ uHat =
      fun i ↦ if isInterior i then fNode i else uNode i) :
    rbfFdGlobalMatrix isInterior W *ᵥ (uNode - uHat) =
      rbfFdOpError isInterior W uNode fNode := by
  ext i
  rw [Matrix.mulVec_sub, Pi.sub_apply, hsol, rbfFdGlobalMatrix_mulVec_apply, rbfFdOpError_def]
  dsimp only
  split_ifs with hi
  · rfl
  · exact sub_self (uNode i)

/-- **Inverse representation $\mathbf{e}_{\mathrm{sol}} = A^{-1}\mathbf{e}_{\mathrm{op}}$**:
when the global collocation matrix is invertible, `uNode - uHat = A⁻¹ *ᵥ e_op`. -/
theorem solError_eq_inv_mulVec_opError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (isInterior : κ → Prop) [DecidablePred isInterior] (W : κ → κ → ℝ)
    (hA : IsUnit (rbfFdGlobalMatrix isInterior W)) (uNode fNode uHat : κ → ℝ)
    (hsol : rbfFdGlobalMatrix isInterior W *ᵥ uHat =
      fun i ↦ if isInterior i then fNode i else uNode i) :
    uNode - uHat = (rbfFdGlobalMatrix isInterior W)⁻¹ *ᵥ rbfFdOpError isInterior W uNode fNode := by
  have heq := rbfFdGlobalMatrix_mulVec_solError_eq_opError isInterior W uNode fNode uHat hsol
  have hmul := congrArg ((rbfFdGlobalMatrix isInterior W)⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec] at hmul
  exact hmul

/-- The mean-$\ell_1$ error norm $\frac{1}{N}\sum_i |e_i|$ on a finite node set. -/
noncomputable def meanL1Error {κ : Type*} [Fintype κ] (e : κ → ℝ) : ℝ :=
  (∑ i : κ, |e i|) / (Fintype.card κ : ℝ)

/-- Definitional formula for `RadialBasis.meanL1Error`. -/
theorem meanL1Error_def {κ : Type*} [Fintype κ] (e : κ → ℝ) :
    meanL1Error e = (∑ i : κ, |e i|) / (Fintype.card κ : ℝ) := rfl

/-- Nonnegativity of `meanL1Error`. -/
theorem meanL1Error_nonneg {κ : Type*} [Fintype κ] (e : κ → ℝ) : 0 ≤ meanL1Error e :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Homogeneity of `meanL1Error` under scalar multiplication. -/
theorem meanL1Error_smul {κ : Type*} [Fintype κ] (c : ℝ) (e : κ → ℝ) :
    meanL1Error (c • e) = |c| * meanL1Error e := by
  simp only [meanL1Error_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_div_assoc]

/-- **Mean-$\ell_1$ operator stability bound**: if every column $\ell_1$-norm of `B` is at most
`C`, then `meanL1Error (B *ᵥ e) ≤ C * meanL1Error e`. -/
theorem meanL1Error_mulVec_le {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (e : κ → ℝ)
    {C : ℝ} (hC : ∀ j, ∑ i, |B i j| ≤ C) :
    meanL1Error (B *ᵥ e) ≤ C * meanL1Error e := by
  rw [meanL1Error_def, meanL1Error_def, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ∑ i, |(B *ᵥ e) i| ≤ ∑ i, ∑ j, |B i j| * |e j| :=
      Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ = ∑ j, (∑ i, |B i j|) * |e j| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, C * |e j| :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)
    _ = C * ∑ j, |e j| := (Finset.mul_sum _ _ _).symm

end BayonaErrorSeries

/-! ### 4. Non-Vacuity Witness: Quadratic-Unisolvent 6-Point Stencil in $\mathbb{R}^2$ -/

section Witnesses

/-- Standard 6-point triangular lattice stencil in $\mathbb{R}^2$:
$(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)$, unisolvent for $\Pi_2(\mathbb{R}^2)$. -/
noncomputable def sixPointStencilFinTwo : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[0, 0]
  | ⟨1, _⟩ => !₂[1, 0]
  | ⟨2, _⟩ => !₂[0, 1]
  | ⟨3, _⟩ => !₂[2, 0]
  | ⟨4, _⟩ => !₂[1, 1]
  | ⟨5, _⟩ => !₂[0, 2]

/-- Definitional characterization of `RadialBasis.sixPointStencilFinTwo`. -/
theorem sixPointStencilFinTwo_def :
    sixPointStencilFinTwo = fun k : Fin 6 ↦
      match k with
      | ⟨0, _⟩ => !₂[0, 0]
      | ⟨1, _⟩ => !₂[1, 0]
      | ⟨2, _⟩ => !₂[0, 1]
      | ⟨3, _⟩ => !₂[2, 0]
      | ⟨4, _⟩ => !₂[1, 1]
      | ⟨5, _⟩ => !₂[0, 2] := by
  ext k j; fin_cases k <;> fin_cases j <;> rfl

/-- The 6 points of `sixPointStencilFinTwo` are pairwise distinct. -/
theorem injective_sixPointStencilFinTwo : Function.Injective sixPointStencilFinTwo := by
  intro a b hab
  have h0 : sixPointStencilFinTwo a 0 = sixPointStencilFinTwo b 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
  have h1 : sixPointStencilFinTwo a 1 = sixPointStencilFinTwo b 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
  fin_cases a <;> fin_cases b <;>
    simp [sixPointStencilFinTwo] at h0 h1 ⊢

/-- **Quadratic unisolvency witness in $\mathbb{R}^2$**: `sixPointStencilFinTwo` is unisolvent
for `euclideanPolySubspace 2 2`. -/
theorem isPolyUnisolventOn_sixPoint_fin_two_deg_two :
    IsPolyUnisolventOn 2 2 sixPointStencilFinTwo := by
  intro p hp hvan
  let a : MvPolynomial.PrincipalLattice 2 2 → ℝ := (euclideanPolyBasis 2 2).repr ⟨p, hp⟩
  have hp_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = ∑ α : MvPolynomial.PrincipalLattice 2 2, a α * euclideanMonomial 2 α.val z :=
    fun z ↦ by
      have hrepr := congrArg (Submodule.subtype (euclideanPolySubspace 2 2))
        ((euclideanPolyBasis 2 2).sum_repr ⟨p, hp⟩)
      simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hrepr z).symm
  let α00 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 0], by decide⟩
  let α10 : MvPolynomial.PrincipalLattice 2 2 := ⟨![1, 0], by decide⟩
  let α01 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 1], by decide⟩
  let α20 : MvPolynomial.PrincipalLattice 2 2 := ⟨![2, 0], by decide⟩
  let α11 : MvPolynomial.PrincipalLattice 2 2 := ⟨![1, 1], by decide⟩
  let α02 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 2], by decide⟩
  have hmem_six : ∀ α : MvPolynomial.PrincipalLattice 2 2,
      α = α00 ∨ α = α10 ∨ α = α01 ∨ α = α20 ∨ α = α11 ∨ α = α02 := fun α ↦ by
    have hsum : α.val 0 + α.val 1 ≤ 2 := by simpa [Fin.sum_univ_two] using α.property
    have h0 : α.val 0 ≤ 2 := by omega
    have h1 : α.val 1 ≤ 2 := by omega
    interval_cases hα0 : α.val 0 <;> interval_cases hα1 : α.val 1 <;> try omega
    · left; ext j; fin_cases j <;> simp [α00, hα0, hα1]
    · right; right; left; ext j; fin_cases j <;> simp [α01, hα0, hα1]
    · right; right; right; right; right; ext j; fin_cases j <;> simp [α02, hα0, hα1]
    · right; left; ext j; fin_cases j <;> simp [α10, hα0, hα1]
    · right; right; right; right; left; ext j; fin_cases j <;> simp [α11, hα0, hα1]
    · right; right; right; left; ext j; fin_cases j <;> simp [α20, hα0, hα1]
  have huniv : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 2)) =
      {α00, α10, α01, α20, α11, α02} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem_six α
  have hp_expand : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = a α00 + a α10 * z 0 + a α01 * z 1 + a α20 * (z 0) ^ 2 +
        a α11 * (z 0 * z 1) + a α02 * (z 1) ^ 2 := fun z ↦ by
    rw [hp_eq z, huniv]
    have hne : α00 ≠ α10 ∧ α00 ≠ α01 ∧ α00 ≠ α20 ∧ α00 ≠ α11 ∧ α00 ≠ α02 ∧
        α10 ≠ α01 ∧ α10 ≠ α20 ∧ α10 ≠ α11 ∧ α10 ≠ α02 ∧
        α01 ≠ α20 ∧ α01 ≠ α11 ∧ α01 ≠ α02 ∧
        α20 ≠ α11 ∧ α20 ≠ α02 ∧ α11 ≠ α02 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;>
        have h0 := congrFun (congrArg Subtype.val h) 0 <;>
        have h1 := congrFun (congrArg Subtype.val h) 1 <;>
        simp [α00, α10, α01, α20, α11, α02] at h0 h1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne, or_self,
      not_false_eq_true, Finset.sum_singleton, euclideanMonomial_def, Fin.prod_univ_two,
      α00, α10, α01, α20, α11, α02, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0 := (hp_expand (sixPointStencilFinTwo 0)).symm.trans (hvan 0)
  have h1 := (hp_expand (sixPointStencilFinTwo 1)).symm.trans (hvan 1)
  have h2 := (hp_expand (sixPointStencilFinTwo 2)).symm.trans (hvan 2)
  have h3 := (hp_expand (sixPointStencilFinTwo 3)).symm.trans (hvan 3)
  have h4 := (hp_expand (sixPointStencilFinTwo 4)).symm.trans (hvan 4)
  have h5 := (hp_expand (sixPointStencilFinTwo 5)).symm.trans (hvan 5)
  simp only [sixPointStencilFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h0 h1 h2 h3 h4 h5
  have ha00 : a α00 = 0 := by linarith
  have ha10 : a α10 = 0 := by linarith
  have ha01 : a α01 = 0 := by linarith
  have ha20 : a α20 = 0 := by linarith
  have ha11 : a α11 = 0 := by linarith
  have ha02 : a α02 = 0 := by linarith
  ext z
  rw [hp_expand z, ha00, ha10, ha01, ha20, ha11, ha02]
  simp

/-- **Active 2D cubic PHS saddle-point invertibility witness**: for radial cubics $\ell = 3$ and
quadratic augmentation $m = 2$ on `EuclideanSpace ℝ (Fin 2)`, `phsSaddleMatrix 2 3 2` is invertible
on `sixPointStencilFinTwo`. -/
theorem isUnit_phsSaddleMatrix_sixPoint_fin_two_deg_two :
    IsUnit (phsSaddleMatrix 2 3 2 sixPointStencilFinTwo) :=
  (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num)
    injective_sixPointStencilFinTwo).mpr isPolyUnisolventOn_sixPoint_fin_two_deg_two

end Witnesses

end RadialBasis
