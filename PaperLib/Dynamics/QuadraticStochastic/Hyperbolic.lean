module

public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Hyperbolic Fixed Points, Spectral Classification, and Local Attraction

This module develops coordinate Jacobian matrices and Devaney's spectral classification and local
attraction theory for discrete-time dynamical systems $x_{n+1} = F(x_n)$ on finite-dimensional
real coordinate spaces $\iota \to \mathbb{R}$:

1. **Coordinate Jacobian matrix**: `Dynamics.fderivMatrix F p` defined via
   `LinearMap.toMatrix' (fderiv ℝ F p).toLinearMap`, accompanied by entrywise and matrix-vector
   evaluation (`fderivMatrix_apply`, `fderivMatrix_mulVec`), identification from an
   explicit Fréchet derivative (`fderivMatrix_of_hasFDerivAt`,
   `fderivMatrix_eq_of_hasFDerivAt`,
   `differentiableAt_and_fderivMatrix_eq_of_hasFDerivAt`), standard calculus evaluations
   (`fderivMatrix_id`, `fderivMatrix_const`, `fderivMatrix_mulVec_map`,
   `fderivMatrix_smul_id`), and non-differentiable vanishing
   (`fderivMatrix_of_not_differentiableAt`).
2. **Complexified Jacobian spectrum and characteristic determinant criterion**: equivalence between
   membership in `spectrum ℂ (J.map Complex.ofRealHom)`, vanishing of the characteristic
   determinant `(J.map Complex.ofRealHom - μ • 1).det = 0`
   (`mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero`), and existence of a nonzero complex
   eigenvector (`mem_spectrum_map_ofRealHom_iff_exists_mulVec_eq_smul`), together with nonemptiness
   on `[Nonempty ι]` (`nonempty_spectrum_map_ofRealHom`) and explicit diagonal/scalar spectra
   (`spectrum_diagonal_map_ofRealHom`, `mem_spectrum_diagonal_map_ofRealHom_iff`,
   `spectrum_smul_one_map_ofRealHom`).
3. **Devaney spectral classification of fixed points**: `Dynamics.IsHyperbolicFixedPt`,
   `Dynamics.IsSpectralAttractingFixedPt`, `Dynamics.IsSpectralRepellingFixedPt`, and
   `Dynamics.IsSaddleFixedPt` (each guarding `DifferentiableAt ℝ F p` so `fderiv` is never read at
   its non-differentiable junk default), explicit `HasFDerivAt` constructors, mutual exclusivity on
   `[Nonempty ι]`, mixed-eigenvalue saddle characterization
   (`isSaddleFixedPt_iff_exists_lt_one_and_gt_one`), and the exhaustive hyperbolic trichotomy
   (`IsHyperbolicFixedPt.trichotomy`).
4. **Schur stability equivalence and Devaney's Local Attraction Theorem**: equivalence between
   `IsSpectralAttractingFixedPt F p` and Schur stability of `fderivMatrix F p`
   (`isSpectralAttractingFixedPt_iff_isSchurStable`), quantitative local exponential contraction
   (`IsSpectralAttractingFixedPt.exists_norm_iterate_sub_le`), discrete-time local asymptotic and
   Lyapunov stability (`IsSpectralAttractingFixedPt.isDiscreteLocallyAsymptoticallyStable`,
   `IsSpectralAttractingFixedPt.isDiscreteLyapunovStable`), and existence of a neighborhood (and
   open neighborhood) of `p` whose forward orbits converge to `p`
   (`IsSpectralAttractingFixedPt.exists_nhds_tendsto_iterate`,
   `IsSpectralAttractingFixedPt.exists_open_nhds_tendsto_iterate`).
5. **Planar `Fin 2 → ℝ` examples**: explicit attracting, repelling, saddle, and non-hyperbolic
   fixed-point examples at `0 : Fin 2 → ℝ`.

## Main declarations

- `Dynamics.fderivMatrix`, `Dynamics.fderivMatrix_def`,
  `Dynamics.fderivMatrix_apply`, `Dynamics.fderivMatrix_mulVec`,
  `Dynamics.fderivMatrix_of_hasFDerivAt`, `Dynamics.fderivMatrix_eq_of_hasFDerivAt`,
  `Dynamics.differentiableAt_and_fderivMatrix_eq_of_hasFDerivAt`,
  `Dynamics.fderivMatrix_id`, `Dynamics.fderivMatrix_const`,
  `Dynamics.fderivMatrix_mulVec_map`, `Dynamics.fderivMatrix_smul_id`,
  `Dynamics.fderivMatrix_of_not_differentiableAt`.
- `Dynamics.mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero`,
  `Dynamics.mem_spectrum_map_ofRealHom_iff_det_smul_sub_eq_zero`,
  `Dynamics.mem_spectrum_map_ofRealHom_iff_exists_mulVec_eq_smul`,
  `Dynamics.nonempty_spectrum_map_ofRealHom`, `Dynamics.spectrum_diagonal_map_ofRealHom`,
  `Dynamics.mem_spectrum_diagonal_map_ofRealHom_iff`, `Dynamics.spectrum_smul_one_map_ofRealHom`.
- `Dynamics.IsHyperbolicFixedPt`, `Dynamics.IsSpectralAttractingFixedPt`,
  `Dynamics.IsSpectralRepellingFixedPt`, `Dynamics.IsSaddleFixedPt`,
  `Dynamics.isHyperbolicFixedPt_of_hasFDerivAt`,
  `Dynamics.isSpectralAttractingFixedPt_of_hasFDerivAt`,
  `Dynamics.isSpectralRepellingFixedPt_of_hasFDerivAt`,
  `Dynamics.isSaddleFixedPt_of_hasFDerivAt`.
- `Dynamics.IsSpectralAttractingFixedPt.isHyperbolicFixedPt`,
  `Dynamics.IsSpectralRepellingFixedPt.isHyperbolicFixedPt`,
  `Dynamics.IsSaddleFixedPt.isHyperbolicFixedPt`, `Dynamics.IsHyperbolicFixedPt.trichotomy`,
  `Dynamics.not_isSpectralAttractingFixedPt_and_isSpectralRepellingFixedPt`,
  `Dynamics.IsSpectralAttractingFixedPt.not_isSpectralRepellingFixedPt`,
  `Dynamics.IsSpectralRepellingFixedPt.not_isSpectralAttractingFixedPt`,
  `Dynamics.IsSpectralAttractingFixedPt.not_isSaddleFixedPt`,
  `Dynamics.IsSpectralRepellingFixedPt.not_isSaddleFixedPt`,
  `Dynamics.isSaddleFixedPt_iff_exists_lt_one_and_gt_one`.
- `Dynamics.isSpectralAttractingFixedPt_iff_isSchurStable`,
  `Dynamics.IsSpectralAttractingFixedPt.exists_norm_iterate_sub_le`,
  `Dynamics.IsSpectralAttractingFixedPt.isDiscreteLocallyAsymptoticallyStable`,
  `Dynamics.IsSpectralAttractingFixedPt.isDiscreteLyapunovStable`,
  `Dynamics.IsSpectralAttractingFixedPt.exists_nhds_tendsto_iterate`,
  `Dynamics.IsSpectralAttractingFixedPt.exists_open_nhds_tendsto_iterate`.
- `Dynamics.isSpectralAttractingFixedPt_half_smul_finTwo`,
  `Dynamics.isSpectralRepellingFixedPt_two_smul_finTwo`,
  `Dynamics.isSaddleFixedPt_diagHalfTwo_finTwo`,
  `Dynamics.not_isHyperbolicFixedPt_id_finTwo`.

## References

* S. K. Shoyimardonov, *A discrete-time epidemic SISI model*, arXiv:2111.13430 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

namespace Dynamics

/-! ### 1. Coordinate Jacobian matrix and Fréchet derivative API -/

section JacobianMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate **Jacobian matrix** $DF(p) \in M_{\iota \times \iota}(\mathbb{R})$ of a map
`F : (ι → ℝ) → (ι → ℝ)` at `p : ι → ℝ`, defined as `LinearMap.toMatrix' (fderiv ℝ F p).toLinearMap`.
When `F` is differentiable at `p`, multiplication by `fderivMatrix F p` represents the
Fréchet derivative `fderiv ℝ F p`. -/
@[expose]
noncomputable def fderivMatrix (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F p).toLinearMap

/-- Definitional unfolding of `Dynamics.fderivMatrix`. -/
theorem fderivMatrix_def (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    fderivMatrix F p = LinearMap.toMatrix' (fderiv ℝ F p).toLinearMap := rfl

/-- Entrywise evaluation of `Dynamics.fderivMatrix` on standard basis vectors
`Pi.single j 1`. -/
@[simp, grind =]
theorem fderivMatrix_apply (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) (i j : ι) :
    fderivMatrix F p i j = fderiv ℝ F p (Pi.single j 1) i := by
  rw [fderivMatrix_def, LinearMap.toMatrix'_apply]
  rfl

/-- Matrix-vector multiplication by `Dynamics.fderivMatrix F p` reproduces
`fderiv ℝ F p v`. -/
@[simp, grind =]
theorem fderivMatrix_mulVec (F : (ι → ℝ) → (ι → ℝ)) (p v : ι → ℝ) :
    fderivMatrix F p *ᵥ v = fderiv ℝ F p v := by
  rw [fderivMatrix_def, LinearMap.toMatrix'_mulVec]
  rfl

/-- Computing `Dynamics.fderivMatrix F p` from an explicit Fréchet derivative
`HasFDerivAt F L p`. -/
theorem fderivMatrix_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {p : ι → ℝ} (hF : HasFDerivAt F L p) :
    fderivMatrix F p = LinearMap.toMatrix' L.toLinearMap := by
  rw [fderivMatrix_def, hF.fderiv]

/-- If `F` has Fréchet derivative `(Matrix.mulVecLin J).toContinuousLinearMap` at `p`, then
`fderivMatrix F p = J`. -/
theorem fderivMatrix_eq_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {J : Matrix ι ι ℝ}
    {p : ι → ℝ} (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p) :
    fderivMatrix F p = J := by
  rw [fderivMatrix_of_hasFDerivAt hF]
  exact Matrix.toMatrix'_mulVecLin J

/-- Bundled differentiability and Jacobian identification from
`HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p`. -/
theorem differentiableAt_and_fderivMatrix_eq_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)}
    {J : Matrix ι ι ℝ} {p : ι → ℝ}
    (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p) :
    DifferentiableAt ℝ F p ∧ fderivMatrix F p = J :=
  ⟨hF.differentiableAt, fderivMatrix_eq_of_hasFDerivAt hF⟩

/-- The Jacobian matrix of the identity map on `ι → ℝ` is the identity matrix `1`. -/
@[simp, grind =]
theorem fderivMatrix_id (p : ι → ℝ) :
    fderivMatrix (id : (ι → ℝ) → (ι → ℝ)) p = 1 := by
  rw [fderivMatrix_of_hasFDerivAt (hasFDerivAt_id p)]
  exact LinearMap.toMatrix'_id

/-- The Jacobian matrix of a constant map on `ι → ℝ` is `0`. -/
@[simp]
theorem fderivMatrix_const (c p : ι → ℝ) :
    fderivMatrix (fun _ : ι → ℝ ↦ c) p = 0 := by
  rw [fderivMatrix_of_hasFDerivAt (hasFDerivAt_const c p)]
  simp

/-- The Jacobian matrix of the linear map `x ↦ J *ᵥ x` equals `J` at every point `p`. -/
@[simp, grind =]
theorem fderivMatrix_mulVec_map (J : Matrix ι ι ℝ) (p : ι → ℝ) :
    fderivMatrix (fun x : ι → ℝ ↦ J *ᵥ x) p = J :=
  fderivMatrix_eq_of_hasFDerivAt (Matrix.mulVecLin J).toContinuousLinearMap.hasFDerivAt

/-- The Jacobian matrix of scalar multiplication `x ↦ c • x` on `ι → ℝ` equals `c • 1`. -/
@[simp, grind =]
theorem fderivMatrix_smul_id (c : ℝ) (p : ι → ℝ) :
    fderivMatrix (fun x : ι → ℝ ↦ c • x) p = c • 1 := by
  have hfun : (fun x : ι → ℝ ↦ c • x) = (fun x : ι → ℝ ↦ (c • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
    ext x i
    simp [Matrix.smul_mulVec]
  rw [hfun, fderivMatrix_mulVec_map]

/-- When `F` is not differentiable at `p`, `fderivMatrix F p` vanishes because
`fderiv ℝ F p = 0`. -/
theorem fderivMatrix_of_not_differentiableAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (hF : ¬ DifferentiableAt ℝ F p) :
    fderivMatrix F p = 0 := by
  rw [fderivMatrix_def, fderiv_zero_of_not_differentiableAt hF]
  simp

end JacobianMatrix

/-! ### 2. Complexified matrix spectrum and characteristic determinant criterion -/

section ComplexSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Characteristic determinant criterion for complex eigenvalues**: a complex scalar `μ : ℂ` lies
in `spectrum ℂ (J.map Complex.ofRealHom)` if and only if
`(J.map Complex.ofRealHom - μ • 1).det = 0`. -/
theorem mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero {J : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ↔
      (J.map Complex.ofRealHom - μ • 1).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : μ • (1 : Matrix ι ι ℂ) - J.map Complex.ofRealHom =
      -(J.map Complex.ofRealHom - μ • 1) := by abel
  rw [hneg, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Symmetric sign form of `mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero`: `μ` lies in
`spectrum ℂ (J.map Complex.ofRealHom)` if and only if
`(μ • 1 - J.map Complex.ofRealHom).det = 0`. -/
theorem mem_spectrum_map_ofRealHom_iff_det_smul_sub_eq_zero {J : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ↔
      (μ • 1 - J.map Complex.ofRealHom).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Eigenvector characterization of `spectrum ℂ (J.map Complex.ofRealHom)`: `μ` belongs to the
complexified spectrum of `J` if and only if `J.map Complex.ofRealHom *ᵥ v = μ • v` for some nonzero
`v : ι → ℂ`. -/
theorem mem_spectrum_map_ofRealHom_iff_exists_mulVec_eq_smul {J : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ J.map Complex.ofRealHom *ᵥ v = μ • v :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul

/-- Over a nonempty finite index type `ι`, the complexified spectrum
`spectrum ℂ (J.map Complex.ofRealHom)` is nonempty. -/
theorem nonempty_spectrum_map_ofRealHom [Nonempty ι] (J : Matrix ι ι ℝ) :
    (spectrum ℂ (J.map Complex.ofRealHom)).Nonempty := by
  open scoped Matrix.Norms.Frobenius in
  exact spectrum.nonempty (J.map Complex.ofRealHom)

/-- A complex scalar `μ` belongs to `spectrum ℂ ((Matrix.diagonal d).map Complex.ofRealHom)` if and
only if `μ = (d i : ℂ)` for some coordinate `i : ι`. -/
theorem mem_spectrum_diagonal_map_ofRealHom_iff {d : ι → ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ ((Matrix.diagonal d).map Complex.ofRealHom) ↔
      ∃ i : ι, (d i : ℂ) = μ := by
  rw [mem_spectrum_map_ofRealHom_iff_det_sub_smul_eq_zero]
  have hdiag : (Matrix.diagonal d).map Complex.ofRealHom - μ • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i : ι ↦ (d i : ℂ) - μ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- The complexified spectrum of a real diagonal matrix `Matrix.diagonal d` equals the range of its
diagonal entries cast to `ℂ`. -/
theorem spectrum_diagonal_map_ofRealHom (d : ι → ℝ) :
    spectrum ℂ ((Matrix.diagonal d).map Complex.ofRealHom) =
      Set.range (fun i : ι ↦ (d i : ℂ)) := by
  ext μ
  exact mem_spectrum_diagonal_map_ofRealHom_iff

/-- Over a nonempty finite index type `ι`, the complexified spectrum of the scalar matrix
`c • (1 : Matrix ι ι ℝ)` is the singleton `{(c : ℂ)}`. -/
@[simp]
theorem spectrum_smul_one_map_ofRealHom [Nonempty ι] (c : ℝ) :
    spectrum ℂ ((c • (1 : Matrix ι ι ℝ)).map Complex.ofRealHom) = {(c : ℂ)} := by
  have hdiag : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, spectrum_diagonal_map_ofRealHom, Set.range_const]

end ComplexSpectrum

/-! ### 3. Devaney spectral classification of fixed points and trichotomy -/

section SpectralClassification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A point `p : ι → ℝ` is a **hyperbolic fixed point** of `F : (ι → ℝ) → (ι → ℝ)` if `F p = p`,
`F` is differentiable at `p`, and no complex eigenvalue of `fderivMatrix F p` lies on the unit
circle (`‖μ‖ ≠ 1`). -/
@[expose]
def IsHyperbolicFixedPt (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ ≠ 1

/-- Definitional unfolding of `Dynamics.IsHyperbolicFixedPt`. -/
theorem isHyperbolicFixedPt_def (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    IsHyperbolicFixedPt F p =
      (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ ≠ 1) := rfl

/-- Characterization of `Dynamics.IsHyperbolicFixedPt`. -/
theorem isHyperbolicFixedPt_iff {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsHyperbolicFixedPt F p ↔
      Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ ≠ 1 := Iff.rfl

/-- Extract `Function.IsFixedPt F p` from `IsHyperbolicFixedPt F p`. -/
theorem IsHyperbolicFixedPt.isFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsHyperbolicFixedPt F p) : Function.IsFixedPt F p := h.1

/-- Extract `DifferentiableAt ℝ F p` from `IsHyperbolicFixedPt F p`. -/
theorem IsHyperbolicFixedPt.differentiableAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsHyperbolicFixedPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Extract `‖μ‖ ≠ 1` on `spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)` from
`IsHyperbolicFixedPt F p`. -/
theorem IsHyperbolicFixedPt.norm_ne_one {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsHyperbolicFixedPt F p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)) : ‖μ‖ ≠ 1 :=
  h.2.2 μ hμ

/-- A point `p : ι → ℝ` is a **spectrally attracting fixed point** (hyperbolic sink) of
`F : (ι → ℝ) → (ι → ℝ)` if `F p = p`, `F` is differentiable at `p`, and every complex eigenvalue of
`fderivMatrix F p` lies strictly inside the open unit disk (`‖μ‖ < 1`). -/
@[expose]
def IsSpectralAttractingFixedPt (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ < 1

/-- Definitional unfolding of `Dynamics.IsSpectralAttractingFixedPt`. -/
theorem isSpectralAttractingFixedPt_def (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    IsSpectralAttractingFixedPt F p =
      (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ < 1) := rfl

/-- Characterization of `Dynamics.IsSpectralAttractingFixedPt`. -/
theorem isSpectralAttractingFixedPt_iff {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsSpectralAttractingFixedPt F p ↔
      Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ‖ < 1 := Iff.rfl

/-- Extract `Function.IsFixedPt F p` from `IsSpectralAttractingFixedPt F p`. -/
theorem IsSpectralAttractingFixedPt.isFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) : Function.IsFixedPt F p := h.1

/-- Extract `DifferentiableAt ℝ F p` from `IsSpectralAttractingFixedPt F p`. -/
theorem IsSpectralAttractingFixedPt.differentiableAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Extract `‖μ‖ < 1` on `spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)` from
`IsSpectralAttractingFixedPt F p`. -/
theorem IsSpectralAttractingFixedPt.norm_lt_one {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)) : ‖μ‖ < 1 :=
  h.2.2 μ hμ

/-- A point `p : ι → ℝ` is a **spectrally repelling fixed point** (hyperbolic source) of
`F : (ι → ℝ) → (ι → ℝ)` if `F p = p`, `F` is differentiable at `p`, and every complex eigenvalue of
`fderivMatrix F p` lies strictly outside the closed unit disk (`1 < ‖μ‖`). -/
@[expose]
def IsSpectralRepellingFixedPt (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), 1 < ‖μ‖

/-- Definitional unfolding of `Dynamics.IsSpectralRepellingFixedPt`. -/
theorem isSpectralRepellingFixedPt_def (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    IsSpectralRepellingFixedPt F p =
      (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), 1 < ‖μ‖) := rfl

/-- Characterization of `Dynamics.IsSpectralRepellingFixedPt`. -/
theorem isSpectralRepellingFixedPt_iff {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsSpectralRepellingFixedPt F p ↔
      Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        ∀ μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), 1 < ‖μ‖ := Iff.rfl

/-- Extract `Function.IsFixedPt F p` from `IsSpectralRepellingFixedPt F p`. -/
theorem IsSpectralRepellingFixedPt.isFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralRepellingFixedPt F p) : Function.IsFixedPt F p := h.1

/-- Extract `DifferentiableAt ℝ F p` from `IsSpectralRepellingFixedPt F p`. -/
theorem IsSpectralRepellingFixedPt.differentiableAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralRepellingFixedPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Extract `1 < ‖μ‖` on `spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)` from
`IsSpectralRepellingFixedPt F p`. -/
theorem IsSpectralRepellingFixedPt.one_lt_norm {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralRepellingFixedPt F p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom)) : 1 < ‖μ‖ :=
  h.2.2 μ hμ

/-- A point `p : ι → ℝ` is a **saddle fixed point** of `F : (ι → ℝ) → (ι → ℝ)` if it is a hyperbolic
fixed point that is neither spectrally attracting nor spectrally repelling. -/
@[expose]
def IsSaddleFixedPt (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : Prop :=
  IsHyperbolicFixedPt F p ∧ ¬ IsSpectralAttractingFixedPt F p ∧
    ¬ IsSpectralRepellingFixedPt F p

/-- Definitional unfolding of `Dynamics.IsSaddleFixedPt`. -/
theorem isSaddleFixedPt_def (F : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    IsSaddleFixedPt F p =
      (IsHyperbolicFixedPt F p ∧ ¬ IsSpectralAttractingFixedPt F p ∧
        ¬ IsSpectralRepellingFixedPt F p) := rfl

/-- Characterization of `Dynamics.IsSaddleFixedPt`. -/
theorem isSaddleFixedPt_iff {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsSaddleFixedPt F p ↔
      IsHyperbolicFixedPt F p ∧ ¬ IsSpectralAttractingFixedPt F p ∧
        ¬ IsSpectralRepellingFixedPt F p := Iff.rfl

/-- Every saddle fixed point is a hyperbolic fixed point. -/
theorem IsSaddleFixedPt.isHyperbolicFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSaddleFixedPt F p) : IsHyperbolicFixedPt F p := h.1

/-- Extract `Function.IsFixedPt F p` from `IsSaddleFixedPt F p`. -/
theorem IsSaddleFixedPt.isFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSaddleFixedPt F p) : Function.IsFixedPt F p := h.1.1

/-- Extract `DifferentiableAt ℝ F p` from `IsSaddleFixedPt F p`. -/
theorem IsSaddleFixedPt.differentiableAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSaddleFixedPt F p) : DifferentiableAt ℝ F p := h.1.2.1

/-- A saddle fixed point is not spectrally attracting. -/
theorem IsSaddleFixedPt.not_isSpectralAttractingFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSaddleFixedPt F p) : ¬ IsSpectralAttractingFixedPt F p := h.2.1

/-- A saddle fixed point is not spectrally repelling. -/
theorem IsSaddleFixedPt.not_isSpectralRepellingFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSaddleFixedPt F p) : ¬ IsSpectralRepellingFixedPt F p := h.2.2

/-- Every spectrally attracting fixed point is hyperbolic. -/
theorem IsSpectralAttractingFixedPt.isHyperbolicFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) : IsHyperbolicFixedPt F p :=
  ⟨h.1, h.2.1, fun μ hμ ↦ (h.2.2 μ hμ).ne⟩

/-- Every spectrally repelling fixed point is hyperbolic. -/
theorem IsSpectralRepellingFixedPt.isHyperbolicFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralRepellingFixedPt F p) : IsHyperbolicFixedPt F p :=
  ⟨h.1, h.2.1, fun μ hμ ↦ (h.2.2 μ hμ).ne'⟩

/-- A spectrally attracting fixed point is not a saddle fixed point. -/
theorem IsSpectralAttractingFixedPt.not_isSaddleFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) : ¬ IsSaddleFixedPt F p :=
  fun hs ↦ hs.2.1 h

/-- A spectrally repelling fixed point is not a saddle fixed point. -/
theorem IsSpectralRepellingFixedPt.not_isSaddleFixedPt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralRepellingFixedPt F p) : ¬ IsSaddleFixedPt F p :=
  fun hs ↦ hs.2.2 h

/-- **Devaney's hyperbolic fixed-point trichotomy**: every hyperbolic fixed point is spectrally
attracting, spectrally repelling, or a saddle fixed point. -/
theorem IsHyperbolicFixedPt.trichotomy {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsHyperbolicFixedPt F p) :
    IsSpectralAttractingFixedPt F p ∨ IsSpectralRepellingFixedPt F p ∨ IsSaddleFixedPt F p := by
  by_cases hattr : IsSpectralAttractingFixedPt F p
  · exact Or.inl hattr
  · by_cases hrep : IsSpectralRepellingFixedPt F p
    · exact Or.inr (Or.inl hrep)
    · exact Or.inr (Or.inr ⟨h, hattr, hrep⟩)

/-- Over a nonempty finite index type `ι`, no point `p : ι → ℝ` can be simultaneously spectrally
attracting and spectrally repelling for `F`. -/
theorem not_isSpectralAttractingFixedPt_and_isSpectralRepellingFixedPt [Nonempty ι]
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    ¬ (IsSpectralAttractingFixedPt F p ∧ IsSpectralRepellingFixedPt F p) := by
  rintro ⟨hattr, hrep⟩
  obtain ⟨μ, hμ⟩ := nonempty_spectrum_map_ofRealHom (fderivMatrix F p)
  exact ((hattr.norm_lt_one hμ).trans (hrep.one_lt_norm hμ)).false

/-- Over a nonempty finite index type `ι`, a spectrally attracting fixed point is not spectrally
repelling. -/
theorem IsSpectralAttractingFixedPt.not_isSpectralRepellingFixedPt [Nonempty ι]
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralAttractingFixedPt F p) :
    ¬ IsSpectralRepellingFixedPt F p :=
  fun hrep ↦ not_isSpectralAttractingFixedPt_and_isSpectralRepellingFixedPt ⟨h, hrep⟩

/-- Over a nonempty finite index type `ι`, a spectrally repelling fixed point is not spectrally
attracting. -/
theorem IsSpectralRepellingFixedPt.not_isSpectralAttractingFixedPt [Nonempty ι]
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralRepellingFixedPt F p) :
    ¬ IsSpectralAttractingFixedPt F p :=
  fun hattr ↦ not_isSpectralAttractingFixedPt_and_isSpectralRepellingFixedPt ⟨hattr, h⟩

/-- **Mixed-eigenvalue characterization of saddle fixed points**: `p` is a saddle fixed point of `F`
if and only if `p` is a hyperbolic fixed point whose complexified Jacobian spectrum contains both an
eigenvalue `μ₁` strictly inside the unit circle (`‖μ₁‖ < 1`) and an eigenvalue `μ₂` strictly outside
the unit circle (`1 < ‖μ₂‖`). -/
theorem isSaddleFixedPt_iff_exists_lt_one_and_gt_one {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsSaddleFixedPt F p ↔
      IsHyperbolicFixedPt F p ∧
        (∃ μ₁ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), ‖μ₁‖ < 1) ∧
        (∃ μ₂ ∈ spectrum ℂ ((fderivMatrix F p).map Complex.ofRealHom), 1 < ‖μ₂‖) := by
  constructor
  · rintro ⟨hhyp, hnattr, hnrep⟩
    refine ⟨hhyp, ?_, ?_⟩
    · rw [isSpectralRepellingFixedPt_iff] at hnrep
      push Not at hnrep
      obtain ⟨μ₁, hμ₁, hle⟩ := hnrep hhyp.1 hhyp.2.1
      exact ⟨μ₁, hμ₁, lt_of_le_of_ne hle (hhyp.norm_ne_one hμ₁)⟩
    · rw [isSpectralAttractingFixedPt_iff] at hnattr
      push Not at hnattr
      obtain ⟨μ₂, hμ₂, hge⟩ := hnattr hhyp.1 hhyp.2.1
      exact ⟨μ₂, hμ₂, lt_of_le_of_ne hge (hhyp.norm_ne_one hμ₂).symm⟩
  · rintro ⟨hhyp, ⟨μ₁, hμ₁, hlt⟩, ⟨μ₂, hμ₂, hgt⟩⟩
    refine ⟨hhyp, ?_, ?_⟩
    · intro hattr
      exact ((hattr.norm_lt_one hμ₂).trans hgt).false
    · intro hrep
      exact (hlt.trans (hrep.one_lt_norm hμ₁)).false

/-- Constructor for `IsHyperbolicFixedPt` from an explicit matrix Fréchet derivative
`HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p`. -/
theorem isHyperbolicFixedPt_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    {J : Matrix ι ι ℝ} (hfix : Function.IsFixedPt F p)
    (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p)
    (hspec : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ‖ ≠ 1) :
    IsHyperbolicFixedPt F p := by
  refine ⟨hfix, hF.differentiableAt, ?_⟩
  rwa [fderivMatrix_eq_of_hasFDerivAt hF]

/-- Constructor for `IsSpectralAttractingFixedPt` from an explicit matrix Fréchet derivative
`HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p`. -/
theorem isSpectralAttractingFixedPt_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    {J : Matrix ι ι ℝ} (hfix : Function.IsFixedPt F p)
    (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p)
    (hspec : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ‖ < 1) :
    IsSpectralAttractingFixedPt F p := by
  refine ⟨hfix, hF.differentiableAt, ?_⟩
  rwa [fderivMatrix_eq_of_hasFDerivAt hF]

/-- Constructor for `IsSpectralRepellingFixedPt` from an explicit matrix Fréchet derivative
`HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p`. -/
theorem isSpectralRepellingFixedPt_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    {J : Matrix ι ι ℝ} (hfix : Function.IsFixedPt F p)
    (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p)
    (hspec : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖μ‖) :
    IsSpectralRepellingFixedPt F p := by
  refine ⟨hfix, hF.differentiableAt, ?_⟩
  rwa [fderivMatrix_eq_of_hasFDerivAt hF]

/-- Constructor for `IsSaddleFixedPt` from an explicit matrix Fréchet derivative
`HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p` and eigenvalues strictly inside and
strictly outside the unit circle. -/
theorem isSaddleFixedPt_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    {J : Matrix ι ι ℝ} (hfix : Function.IsFixedPt F p)
    (hF : HasFDerivAt F (Matrix.mulVecLin J).toContinuousLinearMap p)
    (hhyp : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ‖ ≠ 1)
    (h_lt : ∃ μ₁ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ₁‖ < 1)
    (h_gt : ∃ μ₂ ∈ spectrum ℂ (J.map Complex.ofRealHom), 1 < ‖μ₂‖) :
    IsSaddleFixedPt F p := by
  rw [isSaddleFixedPt_iff_exists_lt_one_and_gt_one, fderivMatrix_eq_of_hasFDerivAt hF]
  exact ⟨isHyperbolicFixedPt_of_hasFDerivAt hfix hF hhyp, h_lt, h_gt⟩

end SpectralClassification

/-! ### 4. Schur stability equivalence and Devaney's Local Attraction Theorem -/

section LocalAttraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Schur characterization of spectrally attracting fixed points**: `p` is a spectrally
attracting fixed point of `F` if and only if `F p = p`, `F` is differentiable at `p`, and
`fderivMatrix F p` is Schur stable (`(fderivMatrix F p) ^ k → 0`). -/
theorem isSpectralAttractingFixedPt_iff_isSchurStable {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} :
    IsSpectralAttractingFixedPt F p ↔
      Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
        (fderivMatrix F p).IsSchurStable := by
  rw [isSpectralAttractingFixedPt_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]

/-- **Quantitative local exponential contraction at a spectrally attracting fixed point**: there
exist `δ > 0`, `C > 0`, and `γ ∈ (0, 1)` such that `‖F^[n] x - p‖ ≤ C * γ ^ n * ‖x - p‖` for every
`x : ι → ℝ` with `‖x - p‖ < δ` and all `n : ℕ`. -/
theorem IsSpectralAttractingFixedPt.exists_norm_iterate_sub_le {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ}
    (h : IsSpectralAttractingFixedPt F p) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : ι → ℝ, ‖x - p‖ < δ → ∀ n : ℕ,
        ‖F^[n] x - p‖ ≤ C * γ ^ n * ‖x - p‖ := by
  have hschur : (fderivMatrix F p).IsSchurStable :=
    (isSpectralAttractingFixedPt_iff_isSchurStable.mp h).2.2
  exact exists_norm_iterate_sub_le_of_hasFDerivAt_of_isSchurStable h.1 h.2.1.hasFDerivAt
    (fun v ↦ (fderivMatrix_mulVec F p v).symm) hschur

/-- **Devaney's Local Attraction Theorem (asymptotic stability form)**: every spectrally attracting
fixed point `p` of `F : (ι → ℝ) → (ι → ℝ)` is discrete-time locally asymptotically stable. -/
theorem IsSpectralAttractingFixedPt.isDiscreteLocallyAsymptoticallyStable
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralAttractingFixedPt F p) :
    IsDiscreteLocallyAsymptoticallyStable F p := by
  have hschur : (LinearMap.toMatrix' (fderiv ℝ F p).toLinearMap).IsSchurStable := by
    rw [← fderivMatrix_def]
    exact (isSpectralAttractingFixedPt_iff_isSchurStable.mp h).2.2
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix' h.1 h.2.1.hasFDerivAt
    hschur

/-- Every spectrally attracting fixed point `p` of `F : (ι → ℝ) → (ι → ℝ)` is discrete-time
Lyapunov stable. -/
theorem IsSpectralAttractingFixedPt.isDiscreteLyapunovStable
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralAttractingFixedPt F p) :
    IsDiscreteLyapunovStable F p :=
  h.isDiscreteLocallyAsymptoticallyStable.isDiscreteLyapunovStable

/-- **Devaney's Local Attraction Theorem (neighborhood filter form)**: if `p` is a spectrally
attracting fixed point of `F`, there exists a neighborhood `U ∈ 𝓝 p` such that `F^[n] x → p` as
`n → ∞` for every `x ∈ U`. -/
theorem IsSpectralAttractingFixedPt.exists_nhds_tendsto_iterate
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralAttractingFixedPt F p) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, Filter.Tendsto (fun n : ℕ ↦ F^[n] x) Filter.atTop (𝓝 p) :=
  h.isDiscreteLocallyAsymptoticallyStable.exists_mem_nhds_tendsto

/-- **Devaney's Local Attraction Theorem (open neighborhood form)**: if `p` is a spectrally
attracting fixed point of `F`, there exists an open set `U : Set (ι → ℝ)` with `p ∈ U` such that
`F^[n] x → p` as `n → ∞` for every `x ∈ U`. -/
theorem IsSpectralAttractingFixedPt.exists_open_nhds_tendsto_iterate
    {F : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} (h : IsSpectralAttractingFixedPt F p) :
    ∃ U : Set (ι → ℝ),
      IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, Filter.Tendsto (fun n : ℕ ↦ F^[n] x) Filter.atTop (𝓝 p) := by
  obtain ⟨W, hW, hattr⟩ := h.exists_nhds_tendsto_iterate
  obtain ⟨U, hUW, hU_open, hpU⟩ := mem_nhds_iff.mp hW
  exact ⟨U, hU_open, hpU, fun x hxU ↦ hattr x (hUW hxU)⟩

end LocalAttraction

/-! ### 5. Planar `Fin 2 → ℝ` examples -/

section PlanarExamples

/-- Attracting planar example: the contraction `x ↦ (1 / 2 : ℝ) • x` on `Fin 2 → ℝ` has a
spectrally attracting fixed point at `0`. -/
theorem isSpectralAttractingFixedPt_half_smul_finTwo :
    IsSpectralAttractingFixedPt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hfun : (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) = (fun x : Fin 2 → ℝ ↦ J *ᵥ x) := by
    ext x i
    simp [J, Matrix.smul_mulVec]
  rw [hfun]
  refine isSpectralAttractingFixedPt_of_hasFDerivAt (by simp [Function.IsFixedPt])
    (Matrix.mulVecLin J).toContinuousLinearMap.hasFDerivAt ?_
  intro μ hμ
  rw [spectrum_smul_one_map_ofRealHom, Set.mem_singleton_iff] at hμ
  rw [hμ]
  norm_num

/-- Repelling planar example: the expansion `x ↦ (2 : ℝ) • x` on `Fin 2 → ℝ` has a spectrally
repelling fixed point at `0`. -/
theorem isSpectralRepellingFixedPt_two_smul_finTwo :
    IsSpectralRepellingFixedPt (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hfun : (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) = (fun x : Fin 2 → ℝ ↦ J *ᵥ x) := by
    ext x i
    simp [J, Matrix.smul_mulVec]
  rw [hfun]
  refine isSpectralRepellingFixedPt_of_hasFDerivAt (by simp [Function.IsFixedPt])
    (Matrix.mulVecLin J).toContinuousLinearMap.hasFDerivAt ?_
  intro μ hμ
  rw [spectrum_smul_one_map_ofRealHom, Set.mem_singleton_iff] at hμ
  rw [hμ]
  norm_num

/-- Saddle planar example: the hyperbolic diagonal map `x ↦ ![(1 / 2 : ℝ) * x 0, 2 * x 1]` on
`Fin 2 → ℝ` has a saddle fixed point at `0` with eigenvalues `1 / 2` and `2`. -/
theorem isSaddleFixedPt_diagHalfTwo_finTwo :
    IsSaddleFixedPt (fun x : Fin 2 → ℝ ↦ ![(1 / 2 : ℝ) * x 0, 2 * x 1]) 0 := by
  let d : Fin 2 → ℝ := ![1 / 2, 2]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hfun : (fun x : Fin 2 → ℝ ↦ ![(1 / 2 : ℝ) * x 0, 2 * x 1]) =
      (fun x : Fin 2 → ℝ ↦ J *ᵥ x) := by
    ext x i
    fin_cases i <;> simp [J, d, Matrix.mulVec_diagonal]
  rw [hfun]
  refine isSaddleFixedPt_of_hasFDerivAt (by simp [Function.IsFixedPt])
    (Matrix.mulVecLin J).toContinuousLinearMap.hasFDerivAt ?_ ?_ ?_
  · intro μ hμ
    rw [spectrum_diagonal_map_ofRealHom, Set.mem_range] at hμ
    obtain ⟨i, rfl⟩ := hμ
    fin_cases i <;> norm_num [d]
  · refine ⟨(1 / 2 : ℂ), ?_, by norm_num⟩
    rw [spectrum_diagonal_map_ofRealHom, Set.mem_range]
    exact ⟨0, by norm_num [d]⟩
  · refine ⟨(2 : ℂ), ?_, by norm_num⟩
    rw [spectrum_diagonal_map_ofRealHom, Set.mem_range]
    exact ⟨1, by norm_num [d]⟩

/-- Non-hyperbolic planar example: `0 : Fin 2 → ℝ` is a differentiable fixed point of `id` whose
Jacobian has unit-modulus eigenvalue `1`, so `¬ IsHyperbolicFixedPt id 0`. -/
theorem not_isHyperbolicFixedPt_id_finTwo :
    ¬ IsHyperbolicFixedPt (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) 0 := by
  intro hhyp
  have hmem : (1 : ℂ) ∈ spectrum ℂ ((fderivMatrix (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) 0).map
      Complex.ofRealHom) := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
    rw [fderivMatrix_id, hone, spectrum_smul_one_map_ofRealHom]
    simp
  have hne := hhyp.norm_ne_one hmem
  norm_num at hne

end PlanarExamples

end Dynamics
