/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.IndirectLyapunov

import PaperLib.Analysis.ODE.FirstInstability
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Hyperbolic Saddles for Autonomous Ordinary Differential Equations

This module develops spectral and dynamical characterizations of hyperbolic saddle equilibria for
autonomous ordinary differential equations `x'(t) = f(x(t))` on finite-dimensional real normed
spaces:

1. **Spectrally hyperbolic saddle matrices**:
   `Matrix.IsSpectrallyHyperbolicSaddle`, requiring `M.IsSpectrallyHyperbolic` together with at
   least one characteristic root of strictly positive real part and at least one characteristic
   root of strictly negative real part, with non-Hurwitz stability, similarity invariance
   `Matrix.isSpectrallyHyperbolicSaddle_conj_iff`, and coordinate/Euclidean operator bridges.
2. **Hyperbolic saddle equilibria and forward/backward instability**:
   `ODE.IsHyperbolicSaddle`, equivalence invariance `ODE.isHyperbolicSaddle_conj_iff`,
   matrix-Jacobian (`ι → ℝ`) and Euclidean-Jacobian (`EuclideanSpace ℝ ι`) characterizations,
   forward-time Chetaev instability (`ODE.IsHyperbolicSaddle.not_isLyapunovStable_of_contDiffAt`
   and `ODE.IsHyperbolicSaddle.not_isLyapunovStable_of_hasFDerivAt_locallyLipschitz`), and
   backward-time instability (`ODE.IsHyperbolicSaddle.not_isLyapunovStable_neg_of_contDiffAt`).
3. **Non-vacuity and sharpness witnesses**:
   explicit planar linear benchmarks distinguishing a hyperbolic saddle `(x, -y)` from a
   hyperbolic sink `(-x, -2y)`, a hyperbolic source `(x, 2y)`, and a non-hyperbolic equilibrium
   `(x, 0)`.

## Main declarations

* `Matrix.IsSpectrallyHyperbolicSaddle`, `Matrix.isSpectrallyHyperbolicSaddle_def`,
  `Matrix.isSpectrallyHyperbolicSaddle_iff`,
  `Matrix.IsSpectrallyHyperbolicSaddle.isSpectrallyHyperbolic`,
  `Matrix.IsSpectrallyHyperbolicSaddle.exists_re_pos`,
  `Matrix.IsSpectrallyHyperbolicSaddle.exists_re_neg`,
  `Matrix.IsSpectrallyHyperbolicSaddle.not_isHurwitzStable`,
  `Matrix.isSpectrallyHyperbolicSaddle_toContinuousLinearMap_mulVecLin_iff`,
  `Matrix.isSpectrallyHyperbolicSaddle_toEuclideanCLM_iff`,
  `Matrix.isSpectrallyHyperbolicSaddle_conj_iff`.
* `ODE.IsHyperbolicSaddle`, `ODE.isHyperbolicSaddle_def`, `ODE.isHyperbolicSaddle_iff`,
  `ODE.isHyperbolicSaddle_of_hasFDerivAt`, `ODE.IsHyperbolicSaddle.apply_eq_zero`,
  `ODE.IsHyperbolicSaddle.isHyperbolicEquilibrium`, `ODE.isHyperbolicSaddle_conj_iff`,
  `ODE.isHyperbolicSaddle_matrix_iff`, `ODE.isHyperbolicSaddle_euclidean_iff`,
  `ODE.IsHyperbolicSaddle.not_isLyapunovStable_of_hasFDerivAt_locallyLipschitz`,
  `ODE.IsHyperbolicSaddle.not_isLyapunovStable_of_contDiffAt`,
  `ODE.IsHyperbolicSaddle.not_isLyapunovStable_neg_of_contDiffAt`.
* `ODE.isHyperbolicSaddle_stdSaddle_finTwo`, `ODE.not_isHyperbolicSaddle_attracting_finTwo`,
  `ODE.not_isHyperbolicSaddle_repelling_finTwo`,
  `ODE.not_isHyperbolicSaddle_nonHyperbolic_finTwo`.

## References

* Rasulov Xaydar Raupovich, *Qualitative analysis of strictly non-Volterra quadratic dynamical
  systems with continuous time*, arXiv:2211.06186 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped NNReal

/-! ### 1. Spectrally Hyperbolic Saddle Matrices -/

namespace Matrix

section SpectralSaddle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` is a **spectrally hyperbolic saddle** if it is spectrally
hyperbolic (no eigenvalue on the imaginary axis) and its characteristic polynomial has at least
one complex root with strictly positive real part and at least one complex root with strictly
negative real part. -/
def IsSpectrallyHyperbolicSaddle (M : Matrix ι ι ℝ) : Prop :=
  M.IsSpectrallyHyperbolic ∧
    (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re) ∧
    (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re < 0)

/-- Definitional expansion of `Matrix.IsSpectrallyHyperbolicSaddle`. -/
theorem isSpectrallyHyperbolicSaddle_def (M : Matrix ι ι ℝ) :
    M.IsSpectrallyHyperbolicSaddle =
      (M.IsSpectrallyHyperbolic ∧
        (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re) ∧
        (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re < 0)) := by rfl

/-- Characterization of `Matrix.IsSpectrallyHyperbolicSaddle`. -/
@[simp, grind =]
theorem isSpectrallyHyperbolicSaddle_iff {M : Matrix ι ι ℝ} :
    M.IsSpectrallyHyperbolicSaddle ↔
      M.IsSpectrallyHyperbolic ∧
        (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re) ∧
        (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re < 0) :=
  Iff.rfl

/-- Every spectrally hyperbolic saddle matrix is spectrally hyperbolic. -/
theorem IsSpectrallyHyperbolicSaddle.isSpectrallyHyperbolic {M : Matrix ι ι ℝ}
    (hM : M.IsSpectrallyHyperbolicSaddle) :
    M.IsSpectrallyHyperbolic :=
  hM.1

/-- A spectrally hyperbolic saddle matrix has an eigenvalue with strictly positive real part. -/
theorem IsSpectrallyHyperbolicSaddle.exists_re_pos {M : Matrix ι ι ℝ}
    (hM : M.IsSpectrallyHyperbolicSaddle) :
    ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re :=
  hM.2.1

/-- A spectrally hyperbolic saddle matrix has an eigenvalue with strictly negative real part. -/
theorem IsSpectrallyHyperbolicSaddle.exists_re_neg {M : Matrix ι ι ℝ}
    (hM : M.IsSpectrallyHyperbolicSaddle) :
    ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re < 0 :=
  hM.2.2

/-- No spectrally hyperbolic saddle matrix is Hurwitz stable. -/
theorem IsSpectrallyHyperbolicSaddle.not_isHurwitzStable {M : Matrix ι ι ℝ}
    (hM : M.IsSpectrallyHyperbolicSaddle) :
    ¬ M.IsHurwitzStable := by
  intro hHurwitz
  rcases hM.exists_re_pos with ⟨z, hz, hz_pos⟩
  have hz_neg := (Matrix.isHurwitzStable_iff.mp hHurwitz) z hz
  linarith

/-- Coordinate-operator characterization of `Matrix.IsSpectrallyHyperbolicSaddle` on `ι → ℝ`. -/
theorem isSpectrallyHyperbolicSaddle_toContinuousLinearMap_mulVecLin_iff (M : Matrix ι ι ℝ) :
    ((LinearMap.toContinuousLinearMap M.mulVecLin :
      (ι → ℝ) →L[ℝ] (ι → ℝ)).IsSpectrallyHyperbolic ∧
      (∃ z : ℂ, Polynomial.aeval z
        ((LinearMap.toContinuousLinearMap M.mulVecLin :
          (ι → ℝ) →L[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).charpoly = 0 ∧ 0 < z.re) ∧
      (∃ z : ℂ, Polynomial.aeval z
        ((LinearMap.toContinuousLinearMap M.mulVecLin :
          (ι → ℝ) →L[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).charpoly = 0 ∧ z.re < 0)) ↔
    M.IsSpectrallyHyperbolicSaddle := by
  simp only [isSpectrallyHyperbolicSaddle_iff,
    isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff,
    charpoly_toContinuousLinearMap_mulVecLin]

/-- Euclidean-operator characterization of `Matrix.IsSpectrallyHyperbolicSaddle` on
`EuclideanSpace ℝ ι`. -/
theorem isSpectrallyHyperbolicSaddle_toEuclideanCLM_iff (M : Matrix ι ι ℝ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsSpectrallyHyperbolic ∧
      (∃ z : ℂ, Polynomial.aeval z
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) M :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly = 0 ∧ 0 < z.re) ∧
      (∃ z : ℂ, Polynomial.aeval z
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) M :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly = 0 ∧ z.re < 0)) ↔
    M.IsSpectrallyHyperbolicSaddle := by
  simp only [isSpectrallyHyperbolicSaddle_iff, isSpectrallyHyperbolic_toEuclideanCLM_iff,
    charpoly_toEuclideanCLM]

private lemma charpoly_inv_mul_mul {M B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * M * B).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm (B⁻¹ * M) B, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB), Matrix.one_mul]

/-- The spectrally hyperbolic saddle property is invariant under similarity
`M ↦ B⁻¹ * M * B`. -/
theorem isSpectrallyHyperbolicSaddle_conj_iff {M B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * M * B).IsSpectrallyHyperbolicSaddle ↔ M.IsSpectrallyHyperbolicSaddle := by
  simp only [isSpectrallyHyperbolicSaddle_iff, isSpectrallyHyperbolic_conj_iff hB,
    charpoly_inv_mul_mul hB]

end SpectralSaddle

end Matrix

/-! ### 2. Hyperbolic Saddle Equilibria and Dynamical Instability -/

namespace ODE

section HyperbolicSaddle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An equilibrium `x₀ : E` of `f : E → E` is a **hyperbolic saddle** if `f x₀ = 0` and `f`
admits a spectrally hyperbolic Fréchet derivative `A : E →L[ℝ] E` at `x₀` whose characteristic
polynomial has both a complex root with strictly positive real part and a complex root with
strictly negative real part. -/
def IsHyperbolicSaddle (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic ∧
    (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) ∧
    (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ z.re < 0)

/-- Definitional expansion of `ODE.IsHyperbolicSaddle`. -/
theorem isHyperbolicSaddle_def (f : E → E) (x₀ : E) :
    IsHyperbolicSaddle f x₀ =
      (f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic ∧
        (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) ∧
        (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ z.re < 0)) := by rfl

/-- Characterization of `ODE.IsHyperbolicSaddle`. -/
@[simp, grind =]
theorem isHyperbolicSaddle_iff {f : E → E} {x₀ : E} :
    IsHyperbolicSaddle f x₀ ↔
      f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic ∧
        (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) ∧
        (∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ z.re < 0) :=
  Iff.rfl

/-- Constructor for `ODE.IsHyperbolicSaddle` from an explicit Fréchet derivative. -/
theorem isHyperbolicSaddle_of_hasFDerivAt {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsSpectrallyHyperbolic)
    (hpos : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re)
    (hneg : ∃ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ z.re < 0) :
    IsHyperbolicSaddle f x₀ :=
  ⟨hf0, A, hf', hA, hpos, hneg⟩

/-- A hyperbolic saddle point is an equilibrium (`f x₀ = 0`). -/
theorem IsHyperbolicSaddle.apply_eq_zero {f : E → E} {x₀ : E} (hf : IsHyperbolicSaddle f x₀) :
    f x₀ = 0 :=
  hf.1

/-- Every hyperbolic saddle equilibrium is a hyperbolic equilibrium. -/
theorem IsHyperbolicSaddle.isHyperbolicEquilibrium {f : E → E} {x₀ : E}
    (hf : IsHyperbolicSaddle f x₀) :
    IsHyperbolicEquilibrium f x₀ := by
  rcases hf with ⟨hf0, A, hf', hA, _, _⟩
  exact isHyperbolicEquilibrium_of_hasFDerivAt hf0 hf' hA

private lemma isHyperbolicSaddle_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsHyperbolicSaddle f x₀) :
    IsHyperbolicSaddle (fun y ↦ e (f (e.symm y))) (e x₀) := by
  rcases hf with ⟨hf0, A, hf', hA, hpos, hneg⟩
  refine ⟨by simp [hf0], (e : E →L[ℝ] F).comp (A.comp (e.symm : F →L[ℝ] E)), ?_, ?_, ?_, ?_⟩
  · have hf'' : HasFDerivAt f A (e.symm (e x₀)) := by simpa using hf'
    exact (e : E →L[ℝ] F).hasFDerivAt.comp (e x₀)
      (hf''.comp (e x₀) (e.symm : F →L[ℝ] E).hasFDerivAt)
  · rw [ContinuousLinearMap.isSpectrallyHyperbolic_iff] at hA ⊢
    intro z hz
    rw [ContinuousLinearMap.charpoly_conj] at hz
    exact hA z hz
  · simpa only [ContinuousLinearMap.charpoly_conj] using hpos
  · simpa only [ContinuousLinearMap.charpoly_conj] using hneg

/-- Hyperbolic saddles are invariant under conjugation by a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem isHyperbolicSaddle_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsHyperbolicSaddle (fun y ↦ e (f (e.symm y))) (e x₀) ↔ IsHyperbolicSaddle f x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isHyperbolicSaddle_conj_of e.symm h,
   isHyperbolicSaddle_conj_of e⟩

/-- Matrix-Jacobian characterization of hyperbolic saddles on `ι → ℝ`. -/
theorem isHyperbolicSaddle_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀) :
    IsHyperbolicSaddle f x₀ ↔ M.IsSpectrallyHyperbolicSaddle := by
  refine ⟨fun ⟨_, A, hA', hA, hpos, hneg⟩ ↦ ?_, fun hM ↦ ?_⟩
  · obtain rfl : A = LinearMap.toContinuousLinearMap M.mulVecLin := hA'.unique hf'
    exact (Matrix.isSpectrallyHyperbolicSaddle_toContinuousLinearMap_mulVecLin_iff M).mp
      ⟨hA, hpos, hneg⟩
  · rcases (Matrix.isSpectrallyHyperbolicSaddle_toContinuousLinearMap_mulVecLin_iff M).mpr hM with
      ⟨hA, hpos, hneg⟩
    exact ⟨hf0, LinearMap.toContinuousLinearMap M.mulVecLin, hf', hA, hpos, hneg⟩

/-- Matrix-Jacobian characterization of hyperbolic saddles on `EuclideanSpace ℝ ι`. -/
theorem isHyperbolicSaddle_euclidean_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀) :
    IsHyperbolicSaddle f x₀ ↔ M.IsSpectrallyHyperbolicSaddle := by
  refine ⟨fun ⟨_, A, hA', hA, hpos, hneg⟩ ↦ ?_, fun hM ↦ ?_⟩
  · obtain rfl : A = Matrix.toEuclideanCLM (𝕜 := ℝ) M := hA'.unique hf'
    exact (Matrix.isSpectrallyHyperbolicSaddle_toEuclideanCLM_iff M).mp ⟨hA, hpos, hneg⟩
  · rcases (Matrix.isSpectrallyHyperbolicSaddle_toEuclideanCLM_iff M).mpr hM with
      ⟨hA, hpos, hneg⟩
    exact ⟨hf0, Matrix.toEuclideanCLM (𝕜 := ℝ) M, hf', hA, hpos, hneg⟩

/-- **Forward-time Chetaev instability of hyperbolic saddles (locally Lipschitz form)**:
if `x₀` is a hyperbolic saddle of `f` and `f` is locally Lipschitz near `x₀`, then `x₀` is not
Lyapunov stable for `x'(t) = f(x(t))`. -/
theorem IsHyperbolicSaddle.not_isLyapunovStable_of_hasFDerivAt_locallyLipschitz
    {f : E → E} {x₀ : E} (hf : IsHyperbolicSaddle f x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U) :
    ¬ IsLyapunovStable f x₀ := by
  rcases hf with ⟨hf0, A, hf', _, hpos, _⟩
  exact PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos hf0 hlip hf' hpos

/-- **Forward-time Chetaev instability of hyperbolic saddles (`C¹` form)**:
if `x₀` is a hyperbolic saddle of `f` and `ContDiffAt ℝ 1 f x₀`, then `x₀` is not Lyapunov
stable for `x'(t) = f(x(t))`. -/
theorem IsHyperbolicSaddle.not_isLyapunovStable_of_contDiffAt
    {f : E → E} {x₀ : E} (hf : IsHyperbolicSaddle f x₀) (hf_c1 : ContDiffAt ℝ 1 f x₀) :
    ¬ IsLyapunovStable f x₀ := by
  rcases hf with ⟨hf0, A, hf', _, hpos, _⟩
  exact PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos hf0 hf_c1 hf' hpos

private lemma aeval_charpoly_neg_eq_zero {A : E →L[ℝ] E} {z : ℂ}
    (hz : Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0) :
    Polynomial.aeval (-z) ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 := by
  have hneg : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) = -((A : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
  rw [hneg, LinearMap.charpoly_neg, map_mul, Polynomial.aeval_comp]
  have hX : Polynomial.aeval (-z) (-Polynomial.X : ℝ[X]) = z := by simp
  rw [hX, hz, mul_zero]

/-- **Backward-time instability of hyperbolic saddles (`C¹` form)**:
if `x₀` is a hyperbolic saddle of `f` and `ContDiffAt ℝ 1 f x₀`, then `x₀` is not Lyapunov
stable for the time-reversed system `x'(t) = -f(x(t))` because the stable eigenvalues of `Df(x₀)`
become unstable eigenvalues of `-Df(x₀)`. -/
theorem IsHyperbolicSaddle.not_isLyapunovStable_neg_of_contDiffAt
    {f : E → E} {x₀ : E} (hf : IsHyperbolicSaddle f x₀) (hf_c1 : ContDiffAt ℝ 1 f x₀) :
    ¬ IsLyapunovStable (-f) x₀ := by
  rcases hf with ⟨hf0, A, hf', _, _, z, hz, hz_neg⟩
  refine PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos
    (by simp [hf0]) hf_c1.neg hf'.neg ?_
  refine ⟨-z, aeval_charpoly_neg_eq_zero hz, ?_⟩
  simpa using hz_neg

end HyperbolicSaddle

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma aeval_charpoly_diag_finTwo (a b : ℝ) (z : ℂ) :
    Polynomial.aeval z (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).charpoly =
      (z - (a : ℂ)) * (z - (b : ℂ)) := by
  have haeval :
      Polynomial.aeval z (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).charpoly =
        ((Matrix.of ![![a, (0 : ℝ)], ![0, b]]).map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.scalar_apply]

private lemma diag_finTwo_eq_mulVec (a b : ℝ) :
    (fun x : Fin 2 → ℝ ↦ ![a * x 0, b * x 1]) =
      fun x : Fin 2 → ℝ ↦
        (LinearMap.toContinuousLinearMap
          (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).mulVecLin) x := by
  ext x i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hasFDerivAt_diag_finTwo (a b : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ ![a * x 0, b * x 1])
      (LinearMap.toContinuousLinearMap
        (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).mulVecLin) 0 := by
  rw [diag_finTwo_eq_mulVec]
  exact (LinearMap.toContinuousLinearMap
    (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).mulVecLin).hasFDerivAt

private lemma isSpectrallyHyperbolic_diag_finTwo {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).IsSpectrallyHyperbolic := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  intro z hz
  rw [aeval_charpoly_diag_finTwo a b z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> simp [ha, hb]

/-- **Positive 2D hyperbolic saddle witness**: the linear planar system `f(x, y) = (x, -y)` has
a hyperbolic saddle equilibrium at `0` with eigenvalues `1 > 0` and `-1 < 0`. -/
theorem isHyperbolicSaddle_stdSaddle_finTwo :
    IsHyperbolicSaddle (fun x : Fin 2 → ℝ ↦ ![x 0, -x 1]) 0 := by
  have hf_eq : (fun x : Fin 2 → ℝ ↦ ![x 0, -x 1]) =
      fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (-1 : ℝ) * x 1] := by
    ext x i; fin_cases i <;> simp
  rw [hf_eq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
  have hf0 : (fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (-1 : ℝ) * x 1]) 0 = 0 := by
    ext i; fin_cases i <;> simp
  refine (isHyperbolicSaddle_matrix_iff (M := M) hf0 (hasFDerivAt_diag_finTwo 1 (-1))).mpr ?_
  refine ⟨isSpectrallyHyperbolic_diag_finTwo one_ne_zero (by norm_num), ?_, ?_⟩
  · exact ⟨1, by rw [aeval_charpoly_diag_finTwo 1 (-1) 1]; norm_num, by norm_num⟩
  · exact ⟨-1, by rw [aeval_charpoly_diag_finTwo 1 (-1) (-1)]; norm_num, by norm_num⟩

/-- **Sharpness witness (hyperbolic sink)**: `f(x, y) = (-x, -2y)` is a hyperbolic equilibrium at
`0` with eigenvalues `-1, -2 < 0`, so it is not a hyperbolic saddle. -/
theorem not_isHyperbolicSaddle_attracting_finTwo :
    IsHyperbolicEquilibrium (fun x : Fin 2 → ℝ ↦ ![-x 0, -2 * x 1]) 0 ∧
      ¬ IsHyperbolicSaddle (fun x : Fin 2 → ℝ ↦ ![-x 0, -2 * x 1]) 0 := by
  have hf_eq : (fun x : Fin 2 → ℝ ↦ ![-x 0, -2 * x 1]) =
      fun x : Fin 2 → ℝ ↦ ![(-1 : ℝ) * x 0, (-2 : ℝ) * x 1] := by
    ext x i; fin_cases i <;> simp
  rw [hf_eq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -2]]
  have hf0 : (fun x : Fin 2 → ℝ ↦ ![(-1 : ℝ) * x 0, (-2 : ℝ) * x 1]) 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hf' := hasFDerivAt_diag_finTwo (-1) (-2)
  have hM_hyp : M.IsSpectrallyHyperbolic :=
    isSpectrallyHyperbolic_diag_finTwo (by norm_num) (by norm_num)
  refine ⟨(isHyperbolicEquilibrium_matrix_iff (M := M) hf0 hf').mpr hM_hyp, fun hsad ↦ ?_⟩
  rcases ((isHyperbolicSaddle_matrix_iff (M := M) hf0 hf').mp hsad).exists_re_pos with
    ⟨z, hz, hz_pos⟩
  rw [aeval_charpoly_diag_finTwo (-1) (-2) z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> norm_num at hz_pos

/-- **Sharpness witness (hyperbolic source)**: `f(x, y) = (x, 2y)` is a hyperbolic equilibrium at
`0` with eigenvalues `1, 2 > 0`, so it is not a hyperbolic saddle. -/
theorem not_isHyperbolicSaddle_repelling_finTwo :
    IsHyperbolicEquilibrium (fun x : Fin 2 → ℝ ↦ ![x 0, 2 * x 1]) 0 ∧
      ¬ IsHyperbolicSaddle (fun x : Fin 2 → ℝ ↦ ![x 0, 2 * x 1]) 0 := by
  have hf_eq : (fun x : Fin 2 → ℝ ↦ ![x 0, 2 * x 1]) =
      fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (2 : ℝ) * x 1] := by
    ext x i; fin_cases i <;> simp
  rw [hf_eq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
  have hf0 : (fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (2 : ℝ) * x 1]) 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hf' := hasFDerivAt_diag_finTwo 1 2
  have hM_hyp : M.IsSpectrallyHyperbolic :=
    isSpectrallyHyperbolic_diag_finTwo one_ne_zero (by norm_num)
  refine ⟨(isHyperbolicEquilibrium_matrix_iff (M := M) hf0 hf').mpr hM_hyp, fun hsad ↦ ?_⟩
  rcases ((isHyperbolicSaddle_matrix_iff (M := M) hf0 hf').mp hsad).exists_re_neg with
    ⟨z, hz, hz_neg⟩
  rw [aeval_charpoly_diag_finTwo 1 2 z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> norm_num at hz_neg

/-- **Sharpness witness (non-hyperbolic equilibrium)**: `f(x, y) = (x, 0)` has eigenvalues `1`
and `0` at `0`, so it is neither a hyperbolic equilibrium nor a hyperbolic saddle. -/
theorem not_isHyperbolicSaddle_nonHyperbolic_finTwo :
    ¬ IsHyperbolicEquilibrium (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) 0 ∧
      ¬ IsHyperbolicSaddle (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) 0 := by
  have hf_eq : (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) =
      fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (0 : ℝ) * x 1] := by
    ext x i; fin_cases i <;> simp
  rw [hf_eq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hf0 : (fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (0 : ℝ) * x 1]) 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hf' := hasFDerivAt_diag_finTwo 1 0
  have hM_not_hyp : ¬ M.IsSpectrallyHyperbolic := fun h ↦ by
    have h0 := (Matrix.isSpectrallyHyperbolic_iff.mp h) 0
      (by rw [aeval_charpoly_diag_finTwo 1 0 0]; simp)
    simp at h0
  have h_not_eq :
      ¬ IsHyperbolicEquilibrium (fun x : Fin 2 → ℝ ↦ ![(1 : ℝ) * x 0, (0 : ℝ) * x 1]) 0 :=
    fun heq ↦ hM_not_hyp ((isHyperbolicEquilibrium_matrix_iff (M := M) hf0 hf').mp heq)
  exact ⟨h_not_eq, fun hsad ↦ h_not_eq hsad.isHyperbolicEquilibrium⟩

end Witnesses

end ODE

end
