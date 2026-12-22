module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Roe Matrices, Roe Numerical Fluxes, and Harten–Hyman Entropy Fixes

Reusable theory for Roe-type approximate Riemann solvers on one-dimensional hyperbolic
conservation and balance-law systems $\partial_t u + \partial_x f(u) = s(u)$ on $\mathbb{R}^n$
(Toro 2013, Chapter 11; Harten–Hyman 1983):

1. **Toro's Roe Jacobian Matrix Criteria (`IsRoeMatrix`)**:
   diagonalizability over $\mathbb{R}$ (`IsHyperbolicMatrixAt`, `IsHyperbolicRoeMatrix`),
   diagonal consistency with the exact flux Jacobian
   `PaperLib.Analysis.PDE.HyperbolicGTV.jacobianMatrix` (`IsConsistentRoeMatrix`), and exact
   Rankine–Hugoniot jump consistency across discontinuities (`IsConservativeRoeMatrix`), together
   with biorthogonal construction `isHyperbolicMatrixAt_of_biorthogonal` and strict-hyperbolicity
   lifting `isHyperbolicMatrixAt_of_isStrictlyHyperbolicAt`.
2. **Roe Numerical Fluxes & Spectral Decomposition** (
 ): centered matrix-jump flux `roeCenteredMatrixFlux`,
   characteristic wave-strength flux `roeWaveFlux`, right/left eigenvector matrix factors
   `roeEigenMatrix`, `roeLeftMatrix`, and `roeSpectralMatrix` ($R D L$), diagonal consistency,
   inversion identity $L R = I$, spectral matrix reconstruction, and exact equality between
   matrix dissipation and wave-sum dissipation.
3. **Harten–Hyman Entropy Fix & Two-Step Source Splitting** (
 ): wave-speed regularization `hartenHymanDelta` and
   `hartenHymanSpeed` with nonnegativity and exact zero-threshold collapse, and two-step
   source-splitting conservative update `splitConservativeUpdate` built on
   `NumericalAnalysis.FiniteVolume.conservativeUpdate`, proving exact periodic discrete
   conservation for the homogeneous step and steady-state equilibrium preservation.
4. **Canonical Witnesses**: positive witnesses for constant linear
   diagonal hyperbolic systems and the inviscid Burgers Roe average, plus a sharp negative witness
   showing that the arithmetic midpoint Jacobian of $f(u) = u^3$ is hyperbolic and consistent yet
   violates `IsConservativeRoeMatrix`.

## Main declarations

- `NumericalAnalysis.FiniteVolume.IsHyperbolicMatrixAt`,
  `NumericalAnalysis.FiniteVolume.isHyperbolicMatrixAt_of_biorthogonal`,
  `NumericalAnalysis.FiniteVolume.isHyperbolicMatrixAt_of_isStrictlyHyperbolicAt`,
  `NumericalAnalysis.FiniteVolume.IsHyperbolicRoeMatrix`,
  `NumericalAnalysis.FiniteVolume.IsConsistentRoeMatrix`,
  `NumericalAnalysis.FiniteVolume.IsConservativeRoeMatrix`,
  `NumericalAnalysis.FiniteVolume.IsRoeMatrix`,
  `NumericalAnalysis.FiniteVolume.roeCenteredMatrixFlux`,
  `NumericalAnalysis.FiniteVolume.roeCenteredMatrixFlux_self`,
  `NumericalAnalysis.FiniteVolume.roeWaveFlux`,
  `NumericalAnalysis.FiniteVolume.roeWaveFlux_self`,
  `NumericalAnalysis.FiniteVolume.roeEigenMatrix`,
  `NumericalAnalysis.FiniteVolume.roeLeftMatrix`,
  `NumericalAnalysis.FiniteVolume.roeSpectralMatrix`,
  `NumericalAnalysis.FiniteVolume.roeLeftMatrix_mul_roeEigenMatrix_eq_one`,
  `NumericalAnalysis.FiniteVolume.roeSpectralMatrix_mulVec`,
  `NumericalAnalysis.FiniteVolume.roeSpectralMatrix_mulVec_of_sum`,
  `NumericalAnalysis.FiniteVolume.roeCenteredMatrixFlux_roeSpectralMatrix_eq_roeWaveFlux`,
  `NumericalAnalysis.FiniteVolume.eq_roeSpectralMatrix_of_rightEigenpair`,
  `NumericalAnalysis.FiniteVolume.hartenHymanDelta`,
  `NumericalAnalysis.FiniteVolume.hartenHymanSpeed`,
  `NumericalAnalysis.FiniteVolume.hartenHymanDelta_nonneg`,
  `NumericalAnalysis.FiniteVolume.hartenHymanSpeed_nonneg`,
  `NumericalAnalysis.FiniteVolume.abs_le_hartenHymanSpeed`,
  `NumericalAnalysis.FiniteVolume.hartenHymanSpeed_zero_delta`,
  `NumericalAnalysis.FiniteVolume.splitConservativeUpdate`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_splitConservativeUpdate_zero_source_eq_of_flux_eq`,
  `NumericalAnalysis.FiniteVolume.splitConservativeUpdate_const_equilibrium`,
  `NumericalAnalysis.FiniteVolume.linDiagFlux`,
  `NumericalAnalysis.FiniteVolume.linDiagMat`,
  `NumericalAnalysis.FiniteVolume.isRoeMatrix_diagLinear`,
  `NumericalAnalysis.FiniteVolume.scalarBurgersFlux`,
  `NumericalAnalysis.FiniteVolume.scalarBurgersRoe`,
  `NumericalAnalysis.FiniteVolume.isRoeMatrix_burgersMidpoint`,
  `NumericalAnalysis.FiniteVolume.scalarCubicFlux`,
  `NumericalAnalysis.FiniteVolume.scalarCubicMidJac`,
  `NumericalAnalysis.FiniteVolume.not_isConservativeRoeMatrix_cubicMidpoint`.

## References

* Nanyondo Josephine, Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
  Proportional Densities*, arXiv:2306.00692 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

open PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### 1. Toro's Roe Matrix Criteria -/

section RoeCriteria

variable {n : ℕ}

/-- Real diagonalizability of an $n \times n$ matrix `M`: there exist real eigenvalues `lam` and
linearly independent right eigenvectors `r` covering $\mathbb{R}^n$. -/
def IsHyperbolicMatrixAt (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (lam : Fin n → ℝ) (r : Fin n → Fin n → ℝ),
    LinearIndependent ℝ r ∧ ∀ i : Fin n, IsRightEigenpair M (lam i) (r i)

theorem isHyperbolicMatrixAt_def (M : Matrix (Fin n) (Fin n) ℝ) :
    IsHyperbolicMatrixAt M =
      (∃ (lam : Fin n → ℝ) (r : Fin n → Fin n → ℝ),
        LinearIndependent ℝ r ∧ ∀ i : Fin n, IsRightEigenpair M (lam i) (r i)) := rfl

@[simp, grind =]
theorem isHyperbolicMatrixAt_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    IsHyperbolicMatrixAt M ↔
      ∃ (lam : Fin n → ℝ) (r : Fin n → Fin n → ℝ),
        LinearIndependent ℝ r ∧ ∀ i : Fin n, IsRightEigenpair M (lam i) (r i) := Iff.rfl

/-- Biorthogonality constructor: any matrix admitting real eigenvalues `lam`, right eigenvectors
`r`, and dual vectors `l` satisfying $l_i \cdot r_j = \delta_{ij}$ satisfies
`IsHyperbolicMatrixAt`. -/
theorem isHyperbolicMatrixAt_of_biorthogonal {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ}
    (hbio : ∀ i j : Fin n, l i ⬝ᵥ r j = if i = j then 1 else 0)
    (hr : ∀ i : Fin n, IsRightEigenpair M (lam i) (r i)) :
    IsHyperbolicMatrixAt M := by
  refine ⟨lam, r, ?_, hr⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot : l i ⬝ᵥ (∑ j : Fin n, c j • r j) = 0 := by rw [hc, dotProduct_zero]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, hbio] at hdot
  simpa using hdot

/-- Every pointwise strictly hyperbolic matrix in the sense of
`PaperLib.Analysis.PDE.HyperbolicGTV` satisfies `IsHyperbolicMatrixAt`. -/
theorem isHyperbolicMatrixAt_of_isStrictlyHyperbolicAt {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ} (hsh : IsStrictlyHyperbolicAt M lam l r) :
    IsHyperbolicMatrixAt M := by
  refine isHyperbolicMatrixAt_of_biorthogonal (lam := lam) (l := l) (r := r) ?_ hsh.2.2.1
  intro i j
  by_cases hij : i = j
  · subst hij; simpa using hsh.2.2.2 i
  · simpa [hij] using hsh.dotProduct_eq_zero_of_ne hij

/-- Property (A) of a Roe matrix field `A` on an admissible state set `Ω`: for every pair
`uL, uR ∈ Ω`, `A uL uR` is real-diagonalizable. -/
def IsHyperbolicRoeMatrix (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ uL ∈ Ω, ∀ uR ∈ Ω, IsHyperbolicMatrixAt (A uL uR)

theorem isHyperbolicRoeMatrix_def
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) :
    IsHyperbolicRoeMatrix A Ω = (∀ uL ∈ Ω, ∀ uR ∈ Ω, IsHyperbolicMatrixAt (A uL uR)) := rfl

@[simp, grind =]
theorem isHyperbolicRoeMatrix_iff
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsHyperbolicRoeMatrix A Ω ↔ ∀ uL ∈ Ω, ∀ uR ∈ Ω, IsHyperbolicMatrixAt (A uL uR) := Iff.rfl

/-- Property (B) of a Roe matrix field `A` for flux `f` on `Ω`: diagonal evaluation
`A u u` agrees with the exact flux Jacobian `jacobianMatrix f u` for all `u ∈ Ω`. -/
def IsConsistentRoeMatrix (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ Ω, A u u = jacobianMatrix f u

theorem isConsistentRoeMatrix_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) :
    IsConsistentRoeMatrix f A Ω = (∀ u ∈ Ω, A u u = jacobianMatrix f u) := rfl

@[simp, grind =]
theorem isConsistentRoeMatrix_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsConsistentRoeMatrix f A Ω ↔ ∀ u ∈ Ω, A u u = jacobianMatrix f u := Iff.rfl

/-- Property (C) of a Roe matrix field `A` for flux `f` on `Ω`: exact conservation across
discontinuities `(A uL uR).mulVec (uR - uL) = f uR - f uL` for all `uL, uR ∈ Ω`. -/
def IsConservativeRoeMatrix (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ uL ∈ Ω, ∀ uR ∈ Ω, (A uL uR).mulVec (uR - uL) = f uR - f uL

theorem isConservativeRoeMatrix_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) :
    IsConservativeRoeMatrix f A Ω =
      (∀ uL ∈ Ω, ∀ uR ∈ Ω, (A uL uR).mulVec (uR - uL) = f uR - f uL) := rfl

@[simp, grind =]
theorem isConservativeRoeMatrix_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsConservativeRoeMatrix f A Ω ↔
      ∀ uL ∈ Ω, ∀ uR ∈ Ω, (A uL uR).mulVec (uR - uL) = f uR - f uL := Iff.rfl

/-- Toro's full Roe matrix predicate on state domain `Ω`: hyperbolicity (A), Jacobian consistency
(B), and Rankine–Hugoniot jump conservation (C). -/
def IsRoeMatrix (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  IsHyperbolicRoeMatrix A Ω ∧ IsConsistentRoeMatrix f A Ω ∧ IsConservativeRoeMatrix f A Ω

theorem isRoeMatrix_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) :
    IsRoeMatrix f A Ω =
      (IsHyperbolicRoeMatrix A Ω ∧ IsConsistentRoeMatrix f A Ω ∧
        IsConservativeRoeMatrix f A Ω) := rfl

@[simp, grind =]
theorem isRoeMatrix_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsRoeMatrix f A Ω ↔
      IsHyperbolicRoeMatrix A Ω ∧ IsConsistentRoeMatrix f A Ω ∧
        IsConservativeRoeMatrix f A Ω := Iff.rfl

/-- Projection from `IsRoeMatrix` to Property (A) (`IsHyperbolicRoeMatrix`). -/
theorem IsRoeMatrix.hyperbolic {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)}
    (h : IsRoeMatrix f A Ω) : IsHyperbolicRoeMatrix A Ω := h.1

/-- Projection from `IsRoeMatrix` to Property (B) (`IsConsistentRoeMatrix`). -/
theorem IsRoeMatrix.consistent {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)}
    (h : IsRoeMatrix f A Ω) : IsConsistentRoeMatrix f A Ω := h.2.1

/-- Projection from `IsRoeMatrix` to Property (C) (`IsConservativeRoeMatrix`). -/
theorem IsRoeMatrix.conservative {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)}
    (h : IsRoeMatrix f A Ω) : IsConservativeRoeMatrix f A Ω := h.2.2

end RoeCriteria

/-! ### 2. Roe Numerical Fluxes and Spectral Decomposition -/

section RoeFluxAndSpectral

variable {n : ℕ}

/-- Matrix-dissipation Roe numerical flux
$F(u_L, u_R) = \frac{1}{2}\bigl(f(u_L) + f(u_R) - B(u_L, u_R)(u_R - u_L)\bigr)$,
covering both the signed Roe Jacobian flux and the entropy-fixed $|B|$ dissipation flux. -/
noncomputable def roeCenteredMatrixFlux (f : (Fin n → ℝ) → (Fin n → ℝ))
    (B : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (uL uR : Fin n → ℝ) : Fin n → ℝ :=
  (1 / 2 : ℝ) • (f uL + f uR - (B uL uR).mulVec (uR - uL))

theorem roeCenteredMatrixFlux_def (f : (Fin n → ℝ) → (Fin n → ℝ))
    (B : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (uL uR : Fin n → ℝ) :
    roeCenteredMatrixFlux f B uL uR =
      (1 / 2 : ℝ) • (f uL + f uR - (B uL uR).mulVec (uR - uL)) := rfl

/-- Diagonal consistency of `roeCenteredMatrixFlux`: $F(u, u) = f(u)$. -/
@[simp, grind =]
theorem roeCenteredMatrixFlux_self (f : (Fin n → ℝ) → (Fin n → ℝ))
    (B : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    roeCenteredMatrixFlux f B u u = f u := by
  ext i
  simp [roeCenteredMatrixFlux_def]
  ring

/-- Wave-strength Roe numerical flux
$\overline{F}(u_L, u_R) = \frac{1}{2}\bigl(f(u_L) + f(u_R) - \sum_i s_i |\lambda_i| r_i\bigr)$
over any real module `E`. -/
noncomputable def roeWaveFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (s lam : Fin n → ℝ) (r : Fin n → E) (uL uR : E) : E :=
  (1 / 2 : ℝ) • (f uL + f uR - ∑ i : Fin n, (s i * |lam i|) • r i)

theorem roeWaveFlux_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (s lam : Fin n → ℝ) (r : Fin n → E) (uL uR : E) :
    roeWaveFlux f s lam r uL uR =
      (1 / 2 : ℝ) • (f uL + f uR - ∑ i : Fin n, (s i * |lam i|) • r i) := rfl

/-- Diagonal consistency of `roeWaveFlux` when all wave strengths vanish. -/
theorem roeWaveFlux_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) {s lam : Fin n → ℝ} (hs : ∀ i : Fin n, s i = 0) (r : Fin n → E) (u : E) :
    roeWaveFlux f s lam r u u = f u := by
  rw [roeWaveFlux_def]
  have hzero : (∑ i : Fin n, (s i * |lam i|) • r i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hs i]
  rw [hzero, sub_zero, smul_add, ← add_smul]
  norm_num

/-- Right eigenvector matrix $R = [r_0 \mid \cdots \mid r_{n-1}]$ with columns `r i`. -/
def roeEigenMatrix (r : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun row col ↦ r col row

theorem roeEigenMatrix_def (r : Fin n → Fin n → ℝ) :
    roeEigenMatrix r = Matrix.of fun row col ↦ r col row := rfl

@[simp, grind =]
theorem roeEigenMatrix_apply (r : Fin n → Fin n → ℝ) (row col : Fin n) :
    roeEigenMatrix r row col = r col row := rfl

/-- Left eigenvector matrix $L$ with rows `l i`. -/
def roeLeftMatrix (l : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun row col ↦ l row col

theorem roeLeftMatrix_def (l : Fin n → Fin n → ℝ) :
    roeLeftMatrix l = Matrix.of fun row col ↦ l row col := rfl

@[simp, grind =]
theorem roeLeftMatrix_apply (l : Fin n → Fin n → ℝ) (row col : Fin n) :
    roeLeftMatrix l row col = l row col := rfl

/-- Spectral matrix product $R\,\mathrm{diag}(d)\,L$ representing $e \Gamma e^{-1}$ or
$e |\Gamma| e^{-1}$ for column matrix $R = \mathrm{roeEigenMatrix}\,r$, diagonal entries `d`,
and row matrix $L = \mathrm{roeLeftMatrix}\,l$. -/
def roeSpectralMatrix (r l : Fin n → Fin n → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  roeEigenMatrix r * Matrix.diagonal d * roeLeftMatrix l

theorem roeSpectralMatrix_def (r l : Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    roeSpectralMatrix r l d = roeEigenMatrix r * Matrix.diagonal d * roeLeftMatrix l := rfl

/-- Biorthogonality $l_i \cdot r_j = \delta_{ij}$ implies $L R = I$. -/
theorem roeLeftMatrix_mul_roeEigenMatrix_eq_one {l r : Fin n → Fin n → ℝ}
    (hbio : ∀ i j : Fin n, l i ⬝ᵥ r j = if i = j then 1 else 0) :
    roeLeftMatrix l * roeEigenMatrix r = 1 := by
  ext i j
  simpa [Matrix.mul_apply, dotProduct, roeLeftMatrix_apply, roeEigenMatrix_apply,
    Matrix.one_apply] using hbio i j

/-- Action of `roeSpectralMatrix r l d` on a vector `w` with modal coordinates
`s i = l i ⬝ᵥ w`: $(R\,\mathrm{diag}(d)\,L)\,w = \sum_i (s_i d_i)\,r_i$. -/
theorem roeSpectralMatrix_mulVec (r l : Fin n → Fin n → ℝ) (d w : Fin n → ℝ) :
    (roeSpectralMatrix r l d).mulVec w = ∑ i : Fin n, ((l i ⬝ᵥ w) * d i) • r i := by
  ext row
  have h1 : (roeLeftMatrix l).mulVec w = fun i ↦ l i ⬝ᵥ w := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have h2 : (Matrix.diagonal d).mulVec (fun i ↦ l i ⬝ᵥ w) = fun i ↦ d i * (l i ⬝ᵥ w) := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [roeSpectralMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    h1, h2]
  simp only [Matrix.mulVec, dotProduct, roeEigenMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `w = ∑ i, s i • r i` and `l i ⬝ᵥ r j = δ_{ij}`, applying `roeSpectralMatrix r l d` to
`w` yields `∑ i, (s i * d i) • r i`. -/
theorem roeSpectralMatrix_mulVec_of_sum {r l : Fin n → Fin n → ℝ} {d s w : Fin n → ℝ}
    (hbio : ∀ i j : Fin n, l i ⬝ᵥ r j = if i = j then 1 else 0)
    (hw : w = ∑ j : Fin n, s j • r j) :
    (roeSpectralMatrix r l d).mulVec w = ∑ i : Fin n, (s i * d i) • r i := by
  rw [roeSpectralMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : l i ⬝ᵥ w = s i := by
    rw [hw]
    simp [dotProduct_sum, dotProduct_smul, smul_eq_mul, hbio]
  rw [hs]

/-- Equivalence between matrix-dissipation Roe flux with $|B| = e |\Gamma| e^{-1}$ and the
wave-strength Roe flux $\frac{1}{2}(f(u_L) + f(u_R) - \sum_i s_i |\lambda_i| r_i)$ whenever
$u_R - u_L = \sum_i s_i r_i$ and $l_i \cdot r_j = \delta_{ij}$. -/
theorem roeCenteredMatrixFlux_roeSpectralMatrix_eq_roeWaveFlux
    (f : (Fin n → ℝ) → (Fin n → ℝ)) {r l : Fin n → Fin n → ℝ} {s lam : Fin n → ℝ}
    {uL uR : Fin n → ℝ} (hbio : ∀ i j : Fin n, l i ⬝ᵥ r j = if i = j then 1 else 0)
    (hw : uR - uL = ∑ j : Fin n, s j • r j) :
    roeCenteredMatrixFlux f (fun _ _ ↦ roeSpectralMatrix r l (fun i ↦ |lam i|)) uL uR =
      roeWaveFlux f s lam r uL uR := by
  rw [roeCenteredMatrixFlux_def, roeWaveFlux_def, roeSpectralMatrix_mulVec_of_sum hbio hw]

/-- Spectral reconstruction: if `M` has right eigenpairs `(lam i, r i)` and `L * R = 1`, then
`M = roeSpectralMatrix r l lam`. -/
theorem eq_roeSpectralMatrix_of_rightEigenpair {M : Matrix (Fin n) (Fin n) ℝ}
    {r l : Fin n → Fin n → ℝ} {lam : Fin n → ℝ}
    (hLR : roeLeftMatrix l * roeEigenMatrix r = 1)
    (hr : ∀ i : Fin n, IsRightEigenpair M (lam i) (r i)) :
    M = roeSpectralMatrix r l lam := by
  have hMR : M * roeEigenMatrix r = roeEigenMatrix r * Matrix.diagonal lam := by
    ext row col
    have hcol := congrFun (isRightEigenpair_iff.mp (hr col)).2 row
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, roeEigenMatrix_apply,
      mul_comm] using hcol
  calc M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (roeEigenMatrix r * roeLeftMatrix l) := by rw [mul_eq_one_comm.mp hLR]
    _ = (M * roeEigenMatrix r) * roeLeftMatrix l := (Matrix.mul_assoc _ _ _).symm
    _ = roeSpectralMatrix r l lam := by rw [hMR, roeSpectralMatrix_def]

end RoeFluxAndSpectral

/-! ### 3. Harten–Hyman Entropy Fix and Two-Step Splitting Scheme -/

section EntropyFixAndSplitting

/-- Harten–Hyman entropy-fix threshold
$\overline{\delta} = \max(0, \lambda_{j+1/2} - \lambda_j, \lambda_{j+1} - \lambda_{j+1/2})$. -/
noncomputable def hartenHymanDelta (lamMid lamL lamR : ℝ) : ℝ :=
  max 0 (max (lamMid - lamL) (lamR - lamMid))

theorem hartenHymanDelta_def (lamMid lamL lamR : ℝ) :
    hartenHymanDelta lamMid lamL lamR = max 0 (max (lamMid - lamL) (lamR - lamMid)) := rfl

/-- Nonnegativity of the Harten–Hyman entropy-fix threshold. -/
theorem hartenHymanDelta_nonneg (lamMid lamL lamR : ℝ) :
    0 ≤ hartenHymanDelta lamMid lamL lamR :=
  le_max_left _ _

/-- Harten–Hyman entropy-fixed characteristic speed: equals `delta` when $|\lambda| \le \delta$,
and $|\lambda|$ otherwise. -/
noncomputable def hartenHymanSpeed (lam delta : ℝ) : ℝ :=
  if |lam| ≤ delta then delta else |lam|

theorem hartenHymanSpeed_def (lam delta : ℝ) :
    hartenHymanSpeed lam delta = if |lam| ≤ delta then delta else |lam| := rfl

/-- When $\delta \ge 0$, `hartenHymanSpeed lam delta` is nonnegative. -/
theorem hartenHymanSpeed_nonneg (lam : ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    0 ≤ hartenHymanSpeed lam delta := by
  rw [hartenHymanSpeed_def]
  split_ifs
  · exact hdelta
  · exact abs_nonneg lam

/-- Lower bound $|\lambda| \le \mathrm{hartenHymanSpeed}(\lambda, \delta)$. -/
theorem abs_le_hartenHymanSpeed (lam delta : ℝ) :
    |lam| ≤ hartenHymanSpeed lam delta := by
  rw [hartenHymanSpeed_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- At $\delta = 0$, the Harten–Hyman speed collapses to $|\lambda|$. -/
@[simp, grind =]
theorem hartenHymanSpeed_zero_delta (lam : ℝ) : hartenHymanSpeed lam 0 = |lam| := by
  rw [hartenHymanSpeed_def]
  split_ifs with h
  · have : |lam| = 0 := le_antisymm h (abs_nonneg lam)
    simp [this]
  · rfl

section Splitting

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-step operator-splitting conservative finite-difference / finite-volume update
$U_j^{n+1} = \bigl(U_j^n - \frac{\Delta t}{\Delta x}(F_j - F_{j-1})\bigr) + \Delta t\,S(U_j^n)$
combining `conservativeUpdate` with an explicit source step. -/
noncomputable def splitConservativeUpdate (dt dx : ℝ) (source : E → E) (u F : ℤ → E)
    (j : ℤ) : E :=
  conservativeUpdate dt dx u F j + dt • source (u j)

theorem splitConservativeUpdate_def (dt dx : ℝ) (source : E → E) (u F : ℤ → E) (j : ℤ) :
    splitConservativeUpdate dt dx source u F j =
      conservativeUpdate dt dx u F j + dt • source (u j) := rfl

/-- Exact discrete mass conservation on $[j_-, j_+]$ for the homogeneous step (or vanishing
source) whenever the boundary numerical fluxes match: $F_{j_+} = F_{j_- - 1}$. -/
theorem sum_Icc_splitConservativeUpdate_zero_source_eq_of_flux_eq (dt dx : ℝ) (u F : ℤ → E)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) (hF : F jMax = F (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, splitConservativeUpdate dt dx (fun _ ↦ 0) u F j =
      ∑ j ∈ Finset.Icc jMin jMax, u j := by
  simp_rw [splitConservativeUpdate_def, smul_zero, add_zero]
  exact sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx u F h hF

/-- Steady-state preservation: a constant profile $u \equiv c$ at equilibrium ($S(c) = 0$) with
constant numerical flux is preserved by `splitConservativeUpdate`. -/
theorem splitConservativeUpdate_const_equilibrium (dt dx : ℝ) (source : E → E) (c f0 : E)
    (hc : source c = 0) (j : ℤ) :
    splitConservativeUpdate dt dx source (fun _ ↦ c) (fun _ ↦ f0) j = c := by
  simp [splitConservativeUpdate_def, hc]

end Splitting

end EntropyFixAndSplitting

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Constant diagonal linear flux $u \mapsto (a u_0, b u_1)$ on $\mathbb{R}^2$. -/
noncomputable def linDiagFlux (a b : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![a * u 0, b * u 1]

/-- Constant diagonal $2 \times 2$ matrix $\mathrm{diag}(a, b)$. -/
noncomputable def linDiagMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]

/-- Positive witness: a constant diagonal linear flux $f(u) = (a u_0, b u_1)$ with constant
Jacobian `Matrix.diagonal ![a, b]` satisfies all three Toro Roe matrix properties globally on
$\mathbb{R}^2$. -/
theorem isRoeMatrix_diagLinear (a b : ℝ) :
    IsRoeMatrix (linDiagFlux a b) (fun _ _ ↦ linDiagMat a b) Set.univ := by
  refine ⟨fun _ _ _ _ ↦ ?_, fun u _ ↦ ?_, fun uL _ uR _ ↦ ?_⟩
  · refine isHyperbolicMatrixAt_of_biorthogonal (lam := ![a, b])
      (l := fun i ↦ Pi.single i (1 : ℝ)) (r := fun i ↦ Pi.single i (1 : ℝ)) ?_ ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
    · intro i
      rw [isRightEigenpair_iff]
      refine ⟨fun h0 ↦ by simpa using congrFun h0 i, ?_⟩
      ext k
      fin_cases i <;> fin_cases k <;>
        simp [linDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext h j
    have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hd0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ linDiagFlux a b v 0)
        (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
      simpa [linDiagFlux] using HasFDerivAt.const_mul hp0 a
    have hd1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ linDiagFlux a b v 1)
        (b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := by
      simpa [linDiagFlux] using HasFDerivAt.const_mul hp1 b
    match h with
    | 0 =>
      rw [jacobianMatrix_apply, hd0.fderiv]
      fin_cases j <;> simp [linDiagMat]
    | 1 =>
      rw [jacobianMatrix_apply, hd1.fderiv]
      fin_cases j <;> simp [linDiagMat]
  · ext i
    fin_cases i <;>
      simp [linDiagMat, linDiagFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Scalar inviscid Burgers flux $u \mapsto \frac{1}{2} u_0^2$ as a $1$-component vector field. -/
noncomputable def scalarBurgersFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ) * (u 0) ^ 2

/-- Arithmetic Roe matrix $\frac{1}{2}(u_L + u_R)$ for the $1$-component Burgers flux. -/
noncomputable def scalarBurgersRoe (uL uR : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (uL 0 + uR 0) / 2

/-- Positive witness: the 1D inviscid Burgers flux $f(u) = \frac{1}{2} u^2$ with arithmetic
Roe-averaged matrix $\overline{A}(u_L, u_R) = \frac{1}{2}(u_L + u_R)$ satisfies `IsRoeMatrix`
globally on $\mathbb{R}$. -/
theorem isRoeMatrix_burgersMidpoint :
    IsRoeMatrix scalarBurgersFlux scalarBurgersRoe Set.univ := by
  refine ⟨fun uL _ uR _ ↦ ?_, fun u _ ↦ ?_, fun uL _ uR _ ↦ ?_⟩
  · refine isHyperbolicMatrixAt_of_biorthogonal (lam := fun _ ↦ (uL 0 + uR 0) / 2)
      (l := fun _ _ ↦ 1) (r := fun _ _ ↦ 1) ?_ ?_
    · intro i j; fin_cases i; fin_cases j; simp [dotProduct]
    · intro i; fin_cases i; rw [isRightEigenpair_iff]
      refine ⟨fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
      ext k; fin_cases k
      simp [scalarBurgersRoe, Matrix.mulVec, dotProduct]
  · ext h j
    match h, j with
    | 0, 0 =>
      have hp0 : HasFDerivAt (fun v : Fin 1 → ℝ ↦ v 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
      have hd : HasFDerivAt (fun v : Fin 1 → ℝ ↦ scalarBurgersFlux v 0)
          (u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
        have hm := HasFDerivAt.const_mul (HasFDerivAt.pow hp0 2) (1 / 2 : ℝ)
        refine hm.congr_fderiv ?_
        ext v; simp; ring
      rw [jacobianMatrix_apply, hd.fderiv]
      simp [scalarBurgersRoe]
  · ext i; fin_cases i
    simp [scalarBurgersRoe, scalarBurgersFlux, Matrix.mulVec, dotProduct]
    ring

/-- Cubic scalar flux $u \mapsto u_0^3$ as a $1$-component vector field. -/
noncomputable def scalarCubicFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ (u 0) ^ 3

/-- Naive arithmetic midpoint Jacobian $3\bigl(\frac{u_L + u_R}{2}\bigr)^2$ for $f(u) = u^3$. -/
noncomputable def scalarCubicMidJac (uL uR : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 3 * ((uL 0 + uR 0) / 2) ^ 2

/-- Sharpness counterexample: for a non-quadratic flux $f(u) = u^3$, the arithmetic midpoint
Jacobian $Df\bigl(\frac{u_L + u_R}{2}\bigr)$ is hyperbolic and consistent with $Df$, yet fails
Property (C) (`IsConservativeRoeMatrix`) at $u_L = 0, u_R = 2$. -/
theorem not_isConservativeRoeMatrix_cubicMidpoint :
    IsHyperbolicRoeMatrix scalarCubicMidJac Set.univ ∧
      IsConsistentRoeMatrix scalarCubicFlux scalarCubicMidJac Set.univ ∧
      ¬ IsConservativeRoeMatrix scalarCubicFlux scalarCubicMidJac Set.univ := by
  refine ⟨fun uL _ uR _ ↦ ?_, fun u _ ↦ ?_, fun hcons ↦ ?_⟩
  · refine isHyperbolicMatrixAt_of_biorthogonal
      (lam := fun _ ↦ 3 * ((uL 0 + uR 0) / 2) ^ 2)
      (l := fun _ _ ↦ 1) (r := fun _ _ ↦ 1) ?_ ?_
    · intro i j; fin_cases i; fin_cases j; simp [dotProduct]
    · intro i; fin_cases i; rw [isRightEigenpair_iff]
      refine ⟨fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
      ext k; fin_cases k
      simp [scalarCubicMidJac, Matrix.mulVec, dotProduct]
  · ext h j
    match h, j with
    | 0, 0 =>
      have hp0 : HasFDerivAt (fun v : Fin 1 → ℝ ↦ v 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
      have hd : HasFDerivAt (fun v : Fin 1 → ℝ ↦ scalarCubicFlux v 0)
          ((3 * (u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
        have hm := HasFDerivAt.pow hp0 3
        refine hm.congr_fderiv ?_
        ext v; simp
      rw [jacobianMatrix_apply, hd.fderiv]
      simp [scalarCubicMidJac]
  · have h := congrFun (hcons (fun _ ↦ 0) (Set.mem_univ _) (fun _ ↦ 2) (Set.mem_univ _)) 0
    simp [scalarCubicMidJac, scalarCubicFlux, Matrix.mulVec, dotProduct] at h
    norm_num at h

end Witnesses

end NumericalAnalysis.FiniteVolume
