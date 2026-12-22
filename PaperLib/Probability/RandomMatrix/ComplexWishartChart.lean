module

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gamma.Sqrt

/-!
# Complex Cholesky and Bartlett Decomposition on the Hermitian Positive-Definite Cone

In Lean with standard axioms, coordinate charts, Lebesgue Haar normalization, Cholesky Jacobian,
Bartlett decomposition, and smallest-eigenvalue Rayleigh characterization for standard nonsingular
complex Wishart matrices on `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)`.

## Main declarations

* `ProbabilityTheory.strictLowerTriangle`, `ProbabilityTheory.hermitianLowerCoordinates`,
  `ProbabilityTheory.hermitianLebesgue`, `ProbabilityTheory.isHermitian_coe_herm`,
  `ProbabilityTheory.isOpen_posDefHermMat`: real-diagonal and complex strictly lower-triangular
  coordinate chart, open positive-definite Hermitian cone, and normalized Lebesgue Haar measure on
  `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)`.
* `ProbabilityTheory.complexLowerTriangleMatrix`,
  `ProbabilityTheory.posDiagComplexLowerRegion`, `ProbabilityTheory.complexCholeskyGram`,
  `ProbabilityTheory.complexCholeskyInv`: complex Cholesky reconstruction, positive-diagonal
  domain, measurable left-inverse, bijection onto the Hermitian positive-definite cone, and real
  Jacobian `2 ^ k * ∏ j, d_j ^ (2 * (k - 1 - j) + 1)`.
* `ProbabilityTheory.nonsingularComplexWishartPDFReal`,
  `ProbabilityTheory.nonsingularComplexWishartPDF`,
  `ProbabilityTheory.nonsingularComplexWishartMeasure`,
  `ProbabilityTheory.complexBartlettDiagMeasure`, `ProbabilityTheory.complexBartlettMeasure`,
  `ProbabilityTheory.map_complexCholeskyGram_bartlett_eq_wishart`: standard nonsingular complex
  Wishart density/measure, Bartlett Cholesky law, and probability normalization.
* `ProbabilityTheory.complexWishartMinEigenvalue`,
  `ProbabilityTheory.le_complexWishartMinEigenvalue_iff`: smallest real eigenvalue of a complex
  Hermitian matrix and its Rayleigh-quotient characterization.

## References

* Anna Yesypenko, *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*,
  arXiv:2610.04574 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Frobenius normed/Borel structure, Hermitian Lebesgue measure, and complex Cholesky -/

section HermitianSubspaceInstances

variable (k : ℕ)

/-- Frobenius `NormedAddCommGroup` on `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)` whose
topology and uniformity are definitionally the subtype ones. -/
scoped instance hermitianMatrixNormedAddCommGroup :
    NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  let _ : NormedAddCommGroup (Matrix (Fin k) (Fin k) ℂ) := Matrix.frobeniusNormedAddCommGroup
  let base : NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
    Submodule.normedAddCommGroup _
  { base with toMetricSpace := base.toMetricSpace.replaceUniformity rfl }

/-- Real `NormedSpace` structure on the `k × k` complex Hermitian subspace. -/
scoped instance hermitianMatrixNormedSpace :
    NormedSpace ℝ (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  let _ : NormedAddCommGroup (Matrix (Fin k) (Fin k) ℂ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin k) (Fin k) ℂ) := Matrix.frobeniusNormedSpace
  { __ := (inferInstance : Module ℝ (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)))
    norm_smul_le r A := norm_smul_le r (A : Matrix (Fin k) (Fin k) ℂ) }

scoped instance hermitianMatrixIsUniformAddGroup :
    IsUniformAddGroup (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

scoped instance hermitianMatrixBorelSpace :
    BorelSpace (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  Subtype.borelSpace _

end HermitianSubspaceInstances

/-- Every element of `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)` is Hermitian. -/
theorem isHermitian_coe_herm {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :
    (W : Matrix (Fin k) (Fin k) ℂ).IsHermitian := W.property

private lemma measurable_cmat_entry {m n : Type*} (i : m) (j : n) :
    Measurable fun G : Matrix m n ℂ ↦ G i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Strictly lower-triangular index pairs `(i, j)` with `j < i` of a `k × k` matrix. -/
abbrev strictLowerTriangle (k : ℕ) := {ij : Fin k × Fin k // ij.2 < ij.1}

private abbrev cholRealIdx (k : ℕ) := Fin k ⊕ (strictLowerTriangle k × Fin 2)

private def cholRealEquiv (k : ℕ) :
    ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) ≃L[ℝ] (cholRealIdx k → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Sum.elim p.1 (fun q ↦ ![(p.2 q.1).re, (p.2 q.1).im] q.2)
      invFun := fun x ↦ (fun j ↦ x (Sum.inl j),
        fun ij ↦ ⟨x (Sum.inr (ij, 0)), x (Sum.inr (ij, 1))⟩)
      map_add' := fun _ _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> rfl
      map_smul' := fun _ _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> simp [Complex.real_smul]
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ Complex.ext rfl rfl)
      right_inv := fun _ ↦ funext fun c ↦ by
        rcases c with j | ⟨ij, b⟩; · rfl
        fin_cases b <;> rfl }

private lemma measurePreserving_cholRealEquiv_symm (k : ℕ) :
    MeasurePreserving (cholRealEquiv k).symm
      (volume : Measure (cholRealIdx k → ℝ))
      (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))) := by
  have hsplit : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : cholRealIdx k ↦ ℝ)
      (volume : Measure (cholRealIdx k → ℝ))
      ((volume : Measure (Fin k → ℝ)).prod
        (volume : Measure ((strictLowerTriangle k × Fin 2) → ℝ))) := by
    simpa only [volume_pi] using MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : cholRealIdx k ↦ (volume : Measure ℝ))
  have hsig : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ ℝ)
        (Equiv.sigmaEquivProd (strictLowerTriangle k) (Fin 2)).symm)
      (volume : Measure ((strictLowerTriangle k × Fin 2) → ℝ))
      (Measure.pi fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ (volume : Measure ℝ)) := by
    simpa only [volume_pi] using MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ ℝ)
      (Equiv.sigmaEquivProd (strictLowerTriangle k) (Fin 2)).symm
  have hcur : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : strictLowerTriangle k) (_ : Fin 2) ↦ ℝ))
      (Measure.pi fun _ : (_ : strictLowerTriangle k) × Fin 2 ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : strictLowerTriangle k ↦ (volume : Measure (Fin 2 → ℝ))) := by
    simpa only [volume_pi] using TauCeti.measurePreserving_piCurry
      (fun (_ : strictLowerTriangle k) (_ : Fin 2) ↦ (volume : Measure ℝ))
  have hcpx : MeasurePreserving
      (fun f : strictLowerTriangle k → (Fin 2 → ℝ) ↦
        fun ij ↦ Complex.measurableEquivPi.symm (f ij))
      (Measure.pi fun _ : strictLowerTriangle k ↦ (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (strictLowerTriangle k → ℂ)) := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi
  have htot := ((MeasurePreserving.id (volume : Measure (Fin k → ℝ))).prod
    (hcpx.comp (hcur.comp hsig))).comp hsplit
  rw [← Measure.volume_eq_prod] at htot
  refine htot.congr (cholRealEquiv k).symm.continuous.measurable (ae_of_all _ fun x ↦ ?_)
  refine Prod.ext (funext fun _ ↦ rfl) (funext fun ij ↦ Complex.ext ?_ ?_) <;>
    simp [cholRealEquiv, MeasurableEquiv.piCurry, Sigma.curry, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.sumPiEquivProdPi]

private instance isAddHaarMeasure_volume_hermCoords (k : ℕ) :
    (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))).IsAddHaarMeasure := by
  rw [← (measurePreserving_cholRealEquiv_symm k).map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map (cholRealEquiv k).symm
    (volume : Measure (cholRealIdx k → ℝ))

/-- Continuous real-linear coordinate chart on `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)`
reading off the `k` real diagonal entries and the `k * (k - 1) / 2` strictly lower complex
entries. -/
def hermitianLowerCoordinates (k : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) ≃L[ℝ]
      (Fin k → ℝ) × (strictLowerTriangle k → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun W ↦ (fun i ↦ ((W : Matrix (Fin k) (Fin k) ℂ) i i).re,
        fun ij ↦ (W : Matrix (Fin k) (Fin k) ℂ) ij.val.1 ij.val.2)
      invFun := fun p ↦ Subtype.mk (Matrix.of fun i j ↦
          if h : j < i then p.2 ⟨(i, j), h⟩
          else if h' : i < j then star (p.2 ⟨(j, i), h'⟩)
          else (p.1 i : ℂ)) <|
        Matrix.IsHermitian.ext fun i j ↦ by
          simp only [Matrix.of_apply]
          by_cases h1 : i < j
          · simp [h1, not_lt_of_gt h1]
          · by_cases h2 : j < i
            · simp [h1, h2]
            · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
              subst hij; simp
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
      map_smul' := fun r W ↦ Prod.ext (funext fun i ↦ by
          change ((r • (W : Matrix (Fin k) (Fin k) ℂ)) i i).re =
            r * ((W : Matrix (Fin k) (Fin k) ℂ) i i).re
          simp [Matrix.smul_apply, Complex.real_smul])
        (funext fun _ ↦ rfl)
      left_inv := fun W ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        change (if h : j < i then (W : Matrix (Fin k) (Fin k) ℂ) i j
          else if i < j then star ((W : Matrix (Fin k) (Fin k) ℂ) j i)
          else (((W : Matrix (Fin k) (Fin k) ℂ) i i).re : ℂ)) =
          (W : Matrix (Fin k) (Fin k) ℂ) i j
        by_cases h1 : j < i
        · simp [h1]
        · by_cases h2 : i < j
          · simp only [h1, dite_false, h2, ite_true]
            exact congr_fun (congr_fun (isHermitian_coe_herm W).eq i) j
          · have hij : i = j := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst hij; simp only [lt_irrefl, dite_false, ite_false]
            have him : ((W : Matrix (Fin k) (Fin k) ℂ) i i).im = 0 := by
              have h := congrArg Complex.im
                (congr_fun (congr_fun (isHermitian_coe_herm W).eq i) i)
              simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
              linarith
            exact Complex.ext rfl him.symm
      right_inv := fun ⟨d, z⟩ ↦ Prod.ext (funext fun i ↦ by
          change ((if h : i < i then z ⟨(i, i), h⟩
            else if h' : i < i then star (z ⟨(i, i), h'⟩)
            else (d i : ℂ))).re = d i; simp)
        (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
          change (if h : j < i then z ⟨(i, j), h⟩
            else if h' : i < j then star (z ⟨(j, i), h'⟩)
            else (d i : ℂ)) = z ⟨(i, j), hij⟩; simp [hij]) }

@[simp]
theorem hermitianLowerCoordinates_apply_fst {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) (i : Fin k) :
    (hermitianLowerCoordinates k W).1 i = ((W : Matrix (Fin k) (Fin k) ℂ) i i).re := (rfl)

@[simp]
theorem hermitianLowerCoordinates_apply_snd {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) (ij : strictLowerTriangle k) :
    (hermitianLowerCoordinates k W).2 ij = (W : Matrix (Fin k) (Fin k) ℂ) ij.val.1 ij.val.2 := (rfl)

theorem coe_hermitianLowerCoordinates_symm_apply {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) (i j : Fin k) :
    (((hermitianLowerCoordinates k).symm p :
      selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ) i j =
      if h : j < i then p.2 ⟨(i, j), h⟩
      else if h' : i < j then star (p.2 ⟨(j, i), h'⟩)
      else (p.1 i : ℂ) := (rfl)

/-- Lebesgue measure on the `k × k` complex Hermitian subspace, normalized by the real diagonal
and planar complex strictly lower-triangular coordinates. -/
def hermitianLebesgue (k : ℕ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))).map
    (hermitianLowerCoordinates k).symm

theorem hermitianLebesgue_def (k : ℕ) :
    hermitianLebesgue k =
      (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))).map
        (hermitianLowerCoordinates k).symm := (rfl)

theorem measurePreserving_hermitianLowerCoordinates_symm (k : ℕ) :
    MeasurePreserving (hermitianLowerCoordinates k).symm volume (hermitianLebesgue k) :=
  ⟨(hermitianLowerCoordinates k).symm.continuous.measurable, rfl⟩

/-- `hermitianLowerCoordinates k` is measure-preserving from `hermitianLebesgue k` to `volume`. -/
theorem measurePreserving_hermitianLowerCoordinates (k : ℕ) :
    MeasurePreserving (hermitianLowerCoordinates k) (hermitianLebesgue k) volume :=
  (measurePreserving_hermitianLowerCoordinates_symm k).symm
    (hermitianLowerCoordinates k).symm.toHomeomorph.toMeasurableEquiv

instance hermitianLebesgueIsAddHaarMeasure (k : ℕ) :
    (hermitianLebesgue k).IsAddHaarMeasure :=
  ContinuousLinearEquiv.isAddHaarMeasure_map (hermitianLowerCoordinates k).symm
    (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)))

theorem isOpen_posDefHermMat (k : ℕ) :
    IsOpen {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
      (W : Matrix (Fin k) (Fin k) ℂ).PosDef} :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint

theorem measurableSet_posDefHermMat (k : ℕ) :
    MeasurableSet {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
      (W : Matrix (Fin k) (Fin k) ℂ).PosDef} :=
  (isOpen_posDefHermMat k).measurableSet

/-- Complex lower-triangular `k × k` matrix assembled from real diagonal `p.1` and strictly
lower-triangular complex entries `p.2`. -/
def complexLowerTriangleMatrix (k : ℕ)
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if h : j < i then p.2 ⟨(i, j), h⟩ else if i = j then (p.1 i : ℂ) else 0

theorem complexLowerTriangleMatrix_def (k : ℕ)
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    complexLowerTriangleMatrix k p = Matrix.of fun i j ↦
      if h : j < i then p.2 ⟨(i, j), h⟩ else if i = j then (p.1 i : ℂ) else 0 := (rfl)

theorem complexLowerTriangleMatrix_isLower {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    (complexLowerTriangleMatrix k p).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  simp [complexLowerTriangleMatrix, not_lt_of_gt hlt, hlt.ne]

@[simp]
theorem complexLowerTriangleMatrix_diag {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) (j : Fin k) :
    complexLowerTriangleMatrix k p j j = (p.1 j : ℂ) := by
  simp [complexLowerTriangleMatrix]

theorem complexLowerTriangleMatrix_of_lt {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) {i j : Fin k} (hij : j < i) :
    complexLowerTriangleMatrix k p i j = p.2 ⟨(i, j), hij⟩ := by
  simp [complexLowerTriangleMatrix, hij]

theorem complexLowerTriangleMatrix_of_gt {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) {i j : Fin k} (hij : i < j) :
    complexLowerTriangleMatrix k p i j = 0 :=
  complexLowerTriangleMatrix_isLower p (OrderDual.toDual_lt_toDual.mpr hij)

/-- Open positive-diagonal region in complex Cholesky coordinates. -/
def posDiagComplexLowerRegion (k : ℕ) :
    Set ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :=
  {p | ∀ j : Fin k, 0 < p.1 j}

theorem mem_posDiagComplexLowerRegion_iff {k : ℕ}
    {p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)} :
    p ∈ posDiagComplexLowerRegion k ↔ ∀ j : Fin k, 0 < p.1 j := Iff.rfl

theorem isOpen_posDiagComplexLowerRegion (k : ℕ) :
    IsOpen (posDiagComplexLowerRegion k) := by
  rw [show posDiagComplexLowerRegion k =
      ⋂ j : Fin k, ((fun d : Fin k → ℝ ↦ d j) ∘ Prod.fst) ⁻¹' Ioi 0 by
    ext p; simp [posDiagComplexLowerRegion]]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioi.preimage ((continuous_apply j).comp continuous_fst)

theorem measurableSet_posDiagComplexLowerRegion (k : ℕ) :
    MeasurableSet (posDiagComplexLowerRegion k) :=
  (isOpen_posDiagComplexLowerRegion k).measurableSet

/-- Complex Cholesky Gram map `(d, z) ↦ L(d, z) * L(d, z)ᴴ`. -/
def complexCholeskyGram (k : ℕ)
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
  ⟨complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k p)ᴴ,
    Matrix.isHermitian_mul_conjTranspose_self _⟩

@[simp]
theorem coe_complexCholeskyGram {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    (complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ) =
      complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k p)ᴴ := (rfl)

private lemma continuous_complexLowerTriangleMatrix (k : ℕ) :
    Continuous (complexLowerTriangleMatrix k) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : j < i
  · rw [funext fun p ↦ complexLowerTriangleMatrix_of_lt p h]
    exact (continuous_apply _).comp continuous_snd
  · by_cases hij : i = j
    · subst hij; rw [funext fun p ↦ complexLowerTriangleMatrix_diag p i]
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
    · rw [funext fun p ↦ complexLowerTriangleMatrix_of_gt p (lt_of_le_of_ne (not_lt.mp h) hij)]
      exact continuous_const

@[fun_prop]
theorem measurable_complexCholeskyGram (k : ℕ) :
    Measurable (complexCholeskyGram k) :=
  (continuous_induced_rng.mpr
    ((continuous_complexLowerTriangleMatrix k).matrix_mul
      (continuous_complexLowerTriangleMatrix k).matrix_conjTranspose)).measurable

theorem det_complexLowerTriangleMatrix {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    (complexLowerTriangleMatrix k p).det = ((∏ j : Fin k, p.1 j : ℝ) : ℂ) := by
  rw [(complexLowerTriangleMatrix_isLower p).det_eq_prod_diag OrderDual.toDual.injective]
  simp [complexLowerTriangleMatrix_diag, Complex.ofReal_prod]

theorem posDef_complexCholeskyGram {k : ℕ}
    {p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)}
    (hp : p ∈ posDiagComplexLowerRegion k) :
    (complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ).PosDef := by
  have hdet : (complexLowerTriangleMatrix k p).det ≠ 0 := by
    rw [det_complexLowerTriangleMatrix]
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hp j).ne')
  have hdet_ct : (complexLowerTriangleMatrix k p)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdet
  have hinj : Function.Injective (complexLowerTriangleMatrix k p)ᴴ.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet_ct))
  simpa [coe_complexCholeskyGram] using Matrix.PosDef.one.conjTranspose_mul_mul_same hinj

private def cholStage {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) : ℕ → Matrix (Fin k) (Fin k) ℂ
  | 0 => 0
  | c + 1 =>
    if hc : c < k then
      let jc : Fin k := ⟨c, hc⟩
      let L := cholStage W c
      let dc : ℝ := Real.sqrt ((W jc jc).re -
        ∑ m : Fin k, if m < jc then Complex.normSq (L jc m) else 0)
      Matrix.of fun i j ↦
        if j = jc then
          if i < jc then 0
          else if i = jc then (dc : ℂ)
          else (W i jc - ∑ m : Fin k, if m < jc then L i m * star (L jc m) else 0) / (dc : ℂ)
        else L i j
    else cholStage W c

private lemma measurable_cholStage (k n : ℕ) :
    Measurable fun W : Matrix (Fin k) (Fin k) ℂ ↦ cholStage W n := by
  induction n with
  | zero => exact measurable_const
  | succ c ih =>
    by_cases hc : c < k
    · let jc : Fin k := ⟨c, hc⟩
      have hL : ∀ i j, Measurable fun W : Matrix (Fin k) (Fin k) ℂ ↦ cholStage W c i j :=
        fun i j ↦ (measurable_cmat_entry i j).comp ih
      have hdc : Measurable fun W : Matrix (Fin k) (Fin k) ℂ ↦ Real.sqrt ((W jc jc).re -
          ∑ m : Fin k, if m < jc then Complex.normSq (cholStage W c jc m) else 0) :=
        Real.continuous_sqrt.measurable.comp
          ((Complex.continuous_re.measurable.comp (measurable_cmat_entry jc jc)).sub
            (Finset.measurable_sum Finset.univ fun m _ ↦ by
              by_cases hm : m < jc
              · simp only [hm, ite_true]
                exact Complex.continuous_normSq.measurable.comp (hL jc m)
              · simp only [hm, ite_false]; exact measurable_const))
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      simp_rw [show ∀ W : Matrix (Fin k) (Fin k) ℂ, cholStage W (c + 1) i j =
          if j = jc then
            if i < jc then 0
            else if i = jc then (Real.sqrt ((W jc jc).re -
              ∑ m : Fin k, if m < jc then Complex.normSq (cholStage W c jc m) else 0) : ℂ)
            else (W i jc - ∑ m : Fin k, if m < jc then
              cholStage W c i m * star (cholStage W c jc m) else 0) /
              (Real.sqrt ((W jc jc).re -
                ∑ m : Fin k, if m < jc then Complex.normSq (cholStage W c jc m) else 0) : ℂ)
          else cholStage W c i j from fun W ↦ by simp [cholStage, hc, jc]]
      by_cases hj : j = jc
      · subst hj; simp only [ite_true]
        by_cases hi1 : i < jc
        · simp only [hi1, ite_true]; exact measurable_const
        · by_cases hi2 : i = jc
          · subst hi2; simp only [lt_irrefl, ite_false, ite_true]
            exact Complex.continuous_ofReal.measurable.comp hdc
          · simp only [hi1, ite_false, hi2]
            refine ((measurable_cmat_entry i jc).sub
              (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)).div
              (Complex.continuous_ofReal.measurable.comp hdc)
            by_cases hm : m < jc
            · simp only [hm, ite_true]
              exact (hL i m).mul (continuous_star.measurable.comp (hL jc m))
            · simp only [hm, ite_false]; exact measurable_const
      · simp only [hj, ite_false]; exact hL i j
    · rw [show (fun W : Matrix (Fin k) (Fin k) ℂ ↦ cholStage W (c + 1)) =
        fun W ↦ cholStage W c from funext fun W ↦ by simp [cholStage, hc]]
      exact ih

private lemma cholStage_eq_of_lt {k : ℕ} {p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)}
    (hp : p ∈ posDiagComplexLowerRegion k) :
    ∀ (n : ℕ) (i j : Fin k), j.val < n →
      cholStage (complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k p)ᴴ) n i j =
        complexLowerTriangleMatrix k p i j := by
  set L := complexLowerTriangleMatrix k p
  intro n
  induction n with
  | zero => have _ := hp; intro _ _ hj; omega
  | succ c ih =>
    intro i j hj
    by_cases hc : c < k
    · let jc : Fin k := ⟨c, hc⟩
      rw [show cholStage (L * Lᴴ) (c + 1) i j =
          if j = jc then
            if i < jc then 0
            else if i = jc then (Real.sqrt (((L * Lᴴ) jc jc).re -
              ∑ m : Fin k, if m < jc then Complex.normSq (cholStage (L * Lᴴ) c jc m) else 0) : ℂ)
            else ((L * Lᴴ) i jc - ∑ m : Fin k, if m < jc then
              cholStage (L * Lᴴ) c i m * star (cholStage (L * Lᴴ) c jc m) else 0) /
              (Real.sqrt (((L * Lᴴ) jc jc).re -
                ∑ m : Fin k, if m < jc then Complex.normSq (cholStage (L * Lᴴ) c jc m) else 0) : ℂ)
          else cholStage (L * Lᴴ) c i j by simp [cholStage, hc, jc]]
      by_cases hjc : j = jc
      · subst hjc; simp only [ite_true]
        have hsum_diag : ((L * Lᴴ) jc jc).re -
            (∑ m : Fin k, if m < jc then Complex.normSq (cholStage (L * Lᴴ) c jc m) else 0) =
            (p.1 jc) ^ 2 := by
          have h1 : ((L * Lᴴ) jc jc).re = ∑ m : Fin k, Complex.normSq (L jc m) := by
            simp [Matrix.mul_apply, Complex.mul_conj]
          have h2 : ∑ m : Fin k, Complex.normSq (L jc m) =
              (∑ m : Fin k, if m < jc then Complex.normSq (L jc m) else 0) + (p.1 jc) ^ 2 := by
            rw [← Finset.sum_filter,
              ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < jc)
                (fun m ↦ Complex.normSq (L jc m))]; congr 1
            rw [Finset.sum_eq_single jc]
            · simp [L, complexLowerTriangleMatrix_diag, Complex.normSq_ofReal, sq]
            · intro m hm hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
              rw [show L jc m = 0 from
                complexLowerTriangleMatrix_of_gt p (lt_of_le_of_ne hm hne.symm), map_zero]
            · simp
          have h3 : (∑ m : Fin k, if m < jc then
                Complex.normSq (cholStage (L * Lᴴ) c jc m) else 0) =
              ∑ m : Fin k, if m < jc then Complex.normSq (L jc m) else 0 :=
            Finset.sum_congr rfl fun m _ ↦ by
              by_cases hm : m < jc
              · simp only [hm, ite_true]; rw [ih jc m hm]
              · simp [hm]
          linarith
        rw [hsum_diag, Real.sqrt_sq (hp jc).le]
        by_cases hi1 : i < jc
        · simp [hi1, L, complexLowerTriangleMatrix_of_gt p hi1]
        · by_cases hi2 : i = jc
          · subst hi2; simp [L, complexLowerTriangleMatrix_diag]
          · simp only [hi1, ite_false, hi2]
            have hent : (L * Lᴴ) i jc = L i jc * (p.1 jc : ℂ) +
                ∑ m : Fin k, if m < jc then L i m * star (L jc m) else 0 := by
              rw [Matrix.mul_apply, ← Finset.sum_filter,
                ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < jc)
                  (fun m ↦ L i m * (Lᴴ m jc)), add_comm]; congr 1
              rw [Finset.sum_eq_single jc]
              · simp [L, complexLowerTriangleMatrix_diag]
              · intro m hm hne
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
                rw [show Lᴴ m jc = star (L jc m) from rfl,
                  show L jc m = 0 from complexLowerTriangleMatrix_of_gt p
                    (lt_of_le_of_ne hm hne.symm), star_zero, mul_zero]
              · simp
            have hsum_off : (∑ m : Fin k, if m < jc then
                  cholStage (L * Lᴴ) c i m * star (cholStage (L * Lᴴ) c jc m) else 0) =
                ∑ m : Fin k, if m < jc then L i m * star (L jc m) else 0 :=
              Finset.sum_congr rfl fun m _ ↦ by
                by_cases hm : m < jc
                · simp only [hm, ite_true, ih i m hm, ih jc m hm]
                · simp [hm]
            rw [hsum_off, hent, add_sub_cancel_right,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hp jc).ne')]
      · simp only [hjc, ite_false]
        exact ih i j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (Fin.val_ne_of_ne hjc))
    · rw [show cholStage (L * Lᴴ) (c + 1) i j = cholStage (L * Lᴴ) c i j by simp [cholStage, hc]]
      exact ih i j (lt_of_lt_of_le j.isLt (not_lt.mp hc))

/-- Measurable left-inverse to `complexCholeskyGram k` on `posDiagComplexLowerRegion k`. -/
def complexCholeskyInv (k : ℕ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :
    (Fin k → ℝ) × (strictLowerTriangle k → ℂ) :=
  let L := cholStage (W : Matrix (Fin k) (Fin k) ℂ) k
  (fun j ↦ (L j j).re, fun ij ↦ L ij.val.1 ij.val.2)

@[fun_prop]
theorem measurable_complexCholeskyInv (k : ℕ) :
    Measurable (complexCholeskyInv k) := by
  have hval : Measurable
      (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) →
        Matrix (Fin k) (Fin k) ℂ) := continuous_subtypeVal.measurable
  have hst := (measurable_cholStage k k).comp hval
  exact Measurable.prodMk
    (measurable_pi_iff.mpr fun j ↦ Complex.continuous_re.measurable.comp
      ((measurable_cmat_entry j j).comp hst))
    (measurable_pi_iff.mpr fun ij ↦ (measurable_cmat_entry ij.val.1 ij.val.2).comp hst)

theorem complexCholeskyInv_gram {k : ℕ}
    {p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)}
    (hp : p ∈ posDiagComplexLowerRegion k) :
    complexCholeskyInv k (complexCholeskyGram k p) = p := by
  have hall : ∀ i j : Fin k,
      cholStage (complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ) k i j =
        complexLowerTriangleMatrix k p i j := fun i j ↦ cholStage_eq_of_lt hp k i j j.isLt
  refine Prod.ext (funext fun j ↦ ?_) (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
  · simp only [complexCholeskyInv, hall j j, complexLowerTriangleMatrix_diag, Complex.ofReal_re]
  · simp only [complexCholeskyInv, hall i j, complexLowerTriangleMatrix_of_lt p hij]

theorem injOn_complexCholeskyGram (k : ℕ) :
    Set.InjOn (complexCholeskyGram k) (posDiagComplexLowerRegion k) :=
  fun _ hp₁ _ hp₂ heq ↦ by
    rw [← complexCholeskyInv_gram hp₁, heq, complexCholeskyInv_gram hp₂]

theorem image_complexCholeskyGram_posDiag (k : ℕ) :
    complexCholeskyGram k '' posDiagComplexLowerRegion k =
      {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
        (W : Matrix (Fin k) (Fin k) ℂ).PosDef} := by
  ext W; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp, hWp⟩ ↦ hWp ▸ posDef_complexCholeskyGram hp, fun hW ↦ ?_⟩
  obtain ⟨B, hB_up, hB_pos, hBB⟩ := hW.exists_isUpperTriangular_conjTranspose_mul_self_eq
  let p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ) :=
    (fun j ↦ (B j j).re, fun ij ↦ star (B ij.val.2 ij.val.1))
  have hp : p ∈ posDiagComplexLowerRegion k := fun j ↦ (Complex.pos_iff.mp (hB_pos j)).1
  have hL : complexLowerTriangleMatrix k p = Bᴴ := by
    ext i j; simp only [complexLowerTriangleMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, p]
    by_cases h1 : j < i
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2; simp only [lt_irrefl, dite_false, ite_true]
        exact Complex.ext rfl (by simp [(Complex.pos_iff.mp (hB_pos i)).2.symm])
      · simp [h1, h2, hB_up (lt_of_le_of_ne (not_lt.mp h1) h2)]
  exact ⟨p, hp, Subtype.ext (by rw [coe_complexCholeskyGram, hL,
    Matrix.conjTranspose_conjTranspose, hBB])⟩

private def cholKey {k : ℕ} : cholRealIdx k → Fin k ×ₗ Fin k ×ₗ Fin 2
  | Sum.inl j => toLex (j, toLex (j, 0))
  | Sum.inr (ij, b) => toLex (ij.val.2, toLex (ij.val.1, b))

private lemma cholKey_injective (k : ℕ) : Function.Injective (cholKey (k := k)) := by
  rintro (j₁ | ⟨⟨⟨i₁, j₁⟩, h₁⟩, b₁⟩) (j₂ | ⟨⟨⟨i₂, j₂⟩, h₂⟩, b₂⟩) heq <;>
    simp only [cholKey, toLex_inj, Prod.mk.injEq] at heq
  · rw [heq.1]
  · exfalso; rcases heq with ⟨rfl, rfl, _⟩; exact lt_irrefl _ h₂
  · exfalso; rcases heq with ⟨rfl, rfl, _⟩; exact lt_irrefl _ h₁
  · rcases heq with ⟨rfl, rfl, rfl⟩; rfl

private def complexCholeskyCoords (k : ℕ) :
    (Fin k → ℝ) × (strictLowerTriangle k → ℂ) →
      (Fin k → ℝ) × (strictLowerTriangle k → ℂ) :=
  hermitianLowerCoordinates k ∘ complexCholeskyGram k

private def fderivComplexCholeskyCoords (k : ℕ)
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) →L[ℝ]
      ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        let M := complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k h)ᴴ +
          complexLowerTriangleMatrix k h * (complexLowerTriangleMatrix k p)ᴴ
        (fun i ↦ (M i i).re, fun ij ↦ M ij.val.1 ij.val.2)
      map_add' := fun h₁ h₂ ↦ by
        have hH : complexLowerTriangleMatrix k (h₁ + h₂) =
            complexLowerTriangleMatrix k h₁ + complexLowerTriangleMatrix k h₂ := by
          ext i j; simp only [complexLowerTriangleMatrix, Matrix.of_apply, Matrix.add_apply]
          split_ifs <;> simp
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
        · simp only [Prod.fst_add, Pi.add_apply, hH, Matrix.conjTranspose_add, Matrix.mul_add,
            Matrix.add_mul, Matrix.add_apply, Complex.add_re]; ring
        · simp only [Prod.snd_add, Pi.add_apply, hH, Matrix.conjTranspose_add, Matrix.mul_add,
            Matrix.add_mul, Matrix.add_apply]; ring
      map_smul' := fun r h ↦ by
        have hH : complexLowerTriangleMatrix k (r • h) = r • complexLowerTriangleMatrix k h := by
          ext i j; simp only [complexLowerTriangleMatrix, Matrix.of_apply, Matrix.smul_apply]
          split_ifs <;> simp [Complex.real_smul]
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
          simp [hH, Matrix.conjTranspose_smul, Complex.real_smul, mul_add] }

private lemma hasFDerivAt_complexLowerEntry {k : ℕ} (i j : Fin k)
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    ∃ Lij : ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) →L[ℝ] ℂ,
      (∀ q, Lij q = complexLowerTriangleMatrix k q i j) ∧
      HasFDerivAt (fun q ↦ complexLowerTriangleMatrix k q i j) Lij p := by
  let Lij : ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) →L[ℝ] ℂ :=
    if h : j < i then
      (ContinuousLinearMap.proj (R := ℝ) ⟨(i, j), h⟩).comp (ContinuousLinearMap.snd ℝ _ _)
    else if i = j then
      Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _))
    else 0
  have happ : ∀ q, Lij q = complexLowerTriangleMatrix k q i j := fun q ↦ by
    simp only [Lij, complexLowerTriangleMatrix, Matrix.of_apply]
    by_cases h : j < i
    · simp [h]
    · by_cases heq : i = j <;> simp [h, heq]
  exact ⟨Lij, happ, (funext happ) ▸ Lij.hasFDerivAt⟩

private lemma hasFDerivAt_complexCholeskyCoords {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    HasFDerivAt (complexCholeskyCoords k) (fderivComplexCholeskyCoords k p) p := by
  have hentry (i j : Fin k) :
      ∃ Mij : ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) →L[ℝ] ℂ,
        HasFDerivAt (fun q ↦ (complexLowerTriangleMatrix k q *
          (complexLowerTriangleMatrix k q)ᴴ) i j) Mij p ∧
        ∀ h, Mij h = (complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k h)ᴴ +
          complexLowerTriangleMatrix k h * (complexLowerTriangleMatrix k p)ᴴ) i j := by
    choose Lfn hLapp hLfderiv using fun m ↦ hasFDerivAt_complexLowerEntry i m p
    choose Rfn hRapp hRfderiv using fun m ↦ hasFDerivAt_complexLowerEntry j m p
    have hterm (m : Fin k) :
        ∃ Tm : ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) →L[ℝ] ℂ,
          HasFDerivAt (fun q ↦ complexLowerTriangleMatrix k q i m *
            star (complexLowerTriangleMatrix k q j m)) Tm p ∧
          ∀ h, Tm h = complexLowerTriangleMatrix k p i m *
              star (complexLowerTriangleMatrix k h j m) +
            complexLowerTriangleMatrix k h i m *
              star (complexLowerTriangleMatrix k p j m) := by
      refine ⟨_, (hLfderiv m).mul (Complex.conjCLE.hasFDerivAt.comp p (hRfderiv m)), fun h ↦ ?_⟩
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hLapp, hRapp]
      change _ * star _ + _ = _; ring
    choose Tfn hTfderiv hTapp using hterm
    refine ⟨∑ m : Fin k, Tfn m, ?_, fun h ↦ ?_⟩
    · exact (HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hTfderiv m).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [Matrix.mul_apply])
    · simp [hTapp, Matrix.mul_apply, Finset.sum_add_distrib]
  choose Mfn hMfderiv hMapp using hentry
  exact ((hasFDerivAt_pi.mpr fun i ↦ Complex.reCLM.hasFDerivAt.comp p (hMfderiv i i)).prodMk
    (hasFDerivAt_pi.mpr fun ij : strictLowerTriangle k ↦ hMfderiv ij.val.1 ij.val.2)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦
      Prod.ext (funext fun i ↦ by simp [fderivComplexCholeskyCoords, hMapp])
        (funext fun ij ↦ by simp [fderivComplexCholeskyCoords, hMapp]))

private lemma fderivComplexCholeskyCoords_apply_fst {k : ℕ}
    (p h : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) (i : Fin k) :
    (fderivComplexCholeskyCoords k p h).1 i =
      ((complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k h)ᴴ +
        complexLowerTriangleMatrix k h * (complexLowerTriangleMatrix k p)ᴴ) i i).re := (rfl)

private lemma fderivComplexCholeskyCoords_apply_snd {k : ℕ}
    (p h : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) (ij : strictLowerTriangle k) :
    (fderivComplexCholeskyCoords k p h).2 ij =
      (complexLowerTriangleMatrix k p * (complexLowerTriangleMatrix k h)ᴴ +
        complexLowerTriangleMatrix k h * (complexLowerTriangleMatrix k p)ᴴ) ij.val.1 ij.val.2 :=
            (rfl)

private lemma det_fderivComplexCholeskyCoords {k : ℕ}
    (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :
    (fderivComplexCholeskyCoords k p).det =
      2 ^ k * ∏ j : Fin k, (p.1 j) ^ (2 * (k - 1 - j.val) + 1) := by
  let e := (cholRealEquiv k).toLinearEquiv
  let T : Module.End ℝ (cholRealIdx k → ℝ) :=
    e.toLinearMap.comp ((fderivComplexCholeskyCoords k p).toLinearMap.comp e.symm.toLinearMap)
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj (fderivComplexCholeskyCoords k p).toLinearMap e,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (cholRealIdx k))]
  set M := LinearMap.toMatrix (Pi.basisFun ℝ (cholRealIdx k)) (Pi.basisFun ℝ (cholRealIdx k)) T
  have hM_apply (r c : cholRealIdx k) : M r c = T (Pi.single c 1) r := by simp [M]
  have hT_inl (x : cholRealIdx k → ℝ) (i : Fin k) :
      T x (Sum.inl i) = (fderivComplexCholeskyCoords k p (e.symm x)).1 i := rfl
  have hT_inr (x : cholRealIdx k → ℝ) (ij : strictLowerTriangle k) (b : Fin 2) :
      T x (Sum.inr (ij, b)) =
        ![((fderivComplexCholeskyCoords k p (e.symm x)).2 ij).re,
          ((fderivComplexCholeskyCoords k p (e.symm x)).2 ij).im] b := rfl
  have he_symm_fst (x : cholRealIdx k → ℝ) (j : Fin k) :
      (e.symm x).1 j = x (Sum.inl j) := rfl
  have he_symm_snd (x : cholRealIdx k → ℝ) (ij : strictLowerTriangle k) :
      (e.symm x).2 ij = ⟨x (Sum.inr (ij, 0)), x (Sum.inr (ij, 1))⟩ := rfl
  have hL_single_inl (j₀ a c : Fin k) :
      complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inl j₀) 1)) a c =
        if a = j₀ ∧ c = j₀ then 1 else 0 := by
    by_cases hlt : c < a
    · have hne : ¬(a = j₀ ∧ c = j₀) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hlt
      rw [complexLowerTriangleMatrix_of_lt _ hlt, he_symm_snd, ite_eq_right hne]
      exact Complex.ext (by simp) (by simp)
    · by_cases heq : a = c
      · subst heq; rw [complexLowerTriangleMatrix_diag, he_symm_fst]
        by_cases haj : a = j₀ <;> simp [haj]
      · have hne : ¬(a = j₀ ∧ c = j₀) := by rintro ⟨rfl, rfl⟩; exact heq rfl
        rw [complexLowerTriangleMatrix_of_gt _ (lt_of_le_of_ne (not_lt.mp hlt) heq),
          ite_eq_right hne]
  have hL_single_inr (kl : strictLowerTriangle k) (b₀ : Fin 2) (a c : Fin k) :
      complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inr (kl, b₀)) 1)) a c =
        if a = kl.val.1 ∧ c = kl.val.2 then (if b₀ = 0 then (1 : ℂ) else Complex.I) else 0 := by
    by_cases hlt : c < a
    · rw [complexLowerTriangleMatrix_of_lt _ hlt, he_symm_snd]
      by_cases hkl : (⟨(a, c), hlt⟩ : strictLowerTriangle k) = kl
      · subst hkl; fin_cases b₀ <;> exact Complex.ext (by simp) (by simp)
      · have hne : ¬(a = kl.val.1 ∧ c = kl.val.2) := fun h ↦ hkl (Subtype.ext (Prod.ext h.1 h.2))
        rw [ite_eq_right hne]; exact Complex.ext (by simp [hkl]) (by simp [hkl])
    · have hne : ¬(a = kl.val.1 ∧ c = kl.val.2) := fun h ↦ hlt (h.1 ▸ h.2 ▸ kl.property)
      rw [ite_eq_right hne]
      by_cases heq : a = c
      · subst heq; rw [complexLowerTriangleMatrix_diag, he_symm_fst]; simp
      · rw [complexLowerTriangleMatrix_of_gt _ (lt_of_le_of_ne (not_lt.mp hlt) heq)]
  have htri : M.BlockTriangular (OrderDual.toDual ∘ cholKey) := by
    intro r c hlt_key
    simp only [Function.comp_apply, OrderDual.toDual_lt_toDual] at hlt_key
    rw [hM_apply]
    rcases c with j₀ | ⟨kl, b₀⟩
    · rcases r with i | ⟨ij, b⟩ <;> simp only [cholKey, Prod.Lex.toLex_lt_toLex] at hlt_key
      · have hij : i < j₀ := by
          rcases hlt_key with h | ⟨rfl, h | ⟨_, h⟩⟩
          · exact h
          · exact absurd h (lt_irrefl _)
          · exact absurd h (Fin.not_lt_zero _)
        rw [hT_inl, fderivComplexCholeskyCoords_apply_fst]
        have h0 : (complexLowerTriangleMatrix k p *
              (complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inl j₀) 1)))ᴴ +
            complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inl j₀) 1)) *
              (complexLowerTriangleMatrix k p)ᴴ) i i = 0 := by
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hL_single_inl j₀, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hij.ne]
        rw [h0, Complex.zero_re]
      · have hj : ij.val.2 < j₀ := hlt_key.elim id fun h ↦ by
          exfalso; have := h.2.elim id (fun h' ↦ absurd h'.2 (Fin.not_lt_zero _))
          exact not_lt_of_gt ij.property (h.1 ▸ this)
        rw [hT_inr]
        have h0 : (fderivComplexCholeskyCoords k p (e.symm (Pi.single (Sum.inl j₀) 1))).2 ij =
            0 := by
          rw [fderivComplexCholeskyCoords_apply_snd]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hL_single_inl j₀, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          simp only [hj.ne, false_and, ite_false, star_zero, mul_zero, zero_add]
          by_cases hm : ij.val.1 = j₀ ∧ m = j₀
          · rw [hm.2, complexLowerTriangleMatrix_of_gt p hj, star_zero, mul_zero]
          · simp [hm]
        rw [h0]; fin_cases b <;> rfl
    · rcases r with i | ⟨ij, b⟩ <;> simp only [cholKey, Prod.Lex.toLex_lt_toLex] at hlt_key
      · have hik : i < kl.val.1 := hlt_key.elim (fun h ↦ h.trans kl.property)
          (fun h ↦ h.2.elim id fun h' ↦ absurd (h.1.symm.trans h'.1) kl.property.ne)
        rw [hT_inl, fderivComplexCholeskyCoords_apply_fst]
        have h0 : (complexLowerTriangleMatrix k p *
              (complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inr (kl, b₀)) 1)))ᴴ +
            complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inr (kl, b₀)) 1)) *
              (complexLowerTriangleMatrix k p)ᴴ) i i = 0 := by
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hL_single_inr kl b₀, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hik.ne]
        rw [h0, Complex.zero_re]
      · rw [hT_inr]
        rcases hlt_key with hcol | ⟨hcol_eq, hrow | ⟨hrow_eq, hb_lt⟩⟩
        · have hj1 : ij.val.2 ≠ kl.val.1 := (hcol.trans kl.property).ne
          have h0 : (fderivComplexCholeskyCoords k p
              (e.symm (Pi.single (Sum.inr (kl, b₀)) 1))).2 ij = 0 := by
            rw [fderivComplexCholeskyCoords_apply_snd]
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              hL_single_inr kl b₀, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            simp only [hj1, false_and, ite_false, star_zero, mul_zero, zero_add]
            by_cases hm : ij.val.1 = kl.val.1 ∧ m = kl.val.2
            · rw [hm.2, complexLowerTriangleMatrix_of_gt p hcol, star_zero, mul_zero]
            · simp [hm]
          rw [h0]; fin_cases b <;> rfl
        · have hj1 : ij.val.2 ≠ kl.val.1 := (ij.property.trans hrow).ne
          have hi1 : ij.val.1 ≠ kl.val.1 := hrow.ne
          have h0 : (fderivComplexCholeskyCoords k p
              (e.symm (Pi.single (Sum.inr (kl, b₀)) 1))).2 ij = 0 := by
            rw [fderivComplexCholeskyCoords_apply_snd]
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              hL_single_inr kl b₀, ← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj1, hi1]
          rw [h0]; fin_cases b <;> rfl
        · have hij_eq : ij = kl := Subtype.ext (Prod.ext hrow_eq hcol_eq)
          subst hij_eq
          have hb01 : b = 0 ∧ b₀ = 1 := by fin_cases b <;> fin_cases b₀ <;> simp_all
          rcases hb01 with ⟨rfl, rfl⟩
          have hj1 : ij.val.2 ≠ ij.val.1 := ij.property.ne
          have hsum : (fderivComplexCholeskyCoords k p
              (e.symm (Pi.single (Sum.inr (ij, 1)) 1))).2 ij = Complex.I * (p.1 ij.val.2 : ℂ) := by
            rw [fderivComplexCholeskyCoords_apply_snd]
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              hL_single_inr ij 1, ← Finset.sum_add_distrib]
            rw [Fintype.sum_eq_single ij.val.2 fun m hm ↦ by simp [hj1, hm]]
            simp [hj1]
          rw [hsum]; simp
  have hdiag_inl (j : Fin k) : M (Sum.inl j) (Sum.inl j) = 2 * p.1 j := by
    rw [hM_apply, hT_inl, fderivComplexCholeskyCoords_apply_fst]
    have hval : (complexLowerTriangleMatrix k p *
          (complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inl j) 1)))ᴴ +
        complexLowerTriangleMatrix k (e.symm (Pi.single (Sum.inl j) 1)) *
          (complexLowerTriangleMatrix k p)ᴴ) j j = ((2 * p.1 j : ℝ) : ℂ) := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hL_single_inl j,
        ← Finset.sum_add_distrib]
      rw [Fintype.sum_eq_single j fun m hm ↦ by simp [hm]]
      simp [complexLowerTriangleMatrix_diag]; ring
    rw [hval, Complex.ofReal_re]
  have hdiag_inr (ij : strictLowerTriangle k) (b : Fin 2) :
      M (Sum.inr (ij, b)) (Sum.inr (ij, b)) = p.1 ij.val.2 := by
    rw [hM_apply, hT_inr]
    have hj1 : ij.val.2 ≠ ij.val.1 := ij.property.ne
    have hsum : (fderivComplexCholeskyCoords k p
        (e.symm (Pi.single (Sum.inr (ij, b)) 1))).2 ij =
        (if b = 0 then (1 : ℂ) else Complex.I) * (p.1 ij.val.2 : ℂ) := by
      rw [fderivComplexCholeskyCoords_apply_snd]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hL_single_inr ij b, ← Finset.sum_add_distrib]
      rw [Fintype.sum_eq_single ij.val.2 fun m hm ↦ by simp [hj1, hm]]
      simp [hj1]
    rw [hsum]; fin_cases b <;> simp
  rw [htri.det_eq_prod_diag (OrderDual.toDual.injective.comp (cholKey_injective k)),
    Fintype.prod_sum_type]
  simp_rw [hdiag_inl, Fintype.prod_prod_type, hdiag_inr, Fin.prod_univ_two, ← sq]
  have hlow : (∏ ij : strictLowerTriangle k, (p.1 ij.val.2) ^ 2) =
      ∏ j : Fin k, (p.1 j) ^ (2 * (k - 1 - j.val)) := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.2 < ij.1)
      (by simp) (fun ij : Fin k × Fin k ↦ (p.1 ij.2) ^ 2),
      Finset.prod_filter, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only
    rw [← Finset.prod_filter, Finset.prod_const,
      show (Finset.univ.filter fun i : Fin k ↦ j < i) = Finset.Ioi j by ext i; simp,
      Fin.card_Ioi, ← pow_mul]
  rw [hlow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_succ']

/-! ### 2. Standard nonsingular complex Wishart law via Bartlett Cholesky -/

/-- Real-valued standard nonsingular complex Wishart density of degree `ν : ℕ`. -/
@[expose]
def nonsingularComplexWishartPDFReal {k : ℕ} (ν : ℕ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) : ℝ :=
  {W' : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
    k ≤ ν ∧ (W' : Matrix (Fin k) (Fin k) ℂ).PosDef}.indicator
    (fun W' ↦ ((W' : Matrix (Fin k) (Fin k) ℂ).det.re) ^ (ν - k) *
        Real.exp (-((W' : Matrix (Fin k) (Fin k) ℂ).trace).re) /
      (Real.pi ^ (k * (k - 1) / 2) * ∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ))) W

/-- Extended nonnegative standard nonsingular complex Wishart density. -/
@[expose]
def nonsingularComplexWishartPDF {k : ℕ} (ν : ℕ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal (nonsingularComplexWishartPDFReal ν W)

/-- Standard nonsingular complex Wishart measure against `hermitianLebesgue k`. -/
def nonsingularComplexWishartMeasure {k : ℕ} (ν : ℕ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) :=
  (hermitianLebesgue k).withDensity (nonsingularComplexWishartPDF ν)

theorem nonsingularComplexWishartMeasure_def {k : ℕ} (ν : ℕ) :
    nonsingularComplexWishartMeasure (k := k) ν =
      (hermitianLebesgue k).withDensity (nonsingularComplexWishartPDF ν) := (rfl)

theorem nonsingularComplexWishartPDFReal_of_posDef {k ν : ℕ} (hk : k ≤ ν)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)}
    (hW : (W : Matrix (Fin k) (Fin k) ℂ).PosDef) :
    nonsingularComplexWishartPDFReal ν W =
      ((W : Matrix (Fin k) (Fin k) ℂ).det.re) ^ (ν - k) *
          Real.exp (-((W : Matrix (Fin k) (Fin k) ℂ).trace).re) /
        (Real.pi ^ (k * (k - 1) / 2) * ∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ)) := by
  rw [nonsingularComplexWishartPDFReal]
  exact Set.indicator_of_mem (And.intro hk hW) _

theorem nonsingularComplexWishartPDF_of_posDef {k ν : ℕ} (hk : k ≤ ν)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)}
    (hW : (W : Matrix (Fin k) (Fin k) ℂ).PosDef) :
    nonsingularComplexWishartPDF ν W =
      ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℂ).det.re) ^ (ν - k) *
          Real.exp (-((W : Matrix (Fin k) (Fin k) ℂ).trace).re) /
        (Real.pi ^ (k * (k - 1) / 2) * ∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ))) := by
  rw [nonsingularComplexWishartPDF, nonsingularComplexWishartPDFReal_of_posDef hk hW]

theorem nonsingularComplexWishartPDF_of_not_posDef {k ν : ℕ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)}
    (hW : ¬ (W : Matrix (Fin k) (Fin k) ℂ).PosDef) :
    nonsingularComplexWishartPDF ν W = 0 := by
  have hnot : W ∉ {W' : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
      k ≤ ν ∧ (W' : Matrix (Fin k) (Fin k) ℂ).PosDef} := fun h ↦ hW h.2
  rw [nonsingularComplexWishartPDF, nonsingularComplexWishartPDFReal,
    Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]

@[fun_prop]
theorem measurable_nonsingularComplexWishartPDFReal (k ν : ℕ) :
    Measurable (nonsingularComplexWishartPDFReal (k := k) ν) := by
  by_cases hk : k ≤ ν
  · have heq : nonsingularComplexWishartPDFReal (k := k) ν =
        {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
            (W : Matrix (Fin k) (Fin k) ℂ).PosDef}.indicator fun W ↦
          ((W : Matrix (Fin k) (Fin k) ℂ).det.re) ^ (ν - k) *
              Real.exp (-((W : Matrix (Fin k) (Fin k) ℂ).trace).re) /
            (Real.pi ^ (k * (k - 1) / 2) * ∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ)) := by
      funext W
      by_cases hW : (W : Matrix (Fin k) (Fin k) ℂ).PosDef
      · rw [nonsingularComplexWishartPDFReal_of_posDef hk hW, Set.indicator_of_mem hW]
      · have hnot : W ∉ {W' : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
            k ≤ ν ∧ (W' : Matrix (Fin k) (Fin k) ℂ).PosDef} := fun h ↦ hW h.2
        rw [nonsingularComplexWishartPDFReal, Set.indicator_of_notMem hnot,
          Set.indicator_of_notMem hW]
    rw [heq]
    have hval : Measurable
        (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) →
          Matrix (Fin k) (Fin k) ℂ) := continuous_subtypeVal.measurable
    have hdet : Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) ↦
        ((W : Matrix (Fin k) (Fin k) ℂ).det).re :=
      Complex.continuous_re.measurable.comp
        ((Continuous.matrix_det continuous_subtypeVal).measurable)
    have htr : Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) ↦
        ((W : Matrix (Fin k) (Fin k) ℂ).trace).re :=
      Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_cmat_entry i i).comp hval
    exact (((hdet.pow_const _).mul (Real.measurable_exp.comp htr.neg)).div_const _).indicator
      (measurableSet_posDefHermMat k)
  · have heq : nonsingularComplexWishartPDFReal (k := k) ν = fun _ ↦ 0 := funext fun W ↦
      Set.indicator_of_notMem (fun h : k ≤ ν ∧ _ ↦ hk h.1) _
    rw [heq]; exact measurable_const

@[fun_prop]
theorem measurable_nonsingularComplexWishartPDF (k ν : ℕ) :
    Measurable (nonsingularComplexWishartPDF (k := k) ν) :=
  (measurable_nonsingularComplexWishartPDFReal k ν).ennreal_ofReal

/-- Root-Gamma law `(gammaMeasure a 1).map Real.sqrt` of a complex Bartlett diagonal entry. -/
def complexBartlettDiagMeasure (a : ℕ) : Measure ℝ :=
  (gammaMeasure (a : ℝ) 1).map Real.sqrt

theorem complexBartlettDiagMeasure_def (a : ℕ) :
    complexBartlettDiagMeasure a = (gammaMeasure (a : ℝ) 1).map Real.sqrt := (rfl)

/-- Product law of independent complex Bartlett coordinates. -/
def complexBartlettMeasure (k ν : ℕ) :
    Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ)) :=
  (Measure.pi fun j : Fin k ↦ complexBartlettDiagMeasure (ν - j.val)).prod
    (Measure.pi fun _ : strictLowerTriangle k ↦ stdComplexGaussianMeasure)

theorem complexBartlettMeasure_def (k ν : ℕ) :
    complexBartlettMeasure k ν =
      (Measure.pi fun j : Fin k ↦ complexBartlettDiagMeasure (ν - j.val)).prod
        (Measure.pi fun _ : strictLowerTriangle k ↦ stdComplexGaussianMeasure) := (rfl)

theorem isProbabilityMeasure_complexBartlettDiagMeasure {a : ℕ} (ha : 0 < a) :
    IsProbabilityMeasure (complexBartlettDiagMeasure a) := by
  let _ : IsProbabilityMeasure (gammaMeasure (a : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr ha) one_pos
  exact ⟨by rw [complexBartlettDiagMeasure,
    Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_complexBartlettMeasure {k ν : ℕ} (hk : k ≤ ν) :
    IsProbabilityMeasure (complexBartlettMeasure k ν) := by
  let _ : ∀ j : Fin k, IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
    fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
      (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hk))
  rw [complexBartlettMeasure_def]; infer_instance

theorem ae_posDiag_complexBartlettMeasure {k ν : ℕ} (hk : k ≤ ν) :
    ∀ᵐ p ∂(complexBartlettMeasure k ν), p ∈ posDiagComplexLowerRegion k := by
  let _ : ∀ j : Fin k, IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
    fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
      (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hk))
  have h1 : ∀ j : Fin k, ∀ᵐ p ∂(complexBartlettMeasure k ν), 0 < p.1 j := fun j ↦ by
    have hpos : ∀ᵐ x ∂(complexBartlettDiagMeasure (ν - j.val)), 0 < x := by
      have hm : MeasurableSet {x : ℝ | ¬ 0 < x} := by
        simpa only [not_lt, ← Iic_def] using (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
      rw [ae_iff, complexBartlettDiagMeasure,
        Measure.map_apply Real.continuous_sqrt.measurable hm]
      have hsub : Real.sqrt ⁻¹' {x : ℝ | ¬ 0 < x} ⊆ {y : ℝ | ¬ 0 < y} :=
        fun _ hy hy0 ↦ hy (Real.sqrt_pos.mpr hy0)
      exact measure_mono_null hsub (ae_iff.mp (ae_pos_gammaMeasure ((ν - j.val : ℕ) : ℝ) 1))
    exact ((MeasureTheory.measurePreserving_eval
        (fun j : Fin k ↦ complexBartlettDiagMeasure (ν - j.val)) j).comp
        MeasureTheory.measurePreserving_fst).quasiMeasurePreserving.ae hpos
  simpa [posDiagComplexLowerRegion, eventually_all] using h1

private lemma card_strictLowerTriangle (k : ℕ) :
    Fintype.card (strictLowerTriangle k) = k * (k - 1) / 2 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.2 < ij.1) (by simp),
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : (∑ i : Fin k, ∑ j : Fin k, if j < i then 1 else 0) = ∑ i : Fin k, i.val :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        show (Finset.univ.filter fun j : Fin k ↦ j < i) = Finset.Iio i by ext j; simp,
        Fin.card_Iio]
  rw [hrow, Fin.sum_univ_eq_sum_range (fun n ↦ n), Finset.sum_range_id]

private lemma stdComplexGaussianMeasure_eq_withDensity :
    stdComplexGaussianMeasure =
      (volume : Measure ℂ).withDensity
        (fun z ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-Complex.normSq z))) := by
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  rw [stdComplexGaussianMeasure_def,
    properComplexGaussianMeasure_eq_withDensity (0 : Fin 1 → ℂ)
      (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosDef.one,
    show (fun w : Fin 1 → ℂ ↦ w 0) = ⇑e from rfl,
    MeasurableEquiv.map_withDensity e volume _, hmp.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [congr_fun (properComplexGaussianPDF_eq_ofReal (0 : Fin 1 → ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) (e.symm z),
    properComplexGaussianPDFReal_of_posDef (0 : Fin 1 → ℂ) (e.symm z) Matrix.PosDef.one]
  congr 1
  simp [e, dotProduct, Matrix.mulVec, Complex.mul_conj, div_eq_mul_inv, mul_comm]

/-- **Complex Bartlett pushforward theorem**: for `k ≤ ν`, pushing `complexBartlettMeasure k ν`
along `complexCholeskyGram k` yields `nonsingularComplexWishartMeasure ν`. -/
theorem map_complexCholeskyGram_bartlett_eq_wishart {k ν : ℕ} (hk : k ≤ ν) :
    (complexBartlettMeasure k ν).map (complexCholeskyGram k) =
      nonsingularComplexWishartMeasure (k := k) ν := by
  let dPDF (j : Fin k) (t : ℝ) : ℝ :=
    (Ioi (0 : ℝ)).indicator (fun t ↦ 2 / ((ν - 1 - j.val).factorial : ℝ) *
      t ^ (2 * (ν - 1 - j.val) + 1) * Real.exp (-t ^ 2)) t
  have hd_meas (j : Fin k) : Measurable (dPDF j) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hd_nn (j : Fin k) (t : ℝ) : 0 ≤ dPDF j t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      simp only [dPDF, Set.indicator_of_mem ht]; positivity
    · simp [dPDF, Set.indicator_of_notMem ht]
  have hd_eq (j : Fin k) : complexBartlettDiagMeasure (ν - j.val) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (dPDF j t)) := by
    have hsub : (ν - j.val : ℕ) = (ν - 1 - j.val) + 1 := by have := j.isLt; omega
    rw [complexBartlettDiagMeasure, map_sqrt_gammaMeasure,
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [dPDF, Set.indicator_of_mem ht]; congr 1
      rw [Real.one_rpow, mul_one, one_mul, hsub, Nat.cast_add, Nat.cast_one,
        Real.Gamma_nat_eq_factorial, show 2 * (((ν - 1 - j.val : ℕ) : ℝ) + 1) - 1 =
          ((2 * (ν - 1 - j.val) + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    · simp [dPDF, Set.indicator_of_notMem ht]
  let zPDF (z : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-Complex.normSq z)
  have hz_meas : Measurable zPDF := by fun_prop
  have hz_nn (z : ℂ) : 0 ≤ zPDF z := by positivity
  let _ : ∀ j : Fin k,
      IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (dPDF j t))) :=
    fun j ↦ hd_eq j ▸ isProbabilityMeasure_complexBartlettDiagMeasure
      (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hk))
  let _ : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (zPDF z))) :=
    stdComplexGaussianMeasure_eq_withDensity ▸ inferInstance
  let fd (d : Fin k → ℝ) : ℝ≥0∞ := ∏ j : Fin k, ENNReal.ofReal (dPDF j (d j))
  let fz (z : strictLowerTriangle k → ℂ) : ℝ≥0∞ :=
    ∏ ij : strictLowerTriangle k, ENNReal.ofReal (zPDF (z ij))
  have hpi_d : Measure.pi (fun j : Fin k ↦ complexBartlettDiagMeasure (ν - j.val)) =
      volume.withDensity fd := by
    rw [funext hd_eq, volume_pi, pi_withDensity _ fun j ↦ (hd_meas j).ennreal_ofReal]
  have hpi_z : Measure.pi (fun _ : strictLowerTriangle k ↦ stdComplexGaussianMeasure) =
      volume.withDensity fz := by
    rw [show (fun _ : strictLowerTriangle k ↦ stdComplexGaussianMeasure) =
      fun _ ↦ volume.withDensity (fun w ↦ ENNReal.ofReal (zPDF w)) from
        funext fun _ ↦ stdComplexGaussianMeasure_eq_withDensity,
      volume_pi, pi_withDensity _ fun _ ↦ hz_meas.ennreal_ofReal]
  have hfd : Measurable fd := Finset.measurable_prod _ fun j _ ↦
    (hd_meas j).ennreal_ofReal.comp (measurable_pi_apply j)
  have hfz : Measurable fz := Finset.measurable_prod _ fun ij _ ↦
    hz_meas.ennreal_ofReal.comp (measurable_pi_apply ij)
  let bPDF (p : (Fin k → ℝ) × (strictLowerTriangle k → ℂ)) : ℝ≥0∞ := fd p.1 * fz p.2
  have hprod_wd : complexBartlettMeasure k ν = volume.withDensity bPDF := by
    let _ : ∀ j : Fin k, IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
      fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
        (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hk))
    let _ : IsProbabilityMeasure (volume.withDensity fd) := hpi_d ▸ inferInstance
    let _ : IsProbabilityMeasure (volume.withDensity fz) := hpi_z ▸ inferInstance
    rw [complexBartlettMeasure_def, hpi_d, hpi_z]
    refine Measure.ext fun s hs ↦ ?_
    have hm_ind : Measurable (s.indicator bPDF) :=
      ((hfd.comp measurable_fst).mul (hfz.comp measurable_snd)).indicator hs
    rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      Measure.volume_eq_prod, lintegral_prod (s.indicator bPDF) hm_ind.aemeasurable]
    have hinner (d : Fin k → ℝ) : (volume.withDensity fz) (Prod.mk d ⁻¹' s) =
        ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (d, z) * fz z ∂volume := by
      rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
        ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
      exact lintegral_congr fun z ↦ by by_cases hz : (d, z) ∈ s <;> simp [hz]
    simp_rw [hinner]
    have hm_in : Measurable fun d : Fin k → ℝ ↦
        ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (d, z) * fz z ∂volume :=
      Measurable.lintegral_prod_right'
        ((measurable_const.indicator hs).mul (hfz.comp measurable_snd))
    rw [lintegral_withDensity_eq_lintegral_mul _ hfd hm_in]
    refine lintegral_congr fun d ↦ ?_
    change fd d * ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (d, z) * fz z ∂volume = _
    have hm_dz : Measurable fun z : strictLowerTriangle k → ℂ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (d, z) * fz z :=
      ((measurable_const.indicator hs).comp measurable_prodMk_left).mul hfz
    rw [← lintegral_const_mul (fd d) hm_dz]
    exact lintegral_congr fun z ↦ by by_cases hdz : (d, z) ∈ s <;> simp [hdz, bPDF]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_complexCholeskyGram k) hs, hprod_wd,
    withDensity_apply _ (hs.preimage (measurable_complexCholeskyGram k)),
    nonsingularComplexWishartMeasure_def, withDensity_apply _ hs]
  have hb_zero : ∀ p, p ∉ posDiagComplexLowerRegion k → bPDF p = 0 := fun p hp ↦ by
    simp only [posDiagComplexLowerRegion, Set.mem_ofPred_eq, not_forall, not_lt] at hp
    obtain ⟨j, hj⟩ := hp
    have hmem : p.1 j ∉ Ioi (0 : ℝ) := not_lt.mpr hj
    have h0 : ENNReal.ofReal (dPDF j (p.1 j)) = 0 := by
      rw [show dPDF j (p.1 j) = 0 from Set.indicator_of_notMem hmem _, ENNReal.ofReal_zero]
    have hfd0 : fd p.1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (f := fun i ↦ ENNReal.ofReal (dPDF i (p.1 i))) h0
    simp [bPDF, hfd0]
  have hlhs : ∫⁻ p in complexCholeskyGram k ⁻¹' s, bPDF p ∂volume =
      ∫⁻ p in posDiagComplexLowerRegion k ∩ (complexCholeskyGram k ⁻¹' s), bPDF p ∂volume := by
    have hms := hs.preimage (measurable_complexCholeskyGram k)
    rw [← lintegral_indicator hms,
      ← lintegral_indicator ((measurableSet_posDiagComplexLowerRegion k).inter hms)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ posDiagComplexLowerRegion k
    · by_cases hps : p ∈ complexCholeskyGram k ⁻¹' s <;> simp [hp, hps]
    · simp [hp, hb_zero p hp]
  let S_pos := {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
    (W : Matrix (Fin k) (Fin k) ℂ).PosDef} ∩ s
  have hrhs_pos : ∫⁻ W in s, nonsingularComplexWishartPDF ν W ∂hermitianLebesgue k =
      ∫⁻ W in S_pos, nonsingularComplexWishartPDF ν W ∂hermitianLebesgue k := by
    rw [← lintegral_indicator hs,
      ← lintegral_indicator ((measurableSet_posDefHermMat k).inter hs)]
    refine lintegral_congr fun W ↦ ?_
    by_cases hW : (W : Matrix (Fin k) (Fin k) ℂ).PosDef
    · by_cases hWs : W ∈ s
      · rw [Set.indicator_of_mem hWs, Set.indicator_of_mem (⟨hW, hWs⟩ : W ∈ S_pos)]
      · rw [Set.indicator_of_notMem hWs,
          Set.indicator_of_notMem (fun h : W ∈ S_pos ↦ hWs h.2)]
    · rw [Set.indicator_of_notMem (fun h : W ∈ S_pos ↦ hW h.1)]
      by_cases hWs : W ∈ s
      · rw [Set.indicator_of_mem hWs, nonsingularComplexWishartPDF_of_not_posDef hW]
      · rw [Set.indicator_of_notMem hWs]
  let U := posDiagComplexLowerRegion k ∩ (complexCholeskyGram k ⁻¹' s)
  have himg_U : complexCholeskyCoords k '' U = hermitianLowerCoordinates k '' S_pos := by
    ext y; simp only [complexCholeskyCoords, Function.comp_apply, Set.mem_image, U, S_pos,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun ⟨p, ⟨hp, hps⟩, hy⟩ ↦ ⟨complexCholeskyGram k p,
      ⟨posDef_complexCholeskyGram hp, hps⟩, hy⟩, fun ⟨W, ⟨hW, hWs⟩, hy⟩ ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ : W ∈ complexCholeskyGram k '' posDiagComplexLowerRegion k := by
      rw [image_complexCholeskyGram_posDiag]; exact hW
    exact ⟨p, ⟨hp, hWs⟩, hy⟩
  have hinj_U : Set.InjOn (complexCholeskyCoords k) U :=
    (hermitianLowerCoordinates k).injective.comp_injOn
      ((injOn_complexCholeskyGram k).mono Set.inter_subset_left)
  have hm_U : MeasurableSet U :=
    (measurableSet_posDiagComplexLowerRegion k).inter
      (hs.preimage (measurable_complexCholeskyGram k))
  have hrhs_coord : ∫⁻ W in S_pos, nonsingularComplexWishartPDF ν W ∂hermitianLebesgue k =
      ∫⁻ y in complexCholeskyCoords k '' U,
        nonsingularComplexWishartPDF ν ((hermitianLowerCoordinates k).symm y) ∂volume := by
    rw [himg_U]
    let eM := (hermitianLowerCoordinates k).toHomeomorph.toMeasurableEquiv
    have hm_S : MeasurableSet S_pos := (measurableSet_posDefHermMat k).inter hs
    have hmap_eq : (hermitianLebesgue k).map eM = volume :=
      (measurePreserving_hermitianLowerCoordinates k).map_eq
    have hmap_ind := eM.measurableEmbedding.lintegral_map (μ := hermitianLebesgue k)
      ((eM '' S_pos).indicator
        (fun y ↦ nonsingularComplexWishartPDF ν ((hermitianLowerCoordinates k).symm y)))
    rw [hmap_eq, lintegral_indicator (eM.measurableEmbedding.measurableSet_image.mpr hm_S)]
      at hmap_ind
    rw [← lintegral_indicator hm_S]
    refine (lintegral_congr fun W ↦ ?_).trans hmap_ind.symm
    have hmem_iff : eM W ∈ eM '' S_pos ↔ W ∈ S_pos := eM.injective.mem_set_image
    by_cases hWS : W ∈ S_pos
    · rw [Set.indicator_of_mem hWS, Set.indicator_of_mem (hmem_iff.mpr hWS)]
      change _ = nonsingularComplexWishartPDF ν
        ((hermitianLowerCoordinates k).symm (hermitianLowerCoordinates k W))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · rw [Set.indicator_of_notMem hWS, Set.indicator_of_notMem (mt hmem_iff.mp hWS)]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ((Fin k → ℝ) × (strictLowerTriangle k → ℂ))) hm_U
    (fun p _ ↦ (hasFDerivAt_complexCholeskyCoords p).hasFDerivWithinAt) hinj_U
    (fun y ↦ nonsingularComplexWishartPDF ν ((hermitianLowerCoordinates k).symm y))
  rw [hlhs, hrhs_pos, hrhs_coord, hjac]
  refine setLIntegral_congr_fun hm_U (fun p hpU ↦ ?_)
  have hp : p ∈ posDiagComplexLowerRegion k := hpU.1
  have hdet_pos : 0 < (fderivComplexCholeskyCoords k p).det := by
    rw [det_fderivComplexCholeskyCoords]
    exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ pow_pos (hp j) _)
  rw [abs_of_pos hdet_pos, det_fderivComplexCholeskyCoords]
  simp only [complexCholeskyCoords, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hprod_nn : 0 ≤ (2 : ℝ) ^ k * ∏ j : Fin k, (p.1 j) ^ (2 * (k - 1 - j.val) + 1) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hp j).le _)
  rw [nonsingularComplexWishartPDF_of_posDef hk (posDef_complexCholeskyGram hp),
    ← ENNReal.ofReal_mul hprod_nn, show bPDF p = ENNReal.ofReal
      ((∏ j : Fin k, dPDF j (p.1 j)) * (∏ ij : strictLowerTriangle k, zPDF (p.2 ij))) by
      simp only [bPDF, fd, fz, ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hd_nn j _),
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hd_nn j _,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ hz_nn _]]; congr 1
  set L := complexLowerTriangleMatrix k p
  have hdetW : ((complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ).det).re =
      ∏ j : Fin k, (p.1 j) ^ 2 := by
    have hc : (complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ).det =
        ((∏ j : Fin k, (p.1 j) ^ 2 : ℝ) : ℂ) := by
      rw [coe_complexCholeskyGram, Matrix.det_mul, Matrix.det_conjTranspose,
        det_complexLowerTriangleMatrix, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ (sq _).symm
    rw [hc, Complex.ofReal_re]
  have htrW : ((complexCholeskyGram k p : Matrix (Fin k) (Fin k) ℂ).trace).re =
      (∑ j : Fin k, (p.1 j) ^ 2) + ∑ ij : strictLowerTriangle k, Complex.normSq (p.2 ij) := by
    have h1 : ((L * Lᴴ).trace).re = ∑ i : Fin k, ∑ j : Fin k, Complex.normSq (L i j) := by
      simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]
    rw [coe_complexCholeskyGram, h1]
    have hrow (i : Fin k) : ∑ j : Fin k, Complex.normSq (L i j) =
        (p.1 i) ^ 2 + ∑ j : Fin k, if h : j < i then Complex.normSq (p.2 ⟨(i, j), h⟩) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)
        (fun j ↦ Complex.normSq (L i j)), add_comm]; congr 1
      · rw [Finset.sum_eq_single i]
        · simp [L, complexLowerTriangleMatrix_diag, Complex.normSq_ofReal, sq]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          rw [show L i j = 0 from complexLowerTriangleMatrix_of_gt p (lt_of_le_of_ne hj hne.symm),
            map_zero]
        · simp
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j < i
        · simp [hj, L, complexLowerTriangleMatrix_of_lt p hj]
        · simp [hj]
    simp_rw [hrow, Finset.sum_add_distrib]; congr 1
    have hsub_sum : (∑ ij : strictLowerTriangle k,
        if h : ij.val.2 < ij.val.1 then Complex.normSq (p.2 ⟨ij.val, h⟩) else 0) =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.2 < ij.1),
          (if h : ij.2 < ij.1 then Complex.normSq (p.2 ⟨ij, h⟩) else 0) :=
      (Finset.sum_subtype (Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.2 < ij.1)
        (fun _ ↦ Finset.mem_filter_univ _)
        (fun ij : Fin k × Fin k ↦ if h : ij.2 < ij.1 then Complex.normSq (p.2 ⟨ij, h⟩) else 0)).symm
    have hrhs_sub : (∑ ij : strictLowerTriangle k,
        if h : ij.val.2 < ij.val.1 then Complex.normSq (p.2 ⟨ij.val, h⟩) else 0) =
        ∑ ij : strictLowerTriangle k, Complex.normSq (p.2 ij) :=
      Finset.sum_congr rfl fun ⟨⟨_, _⟩, hij⟩ _ ↦ dite_eq_left hij
    rw [← hrhs_sub, hsub_sum, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j < i <;> simp [hj]
  have hd_prod : ∏ j : Fin k, dPDF j (p.1 j) =
      2 ^ k * (∏ j : Fin k, (p.1 j) ^ (2 * (ν - 1 - j.val) + 1)) *
        Real.exp (-∑ j : Fin k, (p.1 j) ^ 2) /
        ∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ) := by
    have hmem : ∀ j : Fin k, dPDF j (p.1 j) =
        (2 * (p.1 j) ^ (2 * (ν - 1 - j.val) + 1) * Real.exp (-(p.1 j) ^ 2)) /
          ((ν - 1 - j.val).factorial : ℝ) := fun j ↦ by
      have hj0 : p.1 j ∈ Ioi (0 : ℝ) := hp j
      simp only [dPDF, Set.indicator_of_mem hj0]; ring
    simp_rw [hmem, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
      Finset.sum_neg_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hz_prod : ∏ ij : strictLowerTriangle k, zPDF (p.2 ij) =
      Real.exp (-∑ ij : strictLowerTriangle k, Complex.normSq (p.2 ij)) /
        Real.pi ^ (k * (k - 1) / 2) := by
    simp only [zPDF, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
      Finset.prod_const, Finset.card_univ, card_strictLowerTriangle, inv_pow, div_eq_mul_inv,
      mul_comm]
  have hexp_pow : (∏ j : Fin k, (p.1 j) ^ (2 * (k - 1 - j.val) + 1)) *
      (∏ j : Fin k, (p.1 j) ^ 2) ^ (ν - k) =
      ∏ j : Fin k, (p.1 j) ^ (2 * (ν - 1 - j.val) + 1) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1; have := j.isLt; omega
  rw [hd_prod, hz_prod, hdetW, htrW, neg_add, Real.exp_add]
  have hpi_ne : Real.pi ^ (k * (k - 1) / 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac_ne : (∏ j : Fin k, ((ν - 1 - j.val).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpi_ne, hfac_ne]
  rw [← hexp_pow]

/-- For `k ≤ ν`, `nonsingularComplexWishartMeasure ν` is a Borel probability measure. -/
theorem isProbabilityMeasure_nonsingularComplexWishartMeasure {k ν : ℕ} (hk : k ≤ ν) :
    IsProbabilityMeasure (nonsingularComplexWishartMeasure (k := k) ν) := by
  let _ := isProbabilityMeasure_complexBartlettMeasure hk
  rw [← map_complexCholeskyGram_bartlett_eq_wishart hk]
  exact ⟨by rw [Measure.map_apply (measurable_complexCholeskyGram k) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Under `nonsingularComplexWishartMeasure ν`, almost every sample is positive definite. -/
theorem ae_posDef_nonsingularComplexWishartMeasure (k ν : ℕ) :
    ∀ᵐ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)
      ∂(nonsingularComplexWishartMeasure (k := k) ν),
      (W : Matrix (Fin k) (Fin k) ℂ).PosDef := by
  have hm : MeasurableSet {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) |
      ¬ (W : Matrix (Fin k) (Fin k) ℂ).PosDef} := (measurableSet_posDefHermMat k).compl
  rw [ae_iff, nonsingularComplexWishartMeasure_def, withDensity_apply _ hm]
  exact (lintegral_eq_zero_iff (measurable_nonsingularComplexWishartPDF k ν)).mpr
    (by filter_upwards [ae_restrict_mem hm] with W hW
        exact nonsingularComplexWishartPDF_of_not_posDef hW)

/-! ### 3. Smallest eigenvalue of a complex Hermitian matrix -/

/-- Smallest real eigenvalue of `W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)`, equal to
`(isHermitian_coe_herm W).eigenvalues₀ (Fin.last m)` for `k = m + 1` and `0` for `k = 0`. -/
def complexWishartMinEigenvalue {k : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => (isHermitian_coe_herm W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m))

theorem complexWishartMinEigenvalue_succ {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
    complexWishartMinEigenvalue W = (isHermitian_coe_herm W).eigenvalues₀
      (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m)) := (rfl)

@[simp] theorem complexWishartMinEigenvalue_zero
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℂ)) :
    complexWishartMinEigenvalue W = 0 := (rfl)

@[fun_prop] theorem continuous_complexWishartMinEigenvalue (k : ℕ) :
    Continuous (complexWishartMinEigenvalue (k := k)) := by
  cases k with
  | zero => exact continuous_const
  | succ m => exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (continuous_subtypeVal.subtype_mk fun W ↦ isHermitian_coe_herm W))

@[fun_prop] theorem measurable_complexWishartMinEigenvalue (k : ℕ) :
    Measurable (complexWishartMinEigenvalue (k := k)) :=
  (continuous_complexWishartMinEigenvalue k).measurable

theorem complexWishartMinEigenvalue_le_eigenvalues₀ {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    complexWishartMinEigenvalue W ≤ (isHermitian_coe_herm W).eigenvalues₀ i := by
  rw [complexWishartMinEigenvalue_succ]
  refine (isHermitian_coe_herm W).eigenvalues₀_antitone ?_
  have hi : i.val < m + 1 := by simpa [Fintype.card_fin] using i.isLt
  change i.val ≤ m; omega

private lemma re_star_dotProduct_self {n : Type*} [Fintype n] (x : n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : n, Complex.normSq (x i) := by
  have hc : star x ⬝ᵥ x = ((∑ i : n, Complex.normSq (x i) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hc, Complex.ofReal_re]

/-- Every complex Rayleigh quotient is bounded below by `complexWishartMinEigenvalue W`. -/
theorem complexWishartMinEigenvalue_mul_re_dotProduct_le {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
    (x : Fin (m + 1) → ℂ) :
    complexWishartMinEigenvalue W * (star x ⬝ᵥ x).re ≤
      (star x ⬝ᵥ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x)).re := by
  let hH := isHermitian_coe_herm W
  let b := hH.eigenvectorBasis
  let v : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 x
  have hxx : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq ((b.repr v).ofLp i) := by
    rw [re_star_dotProduct_self]
    have h1 : ∑ i : Fin (m + 1), Complex.normSq (x i) = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
    rw [h1, ← LinearIsometryEquiv.norm_map b.repr v, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ (Complex.normSq_eq_norm_sq _).symm
  have hrepr : ∀ i,
      (b.repr (WithLp.toLp 2 ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x))).ofLp i =
        (hH.eigenvalues i : ℂ) * (b.repr v).ofLp i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, EuclideanSpace.inner_toLp_toLp,
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      show star ⇑(b i) ⬝ᵥ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x) =
        star ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ ⇑(b i)) ⬝ᵥ x by
        rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec],
      hH.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul,
      smul_dotProduct, dotProduct_comm x]
    simp [b]
  have hquad : (star x ⬝ᵥ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x)).re =
      ∑ i, hH.eigenvalues i * Complex.normSq ((b.repr v).ofLp i) := by
    have hin : star x ⬝ᵥ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x) =
        inner ℂ v (WithLp.toLp 2 ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x)) := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rw [hin, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hc : star (b.repr v).ofLp ⬝ᵥ
          (b.repr (WithLp.toLp 2 ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x))).ofLp =
        ((∑ i, hH.eigenvalues i * Complex.normSq ((b.repr v).ofLp i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hrepr, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc star ((b.repr v).ofLp i) * ((hH.eigenvalues i : ℂ) * (b.repr v).ofLp i)
          = (hH.eigenvalues i : ℂ) * ((b.repr v).ofLp i * star ((b.repr v).ofLp i)) := by ring
        _ = ((hH.eigenvalues i * Complex.normSq ((b.repr v).ofLp i) : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]
    rw [hc, Complex.ofReal_re]
  rw [hxx, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [Matrix.IsHermitian.eigenvalues]; exact complexWishartMinEigenvalue_le_eigenvalues₀ W _

/-- Attainment of `complexWishartMinEigenvalue W` by a unit complex eigenvector. -/
theorem exists_unit_eigenvector_complexWishartMinEigenvalue {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
    ∃ v : Fin (m + 1) → ℂ, (star v ⬝ᵥ v).re = 1 ∧
      (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ v =
        (complexWishartMinEigenvalue W : ℂ) • v := by
  let hH := isHermitian_coe_herm W
  let j : Fin (m + 1) := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m))
  refine ⟨⇑(hH.eigenvectorBasis j), ?_, ?_⟩
  · rw [re_star_dotProduct_self]
    have hsq : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.norm_eq_one j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact (Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _).trans hsq
  · rw [hH.mulVec_eigenvectorBasis j, RCLike.real_smul_eq_coe_smul (K := ℂ),
      complexWishartMinEigenvalue_succ]
    congr 2; exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH _

/-- Variational characterization of `complexWishartMinEigenvalue W`. -/
theorem le_complexWishartMinEigenvalue_iff {m : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) (c : ℝ) :
    c ≤ complexWishartMinEigenvalue W ↔
      ∀ x : Fin (m + 1) → ℂ, c * (star x ⬝ᵥ x).re ≤
        (star x ⬝ᵥ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ x)).re := by
  refine ⟨fun hc x ↦ (mul_le_mul_of_nonneg_right hc ?_).trans
      (complexWishartMinEigenvalue_mul_re_dotProduct_le W x), fun h ↦ ?_⟩
  · rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  · obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_complexWishartMinEigenvalue W
    have hv := h v
    rwa [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hv1, mul_one, mul_one] at hv

/-- For positive-definite `W` in positive dimension, `0 < complexWishartMinEigenvalue W`. -/
theorem complexWishartMinEigenvalue_pos {m : ℕ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)}
    (hW : (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).PosDef) :
    0 < complexWishartMinEigenvalue W := by
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_complexWishartMinEigenvalue W
  have hpos := hW.re_dotProduct_pos (x := v) (fun h0 ↦ by simp [h0] at hv1)
  rwa [heig, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv1, mul_one] at hpos

/-- In dimension `1`, `complexWishartMinEigenvalue W` equals `((W : Matrix _ _ ℂ) 0 0).re`. -/
@[simp]
theorem complexWishartMinEigenvalue_finOne
    (W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ)) :
    complexWishartMinEigenvalue W = ((W : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re := by
  obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_complexWishartMinEigenvalue W
  have he0 := congrFun heig 0
  rw [mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at he0
  simpa using congrArg Complex.re
    (mul_right_cancel₀ (fun h : v 0 = 0 ↦ by simp [dotProduct, h] at hv1) he0).symm

end ProbabilityTheory
