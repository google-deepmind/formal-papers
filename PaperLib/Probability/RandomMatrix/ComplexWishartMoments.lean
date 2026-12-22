module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.RandomMatrix.ComplexWishartTail
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Standard Complex Gaussian Matrices, Unitary Invariance, and Pseudoinverse Moments

In Lean with standard axioms, this module constructs the standard proper complex Gaussian matrix
ensemble (`β = 2`), establishes its bi-unitary invariance, row-block splitting, orthogonal
projection independence, and fixed-matrix Frobenius second moment, identifies `G * Gᴴ` with
`nonsingularComplexWishartMeasure ν` via Bartlett row induction, and proves exact inverse-Wishart
Frobenius moments together with squared Euclidean operator-norm pseudoinverse bounds and
low-dimensional sharpness witnesses.

## Main declarations

* `ProbabilityTheory.stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.measurePreserving_mul_left_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.measurePreserving_mul_right_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.measurePreserving_sumRows_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.indepFun_sumRows_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.measurePreserving_splitRows_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.indepFun_splitRows_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.indepFun_mul_right_stdProperComplexGaussianMatrix_of_conjTranspose_mul_eq_zero`
  and `ProbabilityTheory.integral_frobenius_norm_mul_mul_stdProperComplexGaussianMatrix_sq`.
* `ProbabilityTheory.complexGramHerm`,
  `ProbabilityTheory.map_complexGramHerm_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.pinv_eq_of_posDef_mul_conjTranspose`,
  `ProbabilityTheory.frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose`,
  `ProbabilityTheory.l2_opNorm_pinv_sq_of_posDef_mul_conjTranspose`.
* `ProbabilityTheory.integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_le`,
  `ProbabilityTheory.integrable_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix`,
  `ProbabilityTheory.integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le`,
  `ProbabilityTheory.integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le_sq_sub_one`,
  `ProbabilityTheory.not_integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_finOne`,
  `ProbabilityTheory.not_integrable_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_finOne`.

## References

* Anna Yesypenko, *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*,
  arXiv:2610.04574 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private abbrev HermMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)

private abbrev CMat (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

/-! ### 1. Standard complex Gaussian matrices, bi-unitary invariance, and Frobenius moments -/

section StdComplexGaussianMatrix

private lemma measurable_cmat_entry {m n : Type*} (i : m) (j : n) :
    Measurable fun G : Matrix m n ℂ ↦ G i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_curry_cmat (m n : Type*) :
    Measurable (Matrix.of ∘ Function.curry : (m × n → ℂ) → Matrix m n ℂ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)

private lemma measurable_uncurry_cmat (m n : Type*) :
    Measurable (fun G : Matrix m n ℂ ↦ fun p : m × n ↦ G p.1 p.2) :=
  measurable_pi_iff.mpr fun p ↦ measurable_cmat_entry p.1 p.2

/-- Measurable equivalence flattening `Matrix m n ℂ` to `m × n → ℂ`. -/
def matrixUncurryMeasurableEquiv (m n : Type*) : Matrix m n ℂ ≃ᵐ (m × n → ℂ) where
  toFun G p := G p.1 p.2
  invFun := Matrix.of ∘ Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_uncurry_cmat m n
  measurable_invFun := measurable_curry_cmat m n

/-- Standard proper complex Gaussian matrix measure on `Matrix m n ℂ`, with i.i.d. `CN(0, 1)`
entries (`E[‖G i j‖²] = 1`, `E[(G i j)²] = 0`). -/
def stdProperComplexGaussianMatrix (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : Measure (Matrix m n ℂ) :=
  (properComplexGaussianMeasure (0 : m × n → ℂ)
    (1 : Matrix (m × n) (m × n) ℂ)).map (Matrix.of ∘ Function.curry)

theorem stdProperComplexGaussianMatrix_def (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    stdProperComplexGaussianMatrix m n =
      (properComplexGaussianMeasure (0 : m × n → ℂ)
        (1 : Matrix (m × n) (m × n) ℂ)).map (Matrix.of ∘ Function.curry) := (rfl)

instance isProbabilityMeasure_stdProperComplexGaussianMatrix (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsProbabilityMeasure (stdProperComplexGaussianMatrix m n) :=
  ⟨by rw [stdProperComplexGaussianMatrix_def,
      Measure.map_apply (measurable_curry_cmat m n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

theorem measurePreserving_curry_properComplexGaussianMeasure (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    MeasurePreserving (Matrix.of ∘ Function.curry)
      (properComplexGaussianMeasure (0 : m × n → ℂ) (1 : Matrix (m × n) (m × n) ℂ))
      (stdProperComplexGaussianMatrix m n) :=
  ⟨measurable_curry_cmat m n, rfl⟩

theorem measurePreserving_uncurry_stdProperComplexGaussianMatrix
    (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    MeasurePreserving (fun G : Matrix m n ℂ ↦ fun p : m × n ↦ G p.1 p.2)
      (stdProperComplexGaussianMatrix m n)
      (properComplexGaussianMeasure (0 : m × n → ℂ) (1 : Matrix (m × n) (m × n) ℂ)) :=
  (measurePreserving_curry_properComplexGaussianMeasure m n).symm
    (matrixUncurryMeasurableEquiv m n).symm

theorem map_uncurry_stdProperComplexGaussianMatrix_eq_pi (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    (stdProperComplexGaussianMatrix m n).map (fun G : Matrix m n ℂ ↦ fun p : m × n ↦ G p.1 p.2) =
      Measure.pi (fun _ : m × n ↦ stdComplexGaussianMeasure) := by
  rw [(measurePreserving_uncurry_stdProperComplexGaussianMatrix m n).map_eq,
    properComplexGaussianMeasure_zero_one_eq_pi]

private lemma measurable_mul_left_cmat {k m n : Type*} [Fintype m]
    (U : Matrix k m ℂ) : Measurable (fun G : Matrix m n ℂ ↦ U * G) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      measurable_const.mul (measurable_cmat_entry a j)

private lemma measurable_mul_right_cmat {m n l : Type*} [Fintype n]
    (V : Matrix n l ℂ) : Measurable (fun G : Matrix m n ℂ ↦ G * V) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_cmat_entry i b).mul measurable_const

private lemma measurable_submatrix_cmat {m₁ m₂ n₁ n₂ : Type*}
    (r : m₁ → m₂) (c : n₁ → n₂) :
    Measurable (fun G : Matrix m₂ n₂ ℂ ↦ G.submatrix r c) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_cmat_entry (r i) (c j)

/-- **Left co-isometric invariance**: if `U * Uᴴ = 1`, left multiplication `G ↦ U * G` pushes
`stdProperComplexGaussianMatrix m n` to `stdProperComplexGaussianMatrix k n`. -/
theorem measurePreserving_mul_left_stdProperComplexGaussianMatrix
    {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    [DecidableEq k] [DecidableEq m] [DecidableEq n]
    {U : Matrix k m ℂ} (hU : U * Uᴴ = 1) :
    MeasurePreserving (fun G : Matrix m n ℂ ↦ U * G)
      (stdProperComplexGaussianMatrix m n) (stdProperComplexGaussianMatrix k n) := by
  refine ⟨measurable_mul_left_cmat U, ?_⟩
  let L : Matrix (k × n) (m × n) ℂ :=
    Matrix.of fun q p ↦ if q.2 = p.2 then U q.1 p.1 else 0
  have hLL : L * (1 : Matrix (m × n) (m × n) ℂ) * Lᴴ = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [L, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [and_true]
      have hsum : (∑ a : m, ∑ b : n,
            (if j₁ = b then U i₁ a else 0) * (if j₁ = b then star (U i₂ a) else 0)) =
          ∑ a : m, U i₁ a * star (U i₂ a) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Fintype.sum_eq_single j₁ fun b hb ↦ by simp [hb.symm]]; simp
      rw [hsum]; simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hU i₁) i₂
    · simp only [hj, and_false, ite_false]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : j₁ = b
      · subst hb; simp [Ne.symm hj]
      · simp [hb]
  have haff := map_affine_properComplexGaussianMeasure (0 : m × n → ℂ)
    Matrix.PosSemidef.one L 0
  simp only [Matrix.mulVec_zero, add_zero, hLL] at haff
  have hcomp : (fun G : Matrix m n ℂ ↦ U * G) ∘ (Matrix.of ∘ Function.curry) =
      (Matrix.of ∘ Function.curry) ∘ (fun z : m × n → ℂ ↦ L *ᵥ z) := by
    funext z; ext i j
    simp only [Function.comp_apply, Matrix.of_apply, Function.curry_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, L, ite_mul, zero_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Fintype.sum_eq_single j fun b hb ↦ ite_eq_right hb.symm, ite_eq_left rfl]
  rw [stdProperComplexGaussianMatrix_def, stdProperComplexGaussianMatrix_def,
    Measure.map_map (measurable_mul_left_cmat U) (measurable_curry_cmat m n),
    hcomp, ← Measure.map_map (measurable_curry_cmat k n) (by fun_prop), haff]

/-- **Right isometric invariance**: if `Vᴴ * V = 1`, right multiplication `G ↦ G * V` pushes
`stdProperComplexGaussianMatrix m n` to `stdProperComplexGaussianMatrix m l`. -/
theorem measurePreserving_mul_right_stdProperComplexGaussianMatrix
    {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq m] [DecidableEq n] [DecidableEq l]
    {V : Matrix n l ℂ} (hV : Vᴴ * V = 1) :
    MeasurePreserving (fun G : Matrix m n ℂ ↦ G * V)
      (stdProperComplexGaussianMatrix m n) (stdProperComplexGaussianMatrix m l) := by
  refine ⟨measurable_mul_right_cmat V, ?_⟩
  let R : Matrix (m × l) (m × n) ℂ :=
    Matrix.of fun q p ↦ if q.1 = p.1 then V p.2 q.2 else 0
  have hRR : R * (1 : Matrix (m × n) (m × n) ℂ) * Rᴴ = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [R, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [true_and]
      have hsum : (∑ a : m, ∑ b : n,
            (if i₁ = a then V b j₁ else 0) * (if i₁ = a then star (V b j₂) else 0)) =
          ∑ b : n, star (V b j₂) * V b j₁ := by
        rw [Fintype.sum_eq_single i₁ fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hsum]
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using congr_fun (congr_fun hV j₂) j₁
    · simp only [hi, false_and, ite_false]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases ha : i₁ = a
      · subst ha; simp [Ne.symm hi]
      · simp [ha]
  have haff := map_affine_properComplexGaussianMeasure (0 : m × n → ℂ)
    Matrix.PosSemidef.one R 0
  simp only [Matrix.mulVec_zero, add_zero, hRR] at haff
  have hcomp : (fun G : Matrix m n ℂ ↦ G * V) ∘ (Matrix.of ∘ Function.curry) =
      (Matrix.of ∘ Function.curry) ∘ (fun z : m × n → ℂ ↦ R *ᵥ z) := by
    funext z; ext i j
    simp only [Function.comp_apply, Matrix.of_apply, Function.curry_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R, ite_mul, zero_mul]
    rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [stdProperComplexGaussianMatrix_def, stdProperComplexGaussianMatrix_def,
    Measure.map_map (measurable_mul_right_cmat V) (measurable_curry_cmat m n),
    hcomp, ← Measure.map_map (measurable_curry_cmat m l) (by fun_prop), haff]

/-- **Row-block splitting on `m₁ ⊕ m₂`**: restricting rows to `Sum.inl` and `Sum.inr` is
measure-preserving onto the product law. -/
theorem measurePreserving_sumRows_stdProperComplexGaussianMatrix
    (m₁ m₂ n : Type*) [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n] :
    MeasurePreserving
      (fun G : Matrix (m₁ ⊕ m₂) n ℂ ↦ (G.submatrix Sum.inl id, G.submatrix Sum.inr id))
      (stdProperComplexGaussianMatrix (m₁ ⊕ m₂) n)
      ((stdProperComplexGaussianMatrix m₁ n).prod (stdProperComplexGaussianMatrix m₂ n)) := by
  let eIdx : (m₁ ⊕ m₂) × n ≃ (m₁ × n) ⊕ (m₂ × n) := Equiv.sumProdDistrib m₁ m₂ n
  have hmp_idx := (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : (m₁ × n) ⊕ (m₂ × n) ↦ stdComplexGaussianMeasure)).comp
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : (m₁ × n) ⊕ (m₂ × n) ↦ stdComplexGaussianMeasure) eIdx)
  have h1 : MeasurePreserving
      (Matrix.of ∘ Function.curry : (m₁ × n → ℂ) → Matrix m₁ n ℂ)
      (Measure.pi fun _ : m₁ × n ↦ stdComplexGaussianMeasure)
      (stdProperComplexGaussianMatrix m₁ n) := by
    rw [← properComplexGaussianMeasure_zero_one_eq_pi]
    exact measurePreserving_curry_properComplexGaussianMeasure m₁ n
  have h2 : MeasurePreserving
      (Matrix.of ∘ Function.curry : (m₂ × n → ℂ) → Matrix m₂ n ℂ)
      (Measure.pi fun _ : m₂ × n ↦ stdComplexGaussianMeasure)
      (stdProperComplexGaussianMatrix m₂ n) := by
    rw [← properComplexGaussianMeasure_zero_one_eq_pi]
    exact measurePreserving_curry_properComplexGaussianMeasure m₂ n
  have h0 : MeasurePreserving (fun G : Matrix (m₁ ⊕ m₂) n ℂ ↦ fun p : (m₁ ⊕ m₂) × n ↦ G p.1 p.2)
      (stdProperComplexGaussianMatrix (m₁ ⊕ m₂) n)
      (Measure.pi fun _ : (m₁ ⊕ m₂) × n ↦ stdComplexGaussianMeasure) := by
    rw [← properComplexGaussianMeasure_zero_one_eq_pi]
    exact measurePreserving_uncurry_stdProperComplexGaussianMatrix (m₁ ⊕ m₂) n
  have htot := (h1.prod h2).comp (hmp_idx.comp h0)
  refine htot.congr
    ((measurable_submatrix_cmat Sum.inl id).prodMk (measurable_submatrix_cmat Sum.inr id))
    (ae_of_all _ fun G ↦ ?_)
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_) <;>
    simp [eIdx, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply]

theorem indepFun_sumRows_stdProperComplexGaussianMatrix
    (m₁ m₂ n : Type*) [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n] :
    IndepFun (fun G : Matrix (m₁ ⊕ m₂) n ℂ ↦ G.submatrix Sum.inl id)
      (fun G : Matrix (m₁ ⊕ m₂) n ℂ ↦ G.submatrix Sum.inr id)
      (stdProperComplexGaussianMatrix (m₁ ⊕ m₂) n) := by
  have hmp := measurePreserving_sumRows_stdProperComplexGaussianMatrix m₁ m₂ n
  have h1 := MeasureTheory.measurePreserving_fst.comp hmp
  have h2 := MeasureTheory.measurePreserving_snd.comp hmp
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_submatrix_cmat Sum.inl id).aemeasurable
    (measurable_submatrix_cmat Sum.inr id).aemeasurable, hmp.map_eq]
  exact congrArg₂ Measure.prod h1.map_eq.symm h2.map_eq.symm

/-- **Row-block splitting on `Fin (a + b)`**: top `a` rows (`Fin.castAdd b`) and bottom `b` rows
(`Fin.natAdd a`) push `stdProperComplexGaussianMatrix (Fin (a + b)) n` to the product law. -/
theorem measurePreserving_splitRows_stdProperComplexGaussianMatrix
    (a b : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    MeasurePreserving
      (fun G : Matrix (Fin (a + b)) n ℂ ↦
        (G.submatrix (Fin.castAdd b) id, G.submatrix (Fin.natAdd a) id))
      (stdProperComplexGaussianMatrix (Fin (a + b)) n)
      ((stdProperComplexGaussianMatrix (Fin a) n).prod
        (stdProperComplexGaussianMatrix (Fin b) n)) := by
  let P : Matrix (Fin a ⊕ Fin b) (Fin (a + b)) ℂ :=
    (1 : Matrix (Fin (a + b)) (Fin (a + b)) ℂ).submatrix finSumFinEquiv id
  have hPP : P * Pᴴ = 1 := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
  have hmul := (measurePreserving_sumRows_stdProperComplexGaussianMatrix (Fin a) (Fin b) n).comp
    (measurePreserving_mul_left_stdProperComplexGaussianMatrix (n := n) hPP)
  refine hmul.congr
    ((measurable_submatrix_cmat (Fin.castAdd b) id).prodMk
      (measurable_submatrix_cmat (Fin.natAdd a) id))
    (ae_of_all _ fun G ↦ ?_)
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq, P, Matrix.mul_apply,
      Matrix.one_apply, finSumFinEquiv_apply_left]
    rw [Finset.sum_eq_single (Fin.castAdd b i)]
    · simp
    · intro r _ hr; simp [hr.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq, P, Matrix.mul_apply,
      Matrix.one_apply, finSumFinEquiv_apply_right]
    rw [Finset.sum_eq_single (Fin.natAdd a i)]
    · simp
    · intro r _ hr; simp [hr.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem indepFun_splitRows_stdProperComplexGaussianMatrix
    (a b : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    IndepFun (fun G : Matrix (Fin (a + b)) n ℂ ↦ G.submatrix (Fin.castAdd b) id)
      (fun G : Matrix (Fin (a + b)) n ℂ ↦ G.submatrix (Fin.natAdd a) id)
      (stdProperComplexGaussianMatrix (Fin (a + b)) n) := by
  have hmp := measurePreserving_splitRows_stdProperComplexGaussianMatrix a b n
  have h1 := MeasureTheory.measurePreserving_fst.comp hmp
  have h2 := MeasureTheory.measurePreserving_snd.comp hmp
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_submatrix_cmat (Fin.castAdd b) id).aemeasurable
    (measurable_submatrix_cmat (Fin.natAdd a) id).aemeasurable, hmp.map_eq]
  exact congrArg₂ Measure.prod h1.map_eq.symm h2.map_eq.symm

/-- **Orthogonal right-projection independence**: if `H₁ᴴ * H₂ = 0`, then `G ↦ G * H₁` and
`G ↦ G * H₂` are independent under `stdProperComplexGaussianMatrix m n`. -/
theorem indepFun_mul_right_stdProperComplexGaussianMatrix_of_conjTranspose_mul_eq_zero
    {m n l₁ l₂ : Type*} [Fintype m] [Fintype n] [Finite l₁] [Finite l₂]
    [DecidableEq m] [DecidableEq n]
    {H₁ : Matrix n l₁ ℂ} {H₂ : Matrix n l₂ ℂ} (horth : H₁ᴴ * H₂ = 0) :
    IndepFun (fun G : Matrix m n ℂ ↦ G * H₁) (fun G : Matrix m n ℂ ↦ G * H₂)
      (stdProperComplexGaussianMatrix m n) := by
  classical
  let _ := Fintype.ofFinite l₁
  let _ := Fintype.ofFinite l₂
  let R₁ : Matrix (m × l₁) (m × n) ℂ :=
    Matrix.of fun q p ↦ if q.1 = p.1 then H₁ p.2 q.2 else 0
  let R₂ : Matrix (m × l₂) (m × n) ℂ :=
    Matrix.of fun q p ↦ if q.1 = p.1 then H₂ p.2 q.2 else 0
  have hH21 : H₂ᴴ * H₁ = 0 := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose horth
  have hR12 : R₁ * R₂ᴴ = 0 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [R₁, R₂, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
      Matrix.zero_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Fintype.sum_eq_single i₁ fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
      simpa [Matrix.mul_apply, mul_comm] using congr_fun (congr_fun hH21 j₂) j₁
    · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases ha : i₁ = a
      · subst ha; simp [Ne.symm hi]
      · simp [ha]
  have hcov0 : R₁.realify * complexGaussianRealCovariance (1 : Matrix (m × n) (m × n) ℂ) *
      R₂.realifyᵀ = 0 := by
    rw [complexGaussianRealCovariance_def, Matrix.realify_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, hR12,
      Matrix.realify_zero, smul_zero]
  have hind_real := (indepFun_matrix_multivariateGaussian_iff
    (complexToRealEuclidean (m × n) 0)
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix (m × n) (m × n) ℂ)).2
      Matrix.PosSemidef.one) R₁.realify R₂.realify).2 hcov0
  let f₁ : EuclideanSpace ℝ ((m × l₁) ⊕ (m × l₁)) → Matrix m l₁ ℂ :=
    (Matrix.of ∘ Function.curry) ∘ (complexToRealEuclidean (m × l₁)).symm
  let f₂ : EuclideanSpace ℝ ((m × l₂) ⊕ (m × l₂)) → Matrix m l₂ ℂ :=
    (Matrix.of ∘ Function.curry) ∘ (complexToRealEuclidean (m × l₂)).symm
  have hind_comp := hind_real.comp
    ((measurable_curry_cmat m l₁).comp
      (complexToRealEuclidean (m × l₁)).symm.continuous.measurable)
    ((measurable_curry_cmat m l₂).comp
      (complexToRealEuclidean (m × l₂)).symm.continuous.measurable)
  let φ : EuclideanSpace ℝ ((m × n) ⊕ (m × n)) → Matrix m n ℂ :=
    (Matrix.of ∘ Function.curry) ∘ (complexToRealEuclidean (m × n)).symm
  have hφ_mp : MeasurePreserving φ
      (multivariateGaussian (complexToRealEuclidean (m × n) 0)
        (complexGaussianRealCovariance (1 : Matrix (m × n) (m × n) ℂ)))
      (stdProperComplexGaussianMatrix m n) := by
    refine ⟨(measurable_curry_cmat m n).comp
      (complexToRealEuclidean (m × n)).symm.continuous.measurable, ?_⟩
    rw [stdProperComplexGaussianMatrix_def, properComplexGaussianMeasure_def,
      Measure.map_map (measurable_curry_cmat m n)
        (complexToRealEuclidean (m × n)).symm.continuous.measurable]
  have h1_eq : (f₁ ∘ fun x ↦ R₁.realify.toEuclideanLin x) = (fun G ↦ G * H₁) ∘ φ := by
    funext x; ext i j
    have hx := complexToRealEuclidean_mulVec R₁ ((complexToRealEuclidean (m × n)).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    have hlin : (complexToRealEuclidean (m × l₁)).symm (R₁.realify.toEuclideanLin x) =
        R₁ *ᵥ (complexToRealEuclidean (m × n)).symm x :=
      (complexToRealEuclidean (m × l₁)).injective (by simp [hx])
    simp only [f₁, φ, Function.comp_apply, hlin, Matrix.of_apply, Function.curry_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R₁, ite_mul, zero_mul]
    rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have h2_eq : (f₂ ∘ fun x ↦ R₂.realify.toEuclideanLin x) = (fun G ↦ G * H₂) ∘ φ := by
    funext x; ext i j
    have hx := complexToRealEuclidean_mulVec R₂ ((complexToRealEuclidean (m × n)).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    have hlin : (complexToRealEuclidean (m × l₂)).symm (R₂.realify.toEuclideanLin x) =
        R₂ *ᵥ (complexToRealEuclidean (m × n)).symm x :=
      (complexToRealEuclidean (m × l₂)).injective (by simp [hx])
    simp only [f₂, φ, Function.comp_apply, hlin, Matrix.of_apply, Function.curry_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, R₂, ite_mul, zero_mul]
    rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [h1_eq, h2_eq] at hind_comp
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_mul_right_cmat H₁).aemeasurable
      (measurable_mul_right_cmat H₂).aemeasurable, ← hφ_mp.map_eq,
    Measure.map_map ((measurable_mul_right_cmat H₁).prodMk (measurable_mul_right_cmat H₂))
      hφ_mp.measurable,
    Measure.map_map (measurable_mul_right_cmat H₁) hφ_mp.measurable,
    Measure.map_map (measurable_mul_right_cmat H₂) hφ_mp.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_mul_right_cmat H₁).comp hφ_mp.measurable).aemeasurable
    ((measurable_mul_right_cmat H₂).comp hφ_mp.measurable).aemeasurable).mp hind_comp

private lemma integrable_and_integral_entry_mul_mul_sq
    {r m n l : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Matrix r m ℂ) (T : Matrix n l ℂ) (i : r) (j : l) :
    Integrable (fun G : Matrix m n ℂ ↦ ‖(S * G * T) i j‖ ^ 2)
      (stdProperComplexGaussianMatrix m n) ∧
    ∫ G : Matrix m n ℂ, ‖(S * G * T) i j‖ ^ 2 ∂(stdProperComplexGaussianMatrix m n) =
      (∑ a : m, Complex.normSq (S i a)) * (∑ b : n, Complex.normSq (T b j)) := by
  let L : Matrix (Fin 1) (m × n) ℂ := Matrix.of fun _ p ↦ S i p.1 * T p.2 j
  have hpsd : (L * Lᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Lᴴ
  have hmap := map_affine_properComplexGaussianMeasure (0 : m × n → ℂ)
    Matrix.PosSemidef.one L 0
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] at hmap
  have hint0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (L * Lᴴ) 0
  have hval0 := integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) hpsd 0
  simp only [Pi.zero_apply, sub_zero] at hint0 hval0
  have hg_cont : Continuous (fun w : Fin 1 → ℂ ↦ ‖w 0‖ ^ 2) := by fun_prop
  have hL_meas : Measurable (fun z : m × n → ℂ ↦ L *ᵥ z) := by fun_prop
  rw [← hmap] at hint0 hval0
  have hint1 : Integrable ((fun w : Fin 1 → ℂ ↦ ‖w 0‖ ^ 2) ∘ fun z ↦ L *ᵥ z)
      (properComplexGaussianMeasure (0 : m × n → ℂ) 1) :=
    (integrable_map_measure hg_cont.aestronglyMeasurable hL_meas.aemeasurable).mp hint0
  rw [integral_map hL_meas.aemeasurable hg_cont.aestronglyMeasurable] at hval0
  have hmp := measurePreserving_uncurry_stdProperComplexGaussianMatrix m n
  let h : (m × n → ℂ) → ℝ := (fun w : Fin 1 → ℂ ↦ ‖w 0‖ ^ 2) ∘ fun z ↦ L *ᵥ z
  have hfn : ∀ G : Matrix m n ℂ, ‖(S * G * T) i j‖ ^ 2 = h (fun p : m × n ↦ G p.1 p.2) := by
    intro G
    simp only [h, Function.comp_apply, L, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type]
    congr 2
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint2 : Integrable (fun G : Matrix m n ℂ ↦ h (fun p : m × n ↦ G p.1 p.2))
      (stdProperComplexGaussianMatrix m n) := by
    rw [← hmp.map_eq] at hint1
    exact (integrable_map_measure hint1.aestronglyMeasurable hmp.measurable.aemeasurable).mp hint1
  have hRHS : ((L * Lᴴ) 0 0).re =
      (∑ a : m, Complex.normSq (S i a)) * (∑ b : n, Complex.normSq (T b j)) := by
    have hterm : ∀ (a : m) (b : n),
        S i a * T b j * star (S i a * T b j) =
          ((Complex.normSq (S i a) * Complex.normSq (T b j) : ℝ) : ℂ) := fun a b ↦ by
      rw [Complex.star_def, Complex.mul_conj, map_mul, Complex.ofReal_mul]
    simp only [L, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, hterm, ← Complex.ofReal_sum, Complex.ofReal_re,
      ← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨hint2.congr (ae_of_all _ fun G ↦ (hfn G).symm), ?_⟩
  have him : ∫ G : Matrix m n ℂ, h (fun p : m × n ↦ G p.1 p.2)
      ∂(stdProperComplexGaussianMatrix m n) =
      ∫ z : m × n → ℂ, h z ∂(properComplexGaussianMeasure (0 : m × n → ℂ) 1) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hint1.aestronglyMeasurable)).symm
  exact (integral_congr_ae (ae_of_all _ hfn)).trans (him.trans (hval0.trans hRHS))

open scoped Matrix.Norms.Frobenius in
theorem integrable_frobenius_norm_mul_mul_stdProperComplexGaussianMatrix_sq
    {r m n l : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq m] [DecidableEq n]
    (S : Matrix r m ℂ) (T : Matrix n l ℂ) :
    Integrable (fun G : Matrix m n ℂ ↦ ‖S * G * T‖ ^ 2)
      (stdProperComplexGaussianMatrix m n) := by
  have heq : ∀ G : Matrix m n ℂ, ‖S * G * T‖ ^ 2 = ∑ i : r, ∑ j : l, ‖(S * G * T) i j‖ ^ 2 :=
    fun G ↦ (Matrix.frobenius_norm_sq_eq_sum_normSq _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_and_integral_entry_mul_mul_sq S T i j).1).congr
    (ae_of_all _ fun G ↦ (heq G).symm)

open scoped Matrix.Norms.Frobenius in
/-- **Exact fixed-matrix Frobenius second moment**: for deterministic complex matrices `S` and `T`,
`𝔼[‖S * G * T‖_F ^ 2] = ‖S‖_F ^ 2 * ‖T‖_F ^ 2` under `stdProperComplexGaussianMatrix m n`. -/
theorem integral_frobenius_norm_mul_mul_stdProperComplexGaussianMatrix_sq
    {r m n l : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq m] [DecidableEq n]
    (S : Matrix r m ℂ) (T : Matrix n l ℂ) :
    ∫ G : Matrix m n ℂ, ‖S * G * T‖ ^ 2 ∂(stdProperComplexGaussianMatrix m n) =
      ‖S‖ ^ 2 * ‖T‖ ^ 2 := by
  have heq : ∀ G : Matrix m n ℂ, ‖S * G * T‖ ^ 2 = ∑ i : r, ∑ j : l, ‖(S * G * T) i j‖ ^ 2 :=
    fun G ↦ (Matrix.frobenius_norm_sq_eq_sum_normSq _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_and_integral_entry_mul_mul_sq S T i j).1]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_and_integral_entry_mul_mul_sq S T _ j).1,
    (integrable_and_integral_entry_mul_mul_sq S T _ _).2,
    ← Finset.mul_sum, ← Finset.sum_mul, Matrix.frobenius_norm_sq_eq_sum_normSq]
  congr 1; exact Finset.sum_comm

end StdComplexGaussianMatrix

/-! ### 2. Bartlett Gram-to-Wishart law and full-row-rank pseudoinverse identities -/

/-- Hermitian Gram matrix `G * Gᴴ` in `selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)`. -/
def complexGramHerm {k : ℕ} {n : Type*} [Fintype n]
    (G : Matrix (Fin k) n ℂ) : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
  ⟨G * Gᴴ, Matrix.isHermitian_mul_conjTranspose_self G⟩

@[simp, grind =]
theorem coe_complexGramHerm {k : ℕ} {n : Type*} [Fintype n]
    (G : Matrix (Fin k) n ℂ) :
    (complexGramHerm G : Matrix (Fin k) (Fin k) ℂ) = G * Gᴴ := by
  rfl

@[fun_prop]
theorem measurable_complexGramHerm (k : ℕ) (n : Type*) [Fintype n] :
    Measurable (complexGramHerm (k := k) (n := n)) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_cmat_entry i b).mul (continuous_star.measurable.comp (measurable_cmat_entry j b)))
    |>.subtype_mk

private lemma map_normSq_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map Complex.normSq = gammaMeasure 1 1 := by
  have h := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0
  rw [stdComplexGaussianMeasure_def, Measure.map_map Complex.continuous_normSq.measurable
    (measurable_pi_apply 0)]
  have hfn : (Complex.normSq ∘ fun w : Fin 1 → ℂ ↦ w 0) =
      fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 := by
    funext z; simp [Complex.normSq_eq_norm_sq]
  rw [hfn, h]; simp [expMeasure]

private lemma map_sqrt_sum_normSq_stdComplexGaussian {a : ℕ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin a ↦ stdComplexGaussianMeasure).map
        (fun w : Fin a → ℂ ↦ Real.sqrt (∑ l : Fin a, Complex.normSq (w l))) =
      complexBartlettDiagMeasure a := by
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  have h1 : MeasurePreserving Complex.normSq stdComplexGaussianMeasure (gammaMeasure 1 1) :=
    ⟨Complex.continuous_normSq.measurable, map_normSq_stdComplexGaussianMeasure⟩
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin a ↦ stdComplexGaussianMeasure)
    (fun _ : Fin a ↦ gammaMeasure 1 1) (fun _ ↦ h1)
  have hsum := map_sum_pi_gammaMeasure (ι := Fin a) (a := fun _ ↦ 1) (r := 1)
    (fun _ ↦ one_pos) one_pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [complexBartlettDiagMeasure_def, ← hsum, ← hpi.map_eq,
    Measure.map_map Real.continuous_sqrt.measurable (by fun_prop),
    Measure.map_map (by fun_prop) hpi.measurable]
  rfl

private def strictLowerSuccEquiv (m : ℕ) :
    strictLowerTriangle (m + 1) ≃ strictLowerTriangle m ⊕ Fin m where
  toFun ij :=
    if h : ij.val.1.val < m then
      Sum.inl ⟨(⟨ij.val.1.val, h⟩, ⟨ij.val.2.val, lt_trans ij.property h⟩), ij.property⟩
    else
      Sum.inr ⟨ij.val.2.val, lt_of_lt_of_le ij.property (Nat.le_of_lt_succ ij.val.1.isLt)⟩
  invFun s := match s with
    | Sum.inl kl => ⟨(kl.val.1.castSucc, kl.val.2.castSucc), kl.property⟩
    | Sum.inr j => ⟨(Fin.last m, j.castSucc), Fin.castSucc_lt_last j⟩
  left_inv ij := by
    by_cases h : ij.val.1.val < m
    · simp only [h, dite_true]; ext <;> simp
    · simp only [h, dite_false]
      have hlast : ij.val.1.val = m := by have := ij.val.1.isLt; omega
      ext; · exact hlast.symm
      · simp
  right_inv s := by
    rcases s with kl | j
    · simp [kl.val.1.isLt]
    · simp

private def bartlettExtend (m : ℕ)
    (p₀ : (Fin m → ℝ) × (strictLowerTriangle m → ℂ)) (u : (Fin m → ℂ) × ℝ) :
    (Fin (m + 1) → ℝ) × (strictLowerTriangle (m + 1) → ℂ) :=
  (Fin.snoc p₀.1 u.2, Sum.elim p₀.2 u.1 ∘ strictLowerSuccEquiv m)

private lemma measurable_bartlettExtend (m : ℕ) :
    Measurable (Function.uncurry (bartlettExtend m)) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
    · convert measurable_snd.comp measurable_snd using 1; ext x; simp
    · convert (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst) using 1; ext x; simp
  · refine measurable_pi_iff.mpr fun ij ↦ ?_
    rcases h : strictLowerSuccEquiv m ij with kl | j
    · convert (measurable_pi_apply kl).comp (measurable_snd.comp measurable_fst) using 1
      ext x; simp [h]
    · convert (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd) using 1
      ext x; simp [h]

private lemma measurePreserving_bartlettExtend {m ν : ℕ} (hm1 : m + 1 ≤ ν) :
    MeasurePreserving (Function.uncurry (bartlettExtend m))
      ((complexBartlettMeasure m ν).prod
        ((Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure).prod
          (complexBartlettDiagMeasure (ν - m))))
      (complexBartlettMeasure (m + 1) ν) := by
  let _ : ∀ j : Fin (m + 1), IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
    fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
      (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hm1))
  let _ : ∀ j : Fin m, IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
    fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
      (Nat.sub_pos_of_lt (lt_of_lt_of_le (Nat.lt_succ_of_lt j.isLt) hm1))
  let _ : IsProbabilityMeasure (complexBartlettDiagMeasure (ν - m)) :=
    isProbabilityMeasure_complexBartlettDiagMeasure (by omega)
  have hd : MeasurePreserving (fun q : ℝ × (Fin m → ℝ) ↦ Fin.snoc q.2 q.1)
      ((complexBartlettDiagMeasure (ν - m)).prod
        (Measure.pi fun j : Fin m ↦ complexBartlettDiagMeasure (ν - j.val)))
      (Measure.pi fun j : Fin (m + 1) ↦ complexBartlettDiagMeasure (ν - j.val)) := by
    have hsucc := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun j : Fin (m + 1) ↦ complexBartlettDiagMeasure (ν - j.val)) (Fin.last m)).symm
    simp only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] at hsucc
    refine hsucc.congr ?_ (ae_of_all _ fun ⟨r, d⟩ ↦ ?_)
    · refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
      · convert measurable_fst using 1; ext q; simp
      · convert (measurable_pi_apply k).comp measurable_snd using 1; ext q; simp
    · funext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
  have hz : MeasurePreserving
      (fun q : (strictLowerTriangle m → ℂ) × (Fin m → ℂ) ↦
        Sum.elim q.1 q.2 ∘ strictLowerSuccEquiv m)
      ((Measure.pi fun _ : strictLowerTriangle m ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure))
      (Measure.pi fun _ : strictLowerTriangle (m + 1) ↦ stdComplexGaussianMeasure) := by
    have hsum := (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : strictLowerTriangle m ⊕ Fin m ↦ stdComplexGaussianMeasure)).symm
    have hcongr := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : strictLowerTriangle (m + 1) ↦ stdComplexGaussianMeasure)
      (strictLowerSuccEquiv m).symm
    refine (hcongr.comp hsum).congr ?_ (ae_of_all _ fun ⟨z₀, w₁⟩ ↦ ?_)
    · refine measurable_pi_iff.mpr fun ij ↦ ?_
      rcases h : strictLowerSuccEquiv m ij with kl | j
      · simp only [Function.comp_apply, h, Sum.elim_inl]
        exact (measurable_pi_apply kl).comp measurable_fst
      · simp only [Function.comp_apply, h, Sum.elim_inr]
        exact (measurable_pi_apply j).comp measurable_snd
    · funext ij
      rcases h : strictLowerSuccEquiv m ij with kl | j <;>
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
          MeasurableEquiv.sumPiEquivProdPi, h]
  let μA := Measure.pi fun j : Fin m ↦ complexBartlettDiagMeasure (ν - j.val)
  let μB := Measure.pi fun _ : strictLowerTriangle m ↦ stdComplexGaussianMeasure
  let μC := Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure
  let μD := complexBartlettDiagMeasure (ν - m)
  have h1 := MeasureTheory.measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod
    ((MeasureTheory.measurePreserving_prodAssoc μB μC μD).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id μA).prod
    (Measure.measurePreserving_swap (μ := μB.prod μC) (ν := μD))
  have h4 := (MeasureTheory.measurePreserving_prodAssoc μA μD (μB.prod μC)).symm
    MeasurableEquiv.prodAssoc
  have h5 := (Measure.measurePreserving_swap (μ := μA) (ν := μD)).prod
    (MeasurePreserving.id (μB.prod μC))
  rw [complexBartlettMeasure_def, complexBartlettMeasure_def]
  exact ((hd.prod hz).comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))).congr
    (measurable_bartlettExtend m) (ae_of_all _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)

private def stackRowsG {m ν : ℕ}
    (G₀ : Matrix (Fin m) (Fin ν) ℂ) (g : Matrix (Fin 1) (Fin ν) ℂ) :
    Matrix (Fin (m + 1)) (Fin ν) ℂ :=
  Matrix.of fun i j ↦ if h : i.val < m then G₀ ⟨i.val, h⟩ j else g 0 j

private lemma measurable_stackRowsG (m ν : ℕ) :
    Measurable (Function.uncurry (stackRowsG (m := m) (ν := ν))) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases h : i.val < m
  · change Measurable fun x : Matrix (Fin m) (Fin ν) ℂ × Matrix (Fin 1) (Fin ν) ℂ ↦
      if h' : i.val < m then x.1 ⟨i.val, h'⟩ j else x.2 0 j
    simp only [h, dite_true]
    exact (measurable_cmat_entry (⟨i.val, h⟩ : Fin m) j).comp measurable_fst
  · change Measurable fun x : Matrix (Fin m) (Fin ν) ℂ × Matrix (Fin 1) (Fin ν) ℂ ↦
      if h' : i.val < m then x.1 ⟨i.val, h'⟩ j else x.2 0 j
    simp only [h, dite_false]; exact (measurable_cmat_entry (0 : Fin 1) j).comp measurable_snd

private lemma stackRowsG_castSucc {m ν : ℕ}
    (G₀ : Matrix (Fin m) (Fin ν) ℂ) (g : Matrix (Fin 1) (Fin ν) ℂ) (k : Fin m) (j : Fin ν) :
    stackRowsG G₀ g k.castSucc j = G₀ k j := by simp [stackRowsG, k.isLt]

private lemma stackRowsG_last {m ν : ℕ}
    (G₀ : Matrix (Fin m) (Fin ν) ℂ) (g : Matrix (Fin 1) (Fin ν) ℂ) (j : Fin ν) :
    stackRowsG G₀ g (Fin.last m) j = g 0 j := by simp [stackRowsG]

private lemma stackRowsG_splitRows {m ν : ℕ} (G : Matrix (Fin (m + 1)) (Fin ν) ℂ) :
    stackRowsG (G.submatrix (Fin.castAdd 1) id) (G.submatrix (Fin.natAdd m) id) = G := by
  ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [stackRowsG_last, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrArg G (Fin.ext (by simp [Fin.natAdd, Fin.last]))) j
  · rw [stackRowsG_castSucc, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrArg G (Fin.ext rfl)) j

private lemma rowBartlett_gram_eq {m ν : ℕ} (hm1 : m + 1 ≤ ν)
    {G₀ : Matrix (Fin m) (Fin ν) ℂ} (hG₀ : (G₀ * G₀ᴴ).PosDef) :
    ∃ Q : Matrix (Fin ν) (Fin ν) ℂ, Q * Qᴴ = 1 ∧
      ∀ g' : Matrix (Fin 1) (Fin ν) ℂ,
        let hm : m ≤ ν := Nat.le_of_succ_le hm1
        let eν : Fin m ⊕ Fin (ν - m) ≃ Fin ν :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
        let w := g' * Qᴴ
        let w₁ : Fin m → ℂ := fun j ↦ w 0 (eν (Sum.inl j))
        let w₂ : Fin (ν - m) → ℂ := fun r ↦ w 0 (eν (Sum.inr r))
        let d_last : ℝ := Real.sqrt (∑ r : Fin (ν - m), Complex.normSq (w₂ r))
        complexGramHerm (stackRowsG G₀ g') =
          complexCholeskyGram (m + 1)
            (bartlettExtend m (complexCholeskyInv m (complexGramHerm G₀)) (w₁, d_last)) := by
  have hm : m ≤ ν := Nat.le_of_succ_le hm1
  let p₀ := complexCholeskyInv m (complexGramHerm G₀)
  have hmem_img : complexGramHerm G₀ ∈ complexCholeskyGram m '' posDiagComplexLowerRegion m := by
    rw [image_complexCholeskyGram_posDiag]; exact hG₀
  obtain ⟨p', hp', hp'_eq⟩ := hmem_img
  have hp₀_eq : p₀ = p' := by simp only [p₀, ← hp'_eq, complexCholeskyInv_gram hp']
  have hp₀ : p₀ ∈ posDiagComplexLowerRegion m := hp₀_eq ▸ hp'
  have hgram₀ : complexCholeskyGram m p₀ = complexGramHerm G₀ := hp₀_eq ▸ hp'_eq
  let L₀ := complexLowerTriangleMatrix m p₀
  have hL₀_det : L₀.det ≠ 0 := by
    rw [det_complexLowerTriangleMatrix]
    exact Complex.ofReal_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (mem_posDiagComplexLowerRegion_iff.mp hp₀ j).ne')
  have hL₀_gram : L₀ * L₀ᴴ = G₀ * G₀ᴴ := by
    simpa only [coe_complexCholeskyGram, coe_complexGramHerm] using congrArg Subtype.val hgram₀
  obtain ⟨Q, hQQ, hG₀_fac⟩ :=
    Matrix.exists_mul_conjTranspose_eq_one_and_eq_mul_submatrix G₀ (Fin.castLE_injective hm)
      hL₀_det hL₀_gram
  have hQhQ : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQQ
  refine ⟨Q, hQQ, fun g' ↦ ?_⟩
  intro _ eν w w₁ w₂ d_last
  have heν_inl : ∀ j : Fin m, eν (Sum.inl j) = Fin.castLE hm j := fun j ↦ by ext; simp [eν]
  have hg'_eq : g' = w * Q := by simp only [w, Matrix.mul_assoc, hQhQ, Matrix.mul_one]
  let p := bartlettExtend m p₀ (w₁, d_last)
  let L := complexLowerTriangleMatrix (m + 1) p
  have hL_cs_cs : ∀ i j : Fin m, L i.castSucc j.castSucc = L₀ i j := fun i j ↦ by
    change complexLowerTriangleMatrix (m + 1) p i.castSucc j.castSucc =
      complexLowerTriangleMatrix m p₀ i j
    by_cases hij : j < i
    · have hij' : j.castSucc < i.castSucc := hij
      rw [complexLowerTriangleMatrix_of_lt p hij', complexLowerTriangleMatrix_of_lt p₀ hij]
      simp [p, bartlettExtend, strictLowerSuccEquiv, i.isLt]
    · by_cases heq : i = j
      · subst heq; simp [p, bartlettExtend]
      · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hij) heq
        have hgt' : i.castSucc < j.castSucc := hgt
        rw [complexLowerTriangleMatrix_of_gt p hgt', complexLowerTriangleMatrix_of_gt p₀ hgt]
  have hL_cs_last : ∀ i : Fin m, L i.castSucc (Fin.last m) = 0 := fun i ↦
    complexLowerTriangleMatrix_of_gt p (Fin.castSucc_lt_last i)
  have hL_last_cs : ∀ j : Fin m, L (Fin.last m) j.castSucc = w₁ j := fun j ↦ by
    change complexLowerTriangleMatrix (m + 1) p (Fin.last m) j.castSucc = w₁ j
    rw [complexLowerTriangleMatrix_of_lt p (Fin.castSucc_lt_last j)]
    simp [p, bartlettExtend, strictLowerSuccEquiv]
  have hL_last_last : L (Fin.last m) (Fin.last m) = (d_last : ℂ) := by
    simp [L, p, bartlettExtend]
  have hrow_dot : ∀ j : Fin m, (g' * G₀ᴴ) 0 j = ∑ r : Fin m, w₁ r * star (L₀ j r) := fun j ↦ by
    rw [hg'_eq, hG₀_fac, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc w]
    have hQsub : (Q * (Q.submatrix (Fin.castLE hm) id)ᴴ) =
        Matrix.of fun a (r : Fin m) ↦ if a = Fin.castLE hm r then (1 : ℂ) else 0 := by
      ext a r
      rw [Matrix.of_apply]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply] using congrFun (congrFun hQQ a) (Fin.castLE hm r)
    have hwQ : (w * Matrix.of fun a (r : Fin m) ↦ if a = Fin.castLE hm r then (1 : ℂ) else 0) =
        Matrix.of fun _ r ↦ w₁ r := by
      ext i₀ r; fin_cases i₀; simp [Matrix.mul_apply, w₁, heν_inl]
    rw [hQsub, hwQ]; simp [Matrix.mul_apply]
  have hrow_norm : (g' * g'ᴴ) 0 0 =
      ∑ r : Fin m, w₁ r * star (w₁ r) + (d_last : ℂ) * star (d_last : ℂ) := by
    have hgg : g' * g'ᴴ = w * wᴴ := by
      rw [hg'_eq, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc w Q Qᴴ, hQQ,
        Matrix.mul_one]
    have hww : (w * wᴴ) 0 0 = ((∑ b : Fin ν, Complex.normSq (w 0 b) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Complex.star_def, Complex.mul_conj]
    have hsplit_sum : ∑ b : Fin ν, Complex.normSq (w 0 b) =
        ∑ r : Fin m, Complex.normSq (w₁ r) + ∑ r : Fin (ν - m), Complex.normSq (w₂ r) := by
      rw [← eν.sum_comp, Fintype.sum_sum_type]
    have hd_sq : d_last ^ 2 = ∑ r : Fin (ν - m), Complex.normSq (w₂ r) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    rw [hgg, hww, hsplit_sum, ← hd_sq, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [Complex.star_def, Complex.mul_conj]
    · simp [sq]
  apply Subtype.ext; ext i j
  simp only [coe_complexGramHerm, coe_complexCholeskyGram]
  change (stackRowsG G₀ g' * (stackRowsG G₀ g')ᴴ) i j = (L * Lᴴ) i j
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · have lhs_eq : (stackRowsG G₀ g' * (stackRowsG G₀ g')ᴴ) (Fin.last m) (Fin.last m) =
        (g' * g'ᴴ) 0 0 := by simp [Matrix.mul_apply, stackRowsG_last]
    rw [lhs_eq, hrow_norm, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hL_last_cs, hL_last_last]
  · have lhs_eq : (stackRowsG G₀ g' * (stackRowsG G₀ g')ᴴ) (Fin.last m) b.castSucc =
        (g' * G₀ᴴ) 0 b := by simp [Matrix.mul_apply, stackRowsG_last, stackRowsG_castSucc]
    rw [lhs_eq, hrow_dot b, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hL_last_cs, hL_cs_cs, hL_cs_last]
  · have hsym1 := congrFun (congrFun (Matrix.isHermitian_mul_conjTranspose_self
      (stackRowsG G₀ g')).eq a.castSucc) (Fin.last m)
    have hsym2 := congrFun (congrFun (Matrix.isHermitian_mul_conjTranspose_self L).eq
      a.castSucc) (Fin.last m)
    rw [← hsym1, ← hsym2, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    congr 1
    have lhs_eq : (stackRowsG G₀ g' * (stackRowsG G₀ g')ᴴ) (Fin.last m) a.castSucc =
        (g' * G₀ᴴ) 0 a := by simp [Matrix.mul_apply, stackRowsG_last, stackRowsG_castSucc]
    rw [lhs_eq, hrow_dot a, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hL_last_cs, hL_cs_cs, hL_cs_last]
  · have lhs_eq : (stackRowsG G₀ g' * (stackRowsG G₀ g')ᴴ) a.castSucc b.castSucc =
        (G₀ * G₀ᴴ) a b := by simp [Matrix.mul_apply, stackRowsG_castSucc]
    rw [lhs_eq, ← hL₀_gram, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hL_cs_cs, hL_cs_last]

private lemma map_rowStep_stdProperComplexGaussianMatrix {m ν : ℕ} (hm1 : m + 1 ≤ ν) :
    let hm : m ≤ ν := Nat.le_of_succ_le hm1
    let eν : Fin m ⊕ Fin (ν - m) ≃ Fin ν :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
    (stdProperComplexGaussianMatrix (Fin 1) (Fin ν)).map
        (fun w : Matrix (Fin 1) (Fin ν) ℂ ↦
          (fun j : Fin m ↦ w 0 (eν (Sum.inl j)),
            Real.sqrt (∑ r : Fin (ν - m), Complex.normSq (w 0 (eν (Sum.inr r)))))) =
      (Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure).prod
        (complexBartlettDiagMeasure (ν - m)) := by
  intro hm eν
  have hrow0 : MeasurePreserving (fun w : Matrix (Fin 1) (Fin ν) ℂ ↦ fun b : Fin ν ↦ w 0 b)
      (stdProperComplexGaussianMatrix (Fin 1) (Fin ν))
      (Measure.pi fun _ : Fin ν ↦ stdComplexGaussianMeasure) := by
    have h0 := measurePreserving_uncurry_stdProperComplexGaussianMatrix (Fin 1) (Fin ν)
    have hc := (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin 1 × Fin ν ↦ stdComplexGaussianMeasure)
      ((Equiv.uniqueProd (Fin ν) (Fin 1)).symm)).symm (MeasurableEquiv.piCongrLeft _ _)
    rw [properComplexGaussianMeasure_zero_one_eq_pi] at h0
    exact (hc.comp h0).congr (measurable_pi_iff.mpr fun b ↦ measurable_cmat_entry 0 b)
      (ae_of_all _ fun _ ↦ rfl)
  have heν : MeasurePreserving
      (fun v : Fin ν → ℂ ↦ (fun j : Fin m ↦ v (eν (Sum.inl j)),
        fun r : Fin (ν - m) ↦ v (eν (Sum.inr r))))
      (Measure.pi fun _ : Fin ν ↦ stdComplexGaussianMeasure)
      ((Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin (ν - m) ↦ stdComplexGaussianMeasure)) := by
    have hc := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin m ⊕ Fin (ν - m) ↦ stdComplexGaussianMeasure) eν.symm
    have hs := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin (ν - m) ↦ stdComplexGaussianMeasure)
    refine (hs.comp hc).congr
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      (ae_of_all _ fun _ ↦ Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)) <;>
      simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft_apply]
  have hnorm : MeasurePreserving
      (fun w₂ : Fin (ν - m) → ℂ ↦ Real.sqrt (∑ r : Fin (ν - m), Complex.normSq (w₂ r)))
      (Measure.pi fun _ : Fin (ν - m) ↦ stdComplexGaussianMeasure)
      (complexBartlettDiagMeasure (ν - m)) :=
    ⟨by fun_prop, map_sqrt_sum_normSq_stdComplexGaussian (by omega)⟩
  let _ : IsProbabilityMeasure (complexBartlettDiagMeasure (ν - m)) :=
    isProbabilityMeasure_complexBartlettDiagMeasure (by omega)
  exact ((((MeasurePreserving.id _).prod hnorm).comp (heν.comp hrow0)).congr
    ((measurable_pi_iff.mpr fun j ↦ measurable_cmat_entry 0 (eν (Sum.inl j))).prodMk
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun r _ ↦
        Complex.continuous_normSq.measurable.comp (measurable_cmat_entry 0 (eν (Sum.inr r))))))
    (ae_of_all _ fun _ ↦ rfl)).map_eq

/-- **Complex Gram-to-Wishart theorem**: for `k ≤ ν`, pushing
`stdProperComplexGaussianMatrix (Fin k) (Fin ν)` forward along `G ↦ G * Gᴴ` yields
`nonsingularComplexWishartMeasure ν`. -/
theorem map_complexGramHerm_stdProperComplexGaussianMatrix {k ν : ℕ} (hk : k ≤ ν) :
    (stdProperComplexGaussianMatrix (Fin k) (Fin ν)).map complexGramHerm =
      nonsingularComplexWishartMeasure (k := k) ν := by
  induction k with
  | zero =>
    let _ : IsProbabilityMeasure
        ((stdProperComplexGaussianMatrix (Fin 0) (Fin ν)).map complexGramHerm) :=
      ⟨by rw [Measure.map_apply (measurable_complexGramHerm 0 (Fin ν)) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
    let _ : IsProbabilityMeasure (nonsingularComplexWishartMeasure (k := 0) ν) :=
      isProbabilityMeasure_nonsingularComplexWishartMeasure (Nat.zero_le ν)
    refine Measure.ext fun s _ ↦ ?_
    by_cases h0 : (0 : HermMat 0) ∈ s
    · have hs_eq : s = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (0 : HermMat 0) x ▸ h0
      rw [hs_eq, measure_univ, measure_univ]
    · have hs_eq : s = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x (0 : HermMat 0) ▸ hx)
      rw [hs_eq, measure_empty, measure_empty]
  | succ m ih =>
    have hm : m ≤ ν := Nat.le_of_succ_le hk
    have ih_m := ih hm
    let μ₀ := stdProperComplexGaussianMatrix (Fin m) (Fin ν)
    let μ₁ := stdProperComplexGaussianMatrix (Fin 1) (Fin ν)
    let νStep := (Measure.pi fun _ : Fin m ↦ stdComplexGaussianMeasure).prod
      (complexBartlettDiagMeasure (ν - m))
    let _ : IsProbabilityMeasure (complexBartlettDiagMeasure (ν - m)) :=
      isProbabilityMeasure_complexBartlettDiagMeasure (by omega)
    let _ : IsProbabilityMeasure (complexBartlettMeasure m ν) :=
      isProbabilityMeasure_complexBartlettMeasure hm
    have hsplit_mp := measurePreserving_splitRows_stdProperComplexGaussianMatrix m 1 (Fin ν)
    have hmap_split : (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)).map complexGramHerm =
        (μ₀.prod μ₁).map (complexGramHerm ∘ Function.uncurry stackRowsG) := by
      rw [← hsplit_mp.map_eq, Measure.map_map
        ((measurable_complexGramHerm (m + 1) (Fin ν)).comp (measurable_stackRowsG m ν))
        hsplit_mp.measurable]
      congr 1; funext G; simp [Function.comp_apply, Function.uncurry, stackRowsG_splitRows]
    have hp₀_law : μ₀.map (complexCholeskyInv m ∘ complexGramHerm) =
        complexBartlettMeasure m ν := by
      rw [← Measure.map_map (measurable_complexCholeskyInv m)
        (measurable_complexGramHerm m (Fin ν)), ih_m,
        ← map_complexCholeskyGram_bartlett_eq_wishart hm,
        Measure.map_map (measurable_complexCholeskyInv m) (measurable_complexCholeskyGram m)]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [ae_posDiag_complexBartlettMeasure hm] with p hp
      exact complexCholeskyInv_gram hp
    have hae_pos : ∀ᵐ G₀ ∂μ₀, (G₀ * G₀ᴴ).PosDef := by
      have h := ae_posDef_nonsingularComplexWishartMeasure m ν; rw [← ih_m] at h
      exact ae_of_ae_map (measurable_complexGramHerm m (Fin ν)).aemeasurable h
    rw [hmap_split, ← map_complexCholeskyGram_bartlett_eq_wishart hk,
      ← (measurePreserving_bartlettExtend hk).map_eq,
      Measure.map_map (measurable_complexCholeskyGram (m + 1)) (measurable_bartlettExtend m)]
    refine Measure.ext fun s hs ↦ ?_
    have hms1 : MeasurableSet ((complexGramHerm ∘ Function.uncurry
        (stackRowsG (m := m) (ν := ν))) ⁻¹' s) :=
      hs.preimage ((measurable_complexGramHerm (m + 1) (Fin ν)).comp (measurable_stackRowsG m ν))
    have hms2 : MeasurableSet
        ((complexCholeskyGram (m + 1) ∘ Function.uncurry (bartlettExtend m)) ⁻¹' s) :=
      hs.preimage ((measurable_complexCholeskyGram (m + 1)).comp (measurable_bartlettExtend m))
    rw [Measure.map_apply ((measurable_complexGramHerm (m + 1) (Fin ν)).comp
        (measurable_stackRowsG m ν)) hs,
      Measure.map_apply ((measurable_complexCholeskyGram (m + 1)).comp
        (measurable_bartlettExtend m)) hs,
      Measure.prod_apply hms1, Measure.prod_apply hms2]
    let T := (complexCholeskyGram (m + 1) ∘ Function.uncurry (bartlettExtend m)) ⁻¹' s
    let fB : (Fin m → ℝ) × (strictLowerTriangle m → ℂ) → ℝ≥0∞ := fun p₀ ↦ νStep (Prod.mk p₀ ⁻¹' T)
    have hfB_meas : Measurable fB := by
      have hfn_eq : fB = fun p₀ ↦ ∫⁻ u, (T.indicator 1 : _ → ℝ≥0∞) (p₀, u) ∂νStep := by
        funext p₀
        have hsl : (fun u ↦ (T.indicator 1 : _ → ℝ≥0∞) (p₀, u)) =
            (Prod.mk p₀ ⁻¹' T).indicator 1 := by
          funext u; by_cases hu : (p₀, u) ∈ T <;> simp [hu]
        rw [hsl]
        exact (lintegral_indicator_one (hms2.preimage (measurable_const.prodMk measurable_id))).symm
      rw [hfn_eq]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hms2)
    have hfiber : ∀ᵐ G₀ ∂μ₀,
        μ₁ (Prod.mk G₀ ⁻¹' ((complexGramHerm ∘ Function.uncurry stackRowsG) ⁻¹' s)) =
          fB (complexCholeskyInv m (complexGramHerm G₀)) := by
      filter_upwards [hae_pos] with G₀ hG₀
      obtain ⟨Q, hQQ, hgram_eq⟩ := rowBartlett_gram_eq hk hG₀
      have hQmp : MeasurePreserving (fun g' : Matrix (Fin 1) (Fin ν) ℂ ↦ g' * Qᴴ) μ₁ μ₁ :=
        measurePreserving_mul_right_stdProperComplexGaussianMatrix (m := Fin 1) (by simpa using hQQ)
      let eν : Fin m ⊕ Fin (ν - m) ≃ Fin ν :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
      let stepFn : Matrix (Fin 1) (Fin ν) ℂ → (Fin m → ℂ) × ℝ := fun w ↦
        (fun j ↦ w 0 (eν (Sum.inl j)),
          Real.sqrt (∑ r : Fin (ν - m), Complex.normSq (w 0 (eν (Sum.inr r)))))
      have hstep_meas : Measurable stepFn :=
        (measurable_pi_iff.mpr fun j ↦ measurable_cmat_entry 0 (eν (Sum.inl j))).prodMk
          (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun r _ ↦
            Complex.continuous_normSq.measurable.comp (measurable_cmat_entry 0 (eν (Sum.inr r)))))
      have hstep_map : μ₁.map (stepFn ∘ fun g' ↦ g' * Qᴴ) = νStep := by
        rw [← Measure.map_map hstep_meas hQmp.measurable, hQmp.map_eq]
        exact map_rowStep_stdProperComplexGaussianMatrix hk
      have hms_u : MeasurableSet (Prod.mk (complexCholeskyInv m (complexGramHerm G₀)) ⁻¹'
          ((complexCholeskyGram (m + 1) ∘ Function.uncurry (bartlettExtend m)) ⁻¹' s)) :=
        hms2.preimage (measurable_const.prodMk measurable_id)
      change μ₁ {g' | complexGramHerm (stackRowsG G₀ g') ∈ s} =
        νStep (Prod.mk (complexCholeskyInv m (complexGramHerm G₀)) ⁻¹'
          ((complexCholeskyGram (m + 1) ∘ Function.uncurry (bartlettExtend m)) ⁻¹' s))
      rw [← hstep_map, Measure.map_apply (hstep_meas.comp hQmp.measurable) hms_u]
      congr 1; ext g'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Function.uncurry]
      rw [hgram_eq g']
    rw [lintegral_congr_ae hfiber, ← hp₀_law,
      lintegral_map hfB_meas ((measurable_complexCholeskyInv m).comp
        (measurable_complexGramHerm m (Fin ν)))]
    rfl

/-- Under `stdProperComplexGaussianMatrix (Fin k) (Fin ν)` with `k ≤ ν`, almost surely `G * Gᴴ` is
positive definite. -/
theorem ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix {k ν : ℕ} (hk : k ≤ ν) :
    ∀ᵐ G : Matrix (Fin k) (Fin ν) ℂ ∂(stdProperComplexGaussianMatrix (Fin k) (Fin ν)),
      (G * Gᴴ).PosDef := by
  have h := ae_posDef_nonsingularComplexWishartMeasure k ν
  rw [← map_complexGramHerm_stdProperComplexGaussianMatrix hk] at h
  exact ae_of_ae_map (measurable_complexGramHerm k (Fin ν)).aemeasurable h

/-- Full-row-rank Moore--Penrose pseudoinverse identities when `(G * Gᴴ).PosDef`. -/
theorem pinv_eq_of_posDef_mul_conjTranspose {k : ℕ} {n : Type*} [Fintype n]
    {G : Matrix (Fin k) n ℂ} (hG : (G * Gᴴ).PosDef) :
    G.pinv = Gᴴ * (G * Gᴴ)⁻¹ ∧ G * G.pinv = 1 ∧ (G.pinv)ᴴ * G.pinv = (G * Gᴴ)⁻¹ := by
  classical
  have hu : IsUnit (G * Gᴴ).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hmul_inv : (G * Gᴴ) * (G * Gᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv_mul : (G * Gᴴ)⁻¹ * (G * Gᴴ) = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv_herm : ((G * Gᴴ)⁻¹).IsHermitian := hG.isHermitian.inv
  let X : Matrix n (Fin k) ℂ := Gᴴ * (G * Gᴴ)⁻¹
  have hGX : G * X = 1 := by simp only [X, ← Matrix.mul_assoc, hmul_inv]
  have hmp : Matrix.IsMoorePenroseInverse G X :=
    ⟨by rw [hGX, Matrix.one_mul], by rw [Matrix.mul_assoc, hGX, Matrix.mul_one],
      hGX ▸ Matrix.isHermitian_one,
      by simp only [X, Matrix.IsHermitian, Matrix.conjTranspose_mul, hinv_herm.eq,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]⟩
  have hpinv : G.pinv = X := hmp.eq_pinv.symm
  refine ⟨hpinv, hpinv ▸ hGX, ?_⟩
  simp only [hpinv, X, Matrix.conjTranspose_mul, hinv_herm.eq, Matrix.conjTranspose_conjTranspose]
  calc (G * Gᴴ)⁻¹ * G * (Gᴴ * (G * Gᴴ)⁻¹)
      = ((G * Gᴴ)⁻¹ * (G * Gᴴ)) * (G * Gᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (G * Gᴴ)⁻¹ := by rw [hinv_mul, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
/-- When `(G * Gᴴ).PosDef`, `‖G.pinv‖_F ^ 2 = ((G * Gᴴ)⁻¹.trace).re`. -/
theorem frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose {k : ℕ} {n : Type*}
    [Fintype n] {G : Matrix (Fin k) n ℂ} (hG : (G * Gᴴ).PosDef) :
    ‖G.pinv‖ ^ 2 = (((G * Gᴴ)⁻¹).trace).re := by
  have hpinv := (pinv_eq_of_posDef_mul_conjTranspose hG).2.2
  rw [← hpinv, Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.trace, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

open scoped Matrix.Norms.L2Operator in
/-- When `1 ≤ k` and `(G * Gᴴ).PosDef`, the squared Euclidean operator norm `‖G.pinv‖₂ ^ 2`
equals `(complexWishartMinEigenvalue (complexGramHerm G))⁻¹`. -/
theorem l2_opNorm_pinv_sq_of_posDef_mul_conjTranspose {k : ℕ} {n : Type*}
    [Fintype n] (hk : 1 ≤ k) {G : Matrix (Fin k) n ℂ} (hG : (G * Gᴴ).PosDef) :
    ‖G.pinv‖ ^ 2 = (complexWishartMinEigenvalue (complexGramHerm G))⁻¹ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set W := complexGramHerm G
  have hWpos : (W : CMat (m + 1)).PosDef := hG
  have hlam_pos : 0 < complexWishartMinEigenvalue W := complexWishartMinEigenvalue_pos hWpos
  have hu : IsUnit (W : CMat (m + 1)).det := isUnit_iff_ne_zero.mpr hWpos.det_pos.ne'
  have hmul_inv : (W : CMat (m + 1)) * (W : CMat (m + 1))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv_mul : (W : CMat (m + 1))⁻¹ * (W : CMat (m + 1)) = 1 := Matrix.nonsing_inv_mul _ hu
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    (pinv_eq_of_posDef_mul_conjTranspose hG).2.2]
  change ‖(W : CMat (m + 1))⁻¹‖ = (complexWishartMinEigenvalue W)⁻¹
  have hnorm_vec : ∀ z : Fin (m + 1) → ℂ,
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin (m + 1)))‖ ^ 2 = (star z ⬝ᵥ z).re := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hc : star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, Complex.ofReal_re]
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam_pos.le) fun y ↦ ?_
    let x : Fin (m + 1) → ℂ := (W : CMat (m + 1))⁻¹ *ᵥ y.ofLp
    have hWx : (W : CMat (m + 1)) *ᵥ x = y.ofLp := by
      simp only [x, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    have hray := complexWishartMinEigenvalue_mul_re_dotProduct_le W x
    rw [← hnorm_vec x, hWx] at hray
    have hcs : (star x ⬝ᵥ y.ofLp).re ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (m + 1)))‖ * ‖y‖ := by
      have hin : star x ⬝ᵥ y.ofLp = inner ℂ (WithLp.toLp 2 x) y := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
      rw [hin]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm (WithLp.toLp 2 x) y)
    have hle := hray.trans hcs
    have hclm_eq : (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) (W : CMat (m + 1))⁻¹) y =
        WithLp.toLp 2 x := rfl
    rw [hclm_eq]
    by_cases hx0 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (m + 1)))‖ = 0
    · rw [hx0]; positivity
    · have hx_pos : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (m + 1)))‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      exact (le_inv_mul_iff₀ hlam_pos).mpr (by nlinarith)
  · obtain ⟨v, hv1, heig⟩ := exists_unit_eigenvector_complexWishartMinEigenvalue W
    have hv_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (m + 1)))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (m + 1)))‖ ^ 2 = 1 := by
        rw [hnorm_vec, hv1]
      nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (m + 1)))]
    have hvinv : (W : CMat (m + 1))⁻¹ *ᵥ v = ((complexWishartMinEigenvalue W)⁻¹ : ℂ) • v := by
      have h := congrArg ((W : CMat (m + 1))⁻¹ *ᵥ ·) heig
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      have hsm := congrArg (((complexWishartMinEigenvalue W)⁻¹ : ℂ) • ·) h
      rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne'), one_smul] at hsm
      exact hsm.symm
    have happ := Matrix.l2_opNorm_mulVec (W : CMat (m + 1))⁻¹ v
    have hlhs : ‖(WithLp.toLp 2 ((W : CMat (m + 1))⁻¹ *ᵥ v) :
        EuclideanSpace ℂ (Fin (m + 1)))‖ = (complexWishartMinEigenvalue W)⁻¹ := by
      rw [hvinv, ← Complex.ofReal_inv, WithLp.toLp_smul, norm_smul, hv_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    rw [hlhs, hv_norm, mul_one] at happ; exact happ

/-! ### 3. Exact pseudoinverse Frobenius moment and operator-norm moment bounds -/

private lemma re_inv_complexCholeskyGram_last {m : ℕ}
    {p : (Fin (m + 1) → ℝ) × (strictLowerTriangle (m + 1) → ℂ)}
    (hp : p ∈ posDiagComplexLowerRegion (m + 1)) :
    (((complexCholeskyGram (m + 1) p : CMat (m + 1))⁻¹) (Fin.last m) (Fin.last m)).re =
      (p.1 (Fin.last m) ^ 2)⁻¹ := by
  set L := complexLowerTriangleMatrix (m + 1) p
  have htri : L.BlockTriangular OrderDual.toDual := complexLowerTriangleMatrix_isLower p
  have hdet : IsUnit L.det := by
    rw [det_complexLowerTriangleMatrix, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (mem_posDiagComplexLowerRegion_iff.mp hp j).ne')
  have hinv_tri : L⁻¹.BlockTriangular OrderDual.toDual := by
    let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hinv_diag : L⁻¹ (Fin.last m) (Fin.last m) = ((p.1 (Fin.last m) : ℂ))⁻¹ := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (Fin.last m)] at h
    · simp only [L, complexLowerTriangleMatrix_diag] at h
      exact eq_inv_of_mul_eq_one_left h
    · intro r _ hr
      rw [htri (OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne (Fin.le_last r) hr)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hgram_inv : (complexCholeskyGram (m + 1) p : CMat (m + 1))⁻¹ = (L⁻¹)ᴴ * L⁻¹ := by
    rw [coe_complexCholeskyGram, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  rw [hgram_inv, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [Matrix.conjTranspose_apply, hinv_diag, ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro r _ hr
    rw [Matrix.conjTranspose_apply,
      hinv_tri (OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne (Fin.le_last r) hr)),
      star_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma measurable_cmat_inv (k : ℕ) : Measurable (Inv.inv : CMat k → CMat k) := by
  classical
  have hdet : Measurable (Matrix.det : CMat k → ℂ) := continuous_id.matrix_det.measurable
  have hadj : Measurable (Matrix.adjugate : CMat k → CMat k) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.adjugate_apply]
      exact hdet.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
        by_cases h : a = j
        · simp only [h, Matrix.updateRow_self]; exact measurable_const
        · simp only [Matrix.updateRow_ne h]; exact measurable_cmat_entry a b)
  rw [show (Inv.inv : CMat k → CMat k) = fun A ↦ (Ring.inverse A.det) • A.adjugate from
    funext Matrix.inv_def]
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (measurable_inv.comp hdet).mul ((measurable_cmat_entry i j).comp hadj)

private lemma integrable_and_integral_inv_bartlettDiag_sq {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun t : ℝ ↦ (t ^ 2)⁻¹) (complexBartlettDiagMeasure (p + 1)) ∧
      ∫ t : ℝ, (t ^ 2)⁻¹ ∂(complexBartlettDiagMeasure (p + 1)) = 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; rfl
  have hrpow : Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ)) (gammaMeasure ((p : ℝ) + 1) 1) :=
    (integrable_rpow_gammaMeasure_iff hp1_pos one_pos (-1)).mpr (by linarith)
  have hae_eq : (fun x : ℝ ↦ (Real.sqrt x ^ 2)⁻¹) =ᵐ[gammaMeasure ((p : ℝ) + 1) 1]
      fun x : ℝ ↦ x ^ (-1 : ℝ) := by
    filter_upwards [ae_pos_gammaMeasure ((p : ℝ) + 1) 1] with x hx
    simp only [Real.sq_sqrt hx.le, Real.rpow_neg_one]
  have hint : Integrable (fun t : ℝ ↦ (t ^ 2)⁻¹)
      ((gammaMeasure ((p : ℝ) + 1) 1).map Real.sqrt) :=
    (integrable_map_measure (by fun_prop : Measurable fun t : ℝ ↦ (t ^ 2)⁻¹).aestronglyMeasurable
      Real.continuous_sqrt.measurable.aemeasurable).mpr (hrpow.congr hae_eq.symm)
  rw [complexBartlettDiagMeasure_def, hcast]; refine ⟨hint, ?_⟩
  rw [integral_map Real.continuous_sqrt.measurable.aemeasurable hint.aestronglyMeasurable,
    integral_congr_ae hae_eq, integral_rpow_gammaMeasure hp1_pos one_pos (q := -1) (by linarith),
    Real.one_rpow, one_mul, show (p : ℝ) + 1 + -1 = (p : ℝ) by ring, Real.Gamma_add_one hp_pos.ne']
  field_simp [(Real.Gamma_pos_of_pos hp_pos).ne', hp_pos.ne']

private lemma integrable_and_integral_re_inv_gram_diag {m p : ℕ} (hp : 1 ≤ p)
    (i : Fin (m + 1)) :
    Integrable (fun G : Matrix (Fin (m + 1)) (Fin (m + 1 + p)) ℂ ↦ (((G * Gᴴ)⁻¹) i i).re)
      (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin (m + 1 + p))) ∧
      ∫ G : Matrix (Fin (m + 1)) (Fin (m + 1 + p)) ℂ, (((G * Gᴴ)⁻¹) i i).re
        ∂(stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin (m + 1 + p))) = 1 / (p : ℝ) := by
  set ν := m + 1 + p
  have hm1 : m + 1 ≤ ν := by omega
  have hlast : Integrable (fun G : Matrix (Fin (m + 1)) (Fin ν) ℂ ↦
        (((G * Gᴴ)⁻¹) (Fin.last m) (Fin.last m)).re)
      (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) ∧
      ∫ G : Matrix (Fin (m + 1)) (Fin ν) ℂ, (((G * Gᴴ)⁻¹) (Fin.last m) (Fin.last m)).re
        ∂(stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) = 1 / (p : ℝ) := by
    let fW : HermMat (m + 1) → ℝ := fun W ↦ (((W : CMat (m + 1))⁻¹) (Fin.last m) (Fin.last m)).re
    have hfW_meas : Measurable fW :=
      Complex.continuous_re.measurable.comp
        ((measurable_cmat_entry (Fin.last m) (Fin.last m)).comp
          ((measurable_cmat_inv (m + 1)).comp continuous_subtypeVal.measurable))
    have hlaw : (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)).map complexGramHerm =
        (complexBartlettMeasure (m + 1) ν).map (complexCholeskyGram (m + 1)) := by
      rw [map_complexGramHerm_stdProperComplexGaussianMatrix hm1,
        map_complexCholeskyGram_bartlett_eq_wishart hm1]
    let _ : ∀ j : Fin (m + 1), IsProbabilityMeasure (complexBartlettDiagMeasure (ν - j.val)) :=
      fun j ↦ isProbabilityMeasure_complexBartlettDiagMeasure
        (Nat.sub_pos_of_lt (lt_of_lt_of_le j.isLt hm1))
    have heval_mp : MeasurePreserving
        (fun q : (Fin (m + 1) → ℝ) × (strictLowerTriangle (m + 1) → ℂ) ↦ q.1 (Fin.last m))
        (complexBartlettMeasure (m + 1) ν) (complexBartlettDiagMeasure (p + 1)) := by
      rw [complexBartlettMeasure_def]
      have hsub : ν - (Fin.last m).val = p + 1 := by simp [ν]; omega
      have hcomp := (MeasureTheory.measurePreserving_eval
        (fun j : Fin (m + 1) ↦ complexBartlettDiagMeasure (ν - j.val)) (Fin.last m)).comp
        (MeasureTheory.measurePreserving_fst
          (μ := Measure.pi fun j : Fin (m + 1) ↦ complexBartlettDiagMeasure (ν - j.val))
          (ν := Measure.pi fun _ : strictLowerTriangle (m + 1) ↦ stdComplexGaussianMeasure))
      rw [hsub] at hcomp
      exact hcomp.congr ((measurable_pi_apply (Fin.last m)).comp measurable_fst)
        (ae_of_all _ fun _ ↦ rfl)
    obtain ⟨hb_int, hb_val⟩ := integrable_and_integral_inv_bartlettDiag_sq hp
    have hb_pull : Integrable
        (fun q : (Fin (m + 1) → ℝ) × (strictLowerTriangle (m + 1) → ℂ) ↦ (q.1 (Fin.last m) ^ 2)⁻¹)
        (complexBartlettMeasure (m + 1) ν) := by
      rw [← heval_mp.map_eq] at hb_int
      exact (integrable_map_measure hb_int.aestronglyMeasurable
        heval_mp.measurable.aemeasurable).mp hb_int
    have hae_b : (fun q ↦ fW (complexCholeskyGram (m + 1) q)) =ᵐ[complexBartlettMeasure (m + 1) ν]
        fun q ↦ (q.1 (Fin.last m) ^ 2)⁻¹ := by
      filter_upwards [ae_posDiag_complexBartlettMeasure hm1] with q hq
      exact re_inv_complexCholeskyGram_last hq
    have hfW_int_wish : Integrable fW
        ((complexBartlettMeasure (m + 1) ν).map (complexCholeskyGram (m + 1))) :=
      (integrable_map_measure hfW_meas.aestronglyMeasurable
        (measurable_complexCholeskyGram (m + 1)).aemeasurable).mpr (hb_pull.congr hae_b.symm)
    have hfW_int_G : Integrable (fW ∘ complexGramHerm)
        (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) := by
      rw [← hlaw] at hfW_int_wish
      exact (integrable_map_measure hfW_meas.aestronglyMeasurable
        (measurable_complexGramHerm (m + 1) (Fin ν)).aemeasurable).mp hfW_int_wish
    refine ⟨hfW_int_G, ?_⟩
    have hval1 : ∫ G, fW (complexGramHerm G)
          ∂(stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) =
        ∫ W, fW W ∂((complexBartlettMeasure (m + 1) ν).map (complexCholeskyGram (m + 1))) := by
      rw [← hlaw]
      exact (integral_map (measurable_complexGramHerm (m + 1) (Fin ν)).aemeasurable
        (hlaw ▸ hfW_int_wish.aestronglyMeasurable)).symm
    change ∫ G, fW (complexGramHerm G) ∂(stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) = _
    rw [hval1, integral_map (measurable_complexCholeskyGram (m + 1)).aemeasurable
        hfW_int_wish.aestronglyMeasurable, integral_congr_ae hae_b]
    refine (?_ : _ = ∫ t, (t ^ 2)⁻¹ ∂(complexBartlettDiagMeasure (p + 1))).trans hb_val
    rw [← heval_mp.map_eq]
    exact (integral_map heval_mp.measurable.aemeasurable
      (heval_mp.map_eq.symm ▸ hb_int.aestronglyMeasurable)).symm
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
  let P : CMat (m + 1) := (1 : CMat (m + 1)).submatrix σ id
  have hPP : P * Pᴴ = 1 := by
    ext a b; simp [P, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff]
  have hmpP := measurePreserving_mul_left_stdProperComplexGaussianMatrix (n := Fin ν) hPP
  have hswap_eq : ∀ G : Matrix (Fin (m + 1)) (Fin ν) ℂ,
      (((P * G * (P * G)ᴴ)⁻¹) (Fin.last m) (Fin.last m)).re = (((G * Gᴴ)⁻¹) i i).re := fun G ↦ by
    have hdetP : IsUnit P.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hd : P.det * (Pᴴ).det = 1 := by rw [← Matrix.det_mul, hPP, Matrix.det_one]
      rw [h0, zero_mul] at hd; exact zero_ne_one hd
    have hdetPh : IsUnit (Pᴴ).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hd : (Pᴴ).det * P.det = 1 := by
        rw [← Matrix.det_mul, mul_eq_one_comm.mp hPP, Matrix.det_one]
      rw [h0, zero_mul] at hd; exact zero_ne_one hd
    let _ : Invertible P := Matrix.invertibleOfIsUnitDet P hdetP
    let _ : Invertible Pᴴ := Matrix.invertibleOfIsUnitDet Pᴴ hdetPh
    have hprod_eq : P * G * (P * G)ᴴ = P * (G * Gᴴ) * Pᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hconj : (P * G * (P * G)ᴴ)⁻¹ = P * (G * Gᴴ)⁻¹ * Pᴴ := by
      rw [hprod_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        inv_eq_right_inv hPP, inv_eq_left_inv hPP, Matrix.mul_assoc]
    rw [hconj, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [P, σ, Matrix.one_apply]
      · intro b _ hbi
        have hne : σ (Fin.last m) ≠ b := by simpa [σ, Equiv.swap_apply_right] using Ne.symm hbi
        simp [P, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro a _ hai
      have hne : σ (Fin.last m) ≠ a := by simpa [σ, Equiv.swap_apply_right] using Ne.symm hai
      simp [P, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hint_comp : Integrable (fun G : Matrix (Fin (m + 1)) (Fin ν) ℂ ↦
      (((P * G * (P * G)ᴴ)⁻¹) (Fin.last m) (Fin.last m)).re)
      (stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν)) := by
    have h1 := hlast.1; rw [← hmpP.map_eq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hmpP.measurable.aemeasurable).mp h1
  refine ⟨hint_comp.congr (ae_of_all _ hswap_eq), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ hswap_eq)]
  refine (?_ : _ = ∫ G, (((G * Gᴴ)⁻¹) (Fin.last m) (Fin.last m)).re
      ∂(stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin ν))).trans hlast.2
  conv_rhs => rw [← hmpP.map_eq]
  exact (integral_map hmpP.measurable.aemeasurable
    (hmpP.map_eq.symm ▸ hlast.1.aestronglyMeasurable)).symm

open scoped Matrix.Norms.Frobenius in
/-- For all `k : ℕ` and `p ≥ 1`, `‖G.pinv‖_F ^ 2` is integrable under
`stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))`. -/
theorem integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix {k p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℂ ↦ ‖G.pinv‖ ^ 2)
      (stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) := by
  cases k with
  | zero =>
    have h0 : ∀ G : Matrix (Fin 0) (Fin (0 + p)) ℂ, ‖G.pinv‖ ^ 2 = 0 := fun G ↦ by
      simp [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [h0]; exact integrable_zero _ _ _
  | succ m =>
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_and_integral_re_inv_gram_diag hp i).1).congr ?_
    filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix (by omega)] with G hG
    rw [frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose hG, Matrix.trace, Complex.re_sum]; rfl

open scoped Matrix.Norms.Frobenius in
/-- **Exact complex Gaussian pseudoinverse Frobenius second moment**: for all `k : ℕ` and `p ≥ 1`,
`𝔼[‖G.pinv‖_F ^ 2] = k / p` under `stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))`. -/
theorem integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix {k p : ℕ} (hp : 1 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℂ, ‖G.pinv‖ ^ 2
      ∂(stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) = (k : ℝ) / (p : ℝ) := by
  cases k with
  | zero =>
    have h0 : ∀ G : Matrix (Fin 0) (Fin (0 + p)) ℂ, ‖G.pinv‖ ^ 2 = 0 := fun G ↦ by
      simp [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [h0]
  | succ m =>
    let μ := stdProperComplexGaussianMatrix (Fin (m + 1)) (Fin (m + 1 + p))
    have hae : (fun G : Matrix (Fin (m + 1)) (Fin (m + 1 + p)) ℂ ↦ ‖G.pinv‖ ^ 2) =ᵐ[μ]
        fun G ↦ ∑ i : Fin (m + 1), (((G * Gᴴ)⁻¹) i i).re := by
      filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix (by omega)]
        with G hG
      rw [frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose hG, Matrix.trace, Complex.re_sum]; rfl
    rw [integral_congr_ae hae,
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_and_integral_re_inv_gram_diag hp i).1]
    simp_rw [(integrable_and_integral_re_inv_gram_diag hp _).2]; simp [div_eq_mul_inv]

open scoped Matrix.Norms.Frobenius in
/-- Unified-form Frobenius pseudoinverse bound for `p ≥ 2`:
`𝔼[‖G.pinv‖_F ^ 2] = k / p ≤ k / (p - 1)`. -/
theorem integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_le {k p : ℕ} (hp : 2 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℂ, ‖G.pinv‖ ^ 2
      ∂(stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) ≤ (k : ℝ) / ((p : ℝ) - 1) := by
  rw [integral_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix (by omega)]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by linarith) (by linarith)

open scoped Matrix.Norms.L2Operator in
/-- For `k ≥ 1` and `p ≥ 1`, `‖G.pinv‖₂ ^ 2` is integrable under
`stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))`. -/
theorem integrable_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℂ ↦ ‖G.pinv‖ ^ 2)
      (stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) := by
  have hwish := integrable_inv_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure hk hp
  rw [← map_complexGramHerm_stdProperComplexGaussianMatrix (Nat.le_add_right k p)] at hwish
  refine ((integrable_map_measure hwish.aestronglyMeasurable
    (measurable_complexGramHerm k (Fin (k + p))).aemeasurable).mp hwish).congr ?_
  filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix (Nat.le_add_right k p)]
    with G hG
  exact (l2_opNorm_pinv_sq_of_posDef_mul_conjTranspose hk hG).symm

open scoped Matrix.Norms.L2Operator in
/-- **Expected squared pseudoinverse operator-norm bound (`p ≥ 1`)**: for `k ≥ 1` and `p ≥ 1`,
`𝔼[‖G.pinv‖₂ ^ 2] ≤ e ^ 2 * (k + p) / (p * (p + 1))` under `stdProperComplexGaussianMatrix`. -/
theorem integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℂ, ‖G.pinv‖ ^ 2
      ∂(stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) ≤
      (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) * ((p : ℝ) + 1)) := by
  let μ := stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))
  have hae : (fun G : Matrix (Fin k) (Fin (k + p)) ℂ ↦ ‖G.pinv‖ ^ 2) =ᵐ[μ]
      fun G ↦ (complexWishartMinEigenvalue (complexGramHerm G))⁻¹ := by
    filter_upwards
      [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix (Nat.le_add_right k p)]
      with G hG
    exact l2_opNorm_pinv_sq_of_posDef_mul_conjTranspose hk hG
  have hwish_int :=
    integrable_inv_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure hk hp
  have hmap_eq := map_complexGramHerm_stdProperComplexGaussianMatrix (k := k) (ν := k + p)
    (Nat.le_add_right k p)
  have hval : ∫ G : Matrix (Fin k) (Fin (k + p)) ℂ,
        (complexWishartMinEigenvalue (complexGramHerm G))⁻¹ ∂μ =
      ∫ W : HermMat k, (complexWishartMinEigenvalue W)⁻¹
        ∂(nonsingularComplexWishartMeasure (k + p)) := by
    change ∫ G, _ ∂(stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) = _
    rw [← hmap_eq]
    exact (integral_map (measurable_complexGramHerm k (Fin (k + p))).aemeasurable
      (hmap_eq.symm ▸ hwish_int.aestronglyMeasurable)).symm
  rw [integral_congr_ae hae, hval]
  exact integral_inv_complexWishartMinEigenvalue_le hk hp

open scoped Matrix.Norms.L2Operator in
/-- **Expected squared pseudoinverse operator-norm bound (`p ≥ 2`, `p ^ 2 - 1` denominator)**:
for `k ≥ 1` and `p ≥ 2`, `𝔼[‖G.pinv‖₂ ^ 2] ≤ e ^ 2 * (k + p) / (p ^ 2 - 1)`. -/
theorem integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le_sq_sub_one {k p : ℕ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℂ, ‖G.pinv‖ ^ 2
      ∂(stdProperComplexGaussianMatrix (Fin k) (Fin (k + p))) ≤
      (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine (integral_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_le hk (by omega)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)

/-! ### 4. Low-dimensional benchmarks and sharpness of `p ≥ 1` -/

open scoped Matrix.Norms.Frobenius in
private def frobNormSqFinOne (M : Matrix (Fin 1) (Fin 1) ℂ) : ℝ := ‖M‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- **Sharpness of `p ≥ 1` (Frobenius norm)**: in the square case `k = 1`, `p = 0`,
`‖G.pinv‖_F ^ 2` is not integrable under `stdProperComplexGaussianMatrix (Fin 1) (Fin 1)`. -/
theorem not_integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_finOne :
    ¬ Integrable (fun G : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖G.pinv‖ ^ 2)
        (stdProperComplexGaussianMatrix (Fin 1) (Fin 1)) := by
  intro hint
  have heval : MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.normSq (G 0 0))
      (stdProperComplexGaussianMatrix (Fin 1) (Fin 1)) (gammaMeasure 1 1) := by
    have h0 := measurePreserving_uncurry_stdProperComplexGaussianMatrix (Fin 1) (Fin 1)
    rw [properComplexGaussianMeasure_zero_one_eq_pi] at h0
    have h1 := MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 × Fin 1 ↦ stdComplexGaussianMeasure) (0, 0)
    have h2 : MeasurePreserving Complex.normSq stdComplexGaussianMeasure (gammaMeasure 1 1) :=
      ⟨Complex.continuous_normSq.measurable, map_normSq_stdComplexGaussianMeasure⟩
    exact (h2.comp (h1.comp h0)).congr
      (Complex.continuous_normSq.measurable.comp (measurable_cmat_entry 0 0))
      (ae_of_all _ fun _ ↦ rfl)
  have hae : ∀ᵐ G : Matrix (Fin 1) (Fin 1) ℂ ∂(stdProperComplexGaussianMatrix (Fin 1) (Fin 1)),
      ‖G.pinv‖ ^ 2 = (Complex.normSq (G 0 0)) ^ (-1 : ℝ) := by
    filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix le_rfl] with G hG
    rw [frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose hG]
    have hGG : G * Gᴴ = Matrix.of fun _ _ ↦ (Complex.normSq (G 0 0) : ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Complex.mul_conj]
    have hinv : (G * Gᴴ)⁻¹ 0 0 = (((Complex.normSq (G 0 0))⁻¹ : ℝ) : ℂ) := by
      rw [hGG, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
      simp [Ring.inverse_eq_inv']
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, hinv, Complex.ofReal_re,
      Real.rpow_neg_one]
  have hgamma : Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ)) (gammaMeasure 1 1) := by
    rw [← heval.map_eq]
    exact (integrable_map_measure
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-1 : ℝ)).aestronglyMeasurable
      heval.measurable.aemeasurable).mpr (hint.congr hae)
  linarith [(integrable_rpow_gammaMeasure_iff one_pos one_pos (-1)).mp hgamma]

open scoped Matrix.Norms.L2Operator in
/-- **Sharpness of `p ≥ 1` (Euclidean operator norm)**: in the square case `k = 1`, `p = 0`,
`‖G.pinv‖₂ ^ 2` is not integrable under `stdProperComplexGaussianMatrix (Fin 1) (Fin 1)`. -/
theorem not_integrable_l2OpNorm_pinv_sq_stdProperComplexGaussianMatrix_finOne :
    ¬ Integrable (fun G : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖G.pinv‖ ^ 2)
        (stdProperComplexGaussianMatrix (Fin 1) (Fin 1)) := by
  intro hint
  have hae : ∀ᵐ G : Matrix (Fin 1) (Fin 1) ℂ ∂(stdProperComplexGaussianMatrix (Fin 1) (Fin 1)),
      ‖G.pinv‖ ^ 2 = frobNormSqFinOne G.pinv := by
    filter_upwards [ae_posDef_mul_conjTranspose_stdProperComplexGaussianMatrix le_rfl] with G hG
    rw [l2_opNorm_pinv_sq_of_posDef_mul_conjTranspose le_rfl hG,
      show frobNormSqFinOne G.pinv = (((G * Gᴴ)⁻¹).trace).re from
        frobenius_norm_pinv_sq_of_posDef_mul_conjTranspose hG,
      complexWishartMinEigenvalue_finOne, coe_complexGramHerm]
    have hGG : G * Gᴴ = Matrix.of fun _ _ ↦ (Complex.normSq (G 0 0) : ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Complex.mul_conj]
    have hinv : (G * Gᴴ)⁻¹ 0 0 = (((Complex.normSq (G 0 0))⁻¹ : ℝ) : ℂ) := by
      rw [hGG, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
      simp [Ring.inverse_eq_inv']
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, hinv, hGG, Matrix.of_apply,
      Complex.ofReal_re, Complex.ofReal_re]
  exact not_integrable_frobenius_norm_pinv_sq_stdProperComplexGaussianMatrix_finOne (hint.congr hae)

end ProbabilityTheory
