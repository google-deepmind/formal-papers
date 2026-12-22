module

public import PaperLib.LinearAlgebra.CliffordAlgebra.ComplexInteger
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Integral Dirac Spinor Representations of Complexified Clifford Algebras

For every `k : ℕ`, we construct an explicit `GaussianInt`-integral matrix realization of the
complexified Euclidean Clifford algebra `CliffordAlgebra ((diracQuadForm k).baseChange ℂ)` on
`Fin (2 * k) → ℝ` with negative-definite form `diracQuadForm k x = -∑ j, x j ^ 2`, under
standard Lean axioms:

1. **Inductive Dirac gamma matrices**: `diracGamma k : Fin (2 * k) → Matrix (Fin (2 ^ k))
   (Fin (2 ^ k)) ℂ`, built by iterated Kronecker products from the `2 × 2` Pauli blocks
   `pauliSigma1`, `pauliSigma2`, and `pauliGamma`, satisfying `(diracGamma k j) ^ 2 = -1`,
   anticommutation for `j ≠ l`, skew-Hermitian symmetry `(diracGamma k j)ᴴ = -diracGamma k j`,
   and `GaussianInt` entry integrality (`diracGamma_mem_range_gaussianInt`).
2. **Dirac matrix and spinor algebra isomorphisms**:
   * `diracMatrixAlgEquiv k : CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ]
     Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ`,
   * `diracSpinorEquiv k : CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ]
     Module.End ℂ (Fin (2 ^ k) → ℂ)`,
   * `diracEuclideanSpinorEquiv k : CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ]
     Module.End ℂ (EuclideanSpace ℂ (Fin (2 ^ k)))`.
3. **Integrality and Hermitian compatibility**: `diracMatrixAlgEquiv_mem_range_gaussianInt`
   shows that `diracMatrixAlgEquiv k` carries `complexIntSubring` into matrices with
   `GaussianInt` entries, while `diracMatrixAlgEquiv_conjStar`,
   `dotProduct_star_diracSpinorEquiv`, `inner_diracSpinorEquiv_left`, and
   `inner_diracEuclideanSpinorEquiv_left` intertwine `conjStar` with conjugate transpose and the
   standard Euclidean Hermitian inner product.

## Main declarations

* `CliffordAlgebra.diracQuadForm`, `CliffordAlgebra.diracQuadForm_apply`,
  `CliffordAlgebra.diracQuadForm_basis`, `CliffordAlgebra.diracQuadForm_isOrtho`
* `CliffordAlgebra.pauliSigma1`, `CliffordAlgebra.pauliSigma2`, `CliffordAlgebra.pauliGamma`
* `CliffordAlgebra.diracGamma`, `CliffordAlgebra.diracGamma_sq`,
  `CliffordAlgebra.diracGamma_mul_anticomm`, `CliffordAlgebra.diracGamma_conjTranspose`,
  `CliffordAlgebra.diracGamma_mem_range_gaussianInt`
* `CliffordAlgebra.diracMatrixAlgEquiv`, `CliffordAlgebra.diracMatrixAlgEquiv_ι_single`,
  `CliffordAlgebra.diracSpinorEquiv`, `CliffordAlgebra.diracSpinorEquiv_apply`,
  `CliffordAlgebra.diracEuclideanSpinorEquiv`
* `CliffordAlgebra.diracMatrixAlgEquiv_mem_range_gaussianInt`,
  `CliffordAlgebra.diracMatrixAlgEquiv_conjStar`,
  `CliffordAlgebra.dotProduct_star_diracSpinorEquiv`,
  `CliffordAlgebra.inner_diracSpinorEquiv_left`,
  `CliffordAlgebra.inner_diracEuclideanSpinorEquiv_left`

## References

* Ivona Grzegorczyk, Ricardo Suarez, *Clifford Multiplication on Spinor Abelian Varieties*,
  arXiv:2504.04328 (2025) (source licensed under CC BY 4.0).
-/

public section
open scoped ComplexConjugate InnerProductSpace Kronecker Matrix TensorProduct
namespace CliffordAlgebra
section DiracSpinor

/-- The negative-definite Euclidean quadratic form `-∑ j, x_j^2` on `Fin (2 * k) → ℝ`. -/
@[expose] noncomputable def diracQuadForm (k : ℕ) : QuadraticForm ℝ (Fin (2 * k) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (2 * k) ↦ (-1 : ℝ))

/-- Evaluation of `diracQuadForm k` on a coordinate vector. -/
@[simp] theorem diracQuadForm_apply (k : ℕ) (x : Fin (2 * k) → ℝ) :
    diracQuadForm k x = -∑ j, x j ^ 2 := by
  simp [diracQuadForm, QuadraticMap.weightedSumSquares_apply, sq, Finset.sum_neg_distrib]

/-- Every standard basis vector has value `-1` under `diracQuadForm k`. -/
theorem diracQuadForm_basis (k : ℕ) (j : Fin (2 * k)) :
    diracQuadForm k (Pi.basisFun ℝ (Fin (2 * k)) j) = -1 := by
  rw [diracQuadForm_apply, Pi.basisFun_apply]; simp [Pi.single_apply]

/-- The standard basis `Pi.basisFun ℝ (Fin (2 * k))` is orthogonal for `diracQuadForm k`. -/
theorem diracQuadForm_isOrtho (k : ℕ) :
    (QuadraticMap.associated (diracQuadForm k)).IsOrthoᵢ (Pi.basisFun ℝ (Fin (2 * k))) := by
  intro i j hij; rw [Function.onFun, QuadraticMap.associated_apply]
  change ⅟2 • (diracQuadForm k (Pi.basisFun ℝ (Fin (2 * k)) i + Pi.basisFun ℝ (Fin (2 * k)) j) -
    diracQuadForm k (Pi.basisFun ℝ (Fin (2 * k)) i) -
    diracQuadForm k (Pi.basisFun ℝ (Fin (2 * k)) j)) = 0
  have hzero (l : Fin (2 * k)) :
      (Pi.basisFun ℝ (Fin (2 * k)) i l + Pi.basisFun ℝ (Fin (2 * k)) j l) ^ 2 =
        (Pi.basisFun ℝ (Fin (2 * k)) i l) ^ 2 + (Pi.basisFun ℝ (Fin (2 * k)) j l) ^ 2 := by
    by_cases hli : l = i
    · subst hli; simp [hij.symm]
    · simp [hli]
  simp only [diracQuadForm_apply, Pi.add_apply]
  rw [show -(∑ x, (Pi.basisFun ℝ (Fin (2 * k)) i x + Pi.basisFun ℝ (Fin (2 * k)) j x) ^ 2) -
      -(∑ x, Pi.basisFun ℝ (Fin (2 * k)) i x ^ 2) -
      -(∑ x, Pi.basisFun ℝ (Fin (2 * k)) j x ^ 2) = 0 from by
    simp_rw [hzero, Finset.sum_add_distrib]; ring, smul_zero]

/-- The `2 × 2` Pauli block `σ₁ = diag(i, -i)`. -/
@[expose] noncomputable def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => Complex.I | 1, 1 => -Complex.I | _, _ => 0

/-- The `2 × 2` Pauli block `σ₂ = [[0, -1], [1, 0]]`. -/
@[expose] def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0

/-- The `2 × 2` chirality grading block `γ = [[0, 1], [1, 0]]`. -/
@[expose] def pauliGamma : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

private lemma pauli_rels :
    pauliSigma1 * pauliSigma1 = -1 ∧ pauliSigma2 * pauliSigma2 = -1 ∧ pauliGamma * pauliGamma = 1 ∧
      pauliSigma1 * pauliSigma2 = -(pauliSigma2 * pauliSigma1) ∧
      pauliGamma * pauliSigma1 = -(pauliSigma1 * pauliGamma) ∧
      pauliGamma * pauliSigma2 = -(pauliSigma2 * pauliGamma) ∧
      pauliSigma1ᴴ = -pauliSigma1 ∧ pauliSigma2ᴴ = -pauliSigma2 ∧ pauliGammaᴴ = pauliGamma ∧
      pauliGamma = Complex.I • (pauliSigma1 * pauliSigma2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSigma1, pauliSigma2, pauliGamma, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_mem_range_gaussianInt :
    (∀ i j, ∃ g : GaussianInt, pauliSigma1 i j = g) ∧
    (∀ i j, ∃ g : GaussianInt, pauliSigma2 i j = g) ∧
    (∀ i j, ∃ g : GaussianInt, pauliGamma i j = g) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases i <;> fin_cases j
  · exact ⟨⟨0, 1⟩, by simp [pauliSigma1, GaussianInt.toComplex_def]⟩
  · exact ⟨0, by simp [pauliSigma1]⟩
  · exact ⟨0, by simp [pauliSigma1]⟩
  · exact ⟨⟨0, -1⟩, by simp [pauliSigma1, GaussianInt.toComplex_def]⟩
  · exact ⟨0, by simp [pauliSigma2]⟩
  · exact ⟨-1, by simp [pauliSigma2]⟩
  · exact ⟨1, by simp [pauliSigma2]⟩
  · exact ⟨0, by simp [pauliSigma2]⟩
  · exact ⟨0, by simp [pauliGamma]⟩
  · exact ⟨1, by simp [pauliGamma]⟩
  · exact ⟨1, by simp [pauliGamma]⟩
  · exact ⟨0, by simp [pauliGamma]⟩

private noncomputable def kronStepAlgEquiv (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ⊗[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.kroneckerFinAlgEquiv (2 ^ k) 2 ℂ

private noncomputable def kronStep {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  kronStepAlgEquiv k (A ⊗ₜ[ℂ] B)

private lemma kronStep_apply {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin (2 ^ (k + 1))) : kronStep A B r c =
      A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
        B (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 :=
  congrArg (fun M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ ↦ M r c)
    (Matrix.kroneckerFinAlgEquiv_tmul (2 ^ k) 2 ℂ A B)

private lemma kronStep_mul {k : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) : kronStep A₁ B₁ * kronStep A₂ B₂ =
      kronStep (A₁ * A₂) (B₁ * B₂) := by
  rw [kronStep, kronStep, kronStep, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma kronStep_one_one (k : ℕ) : kronStep (k := k) 1 1 = 1 := by
  rw [kronStep, ← Algebra.TensorProduct.one_def, map_one]

private lemma kronStep_neg_left {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : kronStep (-A) B = -kronStep A B := by
  rw [kronStep, kronStep, TensorProduct.neg_tmul, map_neg]

private lemma kronStep_neg_right {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : kronStep A (-B) = -kronStep A B := by
  rw [kronStep, kronStep, TensorProduct.tmul_neg, map_neg]

private lemma kronStep_conjTranspose {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : (kronStep A B)ᴴ = kronStep Aᴴ Bᴴ := by
  ext r c; rw [Matrix.conjTranspose_apply, kronStep_apply, kronStep_apply, star_mul']; rfl

private lemma kronStep_mem_range_gaussianInt {k : ℕ}
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i j, ∃ g : GaussianInt, A i j = g) (hB : ∀ i j, ∃ g : GaussianInt, B i j = g)
    (r c : Fin (2 ^ (k + 1))) : ∃ g : GaussianInt, kronStep A B r c = g := by
  rw [kronStep_apply]; obtain ⟨g₁, hg₁⟩ := hA (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
  obtain ⟨g₂, hg₂⟩ := hB (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2
  exact ⟨g₁ * g₂, by rw [hg₁, hg₂, GaussianInt.toComplex_mul]⟩

/-- Inductive `GaussianInt`-integral Dirac matrices `diracGamma k` in dimension `2 * k` of size
`2 ^ k × 2 ^ k`, built from `pauliSigma1`, `pauliSigma2`, and `pauliGamma`. -/
noncomputable def diracGamma :
    (k : ℕ) → Fin (2 * k) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  | 0 => Fin.elim0
  | k + 1 => fun j ↦ if h : (j : ℕ) < 2 * k then kronStep (diracGamma k ⟨j, h⟩) pauliGamma
    else if (j : ℕ) = 2 * k then kronStep 1 pauliSigma1 else kronStep 1 pauliSigma2

/-- Every Dirac gamma matrix squares to `-1`. -/
@[simp] theorem diracGamma_sq (k : ℕ) (j : Fin (2 * k)) :
    diracGamma k j * diracGamma k j = -1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp only [diracGamma]; split_ifs with h1 _
    · rw [kronStep_mul, ih ⟨j, h1⟩, pauli_rels.2.2.1, kronStep_neg_left, kronStep_one_one]
    · rw [kronStep_mul, one_mul, pauli_rels.1, kronStep_neg_right, kronStep_one_one]
    · rw [kronStep_mul, one_mul, pauli_rels.2.1, kronStep_neg_right, kronStep_one_one]

/-- Distinct Dirac gamma matrices anticommute: `Γ_j Γ_l = - Γ_l Γ_j` for `j ≠ l`. -/
theorem diracGamma_mul_anticomm (k : ℕ) {j l : Fin (2 * k)} (hjl : j ≠ l) :
    diracGamma k j * diracGamma k l = -(diracGamma k l * diracGamma k j) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp only [diracGamma]
    have hjlt : (j : ℕ) < 2 * k + 2 := j.isLt; have hllt : (l : ℕ) < 2 * k + 2 := l.isLt
    have hjne : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hjl (Fin.ext h)
    split_ifs with hj1 hl1 hl2 hj2 hl1' hl2' hl1'' hl2''
    · rw [kronStep_mul, kronStep_mul, ih (Fin.ne_of_val_ne hjne), pauli_rels.2.2.1,
        kronStep_neg_left]
    · rw [kronStep_mul, kronStep_mul, mul_one, one_mul, pauli_rels.2.2.2.2.1, kronStep_neg_right]
    · rw [kronStep_mul, kronStep_mul, mul_one, one_mul, pauli_rels.2.2.2.2.2.1, kronStep_neg_right]
    · rw [kronStep_mul, kronStep_mul, one_mul, mul_one,
        neg_eq_iff_eq_neg.mp pauli_rels.2.2.2.2.1.symm, kronStep_neg_right]
    · exact absurd (hj2.trans hl2'.symm) hjne
    · rw [kronStep_mul, kronStep_mul, one_mul, pauli_rels.2.2.2.1, kronStep_neg_right]
    · rw [kronStep_mul, kronStep_mul, one_mul, mul_one,
        neg_eq_iff_eq_neg.mp pauli_rels.2.2.2.2.2.1.symm, kronStep_neg_right]
    · rw [kronStep_mul, kronStep_mul, one_mul,
        neg_eq_iff_eq_neg.mp pauli_rels.2.2.2.1.symm, kronStep_neg_right]
    · exfalso; omega

/-- Every Dirac gamma matrix is skew-Hermitian: `(diracGamma k j)ᴴ = -diracGamma k j`. -/
@[simp] theorem diracGamma_conjTranspose (k : ℕ) (j : Fin (2 * k)) :
    (diracGamma k j)ᴴ = -diracGamma k j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp only [diracGamma]; split_ifs with h1 _
    · rw [kronStep_conjTranspose, ih ⟨j, h1⟩, pauli_rels.2.2.2.2.2.2.2.2.1, kronStep_neg_left]
    · rw [kronStep_conjTranspose, Matrix.conjTranspose_one, pauli_rels.2.2.2.2.2.2.1,
        kronStep_neg_right]
    · rw [kronStep_conjTranspose, Matrix.conjTranspose_one, pauli_rels.2.2.2.2.2.2.2.1,
        kronStep_neg_right]

/-- Every entry of `diracGamma k j` is a Gaussian integer. -/
theorem diracGamma_mem_range_gaussianInt (k : ℕ) (j : Fin (2 * k)) (r c : Fin (2 ^ k)) :
    ∃ g : GaussianInt, diracGamma k j r c = g := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hone : ∀ a b : Fin (2 ^ k),
        ∃ g : GaussianInt, (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) a b = g := fun a b ↦
      ⟨if a = b then 1 else 0, by by_cases h : a = b <;>
        simp [Matrix.one_apply, h, GaussianInt.toComplex_one, GaussianInt.toComplex_zero]⟩
    dsimp only [diracGamma]; split_ifs with h1 _
    · exact kronStep_mem_range_gaussianInt (ih ⟨j, h1⟩) pauli_mem_range_gaussianInt.2.2 r c
    · exact kronStep_mem_range_gaussianInt hone pauli_mem_range_gaussianInt.1 r c
    · exact kronStep_mem_range_gaussianInt hone pauli_mem_range_gaussianInt.2.1 r c

private lemma tmul_eq_sum_piBasisFun (k : ℕ) (z : ℂ) (v : Fin (2 * k) → ℝ) :
    z ⊗ₜ[ℝ] v = ∑ j, (z * (v j : ℂ)) • (1 ⊗ₜ[ℝ] Pi.basisFun ℝ (Fin (2 * k)) j) := by
  conv_lhs => rw [show v = ∑ j, v j • Pi.basisFun ℝ (Fin (2 * k)) j from by
    simpa using ((Pi.basisFun ℝ (Fin (2 * k))).sum_repr v).symm, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc z ⊗ₜ[ℝ] (v j • Pi.basisFun ℝ (Fin (2 * k)) j)
      = ((v j : ℝ) • z) ⊗ₜ[ℝ] Pi.basisFun ℝ (Fin (2 * k)) j := (TensorProduct.smul_tmul _ _ _).symm
    _ = ((z * (v j : ℂ)) • (1 : ℂ)) ⊗ₜ[ℝ] Pi.basisFun ℝ (Fin (2 * k)) j := by
        rw [Complex.real_smul, mul_comm (v j : ℂ) z, smul_eq_mul, mul_one]
    _ = _ := TensorProduct.smul_tmul' _ _ _

private noncomputable def diracVectorMap (k : ℕ) :
    (Fin (2 * k) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ where
  toFun v := ∑ j, (v j : ℂ) • diracGamma k j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul,
    RingHom.id_apply, Complex.coe_smul, ← Finset.smul_sum]

private lemma diracVectorMap_liftBaseChange_sq (k : ℕ) (w : ℂ ⊗[ℝ] (Fin (2 * k) → ℝ)) :
    (diracVectorMap k).liftBaseChange ℂ w * (diracVectorMap k).liftBaseChange ℂ w =
      algebraMap ℂ _ ((diracQuadForm k).baseChange ℂ w) := by
  let c : Fin (2 * k) → ℂ := fun j ↦ ((Pi.basisFun ℝ (Fin (2 * k))).baseChange ℂ).repr w j
  have hw : w = ∑ j, c j • (1 ⊗ₜ[ℝ] Pi.basisFun ℝ (Fin (2 * k)) j) := by
    conv_lhs => rw [← ((Pi.basisFun ℝ (Fin (2 * k))).baseChange ℂ).sum_repr w]
    simp_rw [Module.Basis.baseChange_apply]; rfl
  have hfw : (diracVectorMap k).liftBaseChange ℂ w = ∑ j, c j • diracGamma k j := by
    rw [hw, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [diracVectorMap, Pi.basisFun_apply]
  have hsum_sq : (∑ j, c j • diracGamma k j) * (∑ j, c j • diracGamma k j) =
      (-(∑ j, c j * c j)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
    have h2 : (2 : ℂ) • ((∑ j, c j • diracGamma k j) * (∑ j, c j • diracGamma k j)) =
        (2 : ℂ) • ((-(∑ j, c j * c j)) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) := by
      have hswap : (∑ j, c j • diracGamma k j) * (∑ l, c l • diracGamma k l) +
          (∑ l, c l • diracGamma k l) * (∑ j, c j • diracGamma k j) = ∑ j, ∑ l, (c j * c l) •
            (diracGamma k j * diracGamma k l + diracGamma k l * diracGamma k j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_add,
          Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (c l)]
      have hdiag (j : Fin (2 * k)) : ∑ l : Fin (2 * k), (c j * c l) •
          (diracGamma k j * diracGamma k l + diracGamma k l * diracGamma k j) =
          (c j * c j) • ((-2 : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) := by
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by
          rw [diracGamma_mul_anticomm k hlj.symm, neg_add_cancel, smul_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj), diracGamma_sq]
        congr 1; ext a b; by_cases h : a = b <;> simp [h]; ring
      rw [two_smul, hswap]; simp_rw [hdiag]; rw [← Finset.sum_smul]; ext a b; by_cases h : a = b
      · simp only [h, neg_smul, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, mul_neg, neg_inj]; ring
      · simp [h]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hQw : (diracQuadForm k).baseChange ℂ w = -(∑ j, c j * c j) := by
    let e := QuadraticForm.baseChangeWeightedSumSquares (A := ℂ) (fun _ : Fin (2 * k) ↦ (-1 : ℝ))
    have htmul (j : Fin (2 * k)) : e (1 ⊗ₜ[ℝ] Pi.basisFun ℝ (Fin (2 * k)) j) =
        Pi.basisFun ℂ (Fin (2 * k)) j := by
      dsimp only [e]; rw [QuadraticForm.baseChangeWeightedSumSquares_apply,
        TensorProduct.piScalarRightHom_tmul]; ext l; simp [Pi.basisFun_apply, Pi.single_apply]
    have he2 (l : Fin (2 * k)) : e w l = c l := by
      rw [hw, map_sum, Finset.sum_apply]; simp_rw [map_smul, htmul]
      simp [Pi.basisFun_apply, Pi.single_apply]
    rw [show (diracQuadForm k).baseChange ℂ w = (QuadraticMap.weightedSumSquares ℂ
      (fun _ : Fin (2 * k) ↦ (-1 : ℂ))) (e w) from by
        simpa [diracQuadForm] using (e.map_app w).symm, QuadraticMap.weightedSumSquares_apply]
    simp_rw [he2, smul_eq_mul, neg_one_mul, Finset.sum_neg_distrib]
  rw [hfw, hsum_sq, hQw, Algebra.algebraMap_eq_smul_one]

private lemma pauli_adjoin_eq_top :
    Algebra.adjoin ℂ ({pauliSigma1, pauliSigma2} : Set (Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
  let S := Algebra.adjoin ℂ ({pauliSigma1, pauliSigma2} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  have hs1 : pauliSigma1 ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hs2 : pauliSigma2 ∈ S :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hgam : pauliGamma ∈ S := pauli_rels.2.2.2.2.2.2.2.2.2 ▸ S.smul_mem (mul_mem hs1 hs2) _
  have hsingle (a b : Fin 2) : Matrix.single a b (1 : ℂ) ∈ S := by
    fin_cases a <;> fin_cases b
    · exact (show Matrix.single (0 : Fin 2) 0 (1 : ℂ) = (2⁻¹ : ℂ) • (1 - Complex.I • pauliSigma1)
        from by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma1]; norm_num) ▸
        S.smul_mem (sub_mem (one_mem S) (S.smul_mem hs1 _)) _
    · exact (show Matrix.single (0 : Fin 2) 1 (1 : ℂ) = (2⁻¹ : ℂ) • (pauliGamma - pauliSigma2)
        from by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliGamma, pauliSigma2]; norm_num) ▸
        S.smul_mem (sub_mem hgam hs2) _
    · exact (show Matrix.single (1 : Fin 2) 0 (1 : ℂ) = (2⁻¹ : ℂ) • (pauliGamma + pauliSigma2)
        from by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliGamma, pauliSigma2]; norm_num) ▸
        S.smul_mem (add_mem hgam hs2) _
    · exact (show Matrix.single (1 : Fin 2) 1 (1 : ℂ) = (2⁻¹ : ℂ) • (1 + Complex.I • pauliSigma1)
        from by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma1]; norm_num) ▸
        S.smul_mem (add_mem (one_mem S) (S.smul_mem hs1 _)) _
  rw [eq_top_iff]; intro M _; rw [Matrix.matrix_eq_sum_single M]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ by
    rw [show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) by simp]
    exact S.smul_mem (hsingle a b) _

private noncomputable def diracMatrixAlgHom (k : ℕ) :
    CliffordAlgebra ((diracQuadForm k).baseChange ℂ) →ₐ[ℂ] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  CliffordAlgebra.lift ((diracQuadForm k).baseChange ℂ)
    ⟨(diracVectorMap k).liftBaseChange ℂ, diracVectorMap_liftBaseChange_sq k⟩

private lemma diracMatrixAlgHom_ι_single (k : ℕ) (j : Fin (2 * k)) :
    diracMatrixAlgHom k (ι ((diracQuadForm k).baseChange ℂ) (1 ⊗ₜ Pi.basisFun ℝ (Fin (2 * k)) j)) =
      diracGamma k j := by
  rw [diracMatrixAlgHom, CliffordAlgebra.lift_ι_apply]; simp [diracVectorMap, Pi.basisFun_apply]

private lemma diracMatrixAlgHom_bijective (k : ℕ) : Function.Bijective (diracMatrixAlgHom k) := by
  have hsurj : ∀ m, Function.Surjective (diracMatrixAlgHom m) := by
    intro m; rw [← AlgHom.range_eq_top]; induction m with
    | zero => rw [eq_top_iff]; intro M _; exact (show M = algebraMap ℂ _ (M 0 0) from by
        ext i j; fin_cases i; fin_cases j; simp [Algebra.algebraMap_eq_smul_one]) ▸
        ⟨algebraMap ℂ _ (M 0 0), AlgHom.commutes _ _⟩
    | succ k ih =>
      let R := (diracMatrixAlgHom (k + 1)).range
      have hgam_mem (j : Fin (2 * (k + 1))) : diracGamma (k + 1) j ∈ R :=
        ⟨ι ((diracQuadForm (k + 1)).baseChange ℂ) (1 ⊗ₜ Pi.basisFun ℝ (Fin (2 * (k + 1))) j),
          diracMatrixAlgHom_ι_single (k + 1) j⟩
      let iR : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
        (kronStepAlgEquiv k).toAlgHom.comp Algebra.TensorProduct.includeRight
      have hright_mem (B : Matrix (Fin 2) (Fin 2) ℂ) : kronStep (k := k) 1 B ∈ R := by
        change iR B ∈ R
        have hle : Algebra.adjoin ℂ ({pauliSigma1, pauliSigma2} : Set _) ≤ R.comap iR :=
          Algebra.adjoin_le_iff.mpr fun B hB ↦ by
            rcases hB with rfl | rfl
            · exact show kronStep (k := k) 1 pauliSigma1 ∈ R by
                simpa [diracGamma] using hgam_mem ⟨2 * k, by omega⟩
            · exact show kronStep (k := k) 1 pauliSigma2 ∈ R by
                simpa [diracGamma] using hgam_mem ⟨2 * k + 1, by omega⟩
        exact hle (pauli_adjoin_eq_top ▸ Algebra.mem_top)
      let iL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ →ₐ[ℂ]
          Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
        (kronStepAlgEquiv k).toAlgHom.comp Algebra.TensorProduct.includeLeft
      have hleft_cliff : (diracMatrixAlgHom k).range ≤ R.comap iL := by
        rintro _ ⟨x, rfl⟩; change iL (diracMatrixAlgHom k x) ∈ R
        induction x using CliffordAlgebra.induction with
        | algebraMap z => rw [AlgHom.commutes]; exact (R.comap iL).algebraMap_mem z
        | ι w => induction w using TensorProduct.inductionOn with
          | tmul z v =>
            rw [tmul_eq_sum_piBasisFun, map_sum, map_sum, map_sum]; refine sum_mem fun j _ ↦ ?_
            rw [map_smul, map_smul, map_smul, diracMatrixAlgHom_ι_single]; refine R.smul_mem ?_ _
            have hmul := mul_mem (by simpa [diracGamma, j.isLt] using hgam_mem ⟨j.val, by omega⟩ :
              kronStep (diracGamma k j) pauliGamma ∈ R) (hright_mem pauliGamma)
            rwa [kronStep_mul, mul_one, pauli_rels.2.2.1] at hmul
          | add _ _ hw hw' => simp only [map_add]; exact R.add_mem hw hw'
        | add _ _ hx hy => simp only [map_add]; exact R.add_mem hx hy
        | mul _ _ hx hy => simp only [map_mul]; exact R.mul_mem hx hy
      rw [eq_top_iff]; intro M _; rw [Matrix.matrix_eq_sum_single M]
      refine sum_mem fun r _ ↦ sum_mem fun c _ ↦ ?_
      rw [show Matrix.single r c (M r c) = M r c • Matrix.single r c (1 : ℂ) by simp]
      refine R.smul_mem ?_ _
      obtain ⟨⟨r₁, r₂⟩, hr⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨c₁, c₂⟩, hc⟩ := finProdFinEquiv.surjective c
      have hiff {x y : Fin (2 ^ (k + 1))} {x₁ y₁ : Fin (2 ^ k)} {x₂ y₂ : Fin 2}
          (hx : finProdFinEquiv (x₁, x₂) = x) (hy : finProdFinEquiv (y₁, y₂) = y) :
          x = y ↔ x₁ = y₁ ∧ x₂ = y₂ :=
        ⟨fun h ↦ Prod.ext_iff.mp (finProdFinEquiv.injective (Fin.ext (show
            (finProdFinEquiv (x₁, x₂) : ℕ) = (finProdFinEquiv (y₁, y₂) : ℕ) by rw [hx, hy, h]))),
          fun ⟨h1, h2⟩ ↦ by subst h1 h2; rw [← hx, ← hy]⟩
      rw [show Matrix.single r c (1 : ℂ) =
          kronStep (Matrix.single r₁ c₁ 1) (Matrix.single r₂ c₂ 1) from by
        ext a b; obtain ⟨⟨a₁, a₂⟩, ha⟩ := finProdFinEquiv.surjective a
        obtain ⟨⟨b₁, b₂⟩, hb⟩ := finProdFinEquiv.surjective b
        simp only [Matrix.single_apply, hiff hr ha, hiff hc hb]
        rw [kronStep_apply, ← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.single_apply, Matrix.single_apply]
        by_cases h1 : r₁ = a₁ <;> by_cases h2 : r₂ = a₂ <;>
          by_cases h3 : c₁ = b₁ <;> by_cases h4 : c₂ = b₂ <;> simp [h1, h2, h3, h4],
        ← mul_one (Matrix.single r₁ c₁ 1), ← one_mul (Matrix.single r₂ c₂ 1), ← kronStep_mul]
      exact mul_mem (hleft_cliff (ih ▸ Algebra.mem_top)) (hright_mem _)
  have hdim : Module.finrank ℂ (CliffordAlgebra ((diracQuadForm k).baseChange ℂ)) =
      Module.finrank ℂ (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
    rw [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_baseChange, Module.finrank_fin_fun,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← pow_add, ← two_mul]
  exact ⟨fun _ _ h ↦ (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (diracMatrixAlgHom k).toLinearMap) hdim).mpr (hsurj k) h, hsurj k⟩

/-- **Dirac matrix isomorphism**: `CliffordAlgebra ((diracQuadForm k).baseChange ℂ)` is
`ℂ`-algebra isomorphic to `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ` for every `k : ℕ`. -/
noncomputable def diracMatrixAlgEquiv (k : ℕ) :
    CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  AlgEquiv.ofBijective (diracMatrixAlgHom k) (diracMatrixAlgHom_bijective k)

/-- `diracMatrixAlgEquiv k` sends the `j`-th real basis generator to `diracGamma k j`. -/
theorem diracMatrixAlgEquiv_ι_single (k : ℕ) (j : Fin (2 * k)) :
    diracMatrixAlgEquiv k (ι ((diracQuadForm k).baseChange ℂ)
      (1 ⊗ₜ Pi.basisFun ℝ (Fin (2 * k)) j)) = diracGamma k j := diracMatrixAlgHom_ι_single k j

/-- **Dirac spinor representation**: `CliffordAlgebra ((diracQuadForm k).baseChange ℂ)` is
`ℂ`-algebra isomorphic to `Module.End ℂ (Fin (2 ^ k) → ℂ)` for every `k : ℕ`. -/
@[expose] noncomputable def diracSpinorEquiv (k : ℕ) :
    CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ (Fin (2 ^ k) → ℂ) :=
  (diracMatrixAlgEquiv k).trans Matrix.toLinAlgEquiv'

/-- `diracSpinorEquiv k` acts on spinors by matrix multiplication of `diracMatrixAlgEquiv k`. -/
@[simp] theorem diracSpinorEquiv_apply (k : ℕ)
    (a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ)) (x : Fin (2 ^ k) → ℂ) :
    diracSpinorEquiv k a x = diracMatrixAlgEquiv k a *ᵥ x := rfl

/-- **Euclidean Dirac spinor representation** on `EuclideanSpace ℂ (Fin (2 ^ k))`. -/
@[expose] noncomputable def diracEuclideanSpinorEquiv (k : ℕ) :
    CliffordAlgebra ((diracQuadForm k).baseChange ℂ) ≃ₐ[ℂ]
      Module.End ℂ (EuclideanSpace ℂ (Fin (2 ^ k))) :=
  (diracMatrixAlgEquiv k).trans (Matrix.toLpLinAlgEquiv 2)

/-- `diracMatrixAlgEquiv k` maps `complexIntSubring` into matrices with `GaussianInt` entries. -/
theorem diracMatrixAlgEquiv_mem_range_gaussianInt (k : ℕ)
    {a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ)}
    (ha : a ∈ complexIntSubring (diracQuadForm k) (Pi.basisFun ℝ (Fin (2 * k)))
      (diracQuadForm_isOrtho k) (fun j ↦ Or.inr (diracQuadForm_basis k j)))
    (r c : Fin (2 ^ k)) : ∃ g : GaussianInt, diracMatrixAlgEquiv k a r c = g := by
  let S_mat : Subring (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :=
    { carrier := {M | ∀ i j, ∃ g : GaussianInt, M i j = g}, zero_mem' := fun _ _ ↦ ⟨0, by simp⟩
      one_mem' := fun i j ↦ ⟨if i = j then 1 else 0, by by_cases h : i = j <;>
        simp [Matrix.one_apply, h, GaussianInt.toComplex_one, GaussianInt.toComplex_zero]⟩
      add_mem' := fun {M N} hM hN i j ↦ by
        obtain ⟨g₁, hg₁⟩ := hM i j; obtain ⟨g₂, hg₂⟩ := hN i j
        exact ⟨g₁ + g₂, by simp [hg₁, hg₂, GaussianInt.toComplex_add]⟩
      neg_mem' := fun {M} hM i j ↦ by
        obtain ⟨g, hg⟩ := hM i j; exact ⟨-g, by simp [hg, GaussianInt.toComplex_neg]⟩
      mul_mem' := fun {M N} hM hN i j ↦ by
        simp only [Matrix.mul_apply]
        choose f hf using fun l ↦ hM i l; choose f' hf' using fun l ↦ hN l j
        exact ⟨∑ l, f l * f' l, by simp [hf, hf', GaussianInt.toComplex_mul, map_sum]⟩ }
  have hbasis (s : Finset (Fin (2 * k))) : diracMatrixAlgEquiv k (basis
      ((diracQuadForm k).baseChange ℂ) ((Pi.basisFun ℝ (Fin (2 * k))).baseChange ℂ) s) ∈ S_mat := by
    rw [basis_eq_prod_map_sort
      (QuadraticForm.isOrthoᵢ_associated_baseChange (diracQuadForm_isOrtho k)) s, map_list_prod]
    refine list_prod_mem fun M hM ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hM; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    rw [Module.Basis.baseChange_apply, diracMatrixAlgEquiv_ι_single]
    exact diracGamma_mem_range_gaussianInt k j
  have hmem : diracMatrixAlgEquiv k a ∈ S_mat := by
    change a ∈ Submodule.span ℤ _ at ha
    refine Submodule.span_induction (p := fun x _ ↦ diracMatrixAlgEquiv k x ∈ S_mat) ?_
      (by rw [map_zero]; exact S_mat.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact S_mat.add_mem hu hv)
      (fun z _ _ hu ↦ by rw [map_zsmul]; exact S_mat.zsmul_mem hu z) ha
    rintro _ ⟨⟨s, bp⟩, rfl⟩; cases bp
    · exact hbasis s
    · simp only [↓reduceIte, map_smul]; intro i j; obtain ⟨g, hg⟩ := hbasis s i j
      exact ⟨⟨0, 1⟩ * g, by
        rw [Matrix.smul_apply, smul_eq_mul, hg, GaussianInt.toComplex_mul,
          GaussianInt.toComplex_def ⟨0, 1⟩]
        simp⟩
  exact hmem r c

/-- `diracMatrixAlgEquiv k` intertwines `conjStar` with conjugate transpose (`ᴴ`). -/
theorem diracMatrixAlgEquiv_conjStar (k : ℕ)
    (a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ)) :
    diracMatrixAlgEquiv k (conjStar (diracQuadForm k) a) = (diracMatrixAlgEquiv k a)ᴴ := by
  induction a using CliffordAlgebra.induction with
  | algebraMap z => simp [Algebra.algebraMap_eq_smul_one]
  | ι w => induction w using TensorProduct.inductionOn with
    | tmul z v =>
      rw [tmul_eq_sum_piBasisFun]; simp only [map_sum, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smulₛₗ, conjStar_ι_tmul, map_one, smul_neg, map_neg, map_smul,
        diracMatrixAlgEquiv_ι_single, map_smul, Matrix.conjTranspose_smul,
        diracMatrixAlgEquiv_ι_single, diracGamma_conjTranspose, smul_neg, starRingEnd_apply]
    | add _ _ hw hw' => simp only [map_add, hw, hw', Matrix.conjTranspose_add]
  | add _ _ hx hy => simp only [map_add, hx, hy, Matrix.conjTranspose_add]
  | mul _ _ hx hy => simp only [conjStar_mul, map_mul, hx, hy, Matrix.conjTranspose_mul]

/-- Compatibility of `diracSpinorEquiv k` with the Hermitian pairing `dotProduct (star u) v`. -/
theorem dotProduct_star_diracSpinorEquiv (k : ℕ)
    (a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ)) (x y : Fin (2 ^ k) → ℂ) :
    star (diracSpinorEquiv k a x) ⬝ᵥ y =
      star x ⬝ᵥ diracSpinorEquiv k (conjStar (diracQuadForm k) a) y := by
  simp only [diracSpinorEquiv_apply, diracMatrixAlgEquiv_conjStar, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec]

/-- Compatibility of `diracSpinorEquiv k` with the standard Euclidean Hermitian inner product on
`Fin (2 ^ k) → ℂ`. -/
theorem inner_diracSpinorEquiv_left (k : ℕ)
    (a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ)) (x y : Fin (2 ^ k) → ℂ) :
    ⟪WithLp.toLp 2 (diracSpinorEquiv k a x), WithLp.toLp 2 y⟫_ℂ =
      ⟪WithLp.toLp 2 x, WithLp.toLp 2 (diracSpinorEquiv k (conjStar (diracQuadForm k) a) y)⟫_ℂ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, dotProduct, Pi.star_apply,
    mul_comm] using dotProduct_star_diracSpinorEquiv k a x y

/-- Compatibility of `diracEuclideanSpinorEquiv k` with the Hermitian inner product on
`EuclideanSpace ℂ (Fin (2 ^ k))`. -/
theorem inner_diracEuclideanSpinorEquiv_left (k : ℕ)
    (a : CliffordAlgebra ((diracQuadForm k).baseChange ℂ))
    (x y : EuclideanSpace ℂ (Fin (2 ^ k))) : ⟪diracEuclideanSpinorEquiv k a x, y⟫_ℂ =
      ⟪x, diracEuclideanSpinorEquiv k (conjStar (diracQuadForm k) a) y⟫_ℂ := by
  change ⟪WithLp.toLp 2 (diracMatrixAlgEquiv k a *ᵥ WithLp.ofLp x), y⟫_ℂ = ⟪x, WithLp.toLp 2
    (diracMatrixAlgEquiv k (conjStar (diracQuadForm k) a) *ᵥ WithLp.ofLp y)⟫_ℂ
  simpa only [diracSpinorEquiv_apply] using
    inner_diracSpinorEquiv_left k a (WithLp.ofLp x) (WithLp.ofLp y)
end DiracSpinor
end CliffordAlgebra
